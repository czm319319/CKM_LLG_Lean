import LimitsToLearning.Setup

/-!
# Inference under stochastic volatility: definitions and Assumption 12

The objects of Appendix J and Assumption 12 (`AssGarchClt`), used by Theorem J.1
(GarchInferenceNull.lean, GarchInference.lean).

Indexing (as in `Sample.lean`). Training row `s : Fin T` is the paper's `t = s + 1`:
`yIS s = y_{s+1}`, `eIS s = ε_{s+1}`, `fIS s = f_s`. Evaluation row `r : Fin m` is the paper's
`r + 1`: `yO r = y_{T+r+1}`, `eO r = η_{r+1} = ε_{T+r+1}`, `fO r = f_{T+r}`, and
`fhat r = (K y)_r = ŷ_{r+1}`. The martingale index `i : ℕ` is the paper's `t = i + 1`, so
`ξ_{i+1}` is `𝒢_{i+1}`-measurable and its conditional moments are taken given `𝒢_i`
(the convention of `AssHet`).

Observables (deterministic functions of a `Sample`): `B = A − W` (`Bmat`), the numerator `Q`
(`garchQ`), `π` (`garchPi`), `V̂_0` (`garchV0`), `ρ_c` (`rhoC`), `Λ(c)` (`garchLam`),
`V̂(c)` (`garchVc`) and `R̂²_{LB}` (`garchLB`). Unobservables: `h` (`garchH`), `π̄`
(`garchPiBar`), `c̄`, `ρ̄` (`cbar`, `rhoBar`, given a value of `b̄`), and `ξ_t`
(`Experiment.garchXi`).

Zero denominators and infinite values:
* `Q` is defined by the closed form `2m⁻¹ y_O'ŷ − y'By`. By (B.21) it equals
  `D − MSE_OOS + N̂`, hence `D(R²_OOS + 𝓛̂_rob)` when `D > 0`. As in the paper, the closed form
  is used throughout, including on `{D = 0}`.
* `R̂²_{LB}` is an infimum over `ℝ` taken in `EReal`, as the paper takes it in `[−∞, ∞]`: an
  unbounded-below set gives `−∞` and the empty set gives `+∞`. Lean's `sInf` on `ℝ` would give
  `0` in both cases.
* `c̄ = a/(a + b̄)` and `ρ̄ = ρ_{c̄}` use `x/0 = 0` on `{a + b̄ = 0}`. For the paper's
  `b̄ = E[b | 𝓗]` this event is null when `m > 0` (then `b̄ ≥ σ̲²` a.s. under Assumption 2). In
  `AssGarchClt`, `b̄` is any `𝓗`-measurable `b̄ ≥ 0` satisfying (a); on `{a + b̄ = 0}` one has
  `a = 0`, so `c̄ = 0`, the value of `a/(a + b̄)` at `a = 0` for every `b̄ > 0`.
* `E[ξ_t² | 𝒢_{t−1}]`, `v̄² = E[v² | 𝓗]`, `E[V̂(c̄) | 𝓗]` and the Lindeberg
  conditional moments are conditional expectations of nonnegative, possibly non-integrable
  variables. They enter through explicit real-valued versions (`CondEq`). The paper shows each
  is a.s. finite (`v̄² < ∞` by (B.6); the others likewise by Hölder's inequality), so real
  versions exist and this adds no hypothesis.
* Condition (b) `(m v̄²)⁻¹ = O_p(1)` is stated without division as
  `1 = O_p(m v̄²)` (`BigOPScale`): for every `ε > 0` there is `M` with
  `P(M m v̄² < 1) ≤ ε` eventually. As in the paper, the event `{v̄² = 0}` counts as an infinite
  inverse.
  (`AwayFromZeroInProb (m v̄²)`, a single level `c` with `P(m v̄² < c) → 0`, would be strictly
  stronger: it excludes e.g. `m v̄² ~ U(0, 1)` for all `n`.)
* Conditions (c), (d), (e) divide by `v̄²`; as in the paper, a ratio with a zero denominator is
  `0` (Lean's `x/0 = 0`). In (c) this makes `|v²/v̄² − 1| = 1` on `{v̄² = 0}`, so (c) already
  forces `P(v̄² = 0) → 0`, which (b) implies anyway.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology
open scoped Matrix

namespace Sample
variable {T m : ℕ} (x : Sample T m)

/-- `B = A − W`, `W = diag(A)`. -/
noncomputable def Bmat : Matrix (Fin T) (Fin T) ℝ := x.A - Matrix.diagonal x.w

/-- The numerator of the robust statistic, `Q = 2m⁻¹ y_O'ŷ − y'By`, which equals
`D − MSE_OOS + N̂` by (B.21). -/
noncomputable def garchQ : ℝ := 2 / (m : ℝ) * (x.yO ⬝ᵥ x.fhat) - quadForm x.Bmat x.yIS

/-- `π = 2(m⁻¹ K'y_O − By)` (J.3). -/
noncomputable def garchPi : Fin T → ℝ :=
  (2 : ℝ) • ((1 / (m : ℝ)) • (x.Kᵀ *ᵥ x.yO) - x.Bmat *ᵥ x.yIS)

/-- `V̂_0 = 4 ∑_t y_t² (∑_{s<t} B_ts y_s)² + 4m⁻² ∑_r y_{T+r}² ŷ_r²` (J.2). -/
noncomputable def garchV0 : ℝ :=
  4 * ∑ t, x.yIS t ^ 2 * (∑ s ∈ Finset.Iio t, x.Bmat t s * x.yIS s) ^ 2
    + 4 / (m : ℝ) ^ 2 * ∑ r, x.yO r ^ 2 * x.fhat r ^ 2

/-- `ρ_c = c(1 + κ𝓛̂)`. -/
noncomputable def rhoC (κ c : ℝ) : ℝ := c * (1 + κ * x.Lhat)

/-- `Λ(c) = Q − ρ_c D` (J.3). -/
noncomputable def garchLam (κ c : ℝ) : ℝ := x.garchQ - x.rhoC κ c * x.D

/-- `V̂(c) = ∑_t y_t² π_t² + m⁻² ∑_r (2 y_{T+r} ŷ_r − ρ_c y_{T+r}²)²` (J.3). -/
noncomputable def garchVc (κ c : ℝ) : ℝ :=
  ∑ t, x.yIS t ^ 2 * x.garchPi t ^ 2
    + 1 / (m : ℝ) ^ 2 * ∑ r, (2 * x.yO r * x.fhat r - x.rhoC κ c * x.yO r ^ 2) ^ 2

/-- `R̂²_{LB} = inf {c ∈ ℝ : Λ(c) ≤ z V̂(c)^{1/2}}` (J.4), with `z` the critical value
(`z = z_{1−γ}`), taken in `EReal` as the paper takes it in `[−∞, ∞]`: `−∞` if the set is
unbounded below, `+∞` if it is empty. -/
noncomputable def garchLB (κ z : ℝ) : EReal :=
  sInf ((fun c : ℝ => (c : EReal)) '' {c : ℝ | x.garchLam κ c ≤ z * Real.sqrt (x.garchVc κ c)})

/-- `h = m⁻¹ K'f_O − BF`. -/
noncomputable def garchH : Fin T → ℝ := (1 / (m : ℝ)) • (x.Kᵀ *ᵥ x.fO) - x.Bmat *ᵥ x.fIS

/-- `π̄_t = 2h_t − 2 ∑_{s<t} B_ts ε_s` (J.5). -/
noncomputable def garchPiBar (t : Fin T) : ℝ :=
  2 * x.garchH t - 2 * ∑ s ∈ Finset.Iio t, x.Bmat t s * x.eIS s

/-- `c̄ = a/(a + b̄)` for a value `bb` of `b̄` (Assumption 12(e)). -/
noncomputable def cbar (bb : ℝ) : ℝ := x.a / (x.a + bb)

/-- `ρ̄ = (1 + κ𝓛̂) a/(a + b̄) = ρ_{c̄}`. -/
noncomputable def rhoBar (κ bb : ℝ) : ℝ := x.rhoC κ (x.cbar bb)

end Sample

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

namespace Experiment
variable (E : Experiment Ω)

/-- The martingale increments `ξ_{i+1}` of (J.5), given `κ` and a choice of `b̄` (the paper's
`E[b | 𝓗]`; in `AssGarchClt` any `𝓗`-measurable `b̄ ≥ 0` satisfying condition (a)):
* training rows `i < T`: `ξ_{i+1} = ε_{i+1} π̄_{i+1}`;
* evaluation rows `i = T + r`, `r < m`:
  `ξ_{T+r+1} = m⁻¹ [2η (ŷ − ρ̄ f_{T+r}) − ρ̄ (η² − σ²_{T+r+1})]` with `η = ε_{T+r+1}`;
* `0` for `i ≥ T + m`. -/
noncomputable def garchXi (κ : ℝ) (bbar : Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if h : i < E.T then (E.sample ω).eIS ⟨i, h⟩ * (E.sample ω).garchPiBar ⟨i, h⟩
  else if h' : i < E.T + E.m then
    1 / (E.m : ℝ) *
      (2 * (E.sample ω).eO ⟨i - E.T, by omega⟩ * ((E.sample ω).fhat ⟨i - E.T, by omega⟩
          - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨i - E.T, by omega⟩)
        - (E.sample ω).rhoBar κ (bbar ω)
          * ((E.sample ω).eO ⟨i - E.T, by omega⟩ ^ 2 - E.sig2 (i + 1) ω))
  else 0

end Experiment

/-- Assumption 12 for a sequence of experiments, with `κ = κ n` (`κ` may vary with `n`; the
paper fixes it, a special case) and explicit versions:
* `bbar n`, an `𝓗`-measurable `b̄ ≥ 0` (the paper's `E[b | 𝓗]`; the proof uses only
  condition (a), so the identity `b̄ = E[b | 𝓗]` is not required);
* `s n i` of `E[ξ_{i+1}² | 𝒢_i]` (`𝒢_i`-measurable, `≥ 0`), so `v² = ∑_{i<T+m} s n i`;
* `vbar2 n` of `v̄² = E[v² | 𝓗]` (`𝓗`-measurable, `≥ 0`);
* `EVc n` of `E[V̂(c̄) | 𝓗]` (`𝓗`-measurable, `≥ 0`);
* `Lind n δ i` of `E[ξ_{i+1}² 1{|ξ_{i+1}| > δ v̄} | 𝒢_i]` (`𝒢_i`-measurable, `≥ 0`), `δ > 0`.
Conditions: `κ𝓛̂ = O_p(1)`, `a = O_p(1)`, `m⁻¹ ∑_r (f_{T+r−1}⁴ + ŷ_r⁴) = O_p(1)`, and (a)–(e).
See the module docstring for (b) and for the divisions by `v̄²`. -/
structure AssGarchClt (P : Measure Ω) (E : ℕ → Experiment Ω) (κ : ℕ → ℝ)
    (bbar : ℕ → Ω → ℝ) (s : ℕ → ℕ → Ω → ℝ) (vbar2 EVc : ℕ → Ω → ℝ)
    (Lind : ℕ → ℝ → ℕ → Ω → ℝ) : Prop where
  bbar_meas : ∀ n, Measurable[(E n).H] (bbar n)
  bbar_nonneg : ∀ n ω, 0 ≤ bbar n ω
  s_meas : ∀ n i, Measurable[(E n).G i] (s n i)
  s_nonneg : ∀ n i ω, 0 ≤ s n i ω
  /-- `s n i = E[ξ_{i+1}² | 𝒢_i]`. -/
  s_def : ∀ n i, CondEq P ((E n).G i)
    (fun ω => (E n).garchXi (κ n) (bbar n) i ω ^ 2) (s n i)
  vbar2_meas : ∀ n, Measurable[(E n).H] (vbar2 n)
  vbar2_nonneg : ∀ n ω, 0 ≤ vbar2 n ω
  /-- `v̄² = E[v² | 𝓗]` with `v² = ∑_{t=1}^{T+m} E[ξ_t² | 𝒢_{t−1}]`. -/
  vbar2_def : ∀ n, CondEq P (E n).H
    (fun ω => ∑ i ∈ Finset.range ((E n).T + (E n).m), s n i ω) (vbar2 n)
  EVc_meas : ∀ n, Measurable[(E n).H] (EVc n)
  EVc_nonneg : ∀ n ω, 0 ≤ EVc n ω
  /-- `EVc = E[V̂(c̄) | 𝓗]`, `c̄ = a/(a + b̄)`. -/
  EVc_def : ∀ n, CondEq P (E n).H
    (fun ω => ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω))) (EVc n)
  Lind_meas : ∀ n δ i, 0 < δ → Measurable[(E n).G i] (Lind n δ i)
  Lind_nonneg : ∀ n δ i ω, 0 < δ → 0 ≤ Lind n δ i ω
  /-- `Lind n δ i = E[ξ_{i+1}² 1{|ξ_{i+1}| > δ v̄} | 𝒢_i]`. -/
  Lind_def : ∀ n δ i, 0 < δ → CondEq P ((E n).G i)
    (fun ω => if δ * Real.sqrt (vbar2 n ω) < |(E n).garchXi (κ n) (bbar n) i ω|
      then (E n).garchXi (κ n) (bbar n) i ω ^ 2 else 0) (Lind n δ i)
  /-- `κ𝓛̂ = O_p(1)`. -/
  kappaL : BigOP P (fun n ω => κ n * ((E n).sample ω).Lhat)
  /-- `a = E_OOS[f²] = O_p(1)`. -/
  a_bdd : BigOP P (fun n ω => ((E n).sample ω).a)
  /-- `m⁻¹ ∑_r (f_{T+r−1}⁴ + ŷ_r⁴) = O_p(1)`. -/
  moment4 : BigOP P (fun n ω =>
    avgO (fun r => ((E n).sample ω).fO r ^ 4 + ((E n).sample ω).fhat r ^ 4))
  /-- (a) `b − b̄ →_p 0`. -/
  cond_a : LittleOP P (fun n ω => (E n).b ω - bbar n ω)
  /-- (b) `(m v̄²)⁻¹ = O_p(1)`, as `1 = O_p(m v̄²)` (see the module docstring). -/
  cond_b : BigOPScale P (fun _ _ => 1) (fun n ω => ((E n).m : ℝ) * vbar2 n ω)
  /-- (c) `v²/v̄² →_p 1`. -/
  cond_c : LittleOP P (fun n ω =>
    (∑ i ∈ Finset.range ((E n).T + (E n).m), s n i ω) / vbar2 n ω - 1)
  /-- (d) `v̄⁻² ∑_t E[ξ_t² 1{|ξ_t| > δ v̄} | 𝒢_{t−1}] →_p 0` for every `δ > 0`. -/
  cond_d : ∀ δ : ℝ, 0 < δ → LittleOP P (fun n ω =>
    (∑ i ∈ Finset.range ((E n).T + (E n).m), Lind n δ i ω) / vbar2 n ω)
  /-- (e) `(V̂(c̄) − E[V̂(c̄) | 𝓗])/v̄² →_p 0`. -/
  cond_e : LittleOP P (fun n ω =>
    (((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω)) - EVc n ω)
      / vbar2 n ω)

end LimitsToLearning
