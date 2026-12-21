import LimitsToLearning.LLG
import LimitsToLearning.RidgeConditions
import LimitsToLearning.SpectralBounds

/-!
# Feedback setup: definitions for Appendix G

Definitions for Theorem G.1, Proposition G.1, Theorems G.2 and G.3, Lemma G.3,
Propositions G.2 and G.3, and case (b) of Theorem 1, Theorem 2 and Theorem I.1.

1. **Generic filtration** (Theorem G.1): `AssFeedback P E F K C0 sigLow` over an
   arbitrary filtration `F : ℕ → MeasurableSpace Ω`: `F t` is the paper's
   `𝓕_t^+`, and `E.f`, `E.eps`, `E.sig2` are the conditional mean, innovation and variance
   relative to it. `AdaptedKernel` is `CausalKernel` with adaptedness in place of
   `𝓗`-measurability. `feedbackXi` is `Ξ` of (G.1).
2. **Feedback frames**: the partitioned-ridge objects `K_⊥, H_⊥, A_⊥, Λ, Λ_O,
   Λ^𝓗, M_Λ, ψ_f, G, Υ, γ_H, γ_A, χ, ϱ, g_⊥, ι` of a frame `(Z, S, U, Θ)` (exogenous
   signals, actual signals, feedback directions, responses) at a penalty `z`.
3. **Designs**: `LowRankDesign` (G.3) and `GeneralDesign`
   (G.6); the signals are *defined* by the model equation from the
   experiment's `f`, `ε`, so the model holds by construction.
4. **Hypothesis bundles**: `LowRankHyp` (hypotheses of Theorem G.2), `GeneralHypRatio`
   (hypotheses of Theorem G.3 together with `P/T = O(1)`), and the four assumptions
   `AssFeedbackRobRatio` (Assumption 6 together with `P/T = O(1)`), `AssFeedbackLlg` (Assumption 7),
   `AssFeedbackClt` (Assumption 8), `AssFeedbackCltTc` (Assumption 9).

Conventions. In every design the experiment's `𝓗` is the paper's `𝓗_Z`, so `E.G t` is
`𝒢_t^Z = 𝓗_Z ∨ σ(ε_1, …, ε_t)`, and `AssHetInnov P E C sigLow` (Setup.lean) states the
innovation conditions of Theorem G.2 (`E[ε_{t+1} | 𝒢_t^Z] = 0`,
`σ²_{t+1} = E[ε²_{t+1} | 𝒢_t^Z] ≥ σ̲²`, `sup_t E[ε⁴_{t+1} | 𝓗_Z] ≤ C_Z`, `C_Z` and `f`
`𝓗_Z`-measurable). The penalty is positive pointwise (`z > 0`: ridge regression (12) is
defined with `z > 0`, while `z⁻¹ = O_p(1)` alone would allow `z ≤ 0`). Training row
`s : Fin T` carries signal `S_s`, `f_s` and `ε_{s+1}` (paper row `s + 1`); evaluation row
`t : Fin m` carries `S_{T+t}`, `f_{T+t}`, `ε_{T+t+1}`. Vectors in `ℝ^J` are `Fin J → ℝ`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## 1. Generic filtration (Theorem G.1) -/

/-- A kernel with `T'` columns adapted to the filtration `F` and causal ((N.2), 0-based):
evaluation row `t` (date `T + t`) is `F_{T+t}`-measurable and puts no weight on `y_{s+1}` for
`s ≥ T + t`. This is `CausalKernel` with `𝓗`-measurability replaced by adaptedness (in case (b)
the weights depend on the training innovations). -/
structure AdaptedKernel (E : Experiment Ω) (F : ℕ → MeasurableSpace Ω) {T' : ℕ}
    (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) : Prop where
  meas : ∀ (t : Fin E.m) (s : Fin T'), Measurable[F (E.T + (t : ℕ))] (fun ω => K ω t s)
  causal : ∀ ω (t : Fin E.m) (s : Fin T'), E.T + (t : ℕ) ≤ (s : ℕ) → K ω t s = 0

/-- Hypotheses of Theorem G.1 for one experiment over a generic filtration
`F` (`F t = 𝓕_t^+`), with forecast weights `K`:
* `F` is a filtration of sub-σ-fields; `f_t`, `σ²_{t+1}` are `F_t`-measurable and `ε_{t+1}` is
  `F_{t+1}`-measurable;
* `E[ε_{t+1} | F_t] = 0` (localized on `{C₀ ≤ M}`) and `σ²_{t+1} = E[ε²_{t+1} | F_t]`;
* `σ²_{t+1} ≥ σ̲² > 0` (non-random);
* `C₀` is `F_0`-measurable and `sup_t E[ε⁴_{t+1} | F_0] ≤ C₀`;
* each evaluation forecast `f̂_t` (row `t`, date `T + t`) is `F_{T+t}`-measurable.
`C₀ = O_p(1)`, `m → ∞` and `a, B̂, ε'Aε = O_p(1)` are sequence-level hypotheses of the
theorems that use this structure. The paper's `T → ∞` is not assumed; `q` enters part (ii) only
through (35). -/
structure AssFeedback (P : Measure Ω) (E : Experiment Ω) (F : ℕ → MeasurableSpace Ω) {T' : ℕ}
    (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (C0 : Ω → ℝ) (sigLow : ℝ) : Prop where
  F_le : ∀ t, F t ≤ mΩ
  F_mono : ∀ t, F t ≤ F (t + 1)
  f_meas : ∀ t, Measurable[F t] (E.f t)
  eps_meas : ∀ t, Measurable[F (t + 1)] (E.eps (t + 1))
  sig2_meas : ∀ t, Measurable[F t] (E.sig2 (t + 1))
  sig2_nonneg : ∀ t ω, 0 ≤ E.sig2 t ω
  /-- `E[ε_{t+1} | F_t] = 0`, localized on `{C₀ ≤ M}`. -/
  mds : ∀ t, CondMeanZeroLoc P (F t) (E.eps (t + 1)) C0
  /-- `σ²_{t+1} = E[ε²_{t+1} | F_t]`. -/
  sig2_def : ∀ t, CondEq P (F t) (fun ω => E.eps (t + 1) ω ^ 2) (E.sig2 (t + 1))
  sigLow_pos : 0 < sigLow
  sig2_low : ∀ t ω, sigLow ≤ E.sig2 (t + 1) ω
  C0_meas : Measurable[F 0] C0
  /-- `sup_t E[ε⁴_{t+1} | F_0] ≤ C₀`. -/
  fourth : ∀ t, CondLE P (F 0) (fun ω => E.eps (t + 1) ω ^ 4) C0
  /-- `f̂_t` is `F_{T+t}`-measurable. -/
  fhat_meas : ∀ t : Fin E.m, Measurable[F (E.T + (t : ℕ))] (fun ω => (E.sampleK K ω).fhat t)

/-- `X₁ = ∑_s w_s f_{s−1} ε_s` (G.1). -/
noncomputable def feedbackX1 (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', (E.sampleK K ω).w s * E.f s ω * E.eps ((s : ℕ) + 1) ω

/-- `X₂ = ∑_{s ≠ r} A_sr ε_s ε_r` (G.1). -/
noncomputable def feedbackX2 (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', ∑ r : Fin T',
    if s ≠ r then (E.sampleK K ω).A s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω else 0

/-- `X₃ = g'Kε/m`, `g = f_OOS − K f_IS` (G.1). -/
noncomputable def feedbackX3 (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  (RobustPieces.g E K ω ⬝ᵥ (K ω *ᵥ (E.sampleK K ω).eIS)) / E.m

/-- The feedback term `Ξ = 2X₁ − X₂ + 2X₃` of (G.1), in `RobustPieces` terms
`Ξ = Ncross − Ooff − Z2` (`feedbackXi_eq`). -/
noncomputable def feedbackXi (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  RobustPieces.Ncross E K ω - RobustPieces.Ooff E K ω - RobustPieces.Z2 E K ω

/-- `Ξ = 2X₁ − X₂ + 2X₃` ((G.1); uses the symmetry of `A`). Proposition G.1 treats
`X₁, X₂, X₃` separately. -/
theorem feedbackXi_eq (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) :
    feedbackXi E K ω = 2 * feedbackX1 E K ω - feedbackX2 E K ω + 2 * feedbackX3 E K ω := by
  set e : Fin T' → ℝ := fun s => E.eps ((s : ℕ) + 1) ω with he
  set A := (E.sampleK K ω).A with hAd
  have hA : ∀ s r, A s r = A r s := fun s r => by
    simp only [hAd, Sample.A, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have h1 : RobustPieces.Ncross E K ω = 2 * feedbackX1 E K ω := by
    simp only [RobustPieces.Ncross, feedbackX1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : RobustPieces.Z2 E K ω = -(2 * feedbackX3 E K ω) := by
    simp only [RobustPieces.Z2, feedbackX3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_div, Experiment.sampleK, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have h2 : RobustPieces.Ooff E K ω = feedbackX2 E K ω := by
    have key : ∀ s r : Fin T', (if s ≠ r then A s r * e s * e r else 0)
        = (if r < s then A s r * e s * e r else 0) + (if s < r then A s r * e s * e r else 0) := by
      intro s r
      rcases lt_trichotomy r s with h | h | h
      · simp [h, h.ne', not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne, not_lt.2 h.le]
    have hswap : ∑ s : Fin T', ∑ r : Fin T', (if s < r then A s r * e s * e r else 0)
        = ∑ s : Fin T', ∑ r : Fin T', (if r < s then A s r * e s * e r else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [hA r s]; ring
    have hO : RobustPieces.Ooff E K ω
        = 2 * ∑ s : Fin T', ∑ r : Fin T', (if r < s then A s r * e s * e r else 0) := by
      simp only [RobustPieces.Ooff, RobustPieces.Ytr, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [he, hAd]; ring
    have hX : feedbackX2 E K ω = ∑ s : Fin T', ∑ r : Fin T', (if s ≠ r then A s r * e s * e r else 0) :=
      rfl
    rw [hO, hX]
    simp only [key, Finset.sum_add_distrib, hswap]
    ring
  rw [feedbackXi, h1, h2, h3]
  ring

/-- An `𝓗`-measurable causal kernel is adapted to any filtration that contains `𝓗`. -/
theorem CausalKernel.toAdapted {E : Experiment Ω} {F : ℕ → MeasurableSpace Ω} {T' : ℕ}
    {K : Ω → Matrix (Fin E.m) (Fin T') ℝ} (hK : CausalKernel E K) (hF : ∀ t, E.H ≤ F t) :
    AdaptedKernel E F K :=
  ⟨fun t s => (hK.meas t s).mono (hF _) le_rfl, hK.causal⟩

/-- Assumption 2 with a causal `𝓗`-measurable kernel gives the hypotheses of Theorem G.1
with `F = 𝒢` (`F_t = 𝒢_t`) and `C₀ = C_𝓗`. -/
theorem AssHet.toAssFeedback {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    {T' : ℕ} {K : Ω → Matrix (Fin E.m) (Fin T') ℝ} (h : AssHet P E C sigLow)
    (hK : CausalKernel E K) : AssFeedback P E E.G K C sigLow := by
  have hG0 : E.G 0 ≤ E.H :=
    sup_le le_rfl (iSup₂_le fun i hi => absurd (hi.1.trans hi.2) (by omega))
  refine
    { F_le := h.G_le
      F_mono := fun t => E.G_mono (Nat.le_succ t)
      f_meas := fun t => (h.f_meas t).mono (E.H_le_G t) le_rfl
      eps_meas := fun t => E.measurable_eps_G (by omega) le_rfl
      sig2_meas := h.sig2_meas
      sig2_nonneg := h.sig2_nonneg
      mds := h.mds
      sig2_def := h.sig2_def
      sigLow_pos := h.sigLow_pos
      sig2_low := h.sig2_low
      C0_meas := h.C_meas.mono (E.H_le_G 0) le_rfl
      fourth := fun t => (h.fourth t).of_le hG0
      fhat_meas := fun t => ?_ }
  simp only [Experiment.sampleK, Sample.fhat, Sample.yIS, Matrix.mulVec, dotProduct, Pi.add_apply]
  refine Finset.measurable_sum _ fun s _ => ?_
  by_cases hs : E.T + (t : ℕ) ≤ (s : ℕ)
  · have e : (fun ω => K ω t s * (E.f s ω + E.eps ((s : ℕ) + 1) ω)) = fun _ => 0 :=
      funext fun ω => by rw [hK.causal ω t s hs, zero_mul]
    rw [e]
    exact measurable_const
  · push Not at hs
    exact ((hK.meas t s).mono (E.H_le_G _) le_rfl).mul
      (((h.f_meas s).mono (E.H_le_G _) le_rfl).add
        (E.measurable_eps_G (by omega) (by omega)))

/-! ## 2. Feedback frames and the partitioned-ridge objects -/

/-- The ridge hat matrix of the training signals `Sg 0, …, Sg (T−1)`:
`H = S(zI + S'S/T)⁻¹S'/T`. -/
noncomputable def ridgeHat {P : ℕ} (Sg : ℕ → Fin P → ℝ) (z : ℝ) (T : ℕ) :
    Matrix (Fin T) (Fin T) ℝ :=
  ridgeHatM z (sigTrain Sg T)

/-- A feedback frame: exogenous signals `Z_t`, actual signals `S_t`, feedback directions `U`
(`P × J`) and responses `Θ_j ∈ ℝ^J`. For the lowrank design `U` is the paper's `U` and `Θ` its
`Θ`; for the general design at `J` directions, `U = U_J` and `Θ_j = U_J'φ_j`. -/
structure FeedbackFrame (Ω : Type) (P J : ℕ) where
  Z : ℕ → Ω → Fin P → ℝ
  S : ℕ → Ω → Fin P → ℝ
  U : Matrix (Fin P) (Fin J) ℝ
  Θ : ℕ → Fin J → ℝ

namespace FeedbackFrame

variable {P J : ℕ} (F : FeedbackFrame Ω P J) (E : Experiment Ω) (z : ℝ) (ω : Ω)

/-- `(I − UU')Z_t`: the exogenous signals with the feedback directions removed. -/
def Zperp (t : ℕ) (ω : Ω) : Fin P → ℝ := (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω

/-- The actual forecast weights: ridge regression (12) on the signals `S_t` at penalty `z`. -/
noncomputable def Kfb : Matrix (Fin E.m) (Fin E.T) ℝ := ridgeKernel (fun t => F.S t ω) z E.T E.m

/-- `K_⊥`: ridge weights on `(I − UU')Z_t` at the same penalty. -/
noncomputable def Kperp : Matrix (Fin E.m) (Fin E.T) ℝ :=
  ridgeKernel (fun t => F.Zperp t ω) z E.T E.m

/-- `H_⊥`: the training hat matrix of that ridge regression. -/
noncomputable def Hperp : Matrix (Fin E.T) (Fin E.T) ℝ := ridgeHat (fun t => F.Zperp t ω) z E.T

/-- `A_⊥ = K_⊥'K_⊥/m`. -/
noncomputable def Aperp : Matrix (Fin E.T) (Fin E.T) ℝ :=
  (1 / (E.m : ℝ)) • ((F.Kperp E z ω)ᵀ * F.Kperp E z ω)

/-- Feedback coordinates `U'S_t` at date `t`. -/
def coord (t : ℕ) (ω : Ω) : Fin J → ℝ := F.Uᵀ *ᵥ F.S t ω

/-- The innovation part of the feedback coordinates at date `t`: `∑_{j<t} Θ_j ε_{t−j}`
(row `t` of `𝚯ε`). -/
def thetaEps (t : ℕ) (ω : Ω) : Fin J → ℝ :=
  ∑ j ∈ Finset.range t, E.eps (t - j) ω • F.Θ j

/-- `Λ^𝓗_t = U'S_t − ∑_{j<t} Θ_j ε_{t−j}`: the paper's `Λ^𝓗`, the feedback coordinates with
the innovations removed, so that `Λ = Λ^𝓗 + 𝚯ε` holds by definition. In both designs it is
`𝓗_Z`-measurable, and it equals `E[Λ | 𝓗_Z]` whenever `Λ` is integrable. -/
def coordH (t : ℕ) (ω : Ω) : Fin J → ℝ := F.coord t ω - F.thetaEps E t ω

/-- `Λ ∈ ℝ^{T×J}`: training feedback coordinates (row `s` is `(U'S_s)'`). -/
def Lam : Matrix (Fin E.T) (Fin J) ℝ := sigTrain (fun t => F.coord t ω) E.T

/-- `Λ_O ∈ ℝ^{m×J}`: evaluation feedback coordinates. -/
def LamO : Matrix (Fin E.m) (Fin J) ℝ := sigEval (fun t => F.coord t ω) E.T E.m

/-- `Λ^𝓗` (training rows). -/
def LamH : Matrix (Fin E.T) (Fin J) ℝ := sigTrain (fun t => F.coordH E t ω) E.T

/-- `Λ^𝓗_O` (evaluation rows). -/
def LamHO : Matrix (Fin E.m) (Fin J) ℝ := sigEval (fun t => F.coordH E t ω) E.T E.m

/-- `M_Λ = zI_J + Λ'(I − H_⊥)Λ/T`. -/
noncomputable def Mlam : Matrix (Fin J) (Fin J) ℝ :=
  z • (1 : Matrix (Fin J) (Fin J) ℝ)
    + (1 / (E.T : ℝ)) • ((F.Lam E ω)ᵀ * (1 - F.Hperp E z ω) * F.Lam E ω)

/-- `ψ_f = Λ'(I − H_⊥)f/T`, `f = (f_0, …, f_{T−1})'`. -/
noncomputable def psiF : Fin J → ℝ :=
  (1 / (E.T : ℝ)) • (((F.Lam E ω)ᵀ * (1 - F.Hperp E z ω)) *ᵥ fun s : Fin E.T => E.f s ω)

/-- `G = Λ_O − K_⊥Λ`. -/
noncomputable def Gmat : Matrix (Fin E.m) (Fin J) ℝ := F.LamO E ω - F.Kperp E z ω * F.Lam E ω

/-- `Υ = G'G/m`. -/
noncomputable def Ups : Matrix (Fin J) (Fin J) ℝ :=
  (1 / (E.m : ℝ)) • ((F.Gmat E z ω)ᵀ * F.Gmat E z ω)

/-- `γ_H = T⁻¹ ∑_{s=1}^T σ_s² ∑_{k=1}^{T−s} (H_⊥)_{s+k,s} Θ_{k−1}` (G.4). In Lean
indices (0-based rows): `T⁻¹ ∑_{s<T} σ²_{s+1} ∑_{s<r<T} (H_⊥)_{r,s} Θ_{r−s−1}`. -/
noncomputable def gammaH : Fin J → ℝ :=
  (1 / (E.T : ℝ)) • ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω •
    ∑ r ∈ Finset.univ.filter (s < ·), F.Hperp E z ω r s • F.Θ ((r : ℕ) - (s : ℕ) - 1)

/-- `γ_A = ∑_{s=1}^T σ_s² ∑_{k=1}^{T−s} (A_⊥)_{s+k,s} Θ_{k−1}` (G.4). -/
noncomputable def gammaA : Fin J → ℝ :=
  ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω •
    ∑ r ∈ Finset.univ.filter (s < ·), F.Aperp E z ω r s • F.Θ ((r : ℕ) - (s : ℕ) - 1)

/-- `χ = Λ̌'ε/T = Λ'(I − H_⊥)ε/T` (Step 3 of the proof of Theorem G.2),
`ε = (ε_1, …, ε_T)'`. -/
noncomputable def chi : Fin J → ℝ :=
  (1 / (E.T : ℝ)) • (((F.Lam E ω)ᵀ * (1 - F.Hperp E z ω)) *ᵥ fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω)

/-- `ϱ = G'K_⊥ε/m` (Step 3 of the proof of Theorem G.2). -/
noncomputable def rho : Fin J → ℝ :=
  (1 / (E.m : ℝ)) • (((F.Gmat E z ω)ᵀ * F.Kperp E z ω) *ᵥ fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω)

/-- `g_⊥ = f_OOS − K_⊥ f_IS`. -/
noncomputable def gPerp : Fin E.m → ℝ :=
  (fun t : Fin E.m => E.f (E.T + (t : ℕ)) ω) - F.Kperp E z ω *ᵥ fun s : Fin E.T => E.f s ω

/-- `ι = ‖ψ_f‖ + ‖G'g_⊥‖/m`. -/
noncomputable def iota : ℝ :=
  vnorm (F.psiF E z ω) + vnorm ((F.Gmat E z ω)ᵀ *ᵥ F.gPerp E z ω) / E.m

end FeedbackFrame

/-! ## 3. Designs -/

/-- The lowrank feedback design (G.3): exogenous signals `Z_t`,
exogenous coordinates `c_t`, non-random directions `U` (`P × J`) and non-random responses
`Θ_j`. The signals are `S_t = Z_t + U(c_t + ∑_{j<t} Θ_j y_{t−j})` (`LowRankDesign.sig`). -/
structure LowRankDesign (Ω : Type) (P J : ℕ) where
  Z : ℕ → Ω → Fin P → ℝ
  c : ℕ → Ω → Fin J → ℝ
  U : Matrix (Fin P) (Fin J) ℝ
  Θ : ℕ → Fin J → ℝ

namespace LowRankDesign

variable {P J : ℕ} (D : LowRankDesign Ω P J) (E : Experiment Ω)

/-- `S_t = Z_t + U(c_t + ∑_{j=0}^{t−1} Θ_j y_{t−j})`, `y_{t−j} = f_{t−j−1} + ε_{t−j}`
(G.3). -/
def sig (t : ℕ) (ω : Ω) : Fin P → ℝ :=
  D.Z t ω + D.U *ᵥ (D.c t ω
    + ∑ j ∈ Finset.range t, (E.f (t - j - 1) ω + E.eps (t - j) ω) • D.Θ j)

/-- The frame of the design. -/
def frame : FeedbackFrame Ω P J := ⟨D.Z, D.sig E, D.U, D.Θ⟩

end LowRankDesign

/-- The general feedback design (G.6): exogenous signals `Z_t` and
non-random responses `φ_j ∈ ℝ^P` (which may depend on `T`, i.e. on the experiment index). The
signals are `S_t = Z_t + ∑_{j<t} φ_j ε_{t−j}` (`GeneralDesign.sig`). -/
structure GeneralDesign (Ω : Type) (P : ℕ) where
  Z : ℕ → Ω → Fin P → ℝ
  φ : ℕ → Fin P → ℝ

namespace GeneralDesign

variable {P : ℕ} (D : GeneralDesign Ω P) (E : Experiment Ω)

/-- `S_t = Z_t + ∑_{j=0}^{t−1} φ_j ε_{t−j}` (G.6). -/
def sig (t : ℕ) (ω : Ω) : Fin P → ℝ :=
  D.Z t ω + ∑ j ∈ Finset.range t, E.eps (t - j) ω • D.φ j

/-- The frame at directions `U` (`P × J`): `Θ_j = U'φ_j`. -/
def frame {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) : FeedbackFrame Ω P J :=
  ⟨D.Z, D.sig E, U, fun j => Uᵀ *ᵥ D.φ j⟩

/-- `Ω = ∑_{j≥0} φ_jφ_j'` (a `tsum`, meaningful under `GeneralHypRatio.φ_summable`). -/
noncomputable def Omega : Matrix (Fin P) (Fin P) ℝ := ∑' j, Matrix.vecMulVec (D.φ j) (D.φ j)

/-- `τ_J = (∑_{j≥0} ‖(I − UU')φ_j‖²)^{1/2}` for a frame `U`. For a top-`J`
eigenframe of `Ω` this is `(tr((I − UU')Ω))^{1/2} = (∑_{i>J} λ_i)^{1/2}`, the paper's
`τ_J`. -/
noncomputable def tau {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) : ℝ :=
  Real.sqrt (∑' j, vnorm ((1 - U * Uᵀ) *ᵥ D.φ j) ^ 2)

end GeneralDesign

/-! ## 4. Hypothesis bundles (sequence level) -/

/-- The hypotheses of Theorem G.2 for a sequence of experiments `E n`
(`(E n).H = 𝓗_Z`), lowrank designs `D n` with `J` fixed, penalties `z n` and fourth-moment
bounds `C n = C_Z`:
* (G.3) with `U'U = I`, `Θ` non-random and fixed across `n`, and
  `∑_j (1 + j)‖Θ_j‖ < ∞`; `Z_t`, `c_t` (and `f_t`, through `innov`) `𝓗_Z`-measurable;
* `T → ∞` and `m/T` bounded away from zero (i.e. `T/m = O(1)`; no upper bound on `m/T`);
* `z` `𝓗_Z`-measurable, `z > 0` (as in the definition (12) of ridge) and `z⁻¹ = O_p(1)`;
* the innovation conditions (`AssHetInnov` w.r.t. `𝒢^Z`) with `C_Z = O_p(1)`;
* `L̂_⊥, q_⊥, a, B̂_⊥, ‖K_⊥Λ^𝓗‖_F²/m = O_p(1)` and
  `‖A_⊥‖_op = o_p(1)`;
* training averages of `f_t⁴`, `‖U'Z_t‖²`, `‖c_t‖²` and evaluation averages of the last two
  are `O_p(1)`. -/
structure LowRankHyp (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} {J : ℕ}
    (D : (n : ℕ) → LowRankDesign Ω (Pd n) J) (z C : ℕ → Ω → ℝ) (sigLow : ℝ) : Prop where
  T_tendsto : Tendsto (fun n => (E n).T) atTop atTop
  ratio : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ((E n).m : ℝ) / (E n).T
  U_orth : ∀ n, (D n).Uᵀ * (D n).U = 1
  Θ_fixed : ∀ n j, (D n).Θ j = (D 0).Θ j
  Θ_summable : Summable (fun j : ℕ => (1 + (j : ℝ)) * vnorm ((D 0).Θ j))
  innov : ∀ n, AssHetInnov P (E n) (C n) sigLow
  C_bigOP : BigOP P C
  Z_meas : ∀ n t i, Measurable[(E n).H] (fun ω => (D n).Z t ω i)
  c_meas : ∀ n t i, Measurable[(E n).H] (fun ω => (D n).c t ω i)
  z_meas : ∀ n, Measurable[(E n).H] (z n)
  z_pos : ∀ n ω, 0 < z n ω
  z_inv : BigOP P (fun n ω => 1 / z n ω)
  Lperp : BigOP P (fun n ω =>
    ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).Lhat)
  qperp : BigOP P (fun n ω =>
    ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).q)
  a : BigOP P (fun n ω => ((E n).sample ω).a)
  Bperp : BigOP P (fun n ω =>
    ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).Bhat)
  KLamH : BigOP P (fun n ω =>
    frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω * ((D n).frame (E n)).LamH (E n) ω) ^ 2
      / (E n).m)
  opAperp : LittleOP P (fun n ω => opNorm (((D n).frame (E n)).Aperp (E n) (z n ω) ω))
  f4 : BigOP P (fun n ω => (∑ t : Fin (E n).T, (E n).f t ω ^ 4) / (E n).T)
  UZ : BigOP P (fun n ω =>
    (∑ t : Fin (E n).T, vnorm ((D n).Uᵀ *ᵥ (D n).Z t ω) ^ 2) / (E n).T)
  c2 : BigOP P (fun n ω => (∑ t : Fin (E n).T, vnorm ((D n).c t ω) ^ 2) / (E n).T)
  UZO : BigOP P (fun n ω =>
    (∑ t : Fin (E n).m, vnorm ((D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) ^ 2) / (E n).m)
  cO : BigOP P (fun n ω =>
    (∑ t : Fin (E n).m, vnorm ((D n).c ((E n).T + t) ω) ^ 2) / (E n).m)

/-- The hypotheses of Theorem G.3 together with `P/T = O(1)` (field `PT`), as required by
Assumptions 7 and 9, for a sequence of experiments `E n`
(`(E n).H = 𝓗_Z`), general designs `D n` (`φ` may depend on `n`), penalties `z n` and
fourth-moment bounds `C n = C_Z`:
* (G.6) with `sup_T tr Ω = sup_n ∑_j ‖φ_j‖² < ∞` and
  `lim_k sup_T ∑_{j≥k} ‖φ_j‖² = 0`; `Z_t` (and `f_t`) `𝓗_Z`-measurable;
* `T → ∞`, `m/T` bounded away from zero, `P/T = O(1)`;
* `z` as in `LowRankHyp`; the innovation conditions with `C_Z = O_p(1)`;
* `‖Z'Z‖_op/T`, `‖Z_O'Z_O‖_op/m` and the training and evaluation averages of `f_t⁴` are
  `O_p(1)`.
`GeneralHyp` (GeneralFeedbackHighDim.lean) is this bundle without `PT`. -/
structure GeneralHypRatio (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (z C : ℕ → Ω → ℝ) (sigLow : ℝ) : Prop where
  T_tendsto : Tendsto (fun n => (E n).T) atTop atTop
  ratio : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ((E n).m : ℝ) / (E n).T
  PT : ∃ c : ℝ, ∀ᶠ n in atTop, (Pd n : ℝ) / (E n).T ≤ c
  φ_summable : ∀ n, Summable (fun j => vnorm ((D n).φ j) ^ 2)
  trace_bdd : ∃ B : ℝ, ∀ n, ∑' j, vnorm ((D n).φ j) ^ 2 ≤ B
  tail : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n, ∑' j, vnorm ((D n).φ (j + k)) ^ 2 ≤ ε
  innov : ∀ n, AssHetInnov P (E n) (C n) sigLow
  C_bigOP : BigOP P C
  Z_meas : ∀ n t i, Measurable[(E n).H] (fun ω => (D n).Z t ω i)
  z_meas : ∀ n, Measurable[(E n).H] (z n)
  z_pos : ∀ n ω, 0 < z n ω
  z_inv : BigOP P (fun n ω => 1 / z n ω)
  ZZ : BigOP P (fun n ω => opNorm (psiHat (sigTrain (fun t => (D n).Z t ω) (E n).T)))
  ZZO : BigOP P (fun n ω =>
    opNorm (psiHat (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m)))
  f4 : BigOP P (fun n ω => (∑ t : Fin (E n).T, (E n).f t ω ^ 4) / (E n).T)
  f4O : BigOP P (fun n ω => (∑ t : Fin (E n).m, (E n).f ((E n).T + t) ω ^ 4) / (E n).m)

/-- Assumption 6 together with `P/T = O(1)`: ridge regression on the signals of a general
design (the forecast weights are `FeedbackFrame.Kfb`, used by the theorems), `GeneralHypRatio`
(the hypotheses of Theorem G.3 and `P/T = O(1)`), and `γ_H^{(J)}, γ_A^{(J)} = o_p(1)` for every
fixed `J ≥ 1`, computed with top eigenframes `UJ n J` of `Ω` (`min(J, P)` columns: for `J > P` all
`P` directions are used). `f_t`, `ε_{t+1}`, `σ²_{t+1}` are relative to `𝒢^Z` through
`(E n).H = 𝓗_Z` and `AssHetInnov`, and `R̃²_*` (`Experiment.Rstar2`) uses them.
`AssFeedbackRob` (GeneralFeedbackHighDim.lean) is Assumption 6 itself, without
`P/T = O(1)`. -/
structure AssFeedbackRobRatio (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (z C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ) : Prop where
  hyp : GeneralHypRatio P E D z C sigLow
  frame : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J)
  gammaH : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
    vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω))
  gammaA : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
    vnorm (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω))

/-- Assumption 7: the fields of `AssFeedbackRobRatio` (which include `P/T = O(1)`) together with
`E[ε²_{t+1} | 𝓗_Z] = σ_ε²` (non-random, `> 0`) and (A.1) given `𝓗_Z` with an
`𝓗_Z`-measurable `C'_Z = O_p(1)` (`VolMixing`, localized on `{C_Z ≤ M}`). -/
structure AssFeedbackLlg (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (z C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ) : Prop
    extends AssFeedbackRobRatio P E D z C sigLow UJ where
  sigEps_pos : 0 < sigEps
  var_H : ∀ n t, CondEq P (E n).H (fun ω => (E n).eps (t + 1) ω ^ 2) (fun _ => sigEps)
  volMix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps
  C'_bigOP : BigOP P C'

/-- Assumption 8, at every penalty `zg u` (`u : ι`, an arbitrary index type; the penalty
grid of Appendix I.4 is finite, with a compact set as an alternative):
the lowrank model and the hypotheses of Theorem G.2 with
`σ²_{t+1} = σ_ε²`, `E[ε³_{t+1} | 𝒢_t^Z] = 0`, `E[ε⁴_{t+1} | 𝒢_t^Z] = 3σ_ε⁴`;
`T‖A_⊥‖_op = O_p(1)`; `‖γ_H‖ + ‖γ_A‖ + ι = o_p(1)` and
`√T(‖γ_H‖ + ι)(‖γ_H‖ + ‖γ_A‖) = o_p(1)`.
The clause "the conditions of case (a) of Theorem I.1 hold for `f̂_⊥`" is not a field: the
theorems that use this assumption take it as the separate hypothesis `MainCaseAConditions`
(Merged.lean). -/
structure AssFeedbackClt (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} {J : ℕ}
    (D : (n : ℕ) → LowRankDesign Ω (Pd n) J) {ι : Type} (zg : ι → ℕ → Ω → ℝ)
    (C : ℕ → Ω → ℝ) (sigLow sigEps : ℝ) : Prop where
  lowrank : ∀ u, LowRankHyp P E D (zg u) C sigLow
  sig2_const : ∀ n t ω, (E n).sig2 (t + 1) ω = sigEps
  third : ∀ n t,
    CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0)
  fourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
    (fun _ => 3 * sigEps ^ 2)
  opAperp : ∀ u, BigOP P (fun n ω =>
    (E n).T * opNorm (((D n).frame (E n)).Aperp (E n) (zg u n ω) ω))
  rate1 : ∀ u, LittleOP P (fun n ω =>
    vnorm (((D n).frame (E n)).gammaH (E n) (zg u n ω) ω)
      + vnorm (((D n).frame (E n)).gammaA (E n) (zg u n ω) ω)
      + ((D n).frame (E n)).iota (E n) (zg u n ω) ω)
  rate2 : ∀ u, LittleOP P (fun n ω =>
    Real.sqrt (E n).T
      * (vnorm (((D n).frame (E n)).gammaH (E n) (zg u n ω) ω)
        + ((D n).frame (E n)).iota (E n) (zg u n ω) ω)
      * (vnorm (((D n).frame (E n)).gammaH (E n) (zg u n ω) ω)
        + vnorm (((D n).frame (E n)).gammaA (E n) (zg u n ω) ω)))

/-- Assumption 9: a general design with
`φ̄ = sup_T ∑_j (1 + j)‖φ_j‖ < ∞`, integers `J_n` with `J_n/√T → 0` and `√T τ_{J_n} → 0`, and
at every penalty `zg u` (`u : ι`, an arbitrary index type), for `J = J_n`: the hypotheses of
Theorem G.3 and `P/T = O(1)` (`GeneralHypRatio`) with `σ²_{t+1} = σ_ε²`, `E[ε³ | 𝒢^Z] = 0`,
`E[ε⁴ | 𝒢^Z] = 3σ_ε⁴`; `√J(‖γ_H‖ + ‖γ_A‖ + ι) = o_p(1)` and `√T(‖γ_H‖ + ι)(‖γ_H‖ + ‖γ_A‖) = o_p(1)`.
`UJ n` is any orthonormal frame with `J_n` columns and `τ_J` is computed from it; with
orthonormal eigenvectors of `Ω` for its `J_n` largest eigenvalues this is the paper's
statement. The case-(a) clause for `f̂_⊥` is a separate hypothesis of the theorems, as in
`AssFeedbackClt`. -/
structure AssFeedbackCltTc (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ)
    (C : ℕ → Ω → ℝ) (sigLow sigEps : ℝ) (J : ℕ → ℕ)
    (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ) : Prop where
  phibar : ∃ B : ℝ, ∀ n, Summable (fun j : ℕ => (1 + (j : ℝ)) * vnorm ((D n).φ j))
    ∧ ∑' j : ℕ, (1 + (j : ℝ)) * vnorm ((D n).φ j) ≤ B
  J_rate : Tendsto (fun n => (J n : ℝ) / Real.sqrt (E n).T) atTop (𝓝 0)
  tau_rate : Tendsto (fun n => Real.sqrt (E n).T * (D n).tau (UJ n)) atTop (𝓝 0)
  frame : ∀ n, (UJ n)ᵀ * UJ n = 1
  general : ∀ u, GeneralHypRatio P E D (zg u) C sigLow
  sig2_const : ∀ n t ω, (E n).sig2 (t + 1) ω = sigEps
  third : ∀ n t,
    CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0)
  fourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
    (fun _ => 3 * sigEps ^ 2)
  rate1 : ∀ u, LittleOP P (fun n ω =>
    Real.sqrt (J n)
      * (vnorm (((D n).frame (E n) (UJ n)).gammaH (E n) (zg u n ω) ω)
        + vnorm (((D n).frame (E n) (UJ n)).gammaA (E n) (zg u n ω) ω)
        + ((D n).frame (E n) (UJ n)).iota (E n) (zg u n ω) ω))
  rate2 : ∀ u, LittleOP P (fun n ω =>
    Real.sqrt (E n).T
      * (vnorm (((D n).frame (E n) (UJ n)).gammaH (E n) (zg u n ω) ω)
        + ((D n).frame (E n) (UJ n)).iota (E n) (zg u n ω) ω)
      * (vnorm (((D n).frame (E n) (UJ n)).gammaH (E n) (zg u n ω) ω)
        + vnorm (((D n).frame (E n) (UJ n)).gammaA (E n) (zg u n ω) ω)))

end LimitsToLearning
