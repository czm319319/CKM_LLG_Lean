import LimitsToLearning.FeedbackCltIdent

/-!
# Propositions G.2 and G.3: the `J`-uniform leading-direction core

The comparison in the leading directions is the same argument in the proof of Proposition G.2
(fixed `J`) and in Step 3 of the proof of Proposition G.3 (`J = J_T`): the exact identities of
FeedbackCltIdent.lean for one feedback frame (`K = F.Kfb` against `K_⊥ = F.Kperp`) and the
three-term bound of `√T(‖χ‖ + ι)(‖χ‖ + ‖ϱ‖)`, with constants free of `J` except through the
displayed factor `J`. The core is stated for a sequence of frames
`F n : FeedbackFrame Ω (Pd n) (J n)`; `LeadRates` lists the rates it uses, and `leading_core`
concludes `FeedbackCltConclusion` between `f̂_⊥` (`leadE`) and `f̂` (`leadK`). The proofs of
Propositions G.2 and G.3 apply it with the rates `leadRates_feedbackClt` and
`leadRates_feedbackCltTc`.

Layout (sections in dependency order):
* Definitions: `leadE`, `leadK`, `LeadRates`, `LeadNorms`, `LeadSmall`, `LeadMeas`.
* `ChiRhoRates`: bounds for the response arrays and the rates of `χ`, `ϱ`
  (`lead_chi_rho_rates`).
* `DerivedNorms`: `LeadRates.norms`, `lead_sigV2`. `SmallRates`: `LeadRates.small`, `lead_Lhat`,
  `lead_Bhat`, `lead_fGap`, `lead_yfhat`. `AdaptedPart`: `LeadRates.meas`, `lead_sigI2`.
  `PivotPart`: `lead_pivot`. `QhatPart`: `lead_Qhat`.
* The core `leading_core`.
* `RatesFixedJ`: `leadRates_feedbackClt` (Proposition G.2). `RatesTc`:
  `leadRates_feedbackCltTc` (Proposition G.3).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

namespace FeedbackCltLead

/-! ## Definitions -/

variable {Pd J : ℕ → ℕ}

/-- The experiment of `f̂_⊥`: `E n` with the weights `K_⊥` of the frame `F n` at penalty `z n`. -/
noncomputable abbrev leadE (E : ℕ → Experiment Ω) (F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n))
    (z : ℕ → Ω → ℝ) (n : ℕ) : Experiment Ω :=
  (E n).withK (fun ω => (F n).Kperp (E n) (z n ω) ω)

/-- The weights of `f̂`: ridge regression on the signals `S_t` of the frame `F n`. -/
noncomputable abbrev leadK (E : ℕ → Experiment Ω) (F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n))
    (z : ℕ → Ω → ℝ) (n : ℕ) : Ω → Matrix (Fin (leadE E F z n).m) (Fin (leadE E F z n).T) ℝ :=
  fun ω => (F n).Kfb (E n) (z n ω) ω

/-- **Rate hypotheses of the leading-direction core** (Step 1 of the proof of Proposition G.2;
Steps 1 and 2 of the proof of Proposition G.3), for experiments
`E n` (`(E n).H = 𝓗_Z`), frames `F n` with `J n` feedback directions, penalties `z n` and
fourth-moment bounds `C n`. Notation: `χ, ϱ, ψ_f, G, Λ, γ_H, γ_A, ι` of `F n` at `z n`.
* `frame`: the lowrank-core setting for each `n` (`𝒢^Z` innovations, `𝓗_Z`-measurability of
  `Z`, `Λ^𝓗`, `z`; `z > 0`; `U'U = I`; `(I − UU')S_t = (I − UU')Z_t`);
* `sig2_const`: `σ²_{t+1} = σ_ε²`;
* `T_tendsto`, `ratio` (`m/T` bounded away from `0` and `∞`), `J_rate` (`(J + 1)/√T → 0`),
  `z_inv` (`z⁻¹ = O_p(1)`);
* Step 1 norms: `‖Λ‖_op ≤ b√T`, `‖G‖_op ≤ b√m` with `b = O_p(1)` (`lamB`, `gB`),
  `T‖A_⊥‖_op`, `𝓛̂_⊥`, `𝓑̂_⊥`, `‖f_O‖²/m`, `‖ε‖²/T` `O_p(1)`;
* Step 1–2 rates: `√(T/(J+1))‖χ + γ_H‖` and `√(T/(J+1))‖ϱ + γ_A‖` are `O_p(1)` (`chi_rate`,
  `rho_rate`; in the paper, `‖χ‖ ≤ ‖γ_H‖ + O_p((J/T)^{1/2})`, `‖ϱ‖ ≤ ‖γ_A‖ + O_p((J/T)^{1/2})`);
* the rate conditions of Assumptions 8 and 9, in the form
  `√(J+1)(‖γ_H‖ + ‖γ_A‖ + ι) = o_p(1)` (`rate1`) and
  `√T(‖γ_H‖ + ι)(‖γ_H‖ + ‖γ_A‖) = o_p(1)` (`rate2`). -/
structure LeadRates (P : Measure Ω) (E : ℕ → Experiment Ω)
    (F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n)) (z C : ℕ → Ω → ℝ) (sigLow sigEps : ℝ) :
    Prop where
  frame : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow
  sig2_const : ∀ n t ω, (E n).sig2 (t + 1) ω = sigEps
  T_tendsto : Tendsto (fun n => (E n).T) atTop atTop
  ratio : ∃ c c' : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c ≤ ((E n).m : ℝ) / (E n).T ∧ ((E n).m : ℝ) / (E n).T ≤ c'
  J_rate : Tendsto (fun n => ((J n : ℝ) + 1) / Real.sqrt (E n).T) atTop (𝓝 0)
  z_inv : BigOP P (fun n ω => 1 / z n ω)
  lamB : ∃ b : ℕ → Ω → ℝ, BigOP P b ∧ ∀ n ω,
    OpBound ((F n).Lam (E n) ω) (b n ω * Real.sqrt (E n).T)
  gB : ∃ b : ℕ → Ω → ℝ, BigOP P b ∧ ∀ n ω,
    OpBound ((F n).Gmat (E n) (z n ω) ω) (b n ω * Real.sqrt (E n).m)
  aperp : BigOP P (fun n ω => (E n).T * opNorm ((F n).Aperp (E n) (z n ω) ω))
  Lperp : BigOP P (fun n ω =>
    ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat)
  Bperp : BigOP P (fun n ω =>
    ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat)
  fO : BigOP P (fun n ω => vnorm ((E n).fOV ω) ^ 2 / (E n).m)
  epsT : BigOP P (fun n ω => vnorm ((E n).epsV ω) ^ 2 / (E n).T)
  chi_rate : BigOP P (fun n ω => Real.sqrt ((E n).T / ((J n : ℝ) + 1))
    * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
  rho_rate : BigOP P (fun n ω => Real.sqrt ((E n).T / ((J n : ℝ) + 1))
    * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω))
  rate1 : LittleOP P (fun n ω => Real.sqrt ((J n : ℝ) + 1)
    * (vnorm ((F n).gammaH (E n) (z n ω) ω) + vnorm ((F n).gammaA (E n) (z n ω) ω)
      + (F n).iota (E n) (z n ω) ω))
  rate2 : LittleOP P (fun n ω => Real.sqrt (E n).T
    * (vnorm ((F n).gammaH (E n) (z n ω) ω) + (F n).iota (E n) (z n ω) ω)
    * (vnorm ((F n).gammaH (E n) (z n ω) ω) + vnorm ((F n).gammaA (E n) (z n ω) ω)))

/-- **Derived norms** (Step 1 of the proofs of Propositions G.2 and G.3; proved from `LeadRates`
by `LeadRates.norms`):
nonnegative `O_p(1)` sequences `lb, gb, kp, kb` with, for every `n` and `ω`, `‖Λ‖_op ≤ lb√T`,
`‖G‖_op ≤ gb√m`, `‖Υ‖_op ≤ gb²`, `‖K_⊥‖_op ≤ kp`, `‖K‖_op ≤ kb` (`K = F.Kfb`). -/
structure LeadNorms (P : Measure Ω) (E : ℕ → Experiment Ω)
    (F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n)) (z : ℕ → Ω → ℝ) : Prop where
  bounds : ∃ lb gb kp kb : ℕ → Ω → ℝ, BigOP P lb ∧ BigOP P gb ∧ BigOP P kp ∧ BigOP P kb ∧ ∀ n ω,
    0 ≤ lb n ω ∧ 0 ≤ gb n ω ∧ 0 ≤ kp n ω ∧ 0 ≤ kb n ω
    ∧ OpBound ((F n).Lam (E n) ω) (lb n ω * Real.sqrt (E n).T)
    ∧ OpBound ((F n).Gmat (E n) (z n ω) ω) (gb n ω * Real.sqrt (E n).m)
    ∧ OpBound ((F n).Ups (E n) (z n ω) ω) (gb n ω ^ 2)
    ∧ OpBound ((F n).Kperp (E n) (z n ω) ω) (kp n ω)
    ∧ OpBound ((F n).Kfb (E n) (z n ω) ω) (kb n ω)

/-- **Derived small rates** (Steps 1 and 2 of the proof of Proposition G.2, Step 2 of the proof
of Proposition G.3; proved from `LeadRates` by `LeadRates.small`): `‖χ‖, ‖ϱ‖, ι, ‖γ_H‖, ‖γ_A‖`
and `‖v̄‖`, `v̄ = M_Λ⁻¹(ψ_f + χ)`, are
`o_p(1)`; `(J + 1)/T → 0`, `(J + 1)/m → 0`; `E_OOS[η²] = ∑_t ε²_{T+t+1}/m = O_p(1)`. -/
structure LeadSmall (P : Measure Ω) (E : ℕ → Experiment Ω)
    (F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n)) (z : ℕ → Ω → ℝ) : Prop where
  chi : LittleOP P (fun n ω => vnorm ((F n).chi (E n) (z n ω) ω))
  rho : LittleOP P (fun n ω => vnorm ((F n).rho (E n) (z n ω) ω))
  iota : LittleOP P (fun n ω => (F n).iota (E n) (z n ω) ω)
  gammaH : LittleOP P (fun n ω => vnorm ((F n).gammaH (E n) (z n ω) ω))
  gammaA : LittleOP P (fun n ω => vnorm ((F n).gammaA (E n) (z n ω) ω))
  vbar : LittleOP P (fun n ω => vnorm (((F n).Mlam (E n) (z n ω) ω)⁻¹
    *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω)))
  J_T : Tendsto (fun n => ((J n : ℝ) + 1) / (E n).T) atTop (𝓝 0)
  J_m : Tendsto (fun n => ((J n : ℝ) + 1) / (E n).m) atTop (𝓝 0)
  eta : BigOP P (fun n ω =>
    (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m)

/-- **Adaptedness** (Step 2 of the proof of Proposition G.2, Step 3 of the proof of
Proposition G.3; proved from `LeadRates` by `LeadRates.meas`):
row `t` of `G = Λ_O − K_⊥Λ` (forecast origin `T + t`) is `𝒢_{T+t}`-measurable, and
`v̄ = M_Λ⁻¹(ψ_f + χ)` is `𝒢_T`-measurable (determined by the end of training). -/
structure LeadMeas (E : ℕ → Experiment Ω)
    (F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n)) (z : ℕ → Ω → ℝ) : Prop where
  Gmat_row : ∀ n (t : Fin (E n).m) (i : Fin (J n)),
    Measurable[(E n).G ((E n).T + (t : ℕ))] (fun ω => (F n).Gmat (E n) (z n ω) ω t i)
  vbar : ∀ n (i : Fin (J n)), Measurable[(E n).G (E n).T] (fun ω =>
    (((F n).Mlam (E n) (z n ω) ω)⁻¹ *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω)) i)

variable {P : Measure Ω} {E : ℕ → Experiment Ω}
  {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (J n)} {z C : ℕ → Ω → ℝ} {sigLow sigEps : ℝ}

/-! ## Response arrays and the rates of `χ`, `ϱ`

Array bounds (the input `hθ` of `lead_chi_rho_rates`, supplied by `leadRates_feedbackClt` and
`leadRates_feedbackCltTc`): deterministic bounds for the response arrays `𝚯^{(i)}` (`thTr`),
`𝚯_O^{(i)}` (`thO`), `𝚯_OO^{(i)}` (`thOO`) of a frame, summed over the `J` coordinates, with
constants free of `J` (Step 1 of the proof of Proposition G.3: `∑_i‖𝚯^{(i)}‖_F² ≤ T∑_k‖Θ_k‖²`,
the counting bound `∑_i‖𝚯_O^{(i)}‖_F² ≤ ∑_k(1 + k)‖Θ_k‖²` (each pair of an evaluation row and a
training innovation at lag `k` occurs at most `1 + k` times), and Minkowski
`∑_i(∑_k|Θ_{k,i}|)² ≤ (∑_k‖Θ_k‖)²` for the operator norms `‖𝚯_OO^{(i)}‖_op ≤ ∑_k|Θ_{k,i}|`).
Proof: `causalConv_frob_sq_le`, `causalConv_frob_sq_le_lag`, `causalConv_opBound`
(SpectralBounds.lean), summed over `i` with `vnorm_sq`.

The `χ`, `ϱ` rates (the fields `chi_rate`, `rho_rate` of `LeadRates`; Step 1 of the proof of
Proposition G.2 and Step 2 of the proof of Proposition G.3). The measurability of
`‖χ + γ_H‖`, `‖ϱ + γ_A‖` needed by `BigOP.of_condLE` is proved in this section. Proof:
`condLE_chi_add_gammaH`, `condLE_rho_add_gammaA` (LowRankMoments; `J`-free constants), each term
bounded by `O_p((J+1)/T)`:
* `χ`: `‖(I − H_⊥)'Λ^𝓗‖_F ≤ ‖Λ^𝓗‖_F` and `∑_i‖𝚯^{(i)'}(I − H_⊥)‖_F² ≤ ∑_i‖𝚯^{(i)}‖_F² ≤ TB`
  (needs `‖I − H_⊥‖_op ≤ 1`, from `0 ≤ H_⊥ ≤ I`: `FeedbackFrame.Hperp_quad_bounds`);
* `ϱ`: `‖K_⊥'Λ_O^𝓗‖_F² ≤ m‖A_⊥‖‖Λ_O^𝓗‖_F²`, `‖A_⊥Λ^𝓗‖_F² ≤ ‖A_⊥‖²‖Λ^𝓗‖_F²`,
  `∑_i‖𝚯^{(i)'}A_⊥‖_F² ≤ ‖A_⊥‖²TB`, `∑_i‖𝚯_O^{(i)'}K_⊥‖_F² ≤ m‖A_⊥‖B`,
  `(∑_i‖𝚯_O^{(i)}‖_F²)𝓛̂_⊥/m ≤ B𝓛̂_⊥/m` (**counting bound**, input `hθ`; the crude bound
  `m∑‖Θ_k‖²` is not enough here), `∑_i‖𝚯_OO^{(i)'}K_⊥‖_F² ≤ (∑_i‖𝚯_OO^{(i)}‖_op²)m𝓛̂_⊥ ≤ Bm𝓛̂_⊥`
  (`causalConv_opBound`), with `T‖A_⊥‖_op`, `𝓛̂_⊥`, `C = O_p(1)` and
  `m/T ≥ c`;
* then `BigOP.of_condLE` (GarchInference) with `𝓗_Z`-measurable bounds (`MeasMat` toolkit,
  `LowRankFrameHyp.Kperp_meas`) and the measurability of `‖χ + γ_H‖`, `‖ϱ + γ_A‖`.
-/

section ChiRhoRates

variable {Pd₀ J₀ : ℕ} (F₀ : FeedbackFrame Ω Pd₀ J₀) (E₀ : Experiment Ω)

omit mΩ in
/-- `∑_i ‖causalConv(Θ_{·,i})‖_F² ≤ r ∑_{k<a+r} ‖Θ_k‖²` (rows `r`, offset `a`, columns `c`). -/
theorem sum_frob_causalConv_le (a r c : ℕ) :
    ∑ i, frob (causalConv (fun k => F₀.Θ k i) a r c) ^ 2
      ≤ r * ∑ k ∈ Finset.range (a + r), vnorm (F₀.Θ k) ^ 2 := by
  calc ∑ i, frob (causalConv (fun k => F₀.Θ k i) a r c) ^ 2
      ≤ ∑ i, (r : ℝ) * ∑ k ∈ Finset.range (a + r), F₀.Θ k i ^ 2 :=
        Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ a r c
    _ = r * ∑ k ∈ Finset.range (a + r), vnorm (F₀.Θ k) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [vnorm_sq_eq_sum]

omit mΩ in
/-- `∑_i ‖𝚯^{(i)}‖_F² ≤ T ∑_{k<T} ‖Θ_k‖²` (Step 1 of the proof of Proposition G.3). -/
theorem sum_frob_thTr_le :
    ∑ i, frob (F₀.thTr E₀ i) ^ 2 ≤ E₀.T * ∑ k ∈ Finset.range E₀.T, vnorm (F₀.Θ k) ^ 2 := by
  have h := sum_frob_causalConv_le F₀ 0 E₀.T E₀.T
  rw [zero_add] at h
  exact h

omit mΩ in
/-- **Counting bound** `∑_i ‖𝚯_O^{(i)}‖_F² ≤ ∑_{k<T+m} (1 + k)‖Θ_k‖²` (Step 1 of the proof of
Proposition G.3). -/
theorem sum_frob_thO_le :
    ∑ i, frob (F₀.thO E₀ i) ^ 2
      ≤ ∑ k ∈ Finset.range (E₀.T + E₀.m), ((k : ℝ) + 1) * vnorm (F₀.Θ k) ^ 2 := by
  calc ∑ i, frob (F₀.thO E₀ i) ^ 2
      ≤ ∑ i, ∑ k ∈ Finset.range (E₀.T + E₀.m), ((k : ℝ) + 1) * F₀.Θ k i ^ 2 :=
        Finset.sum_le_sum fun i _ => causalConv_frob_sq_le_lag (fun k => F₀.Θ k i) E₀.T E₀.m
    _ = ∑ k ∈ Finset.range (E₀.T + E₀.m), ((k : ℝ) + 1) * vnorm (F₀.Θ k) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [vnorm_sq_eq_sum, Finset.mul_sum]

omit mΩ in
/-- Minkowski: `∑_i (∑_{k<N} |Θ_{k,i}|)² ≤ (∑_{k<N} ‖Θ_k‖)²`. -/
theorem sum_sq_abs_theta_le (N : ℕ) :
    ∑ i, (∑ k ∈ Finset.range N, |F₀.Θ k i|) ^ 2
      ≤ (∑ k ∈ Finset.range N, vnorm (F₀.Θ k)) ^ 2 := by
  have hv : ∀ k, vnorm (fun i => |F₀.Θ k i|) = vnorm (F₀.Θ k) := fun k => by
    simp only [vnorm, dotProduct, abs_mul_abs_self]
  have hsum : (fun i => ∑ k ∈ Finset.range N, |F₀.Θ k i|)
      = ∑ k ∈ Finset.range N, fun i => |F₀.Θ k i| := by
    funext i; rw [Finset.sum_apply]
  have htri := vnorm_sum_le (Finset.range N) (fun k i => |F₀.Θ k i|)
  simp only [hv] at htri
  calc ∑ i, (∑ k ∈ Finset.range N, |F₀.Θ k i|) ^ 2
      = vnorm (fun i => ∑ k ∈ Finset.range N, |F₀.Θ k i|) ^ 2 := by
        rw [vnorm_sq_eq_sum]
    _ ≤ (∑ k ∈ Finset.range N, vnorm (F₀.Θ k)) ^ 2 := by
        rw [hsum]
        exact pow_le_pow_left₀ (vnorm_nonneg _) htri 2

omit mΩ in
/-- `‖𝚯_OO^{(i)}‖_op ≤ ∑_{k<m} |Θ_{k,i}|` (`causalConv_opBound`, offset `0`). -/
theorem thOO_opBound (i : Fin J₀) :
    OpBound (F₀.thOO E₀ i) (∑ k ∈ Finset.range E₀.m, |F₀.Θ k i|) := by
  have h := causalConv_opBound (fun k => F₀.Θ k i) 0 E₀.m E₀.m
  rw [zero_add] at h
  exact h

namespace ChiRhoAux

/-! Helpers for `lead_chi_rho_rates`. -/

private lemma chiRho_frob_sq_le_right {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℝ)
    {Y : Matrix (Fin b) (Fin c) ℝ} {k : ℝ} (hY : OpBound Y k) :
    frob (X * Y) ^ 2 ≤ frob X ^ 2 * k ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (frob_mul_le_right X hY) 2

/-- `‖A_⊥‖_op ≤ opNorm A_⊥` in `OpBound` form (from `A_⊥ = K_⊥'K_⊥/m`, `‖K_⊥‖² ≤ m‖A_⊥‖`). -/
private lemma chiRho_Aperp_opBound {Pd J : ℕ} (F : FeedbackFrame Ω Pd J) (E : Experiment Ω) (z : ℝ)
    (ω : Ω) : OpBound (F.Aperp E z ω) (opNorm (F.Aperp E z ω)) := by
  have hK := F.Kperp_opBound E z ω
  have hn := opNorm_nonneg (F.Aperp E z ω)
  have hmul : OpBound (F.Aperp E z ω) (|1 / (E.m : ℝ)| * (Real.sqrt (E.m * opNorm (F.Aperp E z ω))
      * Real.sqrt (E.m * opNorm (F.Aperp E z ω)))) :=
    (hK.transpose.mul hK).smul (1 / (E.m : ℝ))
  refine hmul.mono ?_
  rw [Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) hn), abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos E.m with h0 | h0
  · have h0' : (E.m : ℝ) = 0 := by exact_mod_cast h0
    rw [h0', zero_mul, mul_zero]
    exact hn
  · rw [← mul_assoc, one_div_mul_cancel (Nat.cast_pos.2 h0).ne', one_mul]

/-- Conditional Markov with a deterministic scale: if `E[Z_n² | m_n] ≤ U_n`, `w_n ≥ 0` and
`|w_n U_n| ≤ Y_n` eventually with `Y = O_p(1)`, then `√w_n Z_n = O_p(1)`. -/
private lemma chiRho_of_condLE_scaled {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mΩ) {Z U Y : ℕ → Ω → ℝ} {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hZm : ∀ n, Measurable (Z n)) (hZ0 : ∀ n ω, 0 ≤ Z n ω)
    (hUm : ∀ n, Measurable[m n] (U n)) (hcond : ∀ n, CondLE P (m n) (fun ω => Z n ω ^ 2) (U n))
    (hY : BigOP P Y) (hUY : ∀ᶠ n in atTop, ∀ ω, |w n * U n ω| ≤ Y n ω) :
    BigOP P (fun n ω => Real.sqrt (w n) * Z n ω) := by
  have h1 : BigOP P (fun n ω => w n * Z n ω ^ 2) :=
    BigOP.of_condLE (X := fun n ω => w n * Z n ω ^ 2) (U := fun n ω => w n * U n ω) hm
      (fun n => measurable_const.mul ((hZm n).pow_const 2))
      (fun n ω => mul_nonneg (hw n) (sq_nonneg _))
      (fun n => measurable_const.mul (hUm n))
      (fun n => CondLE.mul_left (w := fun _ => w n) (hm n) (hcond n) ((hZm n).pow_const 2)
        ((hUm n).mono (hm n) le_rfl) measurable_const (fun _ => hw n))
      (bigOP_of_ev_le hY hUY)
  refine bigOP_of_ev_le h1.sqrt (Eventually.of_forall fun n ω => le_of_eq ?_)
  rw [Real.sqrt_mul (hw n), Real.sqrt_sq (hZ0 n ω),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hZ0 n ω))]

/-- The scalar algebra of the `χ` bound. -/
private lemma chiRho_chi_alg {T J1 sC C x1 L x2 B : ℝ} (hT : 0 < T) (hJ : 1 ≤ J1) (hsC : 0 ≤ sC)
    (h1 : x1 ≤ L) (hx1 : 0 ≤ x1) (h2 : x2 ≤ T * B) (hx2 : 0 ≤ x2) :
    |T / J1 * (2 * (sC * x1 + 16 * C * x2) / T ^ 2)|
      ≤ 2 * (sC * (L / (T * J1))) + 32 * |B| * |C| := by
  have hJ0 : 0 < J1 := by linarith
  have hB : 0 ≤ B := by nlinarith
  have hT' := hT.ne'
  have hJ' := hJ0.ne'
  have hJinv : 1 / J1 ≤ 1 := by rw [div_le_one hJ0]; exact hJ
  rw [abs_of_nonneg hB]
  have habs : |sC * x1 + 16 * C * x2| ≤ sC * L + 16 * |C| * (T * B) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hsC hx1), abs_mul, abs_mul, abs_of_nonneg hx2,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hsC)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc |T / J1 * (2 * (sC * x1 + 16 * C * x2) / T ^ 2)|
      = T / J1 * (2 * |sC * x1 + 16 * C * x2| / T ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < T ^ 2)]
    _ ≤ T / J1 * (2 * (sC * L + 16 * |C| * (T * B)) / T ^ 2) := by gcongr
    _ = 2 * (sC * (L / (T * J1))) + 32 * B * |C| * (1 / J1) := by field_simp; ring
    _ ≤ 2 * (sC * (L / (T * J1))) + 32 * B * |C| * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hJinv (by positivity))
    _ = 2 * (sC * (L / (T * J1))) + 32 * B * |C| := by ring

/-- The scalar algebra of the `ϱ` bound (six terms of `condLE_rho_add_gammaA`). -/
private lemma chiRho_rho_alg {T J1 m c sC C a L1 L2 x1 x2 x3 x4 x5 x6 tr Lh B : ℝ}
    (hT : 0 < T) (hJ : 1 ≤ J1) (hm : 1 ≤ m) (hc : 0 < c) (hcm : c ≤ m / T) (hsC : 0 ≤ sC)
    (ha : 0 ≤ a) (hLh : 0 ≤ Lh) (htr : tr = Lh)
    (h1 : x1 ≤ m * a * L1) (h2 : x2 ≤ a ^ 2 * L2) (h3 : x3 ≤ a ^ 2 * (T * B))
    (h4 : x4 ≤ a * B / m) (h5 : x5 ≤ B) (h6 : x6 ≤ B * Lh / m)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5) (hx6 : 0 ≤ x6) :
    |T / J1 * (6 * (sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3 + 16 * C * x4
        + C * x5 * tr / m + 4 * C * x6))|
      ≤ 6 * (sC * (T * a) * (L1 / (m * J1)) + sC * ((T * a) * (T * a)) * (L2 / (T * J1))
        + 16 * |B| * (|C| * ((T * a) * (T * a))) + 16 * |B| * (|C| * (T * a))
        + 5 * |B| / c * (|C| * Lh)) := by
  rw [htr]
  have hJ0 : 0 < J1 := by linarith
  have hm0 : 0 < m := by linarith
  have hB : 0 ≤ B := hx5.trans h5
  have hT' := hT.ne'
  have hJ' := hJ0.ne'
  have hm' := hm0.ne'
  have hc' := hc.ne'
  rw [abs_of_nonneg hB]
  have hw : 0 ≤ T / J1 := by positivity
  have hTm : T / m ≤ 1 / c := by
    rw [div_le_div_iff₀ hm0 hc, one_mul]
    rw [le_div_iff₀ hT] at hcm
    linarith
  have hJinv : 1 / J1 ≤ 1 := by rw [div_le_one hJ0]; exact hJ
  have hJm : 1 / (J1 * m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hCa := abs_nonneg C
  have b1 : T / J1 * |sC * x1 / m ^ 2| ≤ sC * (T * a) * (L1 / (m * J1)) := by
    rw [abs_of_nonneg (by positivity)]
    calc T / J1 * (sC * x1 / m ^ 2) ≤ T / J1 * (sC * (m * a * L1) / m ^ 2) := by gcongr
      _ = sC * (T * a) * (L1 / (m * J1)) := by field_simp
  have b2 : T / J1 * |sC * x2| ≤ sC * ((T * a) * (T * a)) * (L2 / (T * J1)) := by
    rw [abs_of_nonneg (by positivity)]
    calc T / J1 * (sC * x2) ≤ T / J1 * (sC * (a ^ 2 * L2)) := by gcongr
      _ = sC * ((T * a) * (T * a)) * (L2 / (T * J1)) := by field_simp
  have b3 : T / J1 * |16 * C * x3| ≤ 16 * B * (|C| * ((T * a) * (T * a))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx3, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    calc T / J1 * (16 * |C| * x3) ≤ T / J1 * (16 * |C| * (a ^ 2 * (T * B))) := by gcongr
      _ = 16 * B * (|C| * ((T * a) * (T * a))) * (1 / J1) := by field_simp
      _ ≤ 16 * B * (|C| * ((T * a) * (T * a))) * 1 :=
          mul_le_mul_of_nonneg_left hJinv (by positivity)
      _ = _ := mul_one _
  have b4 : T / J1 * |16 * C * x4| ≤ 16 * B * (|C| * (T * a)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx4, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    calc T / J1 * (16 * |C| * x4) ≤ T / J1 * (16 * |C| * (a * B / m)) := by gcongr
      _ = 16 * B * (|C| * (T * a)) * (1 / (J1 * m)) := by field_simp
      _ ≤ 16 * B * (|C| * (T * a)) * 1 := mul_le_mul_of_nonneg_left hJm (by positivity)
      _ = _ := mul_one _
  have b5 : T / J1 * |C * x5 * Lh / m| ≤ B / c * (|C| * Lh) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hx5, abs_of_nonneg hLh, abs_of_pos hm0]
    calc T / J1 * (|C| * x5 * Lh / m) ≤ T / J1 * (|C| * B * Lh / m) := by gcongr
      _ = B * (|C| * Lh) * (T / m) * (1 / J1) := by field_simp
      _ ≤ B * (|C| * Lh) * (1 / c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTm (by positivity)) hJinv (by positivity)
            (by positivity)
      _ = B / c * (|C| * Lh) := by ring
  have b6 : T / J1 * |4 * C * x6| ≤ 4 * B / c * (|C| * Lh) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx6, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc T / J1 * (4 * |C| * x6) ≤ T / J1 * (4 * |C| * (B * Lh / m)) := by gcongr
      _ = 4 * B * (|C| * Lh) * (T / m) * (1 / J1) := by field_simp
      _ ≤ 4 * B * (|C| * Lh) * (1 / c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTm (by positivity)) hJinv (by positivity)
            (by positivity)
      _ = 4 * B / c * (|C| * Lh) := by ring
  have a1 := abs_add_le (sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3 + 16 * C * x4
    + C * x5 * Lh / m) (4 * C * x6)
  have a2 := abs_add_le (sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3 + 16 * C * x4)
    (C * x5 * Lh / m)
  have a3 := abs_add_le (sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3) (16 * C * x4)
  have a4 := abs_add_le (sC * x1 / m ^ 2 + sC * x2) (16 * C * x3)
  have a5 := abs_add_le (sC * x1 / m ^ 2) (sC * x2)
  have hsum : |sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3 + 16 * C * x4 + C * x5 * Lh / m
      + 4 * C * x6| ≤ |sC * x1 / m ^ 2| + |sC * x2| + |16 * C * x3| + |16 * C * x4|
        + |C * x5 * Lh / m| + |4 * C * x6| := by linarith
  rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have e5 : 5 * B / c * (|C| * Lh) = B / c * (|C| * Lh) + 4 * B / c * (|C| * Lh) := by ring
  rw [e5]
  calc T / J1 * (6 * |sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3 + 16 * C * x4 + C * x5 * Lh / m
        + 4 * C * x6|)
      = 6 * (T / J1 * |sC * x1 / m ^ 2 + sC * x2 + 16 * C * x3 + 16 * C * x4 + C * x5 * Lh / m
        + 4 * C * x6|) := by ring
    _ ≤ 6 * (T / J1 * (|sC * x1 / m ^ 2| + |sC * x2| + |16 * C * x3| + |16 * C * x4|
        + |C * x5 * Lh / m| + |4 * C * x6|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hw) (by norm_num)
    _ = 6 * (T / J1 * |sC * x1 / m ^ 2| + T / J1 * |sC * x2| + T / J1 * |16 * C * x3|
        + T / J1 * |16 * C * x4| + (T / J1 * |C * x5 * Lh / m| + T / J1 * |4 * C * x6|)) := by
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) (add_le_add b5 b6)

/-- The `𝓗_Z`-measurability of the bound of `condLE_chi_add_gammaH`. -/
theorem chiBound_meas {P : Measure Ω} {E : Experiment Ω} {Pd J : ℕ} {F : FeedbackFrame Ω Pd J}
    {z C : Ω → ℝ} {sigLow : ℝ} (h : LowRankFrameHyp P E F z C sigLow) :
    Measurable[E.H] (fun ω => 2 * (Real.sqrt (C ω)
      * frob ((1 - F.Hperp E (z ω) ω)ᵀ * F.LamH E ω) ^ 2
      + 16 * C ω * ∑ i, frob ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) ^ 2) / (E.T : ℝ) ^ 2) := by
  refine Measurable.div_const (measurable_const.mul ((h.innov.C_meas.sqrt.mul
    (measurable_frob_sq_H fun a b => ?_)).add ((h.innov.C_meas.const_mul 16).mul
    (Finset.measurable_sum _ fun i _ => measurable_frob_sq_H fun a b => ?_)))) _
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.sub (h.Hperp_meas k a)).mul (h.coordH_meas k b)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (measurable_const.sub (h.Hperp_meas k b))

/-- The `𝓗_Z`-measurability of the bound of `condLE_rho_add_gammaA`. -/
theorem rhoBound_meas {P : Measure Ω} {E : Experiment Ω} {Pd J : ℕ} {F : FeedbackFrame Ω Pd J}
    {z C : Ω → ℝ} {sigLow : ℝ} (h : LowRankFrameHyp P E F z C sigLow) :
    Measurable[E.H] (fun ω => 6 * (Real.sqrt (C ω) * frob ((F.Kperp E (z ω) ω)ᵀ * F.LamHO E ω) ^ 2
        / (E.m : ℝ) ^ 2
      + Real.sqrt (C ω) * frob (F.Aperp E (z ω) ω * F.LamH E ω) ^ 2
      + 16 * C ω * ∑ i, frob ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ^ 2
      + 16 * C ω * ∑ i, frob ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2 / (E.m : ℝ) ^ 2
      + C ω * (∑ i, frob (F.thO E i) ^ 2) * (F.Aperp E (z ω) ω).trace / E.m
      + 4 * C ω * ∑ i, frob ((F.thOO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2 / (E.m : ℝ) ^ 2)) := by
  have hK := h.Kperp_meas
  have hA := h.Aperp_meas
  have hCm := h.innov.C_meas
  have mm : ∀ {a b c : ℕ} {X : Ω → Matrix (Fin a) (Fin b) ℝ}
      {Y : Ω → Matrix (Fin b) (Fin c) ℝ}, (∀ i j, Measurable[E.H] fun ω => X ω i j) →
      (∀ i j, Measurable[E.H] fun ω => Y ω i j) →
      ∀ i j, Measurable[E.H] fun ω => (X ω * Y ω) i j := by
    intro a b c X Y hX hY i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hX i k).mul (hY k j)
  have hLH' : ∀ i j, Measurable[E.H] fun ω => F.LamH E ω i j := fun i j => h.coordH_meas i j
  have hLHO' : ∀ i j, Measurable[E.H] fun ω => F.LamHO E ω i j := fun i j => h.coordH_meas _ j
  have hc : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) i j,
      Measurable[E.H] fun _ : Ω => M i j := fun _ _ _ => measurable_const
  have hsq : ∀ {a b : ℕ} {X : Ω → Matrix (Fin a) (Fin b) ℝ},
      (∀ i j, Measurable[E.H] fun ω => X ω i j) →
      Measurable[E.H] fun ω => frob (X ω) ^ 2 := fun hX => measurable_frob_sq_H hX
  have hKt : ∀ i j, Measurable[E.H] fun ω => ((F.Kperp E (z ω) ω)ᵀ) i j := fun i j => hK j i
  have htr : Measurable[E.H] fun ω => (F.Aperp E (z ω) ω).trace :=
    Finset.measurable_sum _ fun i _ => hA i i
  refine Measurable.fun_mul measurable_const ?_
  refine Measurable.fun_add (Measurable.fun_add (Measurable.fun_add (Measurable.fun_add
    (Measurable.fun_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact (hCm.sqrt.fun_mul (hsq (mm hKt hLHO'))).div_const _
  · exact hCm.sqrt.fun_mul (hsq (mm hA hLH'))
  · exact (hCm.const_mul 16).fun_mul (Finset.measurable_sum _ fun i _ => hsq (mm (hc _) hA))
  · exact (hCm.const_mul 16).fun_mul
      (Finset.measurable_sum _ fun i _ => (hsq (mm (hc _) hK)).div_const _)
  · exact ((hCm.fun_mul measurable_const).fun_mul htr).div_const _
  · exact (hCm.const_mul 4).fun_mul
      (Finset.measurable_sum _ fun i _ => (hsq (mm (hc _) hK)).div_const _)

/-- `√(T/(J+1))‖χ + γ_H‖ = O_p(1)` (Step 1 of the proof of Proposition G.2, Step 2 of the
proof of Proposition G.3). -/
theorem chi_rate [IsProbabilityMeasure P]
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow) (hC : BigOP P C)
    (hpos : ∀ᶠ n in atTop, 0 < (E n).T)
    (hLH : BigOP P (fun n ω => frob ((F n).LamH (E n) ω) ^ 2 / ((E n).T * ((J n : ℝ) + 1))))
    (B : ℝ) (hB : ∀ n, ∑ i, frob ((F n).thTr (E n) i) ^ 2 ≤ (E n).T * B) :
    BigOP P (fun n ω => Real.sqrt ((E n).T / ((J n : ℝ) + 1))
        * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω)) := by
  have hY := (BigOP.const_mul 2 (hC.sqrt.mul hLH)).add (BigOP.const_mul (32 * |B|) hC.abs)
  refine chiRho_of_condLE_scaled (m := fun n => (E n).H) (fun n => (hF n).innov.H_le)
    (fun n => by positivity) (fun n => (hF n).measurable_chi_add_gammaH)
    (fun n ω => vnorm_nonneg _) (fun n => chiBound_meas (hF n))
    (fun n => condLE_chi_add_gammaH (hF n)) hY ?_
  filter_upwards [hpos] with n hn ω
  have hz := (hF n).z_pos ω
  have hH : OpBound (1 - (F n).Hperp (E n) (z n ω) ω)ᵀ 1 :=
    ((F n).one_sub_Hperp_opBound (E n) (z n ω) ω hz).transpose
  have h1 : frob ((1 - (F n).Hperp (E n) (z n ω) ω)ᵀ * (F n).LamH (E n) ω) ^ 2
      ≤ frob ((F n).LamH (E n) ω) ^ 2 := by
    have := frob_mul_sq_le hH ((F n).LamH (E n) ω)
    rwa [one_pow, one_mul] at this
  have h2 : ∑ i, frob (((F n).thTr (E n) i)ᵀ * (1 - (F n).Hperp (E n) (z n ω) ω)) ^ 2
      ≤ (E n).T * B := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hB n)
    have := chiRho_frob_sq_le_right ((F n).thTr (E n) i)ᵀ
      ((F n).one_sub_Hperp_opBound (E n) (z n ω) ω hz)
    rwa [one_pow, mul_one, frob_transpose] at this
  have hJ1 : (1 : ℝ) ≤ (J n : ℝ) + 1 := by
    have := (Nat.cast_nonneg (J n) : (0 : ℝ) ≤ J n); linarith
  exact chiRho_chi_alg (by exact_mod_cast hn) hJ1 (Real.sqrt_nonneg _) h1 (sq_nonneg _) h2
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `√(T/(J+1))‖ϱ + γ_A‖ = O_p(1)` (Step 1 of the proof of Proposition G.2, Step 2 of the
proof of Proposition G.3). -/
theorem rho_rate [IsProbabilityMeasure P]
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow) (hC : BigOP P C)
    (c : ℝ) (hc0 : 0 < c)
    (hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m ∧ c ≤ ((E n).m : ℝ) / (E n).T)
    (haperp : BigOP P (fun n ω => (E n).T * opNorm ((F n).Aperp (E n) (z n ω) ω)))
    (hLperp : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat))
    (hLH : BigOP P (fun n ω => frob ((F n).LamH (E n) ω) ^ 2 / ((E n).T * ((J n : ℝ) + 1))))
    (hLHO : BigOP P (fun n ω =>
      frob ((F n).LamHO (E n) ω) ^ 2 / ((E n).m * ((J n : ℝ) + 1))))
    (B : ℝ) (hB : ∀ n, ∑ i, frob ((F n).thTr (E n) i) ^ 2 ≤ (E n).T * B
      ∧ ∑ i, frob ((F n).thO (E n) i) ^ 2 ≤ B
      ∧ ∑ i, (∑ k ∈ Finset.range (E n).m, |(F n).Θ k i|) ^ 2 ≤ B) :
    BigOP P (fun n ω => Real.sqrt ((E n).T / ((J n : ℝ) + 1))
        * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω)) := by
  have y1 := (hC.sqrt.mul haperp).mul hLHO
  have y2 := (hC.sqrt.mul (haperp.mul haperp)).mul hLH
  have y3 := BigOP.const_mul (16 * |B|) (hC.abs.mul (haperp.mul haperp))
  have y4 := BigOP.const_mul (16 * |B|) (hC.abs.mul haperp)
  have y5 := BigOP.const_mul (5 * |B| / c) (hC.abs.mul hLperp)
  have hY := BigOP.const_mul 6 ((((y1.add y2).add y3).add y4).add y5)
  refine chiRho_of_condLE_scaled (m := fun n => (E n).H) (fun n => (hF n).innov.H_le)
    (fun n => by positivity) (fun n => (hF n).measurable_rho_add_gammaA)
    (fun n ω => vnorm_nonneg _) (fun n => rhoBound_meas (hF n))
    (fun n => condLE_rho_add_gammaA (hF n)) hY ?_
  filter_upwards [hpos] with n hn ω
  obtain ⟨hT, hm, hcm⟩ := hn
  obtain ⟨hB1, hB2, hB3⟩ := hB n
  have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
  have hm1 : (1 : ℝ) ≤ (E n).m := by exact_mod_cast hm
  have hm' : (0 : ℝ) < (E n).m := by linarith
  have hm0 : ((E n).m : ℝ) ≠ 0 := hm'.ne'
  have hm2 : (0 : ℝ) < ((E n).m : ℝ) ^ 2 := pow_pos hm' 2
  have hJ1 : (1 : ℝ) ≤ (J n : ℝ) + 1 := by
    have := (Nat.cast_nonneg (J n) : (0 : ℝ) ≤ J n); linarith
  set K := (F n).Kperp (E n) (z n ω) ω with hKd
  set A := (F n).Aperp (E n) (z n ω) ω with hAd
  set a := opNorm A with had
  set Lh := ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat with hLhd
  have ha0 : 0 ≤ a := opNorm_nonneg _
  have hKop : OpBound K (Real.sqrt ((E n).m * a)) := (F n).Kperp_opBound (E n) (z n ω) ω
  have hma : Real.sqrt ((E n).m * a) ^ 2 = (E n).m * a := Real.sq_sqrt (mul_nonneg hm'.le ha0)
  have hAop : OpBound A a := chiRho_Aperp_opBound (F n) (E n) (z n ω) ω
  have hLh : Lh = 1 / ((E n).m : ℝ) * frob K ^ 2 := lhat_eq _ _ _
  have hLh0 : 0 ≤ Lh := by rw [hLh]; positivity
  have hfK : frob K ^ 2 = (E n).m * Lh := by rw [hLh]; field_simp
  have h1 : frob (Kᵀ * (F n).LamHO (E n) ω) ^ 2 ≤ (E n).m * a * frob ((F n).LamHO (E n) ω) ^ 2 := by
    have := frob_mul_sq_le hKop.transpose ((F n).LamHO (E n) ω)
    rwa [hma] at this
  have h2 : frob (A * (F n).LamH (E n) ω) ^ 2 ≤ a ^ 2 * frob ((F n).LamH (E n) ω) ^ 2 :=
    frob_mul_sq_le hAop _
  have h3 : ∑ i, frob (((F n).thTr (E n) i)ᵀ * A) ^ 2 ≤ a ^ 2 * ((E n).T * B) := by
    calc ∑ i, frob (((F n).thTr (E n) i)ᵀ * A) ^ 2
        ≤ ∑ i, a ^ 2 * frob ((F n).thTr (E n) i) ^ 2 := Finset.sum_le_sum fun i _ => by
          have := chiRho_frob_sq_le_right ((F n).thTr (E n) i)ᵀ hAop
          rw [frob_transpose] at this
          linarith
      _ = a ^ 2 * ∑ i, frob ((F n).thTr (E n) i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ a ^ 2 * ((E n).T * B) := mul_le_mul_of_nonneg_left hB1 (sq_nonneg _)
  have h4 : ∑ i, frob (((F n).thO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2 ≤ a * B / (E n).m := by
    calc ∑ i, frob (((F n).thO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
        ≤ ∑ i, a / (E n).m * frob ((F n).thO (E n) i) ^ 2 := Finset.sum_le_sum fun i _ => by
          have := chiRho_frob_sq_le_right ((F n).thO (E n) i)ᵀ hKop
          rw [frob_transpose, hma] at this
          rw [div_le_iff₀ hm2]
          calc frob (((F n).thO (E n) i)ᵀ * K) ^ 2
              ≤ frob ((F n).thO (E n) i) ^ 2 * ((E n).m * a) := this
            _ = a / (E n).m * frob ((F n).thO (E n) i) ^ 2 * ((E n).m : ℝ) ^ 2 := by
                field_simp
      _ = a / (E n).m * ∑ i, frob ((F n).thO (E n) i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ a / (E n).m * B := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = a * B / (E n).m := by ring
  have h6 : ∑ i, frob (((F n).thOO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
      ≤ B * Lh / (E n).m := by
    calc ∑ i, frob (((F n).thOO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
        ≤ ∑ i, (∑ k ∈ Finset.range (E n).m, |(F n).Θ k i|) ^ 2
            * (frob K ^ 2 / ((E n).m : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => by
          have := frob_mul_sq_le (thOO_opBound (F n) (E n) i).transpose K
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right this hm2.le
      _ = (∑ i, (∑ k ∈ Finset.range (E n).m, |(F n).Θ k i|) ^ 2)
            * (frob K ^ 2 / ((E n).m : ℝ) ^ 2) := by rw [Finset.sum_mul]
      _ ≤ B * (frob K ^ 2 / ((E n).m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hB3 (by positivity)
      _ = B * Lh / (E n).m := by rw [hfK]; field_simp
  exact chiRho_rho_alg hT' hJ1 hm1 hc0 hcm (Real.sqrt_nonneg _) ha0 hLh0 rfl h1 h2 h3 h4 hB2 h6
    (sq_nonneg _) (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => by positivity)

end ChiRhoAux

/-- **`χ`, `ϱ` rates** (Step 1 of the proof of Proposition G.2, Step 2 of the proof of
Proposition G.3): `√(T/(J+1))‖χ + γ_H‖` and `√(T/(J+1))‖ϱ + γ_A‖` are
`O_p(1)`, from the lowrank-core setting, `C = O_p(1)`, `m/T ≥ c`, `T‖A_⊥‖_op = O_p(1)`,
`𝓛̂_⊥ = O_p(1)`, the `𝓗_Z`-parts `‖Λ^𝓗‖_F²/(T(J+1))`, `‖Λ_O^𝓗‖_F²/(m(J+1))` `O_p(1)`, and the
response bounds `∑_i‖𝚯^{(i)}‖_F² ≤ TB`, `∑_i‖𝚯_O^{(i)}‖_F² ≤ B` (counting bound),
`∑_i(∑_{k<m}|Θ_{k,i}|)² ≤ B` (so `∑_i‖𝚯_OO^{(i)}‖_op² ≤ B` by `causalConv_opBound`), `B` free of
`n` and `J` (from `sum_frob_thTr_le`, `sum_frob_thO_le`, `sum_sq_abs_theta_le`). -/
theorem lead_chi_rho_rates [IsProbabilityMeasure P]
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow) (hC : BigOP P C)
    (hratio : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ((E n).m : ℝ) / (E n).T)
    (haperp : BigOP P (fun n ω => (E n).T * opNorm ((F n).Aperp (E n) (z n ω) ω)))
    (hLperp : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat))
    (hLH : BigOP P (fun n ω => frob ((F n).LamH (E n) ω) ^ 2 / ((E n).T * ((J n : ℝ) + 1))))
    (hLHO : BigOP P (fun n ω =>
      frob ((F n).LamHO (E n) ω) ^ 2 / ((E n).m * ((J n : ℝ) + 1))))
    (hθ : ∃ B : ℝ, ∀ n, ∑ i, frob ((F n).thTr (E n) i) ^ 2 ≤ (E n).T * B
      ∧ ∑ i, frob ((F n).thO (E n) i) ^ 2 ≤ B
      ∧ ∑ i, (∑ k ∈ Finset.range (E n).m, |(F n).Θ k i|) ^ 2 ≤ B) :
    BigOP P (fun n ω => Real.sqrt ((E n).T / ((J n : ℝ) + 1))
        * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
      ∧ BigOP P (fun n ω => Real.sqrt ((E n).T / ((J n : ℝ) + 1))
        * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω)) := by
  obtain ⟨c, hc0, hc⟩ := hratio
  obtain ⟨B, hB⟩ := hθ
  have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m ∧ c ≤ ((E n).m : ℝ) / (E n).T := by
    filter_upwards [hc] with n hn
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.pos_of_ne_zero fun h => ?_, hn⟩
    · rw [h, Nat.cast_zero, div_zero] at hn; linarith
    · rw [h, Nat.cast_zero, zero_div] at hn; linarith
  exact ⟨ChiRhoAux.chi_rate hF hC (hpos.mono fun n h => h.1) hLH B (fun n => (hB n).1),
    ChiRhoAux.rho_rate hF hC c hc0 hpos haperp hLperp hLH hLHO B hB⟩

end ChiRhoRates

/-! ## Derived norms and `σ_V²`

`LeadNorms` is used by the sections that follow. Step 1 of the proof of Proposition G.2
(`‖K_⊥‖_op² = m‖A_⊥‖_op`, `‖Δ‖_op ≤ ‖G‖‖Λ‖/(zT)`, `‖K‖_op = O_p(1)`) and Step 1 of the proof
of Proposition G.3 (`‖Υ‖_op ≤ ‖G‖_op²/m`).

`σ_V²`: Step 3 of the proof of Proposition G.2
(`|tr(A²) − tr(A_⊥²)| ≤ 2J‖A − A_⊥‖_op(‖A‖_op + ‖A_⊥‖_op)`) and Step 3 of the proof of
Proposition G.3 (`σ_V^{J2} − σ²_{V,⊥} = O_p(J/T)`). `σ_V² = 2T tr(A²)` (`Experiment.sigV2`,
`A = K'K/m`). The argument of the discarded directions (`‖K − K_⊥‖_F T/√m` small) does not
apply here; the proof uses the rank-`J` structure of `A − A_⊥ = (K'Δ + Δ'K_⊥)/m`
(`feedbackClt_A_diff`, `Δ = GM_Λ⁻¹Λ̌'/T`), through Frobenius norms:
`tr(A²) − tr(A_⊥²) = tr((A − A_⊥)A) + tr(A_⊥(A − A_⊥))`, `|tr(XY)| ≤ ‖X‖_F‖Y‖_F`
(`FeedbackCltTc.abs_trace_mul_le_frob`), `‖G‖_F ≤ √J‖G‖_op` (`G` is `m × J`), so
`‖Δ‖_F ≤ √J·gb√m·lb√T/(zT)`, `‖A − A_⊥‖_F ≤ (kb + kp)‖Δ‖_F/m`, and
`‖A_⊥‖_F² ≤ ‖A_⊥‖_op 𝓛̂_⊥` (`aperp`, `Lperp`), giving `2T|tr(A²) − tr(A_⊥²)| = O_p((J/m)^{1/2})`.
-/

section DerivedNorms

namespace NormsAux

/-- `‖I_n‖_F = √n`. -/
theorem frob_one (n : ℕ) : frob (1 : Matrix (Fin n) (Fin n) ℝ) = Real.sqrt n := by
  rw [frob]
  congr 1
  simp [Matrix.one_apply]

/-- `‖M‖_F ≤ √n·c` for an `m × n` matrix with `‖M‖_op ≤ c` (`‖G‖_F ≤ √J‖G‖_op`). -/
theorem frob_le_sqrt_mul {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (h : OpBound M c) :
    frob M ≤ Real.sqrt n * c := by
  have := frob_mul_le_left h (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [Matrix.mul_one, frob_one] at this
  linarith [mul_comm c (Real.sqrt n)]

/-- `√a √b / b = √(a/b)` (both sides `0` when `b = 0`). -/
theorem sqrt_mul_sqrt_div (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b / b = Real.sqrt (a / b) := by
  rcases hb.eq_or_lt with h0 | h0
  · subst h0; simp
  · have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 h0
    rw [Real.sqrt_div' a hb, eq_div_iff hs.ne', div_mul_eq_mul_div, div_eq_iff h0.ne', mul_assoc,
      Real.mul_self_sqrt hb]

/-- Real-variable core of the `σ_V²` comparison. -/
theorem sigV2_real {T m c s X kb kp L F₁ F₂ cc : ℝ} (hT : 0 < T) (hm : 0 < m) (hc : 0 < c)
    (hcm : c ≤ m / T) (hs : 0 ≤ s) (hX : 0 ≤ X) (hkb : 0 ≤ kb) (hkp : 0 ≤ kp) (hL : 0 ≤ L)
    (hF₁0 : 0 ≤ F₁) (hF₂0 : 0 ≤ F₂) (hcc : cc ≤ Real.sqrt m * s * X)
    (hF₁ : F₁ ≤ F₂ + cc) (hF₂ : F₂ ≤ Real.sqrt m * L) :
    2 * T / m ^ 2 * (cc * (kb + kp) * (kb * F₁ + kp * F₂))
      ≤ s * (2 / c * X * (kb + kp) ^ 2 * L) + s * (s * (2 / c * X ^ 2 * kb * (kb + kp))) := by
  have hq : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hm2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  generalize Real.sqrt m = q at hq hm2 hcc hF₂
  have h1 : kb * F₁ + kp * F₂ ≤ q * ((kb + kp) * L + kb * s * X) := by
    have a1 : kb * F₁ ≤ kb * (q * L + q * s * X) :=
      mul_le_mul_of_nonneg_left (by linarith) hkb
    have a2 : kp * F₂ ≤ kp * (q * L) := mul_le_mul_of_nonneg_left hF₂ hkp
    nlinarith
  have h2 : cc * (kb + kp) * (kb * F₁ + kp * F₂)
      ≤ (q * s * X) * (kb + kp) * (q * ((kb + kp) * L + kb * s * X)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcc (by positivity)) h1 (by positivity)
      (by positivity)
  have hTm : T / m ≤ 1 / c := by
    rw [div_le_div_iff₀ hm hc]
    rw [le_div_iff₀ hT] at hcm
    linarith
  calc 2 * T / m ^ 2 * (cc * (kb + kp) * (kb * F₁ + kp * F₂))
      ≤ 2 * T / m ^ 2 * ((q * s * X) * (kb + kp) * (q * ((kb + kp) * L + kb * s * X))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * T / m ^ 2 * (q * q) * (s * X * (kb + kp) * ((kb + kp) * L + kb * s * X)) := by ring
    _ = 2 * (T / m) * (s * X * (kb + kp) * ((kb + kp) * L + kb * s * X)) := by
        rw [hm2]; field_simp
    _ ≤ 2 * (1 / c) * (s * X * (kb + kp) * ((kb + kp) * L + kb * s * X)) := by gcongr
    _ = _ := by ring

/-- Pointwise `σ_V²` bound (Step 3 of the proofs of Propositions G.2 and G.3): with
`K − K_⊥ = Δ = GM_Λ⁻¹Λ̌'/T`, `‖Δ‖_F ≤ √J‖G‖_op‖Λ‖_op/(zT)`, `‖K_⊥‖_F² = m𝓛̂_⊥` and
`|tr(XY)| ≤ ‖X‖_F‖Y‖_F`,
`|σ_V² − σ²_{V,⊥}| ≤ s·Y₁ + s²·Y₂` with `s = ((J+1)/T)^{1/2}`. -/
theorem sigV2_pt {p Jn : ℕ} (F₀ : FeedbackFrame Ω p Jn) (E₀ : Experiment Ω) (z₀ : ℝ) (ω : Ω)
    (hz : 0 < z₀) (hU : F₀.Uᵀ * F₀.U = 1)
    (hperp : ∀ t, (1 - F₀.U * F₀.Uᵀ) *ᵥ F₀.S t ω = (1 - F₀.U * F₀.Uᵀ) *ᵥ F₀.Z t ω)
    {lb gb kp kb c : ℝ} (hlb : 0 ≤ lb) (hgb : 0 ≤ gb) (hc : 0 < c)
    (hT : 1 ≤ E₀.T) (hcm : c ≤ (E₀.m : ℝ) / E₀.T)
    (hL : OpBound (F₀.Lam E₀ ω) (lb * Real.sqrt E₀.T))
    (hG : OpBound (F₀.Gmat E₀ z₀ ω) (gb * Real.sqrt E₀.m))
    (hKp : OpBound (F₀.Kperp E₀ z₀ ω) kp) (hKb : OpBound (F₀.Kfb E₀ z₀ ω) kb) :
    |2 * (E₀.T : ℝ) / (E₀.m : ℝ) ^ 2 * ((F₀.Kfb E₀ z₀ ω)ᵀ * F₀.Kfb E₀ z₀ ω
          * ((F₀.Kfb E₀ z₀ ω)ᵀ * F₀.Kfb E₀ z₀ ω)).trace
      - 2 * (E₀.T : ℝ) / (E₀.m : ℝ) ^ 2 * ((F₀.Kperp E₀ z₀ ω)ᵀ * F₀.Kperp E₀ z₀ ω
          * ((F₀.Kperp E₀ z₀ ω)ᵀ * F₀.Kperp E₀ z₀ ω)).trace|
      ≤ Real.sqrt (((Jn : ℝ) + 1) / E₀.T) * (2 / c * (gb * lb * (1 / z₀)) * (kb + kp) ^ 2
          * Real.sqrt |((1 / (E₀.m : ℝ)) • ((F₀.Kperp E₀ z₀ ω)ᵀ * F₀.Kperp E₀ z₀ ω)).trace|)
        + Real.sqrt (((Jn : ℝ) + 1) / E₀.T) * (Real.sqrt (((Jn : ℝ) + 1) / E₀.T)
          * (2 / c * (gb * lb * (1 / z₀)) ^ 2 * kb * (kb + kp))) := by
  have hT0 : (0 : ℝ) < E₀.T := by exact_mod_cast hT
  have hm : (0 : ℝ) < E₀.m := by
    have : 0 < (E₀.m : ℝ) / E₀.T := hc.trans_le hcm
    exact (div_pos_iff_of_pos_right hT0).1 this
  have hD : F₀.Kfb E₀ z₀ ω - F₀.Kperp E₀ z₀ ω = F₀.Delta E₀ z₀ ω := by
    rw [F₀.Kfb_eq_Kperp_add_Delta E₀ z₀ ω hU hperp hz]; abel
  -- `‖K − K_⊥‖_F ≤ √m·s·X`
  have hcc : frob (F₀.Kfb E₀ z₀ ω - F₀.Kperp E₀ z₀ ω)
      ≤ Real.sqrt E₀.m * Real.sqrt (((Jn : ℝ) + 1) / E₀.T) * (gb * lb * (1 / z₀)) := by
    have hMi := F₀.Mlam_inv_opBound E₀ z₀ ω hz
    have hLc := (F₀.Lcheck_opBound E₀ z₀ ω hz hL).transpose
    have h1 := frob_mul_le_right (F₀.Gmat E₀ z₀ ω * (F₀.Mlam E₀ z₀ ω)⁻¹) hLc
    have h2 := frob_mul_le_right (F₀.Gmat E₀ z₀ ω) hMi
    have h3 := frob_le_sqrt_mul hG
    rw [hD, FeedbackFrame.Delta, frob_smul, abs_of_pos (by positivity)]
    have hJ : Real.sqrt (Jn : ℝ) * Real.sqrt E₀.T / E₀.T ≤ Real.sqrt (((Jn : ℝ) + 1) / E₀.T) := by
      rw [sqrt_mul_sqrt_div _ hT0.le]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hT0.le)
    calc 1 / (E₀.T : ℝ) * frob (F₀.Gmat E₀ z₀ ω * (F₀.Mlam E₀ z₀ ω)⁻¹ * (F₀.Lcheck E₀ z₀ ω)ᵀ)
        ≤ 1 / (E₀.T : ℝ) * (Real.sqrt (Jn : ℝ) * (gb * Real.sqrt E₀.m) * (1 / z₀)
          * (lb * Real.sqrt E₀.T)) := by
          gcongr
          calc _ ≤ _ := h1
            _ ≤ frob (F₀.Gmat E₀ z₀ ω) * (1 / z₀) * (lb * Real.sqrt E₀.T) := by gcongr
            _ ≤ _ := by gcongr
      _ = Real.sqrt E₀.m * (Real.sqrt (Jn : ℝ) * Real.sqrt E₀.T / E₀.T) * (gb * lb * (1 / z₀)) := by
          ring
      _ ≤ _ := by gcongr
  set K₁ := F₀.Kfb E₀ z₀ ω with hK₁
  set K₂ := F₀.Kperp E₀ z₀ ω with hK₂
  set cc := frob (K₁ - K₂) with hccd
  -- `‖K_⊥‖_F = (m𝓛̂_⊥)^{1/2}`, `‖K‖_F ≤ ‖K_⊥‖_F + ‖K − K_⊥‖_F`
  have hF₂sq : frob K₂ ^ 2 = E₀.m * ((1 / (E₀.m : ℝ)) • (K₂ᵀ * K₂)).trace := by
    rw [FeedbackCltTc.frob_sq_eq_trace, Matrix.trace_smul, smul_eq_mul]; field_simp
  have hF₂ : frob K₂ ≤ Real.sqrt E₀.m
      * Real.sqrt |((1 / (E₀.m : ℝ)) • (K₂ᵀ * K₂)).trace| := by
    rw [← Real.sqrt_mul hm.le, ← Real.sqrt_sq (frob_nonneg K₂), hF₂sq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_abs_self _) hm.le)
  have hF₁ : frob K₁ ≤ frob K₂ + cc := by
    have := frob_add_le K₂ (K₁ - K₂)
    rwa [add_sub_cancel] at this
  -- trace algebra (as in `FeedbackCltTc.disc_sigV2`)
  have hΔ : K₁ᵀ * (K₁ - K₂) + (K₁ - K₂)ᵀ * K₂ = K₁ᵀ * K₁ - K₂ᵀ * K₂ := by
    rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]
    abel
  have hX : K₁ᵀ * K₁ * (K₁ᵀ * K₁) - K₂ᵀ * K₂ * (K₂ᵀ * K₂)
      = K₁ᵀ * (K₁ - K₂) * (K₁ᵀ * K₁) + (K₁ - K₂)ᵀ * K₂ * (K₁ᵀ * K₁)
        + (K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂)) + (K₂ᵀ * K₂) * ((K₁ - K₂)ᵀ * K₂) := by
    calc K₁ᵀ * K₁ * (K₁ᵀ * K₁) - K₂ᵀ * K₂ * (K₂ᵀ * K₂)
        = (K₁ᵀ * K₁ - K₂ᵀ * K₂) * (K₁ᵀ * K₁) + (K₂ᵀ * K₂) * (K₁ᵀ * K₁ - K₂ᵀ * K₂) := by
          rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = (K₁ᵀ * (K₁ - K₂) + (K₁ - K₂)ᵀ * K₂) * (K₁ᵀ * K₁)
          + (K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂) + (K₁ - K₂)ᵀ * K₂) := by rw [hΔ]
      _ = _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
  have htr : (K₁ᵀ * K₁ * (K₁ᵀ * K₁)).trace - (K₂ᵀ * K₂ * (K₂ᵀ * K₂)).trace
      = (K₁ᵀ * (K₁ - K₂) * (K₁ᵀ * K₁)).trace + ((K₁ - K₂)ᵀ * K₂ * (K₁ᵀ * K₁)).trace
        + ((K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂))).trace + ((K₂ᵀ * K₂) * ((K₁ - K₂)ᵀ * K₂)).trace := by
    rw [← Matrix.trace_sub, hX, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  rw [← mul_sub, htr]
  have hkb0 : 0 ≤ kb := hKb.1
  have hkp0 : 0 ≤ kp := hKp.1
  have hc0 : 0 ≤ cc := frob_nonneg _
  have hA1 : frob (K₁ᵀ * (K₁ - K₂)) ≤ kb * cc := frob_mul_le_left hKb.transpose _
  have hB1 : frob ((K₁ - K₂)ᵀ * K₂) ≤ cc * kp := by
    have := frob_mul_le_right (K₁ - K₂)ᵀ hKp
    rwa [frob_transpose] at this
  have hX1 : frob (K₁ᵀ * K₁) ≤ kb * frob K₁ := frob_mul_le_left hKb.transpose _
  have hX2 : frob (K₂ᵀ * K₂) ≤ kp * frob K₂ := frob_mul_le_left hKp.transpose _
  have t1 := FeedbackCltTc.abs_trace_mul_le_frob (K₁ᵀ * (K₁ - K₂)) (K₁ᵀ * K₁)
  have t2 := FeedbackCltTc.abs_trace_mul_le_frob ((K₁ - K₂)ᵀ * K₂) (K₁ᵀ * K₁)
  have t3 := FeedbackCltTc.abs_trace_mul_le_frob (K₂ᵀ * K₂) (K₁ᵀ * (K₁ - K₂))
  have t4 := FeedbackCltTc.abs_trace_mul_le_frob (K₂ᵀ * K₂) ((K₁ - K₂)ᵀ * K₂)
  have f0 : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), 0 ≤ frob M := fun M => frob_nonneg M
  have hsum : |(K₁ᵀ * (K₁ - K₂) * (K₁ᵀ * K₁)).trace + ((K₁ - K₂)ᵀ * K₂ * (K₁ᵀ * K₁)).trace
        + ((K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂))).trace + ((K₂ᵀ * K₂) * ((K₁ - K₂)ᵀ * K₂)).trace|
      ≤ cc * (kb + kp) * (kb * frob K₁ + kp * frob K₂) := by
    refine (FeedbackCltTc.abs_add4_le _ _ _ _).trans ?_
    have e1 := t1.trans (mul_le_mul hA1 hX1 (f0 _) (by positivity))
    have e2 := t2.trans (mul_le_mul hB1 hX1 (f0 _) (by positivity))
    have e3 := t3.trans (mul_le_mul hX2 hA1 (f0 _) (mul_nonneg hkp0 (f0 _)))
    have e4 := t4.trans (mul_le_mul hX2 hB1 (f0 _) (mul_nonneg hkp0 (f0 _)))
    nlinarith [e1, e2, e3, e4]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * E₀.T / ((E₀.m : ℝ)) ^ 2)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  exact sigV2_real hT0 hm hc hcm (Real.sqrt_nonneg _) (by positivity) hkb0 hkp0
    (Real.sqrt_nonneg _) (f0 _) (f0 _) hcc hF₁ hF₂

end NormsAux

/-- **Derived norms** (Step 1 of the proofs of Propositions G.2 and G.3): `LeadNorms` from
`LeadRates`. Proof: `lb = |b|`,
`gb = |b|` from `lamB`, `gB`; `kp = (m‖A_⊥‖_op)^{1/2}` (`FeedbackFrame.Kperp_opBound`), `O_p(1)`
from `aperp` and `ratio`; `kb = kp + gb·lb·√(m/T)/z` (`FeedbackFrame.Kfb_opBound`, `frame`,
`z_inv`, `ratio`); `‖Υ‖ ≤ gb²` from `Υ = G'G/m`. -/
theorem LeadRates.norms [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps) :
    LeadNorms P E F z := by
  obtain ⟨bL, hbL, hL⟩ := h.lamB
  obtain ⟨bG, hbG, hG⟩ := h.gB
  obtain ⟨c, c', hc, hcc⟩ := h.ratio
  have hT1 : ∀ᶠ n in atTop, 1 ≤ (E n).T := h.T_tendsto.eventually_ge_atTop 1
  -- `m/T = O(1)`
  have hr0 : BigOP P (fun n (_ : Ω) => ((E n).m : ℝ) / (E n).T) := by
    refine BigOP.of_bigO1 ⟨c', ?_⟩
    filter_upwards [hcc] with n hn
    rw [abs_of_nonneg (hc.le.trans hn.1)]
    exact hn.2
  -- `‖K_⊥‖_op ≤ (m‖A_⊥‖_op)^{1/2} = ((m/T)·T‖A_⊥‖_op)^{1/2}`
  have hkp : BigOP P (fun n ω => Real.sqrt ((E n).m * opNorm ((F n).Aperp (E n) (z n ω) ω))) := by
    refine BigOP.sqrt (BigOP.of_abs_le_ev (hr0.mul' h.aperp) ?_)
    filter_upwards [hT1] with n hn
    intro ω
    have hT : ((E n).T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine le_of_eq (congrArg _ ?_)
    field_simp
  -- `‖K‖_op ≤ ‖K_⊥‖_op + ‖G‖_op‖Λ‖_op/(zT)`, `‖G‖‖Λ‖/(zT) ≤ gb·lb·(m/T)^{1/2}/z`
  have hkb : BigOP P (fun n ω => Real.sqrt ((E n).m * opNorm ((F n).Aperp (E n) (z n ω) ω))
      + |bG n ω| * Real.sqrt (E n).m * (|bL n ω| * Real.sqrt (E n).T) / (z n ω * (E n).T)) := by
    refine hkp.add' (BigOP.congr' (((hbG.abs.mul' hbL.abs).mul' h.z_inv).mul' hr0.sqrt)
      fun n ω => ?_)
    rw [← NormsAux.sqrt_mul_sqrt_div _ (Nat.cast_nonneg _)]
    ring
  refine ⟨fun n ω => |bL n ω|, fun n ω => |bG n ω|,
    fun n ω => Real.sqrt ((E n).m * opNorm ((F n).Aperp (E n) (z n ω) ω)), _,
    hbL.abs, hbG.abs, hkp, hkb, fun n ω => ?_⟩
  beta_reduce
  have hz := (h.frame n).z_pos ω
  have hL' : OpBound ((F n).Lam (E n) ω) (|bL n ω| * Real.sqrt (E n).T) :=
    (hL n ω).mono (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have hG' : OpBound ((F n).Gmat (E n) (z n ω) ω) (|bG n ω| * Real.sqrt (E n).m) :=
    (hG n ω).mono (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have hK := (F n).Kperp_opBound (E n) (z n ω) ω
  have hKb := (F n).Kfb_opBound (E n) (z n ω) ω (h.frame n).U_orth
    (fun t => (h.frame n).perp t ω) hz hL' hG' hK
  refine ⟨abs_nonneg _, abs_nonneg _, Real.sqrt_nonneg _, hKb.1, hL', hG', ?_, hK, hKb⟩
  -- `‖Υ‖_op = ‖G'G‖_op/m ≤ gb²`
  refine ((hG'.transpose.mul hG').smul (1 / ((E n).m : ℝ))).mono ?_
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
  · have hm0 : ((E n).m : ℝ) = 0 := by exact_mod_cast h0
    rw [hm0, div_zero, zero_mul]
    positivity
  · have hm : (0 : ℝ) < (E n).m := by exact_mod_cast h0
    calc 1 / ((E n).m : ℝ) * (|bG n ω| * Real.sqrt (E n).m * (|bG n ω| * Real.sqrt (E n).m))
        = |bG n ω| ^ 2 * ((Real.sqrt (E n).m * Real.sqrt (E n).m) / (E n).m) := by ring
      _ = |bG n ω| ^ 2 := by rw [Real.mul_self_sqrt hm.le, div_self hm.ne', mul_one]
      _ ≤ |bG n ω| ^ 2 := le_rfl

/-- `σ_V² − σ²_{V,⊥} = o_p(1)` (Step 3 of the proofs of Propositions G.2 and G.3). -/
theorem lead_sigV2 [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) :
    LittleOP P (fun n ω =>
      ((leadE E F z n).withK (leadK E F z n)).sigV2 ω - (leadE E F z n).sigV2 ω) := by
  obtain ⟨lb, gb, kp, kb, hlb, hgb, hkp, hkb, hb⟩ := hN.bounds
  obtain ⟨c, c', hc, hcc⟩ := h.ratio
  have hT1 : ∀ᶠ n in atTop, 1 ≤ (E n).T := h.T_tendsto.eventually_ge_atTop 1
  -- `s = ((J+1)/T)^{1/2} → 0`
  have hδ : LittleOP P (fun n (_ : Ω) => Real.sqrt (((J n : ℝ) + 1) / (E n).T)) := by
    refine LittleOP.of_tendsto_const ?_
    have := (Real.continuous_sqrt.tendsto 0).comp hS.J_T
    simpa only [Function.comp_def, Real.sqrt_zero] using this
  have hX : BigOP P (fun n ω => gb n ω * lb n ω * (1 / z n ω)) := (hgb.mul' hlb).mul' h.z_inv
  have hY1 : BigOP P (fun n ω => 2 / c * (gb n ω * lb n ω * (1 / z n ω)) * (kb n ω + kp n ω) ^ 2
      * Real.sqrt |((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat|) :=
    BigOP.congr' ((((BigOP.const' (2 / c)).mul' hX).mul' ((hkb.add' hkp).mul' (hkb.add' hkp))).mul'
      h.Lperp.abs.sqrt) fun n ω => by ring
  have hY2 : BigOP P (fun n ω => 2 / c * (gb n ω * lb n ω * (1 / z n ω)) ^ 2 * kb n ω
      * (kb n ω + kp n ω)) :=
    BigOP.congr' ((((BigOP.const' (2 / c)).mul' (hX.mul' hX)).mul' hkb).mul' (hkb.add' hkp))
      fun n ω => by ring
  refine LittleOP.of_abs_le_ev ((hδ.mulB hY1).add' (hδ.mulB (hδ.mulB hY2).bigOP)) ?_
  filter_upwards [hT1, hcc] with n hn hcn
  intro ω
  obtain ⟨hlb0, hgb0, -, -, hL, hG, -, hKp, hKb⟩ := hb n ω
  refine le_trans ?_ (le_abs_self _)
  exact NormsAux.sigV2_pt (F n) (E n) (z n ω) ω ((h.frame n).z_pos ω) (h.frame n).U_orth
    (fun t => (h.frame n).perp t ω) hlb0 hgb0 hc hn hcn.1 hL hG hKp hKb

end DerivedNorms

/-! ## Derived small rates and the fields `Lhat`, `Bhat`, `fGap`, `yfhat`

`LeadSmall` is used by the sections that follow. Steps 1 and 2 of the proof of Proposition G.2
and Step 2 of the proof of Proposition G.3: `‖χ‖ ≤ ‖γ_H‖ + O_p((J/T)^{1/2})`,
`‖ϱ‖ ≤ ‖γ_A‖ + O_p((J/T)^{1/2})`, `γ_H, γ_A, ι = o_p(1)`.

Step 3 of the proofs of Propositions G.2 and G.3: `𝓛̂ − 𝓛̂_⊥ = O_p(J/m)`,
`𝓑̂ − 𝓑̂_⊥ = O_p(ι²)`, `E_OOS[f(f − f̂^s)]` difference `O_p(ι)`, `E_OOS[y f̂]` difference
`y_O'G M_Λ⁻¹(ψ_f + χ)/m = O_p(‖v̄‖)`. Each from an exact identity at one `ω`
(`FeedbackCltTc.lead_Lhat_le`; `feedbackClt_Bhat_diff`; `feedbackClt_fGap_diff`;
`feedbackClt_yfhat_diff`), the norms `hN : LeadNorms` and the rates `hS : LeadSmall`.
The `withK`/`sampleK` forms are related by `rfl` (`FeedbackCltTc.sample_withK`,
`withK_withK`, `Experiment.gvec` unfolds to `RobustPieces.g`, as in
`feedbackCltTc_discarded`, FeedbackCltTc.lean).
-/

section SmallRates

namespace SmallAux

/-! Helpers: real-variable bounds and the one-`ω` bounds of the four fields. -/

/-- `0 ≤ a ≤ a'`, `0 ≤ c ≤ c'`, `0 ≤ b` give `abc ≤ a'bc'`. -/
theorem mul3_le {a a' b c c' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcc : c ≤ c') : a * b * c ≤ a' * b * c' :=
  mul_le_mul (mul_le_mul_of_nonneg_right haa hb) hcc hc (mul_nonneg (ha.trans haa) hb)

/-- `0 ≤ x ≤ y` gives `|x| ≤ |y|`. -/
theorem abs_le_abs_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : |x| ≤ |y| := by
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  exact hxy

/-- `‖x‖√m/m = (‖x‖²/m)^{1/2}` for `m > 0`. -/
theorem vnorm_mul_sqrt_div {k : ℕ} (x : Fin k → ℝ) {m : ℝ} (hm : 0 < m) :
    vnorm x * Real.sqrt m / m = Real.sqrt (vnorm x ^ 2 / m) := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (vnorm_nonneg _),
    div_eq_div_iff hm.ne' (Real.sqrt_pos.2 hm).ne', mul_assoc, Real.mul_self_sqrt hm.le]

/-- `s ≤ √(J+1)·s` for `s = a + b + c ≥ 0` (the components of `rate1`). -/
theorem le_rate1 (J : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a + b + c ≤ Real.sqrt ((J : ℝ) + 1) * (a + b + c) :=
  le_mul_of_one_le_left (add_nonneg (add_nonneg ha hb) hc)
    (Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]))

/-- `√(J/T)·(√(T/J)·v) = v` for `J, T > 0`. -/
theorem sqrt_ratio_cancel {J T : ℝ} (hJ : 0 < J) (hT : 0 < T) (v : ℝ) :
    Real.sqrt (J / T) * (Real.sqrt (T / J) * v) = v := by
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hJ.le hT.le), div_mul_div_comm, mul_comm J T,
    div_self (mul_pos hT hJ).ne', Real.sqrt_one, one_mul]

/-- Real-variable core of `lead_Lhat` (Steps 1 and 3 of the proof of Proposition G.2): with
`lam = lb√T`, `gG = gb√m` and `m ≥ cT`, the bound of `FeedbackCltTc.lead_Lhat_le` is at most
`((J+1)/T)(2 lb gb kp z⁻¹/√c + lb² gb² z⁻²)`. -/
theorem Lhat_real {J lb gb kp z c T m : ℝ} (hJ : 0 ≤ J) (hlb : 0 ≤ lb) (hgb : 0 ≤ gb)
    (hkp : 0 ≤ kp) (hz : 0 < z) (hc : 0 < c) (hT : 0 < T) (hcm : c * T ≤ m) :
    J * (2 * (lb * Real.sqrt T) * (gb * Real.sqrt m) * kp / (z * m * T)
        + (lb * Real.sqrt T) ^ 2 * (gb * Real.sqrt m) ^ 2 / (z ^ 2 * m * T ^ 2))
      ≤ (J + 1) / T * (2 * lb * gb * kp * (1 / z) / Real.sqrt c
        + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) := by
  have hm : 0 < m := lt_of_lt_of_le (mul_pos hc hT) hcm
  have hsab : Real.sqrt c * Real.sqrt T ≤ Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hcm
  have hs := Real.sqrt_pos.2 hc
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ T = a ^ 2 :=
    ⟨Real.sqrt T, Real.sqrt_pos.2 hT, (Real.sq_sqrt hT.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ m = b ^ 2 :=
    ⟨Real.sqrt m, Real.sqrt_pos.2 hm, (Real.sq_sqrt hm.le).symm⟩
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le] at hsab ⊢
  have e1 : 2 * (lb * a) * (gb * b) * kp / (z * b ^ 2 * a ^ 2)
      = 2 * lb * gb * kp / (z * a * b) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have e2 : (lb * a) ^ 2 * (gb * b) ^ 2 / (z ^ 2 * b ^ 2 * (a ^ 2) ^ 2)
      = lb ^ 2 * gb ^ 2 * (1 / z) ^ 2 / a ^ 2 := by
    field_simp
  have e3 : 2 * lb * gb * kp * (1 / z) / Real.sqrt c / a ^ 2
      = 2 * lb * gb * kp / (z * a * (Real.sqrt c * a)) := by
    field_simp
  have i1 : 2 * lb * gb * kp / (z * a * b) ≤ 2 * lb * gb * kp * (1 / z) / Real.sqrt c / a ^ 2 := by
    rw [e3]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hsab (by positivity))
  have hW : 0 ≤ (2 * lb * gb * kp * (1 / z) / Real.sqrt c + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2)
      / a ^ 2 := by positivity
  rw [e1, e2]
  calc J * (2 * lb * gb * kp / (z * a * b) + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2 / a ^ 2)
      ≤ J * (2 * lb * gb * kp * (1 / z) / Real.sqrt c / a ^ 2
          + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2 / a ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hJ
    _ = J * ((2 * lb * gb * kp * (1 / z) / Real.sqrt c + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2)
          / a ^ 2) := by ring
    _ ≤ (J + 1) * ((2 * lb * gb * kp * (1 / z) / Real.sqrt c + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2)
          / a ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hW
    _ = (J + 1) / a ^ 2 * (2 * lb * gb * kp * (1 / z) / Real.sqrt c
          + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) := by ring

variable {p Jd : ℕ} (Fr : FeedbackFrame Ω p Jd) (Ex : Experiment Ω) (zf : Ω → ℝ) (ω : Ω)

/-- One-`ω` bound of the `𝓑̂` difference (Step 3 of the proof of Proposition G.2):
`|𝓑̂ − 𝓑̂_⊥| ≤ ι(ι(2z⁻¹ + υz⁻²))`,
`υ = gb² ≥ ‖Υ‖_op` (`feedbackClt_Bhat_diff`). -/
theorem Bhat_pt (hz : 0 < zf ω) (hU : Fr.Uᵀ * Fr.U = 1)
    (hS : ∀ t, (1 - Fr.U * Fr.Uᵀ) *ᵥ Fr.S t ω = (1 - Fr.U * Fr.Uᵀ) *ᵥ Fr.Z t ω) {gb : ℝ}
    (hΥ : OpBound (Fr.Ups Ex (zf ω) ω) (gb ^ 2)) :
    |(Ex.sampleK (fun ω' => Fr.Kfb Ex (zf ω') ω') ω).Bhat
        - (Ex.sampleK (fun ω' => Fr.Kperp Ex (zf ω') ω') ω).Bhat|
      ≤ Fr.iota Ex (zf ω) ω * (Fr.iota Ex (zf ω) ω
        * (2 * (1 / zf ω) + gb ^ 2 * (1 / zf ω) ^ 2)) := by
  rw [feedbackClt_Bhat_diff Fr Ex zf ω hz hU hS]
  have hM := Fr.Mlam_inv_opBound Ex (zf ω) ω hz
  have hMUM := (hM.mul hΥ).mul hM
  have hψ := FeedbackCltTc.psiF_le_iota Fr Ex zf ω
  have hGg := FeedbackCltTc.Gg_le_iota Fr Ex zf ω
  have hw : 0 ≤ 1 / zf ω := (one_div_pos.2 hz).le
  have h1 := FeedbackCltTc.abs_dot_mulVec_le (Fr.psiF Ex (zf ω) ω) hM
    ((Fr.Gmat Ex (zf ω) ω)ᵀ *ᵥ Fr.gPerp Ex (zf ω) ω)
  have h2 := (FeedbackCltTc.abs_dot_mulVec_le (Fr.psiF Ex (zf ω) ω) hMUM
    (Fr.psiF Ex (zf ω) ω)).trans (mul3_le (vnorm_nonneg _) hψ hMUM.1 (vnorm_nonneg _) hψ)
  have t1 : |-2 * (Fr.psiF Ex (zf ω) ω ⬝ᵥ ((Fr.Mlam Ex (zf ω) ω)⁻¹
        *ᵥ ((Fr.Gmat Ex (zf ω) ω)ᵀ *ᵥ Fr.gPerp Ex (zf ω) ω))) / Ex.m|
      ≤ 2 * (Fr.iota Ex (zf ω) ω * (1 / zf ω) * Fr.iota Ex (zf ω) ω) := by
    rw [abs_div, abs_mul, abs_neg, abs_two, Nat.abs_cast, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    calc _ ≤ vnorm (Fr.psiF Ex (zf ω) ω) * (1 / zf ω)
            * vnorm ((Fr.Gmat Ex (zf ω) ω)ᵀ *ᵥ Fr.gPerp Ex (zf ω) ω) / Ex.m :=
          div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = vnorm (Fr.psiF Ex (zf ω) ω) * (1 / zf ω)
            * (vnorm ((Fr.Gmat Ex (zf ω) ω)ᵀ *ᵥ Fr.gPerp Ex (zf ω) ω) / Ex.m) := by ring
      _ ≤ _ := mul3_le (vnorm_nonneg _) hψ hw
            (div_nonneg (vnorm_nonneg _) (Nat.cast_nonneg _)) hGg
  exact (abs_add_le _ _).trans ((add_le_add t1 h2).trans (le_of_eq (by ring)))

/-- One-`ω` bound of the `E_OOS[f(f − f̂^s)]` difference (Step 3 of the proof of
Proposition G.2): `|f_O'GM_Λ⁻¹ψ_f|/m ≤ ι((‖f_O‖²/m)^{1/2}·gb·z⁻¹)` (`feedbackClt_fGap_diff`). -/
theorem fGap_pt (hz : 0 < zf ω) (hU : Fr.Uᵀ * Fr.U = 1)
    (hS : ∀ t, (1 - Fr.U * Fr.Uᵀ) *ᵥ Fr.S t ω = (1 - Fr.U * Fr.Uᵀ) *ᵥ Fr.Z t ω) {gb : ℝ}
    (hgb : 0 ≤ gb) (hG : OpBound (Fr.Gmat Ex (zf ω) ω) (gb * Real.sqrt Ex.m)) :
    |avgO (fun t => Ex.f (Ex.T + (t : ℕ)) ω
          * RobustPieces.g Ex (fun ω' => Fr.Kfb Ex (zf ω') ω') ω t)
      - avgO (fun t => Ex.f (Ex.T + (t : ℕ)) ω
          * RobustPieces.g Ex (fun ω' => Fr.Kperp Ex (zf ω') ω') ω t)|
      ≤ Fr.iota Ex (zf ω) ω * (Real.sqrt (vnorm (Ex.fOV ω) ^ 2 / Ex.m) * gb * (1 / zf ω)) := by
  rw [feedbackClt_fGap_diff Fr Ex zf ω hz hU hS, abs_div, abs_neg, Nat.abs_cast]
  have hM := Fr.Mlam_inv_opBound Ex (zf ω) ω hz
  have hι := FeedbackCltTc.iota_nonneg Fr Ex zf ω
  have hψ := FeedbackCltTc.psiF_le_iota Fr Ex zf ω
  have hw : 0 ≤ 1 / zf ω := (one_div_pos.2 hz).le
  have hR : 0 ≤ Fr.iota Ex (zf ω) ω * (Real.sqrt (vnorm (Ex.fOV ω) ^ 2 / Ex.m) * gb * (1 / zf ω)) :=
    mul_nonneg hι (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hgb) hw)
  rcases Nat.eq_zero_or_pos Ex.m with hm0 | hm0
  · have h0 : (Ex.m : ℝ) = 0 := by exact_mod_cast hm0
    exact (le_of_eq (by rw [h0, div_zero])).trans hR
  have hm : (0 : ℝ) < Ex.m := by exact_mod_cast hm0
  have hv : vnorm ((Fr.Mlam Ex (zf ω) ω)⁻¹ *ᵥ Fr.psiF Ex (zf ω) ω)
      ≤ 1 / zf ω * Fr.iota Ex (zf ω) ω :=
    (hM.2 _).trans (mul_le_mul_of_nonneg_left hψ hw)
  have hd := FeedbackCltTc.abs_dot_mulVec_le (Ex.fOV ω) hG
    ((Fr.Mlam Ex (zf ω) ω)⁻¹ *ᵥ Fr.psiF Ex (zf ω) ω)
  calc |(fun t : Fin Ex.m => Ex.f (Ex.T + (t : ℕ)) ω) ⬝ᵥ (Fr.Gmat Ex (zf ω) ω
          *ᵥ ((Fr.Mlam Ex (zf ω) ω)⁻¹ *ᵥ Fr.psiF Ex (zf ω) ω))| / Ex.m
      ≤ vnorm (Ex.fOV ω) * (gb * Real.sqrt Ex.m) * (1 / zf ω * Fr.iota Ex (zf ω) ω) / Ex.m := by
        refine div_le_div_of_nonneg_right (hd.trans ?_) hm.le
        exact mul_le_mul_of_nonneg_left hv
          (mul_nonneg (vnorm_nonneg _) (mul_nonneg hgb (Real.sqrt_nonneg _)))
    _ = Fr.iota Ex (zf ω) ω * (vnorm (Ex.fOV ω) * Real.sqrt Ex.m / Ex.m * gb * (1 / zf ω)) := by
        ring
    _ = _ := by rw [vnorm_mul_sqrt_div _ hm]

/-- One-`ω` bound of the `E_OOS[y f̂]` difference (Step 3 of the proof of Proposition G.2):
`|y_O'Gv̄|/m ≤ ‖v̄‖((‖f_O‖²/m)^{1/2} + (E_OOS[η²])^{1/2})gb` (`feedbackClt_yfhat_diff`,
`y_O = f_O + η`). -/
theorem yfhat_pt (hz : 0 < zf ω) (hU : Fr.Uᵀ * Fr.U = 1)
    (hS : ∀ t, (1 - Fr.U * Fr.Uᵀ) *ᵥ Fr.S t ω = (1 - Fr.U * Fr.Uᵀ) *ᵥ Fr.Z t ω) {gb : ℝ}
    (hgb : 0 ≤ gb) (hG : OpBound (Fr.Gmat Ex (zf ω) ω) (gb * Real.sqrt Ex.m)) :
    |avgO (fun t => (Ex.sampleK (fun ω' => Fr.Kperp Ex (zf ω') ω') ω).yO t
          * (Ex.sampleK (fun ω' => Fr.Kfb Ex (zf ω') ω') ω).fhat t)
      - avgO (fun t => (Ex.sampleK (fun ω' => Fr.Kperp Ex (zf ω') ω') ω).yO t
          * (Ex.sampleK (fun ω' => Fr.Kperp Ex (zf ω') ω') ω).fhat t)|
      ≤ vnorm ((Fr.Mlam Ex (zf ω) ω)⁻¹ *ᵥ (Fr.psiF Ex (zf ω) ω + Fr.chi Ex (zf ω) ω))
        * ((Real.sqrt (vnorm (Ex.fOV ω) ^ 2 / Ex.m)
          + Real.sqrt ((∑ t : Fin Ex.m, Ex.eps (Ex.T + (t : ℕ) + 1) ω ^ 2) / Ex.m)) * gb) := by
  have hid := feedbackClt_yfhat_diff Fr Ex zf ω hz hU hS
  have hy : (Ex.sampleK (fun ω' => Fr.Kperp Ex (zf ω') ω') ω).yO
      = (Ex.sampleK (fun ω' => Fr.Kfb Ex (zf ω') ω') ω).yO :=
    FeedbackCltAux.sampleK_yO Ex ω _ _
  rw [hy] at hid ⊢
  rw [hid]
  have hyO : (Ex.sampleK (fun ω' => Fr.Kfb Ex (zf ω') ω') ω).yO
      = Ex.fOV ω + (fun t : Fin Ex.m => Ex.eps (Ex.T + (t : ℕ) + 1) ω) := rfl
  rw [hyO, abs_div, Nat.abs_cast]
  set v := (Fr.Mlam Ex (zf ω) ω)⁻¹ *ᵥ (Fr.psiF Ex (zf ω) ω + Fr.chi Ex (zf ω) ω) with hv
  set η : Fin Ex.m → ℝ := fun t => Ex.eps (Ex.T + (t : ℕ) + 1) ω with hη
  have hR : 0 ≤ vnorm v * ((Real.sqrt (vnorm (Ex.fOV ω) ^ 2 / Ex.m)
      + Real.sqrt ((∑ t : Fin Ex.m, Ex.eps (Ex.T + (t : ℕ) + 1) ω ^ 2) / Ex.m)) * gb) :=
    mul_nonneg (vnorm_nonneg _)
      (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hgb)
  rcases Nat.eq_zero_or_pos Ex.m with hm0 | hm0
  · have h0 : (Ex.m : ℝ) = 0 := by exact_mod_cast hm0
    exact (le_of_eq (by rw [h0, div_zero])).trans hR
  have hm : (0 : ℝ) < Ex.m := by exact_mod_cast hm0
  have hd := FeedbackCltTc.abs_dot_mulVec_le (Ex.fOV ω + η) hG v
  have ha := vnorm_add_le (Ex.fOV ω) η
  have hη2 : vnorm η ^ 2 = ∑ t : Fin Ex.m, Ex.eps (Ex.T + (t : ℕ) + 1) ω ^ 2 := by
    rw [vnorm_sq, hη]
    simp only [dotProduct, sq]
  calc |(Ex.fOV ω + η) ⬝ᵥ (Fr.Gmat Ex (zf ω) ω *ᵥ v)| / Ex.m
      ≤ (vnorm (Ex.fOV ω) + vnorm η) * (gb * Real.sqrt Ex.m) * vnorm v / Ex.m := by
        refine div_le_div_of_nonneg_right (hd.trans ?_) hm.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
          (mul_nonneg hgb (Real.sqrt_nonneg _))) (vnorm_nonneg _)
    _ = vnorm v * ((vnorm (Ex.fOV ω) * Real.sqrt Ex.m / Ex.m
          + vnorm η * Real.sqrt Ex.m / Ex.m) * gb) := by ring
    _ = _ := by rw [vnorm_mul_sqrt_div _ hm, vnorm_mul_sqrt_div _ hm, hη2]

/-- `(J+1)/T → 0` (from `J_rate`, `√T ≤ T` for `T ≥ 1`). -/
theorem J_T (h : LeadRates P E F z C sigLow sigEps) :
    Tendsto (fun n => ((J n : ℝ) + 1) / (E n).T) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.J_rate
    (Eventually.of_forall fun n => div_nonneg (by positivity) (Nat.cast_nonneg _)) ?_
  filter_upwards [h.T_tendsto.eventually_ge_atTop 1] with n hT
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
  have hs : 1 ≤ Real.sqrt (E n).T := Real.one_le_sqrt.2 hT'
  have hsT : Real.sqrt (E n).T ≤ (E n).T := by
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (E n).T by linarith)]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hsT

/-- `(J+1)/m → 0` (from `J_T` and `m/T ≥ c > 0`). -/
theorem J_m (h : LeadRates P E F z C sigLow sigEps) :
    Tendsto (fun n => ((J n : ℝ) + 1) / (E n).m) atTop (𝓝 0) := by
  obtain ⟨c, c', hc, hev⟩ := h.ratio
  have h2 := (J_T h).const_mul (1 / c)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => div_nonneg (by positivity) (Nat.cast_nonneg _)) ?_
  filter_upwards [hev, h.T_tendsto.eventually_ge_atTop 1] with n hr hT
  have hT0 : (0 : ℝ) < (E n).T := by
    have : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
    linarith
  have hcm : c * (E n).T ≤ (E n).m := (le_div_iff₀ hT0).1 hr.1
  calc ((J n : ℝ) + 1) / (E n).m ≤ ((J n : ℝ) + 1) / (c * (E n).T) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc hT0) hcm
    _ = 1 / c * (((J n : ℝ) + 1) / (E n).T) := by rw [div_mul_div_comm, one_mul]

end SmallAux

/-- **Small rates** (Steps 1 and 2 of the proof of Proposition G.2, Step 2 of the proof of
Proposition G.3): `LeadSmall` from `LeadRates`. Proof for `χ`:
`‖χ‖ ≤ ‖γ_H‖ + ((J+1)/T)^{1/2}·(√(T/(J+1))‖χ + γ_H‖)` (`T > 0` eventually), with
`chi_rate`, `J_rate` and `rate1` (`‖γ_H‖ ≤ √(J+1)‖γ_H‖`); likewise `ϱ` with `rho_rate`;
`‖v̄‖ ≤ z⁻¹(ι + ‖χ‖)` (`FeedbackFrame.Mlam_inv_opBound`, `FeedbackCltTc.psiF_le_iota`);
`(J+1)/m → 0` from `J_rate` and `ratio`; `eta` from `FeedbackCltTc.evalNoise_bigOP` with
`(h.frame n).innov`, `sig2_const`. -/
theorem LeadRates.small [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps) :
    LeadSmall P E F z := by
  have hJT := SmallAux.J_T h
  have hδ : LittleOP P (fun n (_ : Ω) => Real.sqrt (((J n : ℝ) + 1) / (E n).T)) := by
    refine LittleOP.of_tendsto_const ?_
    have h1 := hJT.sqrt
    rwa [Real.sqrt_zero] at h1
  have hR := h.rate1
  have hcomp : ∀ n ω, vnorm ((F n).gammaH (E n) (z n ω) ω)
      + vnorm ((F n).gammaA (E n) (z n ω) ω) + (F n).iota (E n) (z n ω) ω
      ≤ Real.sqrt ((J n : ℝ) + 1) * (vnorm ((F n).gammaH (E n) (z n ω) ω)
        + vnorm ((F n).gammaA (E n) (z n ω) ω) + (F n).iota (E n) (z n ω) ω) := fun n ω =>
    SmallAux.le_rate1 (J n) (vnorm_nonneg _) (vnorm_nonneg _)
      (FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω)
  have hgH : LittleOP P (fun n ω => vnorm ((F n).gammaH (E n) (z n ω) ω)) := by
    refine hR.of_abs_le fun n ω => SmallAux.abs_le_abs_of_le (vnorm_nonneg _) ?_
    have := hcomp n ω
    have := vnorm_nonneg ((F n).gammaA (E n) (z n ω) ω)
    have := FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω
    linarith
  have hgA : LittleOP P (fun n ω => vnorm ((F n).gammaA (E n) (z n ω) ω)) := by
    refine hR.of_abs_le fun n ω => SmallAux.abs_le_abs_of_le (vnorm_nonneg _) ?_
    have := hcomp n ω
    have := vnorm_nonneg ((F n).gammaH (E n) (z n ω) ω)
    have := FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω
    linarith
  have hiota : LittleOP P (fun n ω => (F n).iota (E n) (z n ω) ω) := by
    refine hR.of_abs_le fun n ω =>
      SmallAux.abs_le_abs_of_le (FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω) ?_
    have := hcomp n ω
    have := vnorm_nonneg ((F n).gammaH (E n) (z n ω) ω)
    have := vnorm_nonneg ((F n).gammaA (E n) (z n ω) ω)
    linarith
  have hchi : LittleOP P (fun n ω => vnorm ((F n).chi (E n) (z n ω) ω)) := by
    refine LittleOP.of_abs_le_ev ((hδ.mulB h.chi_rate).add' hR) ?_
    filter_upwards [h.T_tendsto.eventually_ge_atTop 1] with n hT
    intro ω
    have hT0 : (0 : ℝ) < (E n).T := by
      have : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
      linarith
    have hJ0 : (0 : ℝ) < (J n : ℝ) + 1 := by positivity
    have e := SmallAux.sqrt_ratio_cancel hJ0 hT0
      (vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
    have h1 := vnorm_sub_le'
      ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω) ((F n).gammaH (E n) (z n ω) ω)
    rw [add_sub_cancel_right] at h1
    have h2 := hcomp n ω
    have h3 := vnorm_nonneg ((F n).gammaA (E n) (z n ω) ω)
    have h4 := FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω
    exact SmallAux.abs_le_abs_of_le (vnorm_nonneg _) (by linarith)
  have hrho : LittleOP P (fun n ω => vnorm ((F n).rho (E n) (z n ω) ω)) := by
    refine LittleOP.of_abs_le_ev ((hδ.mulB h.rho_rate).add' hR) ?_
    filter_upwards [h.T_tendsto.eventually_ge_atTop 1] with n hT
    intro ω
    have hT0 : (0 : ℝ) < (E n).T := by
      have : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
      linarith
    have hJ0 : (0 : ℝ) < (J n : ℝ) + 1 := by positivity
    have e := SmallAux.sqrt_ratio_cancel hJ0 hT0
      (vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω))
    have h1 := vnorm_sub_le'
      ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω) ((F n).gammaA (E n) (z n ω) ω)
    rw [add_sub_cancel_right] at h1
    have h2 := hcomp n ω
    have h3 := vnorm_nonneg ((F n).gammaH (E n) (z n ω) ω)
    have h4 := FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω
    exact SmallAux.abs_le_abs_of_le (vnorm_nonneg _) (by linarith)
  have hvbar : LittleOP P (fun n ω => vnorm (((F n).Mlam (E n) (z n ω) ω)⁻¹
      *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω))) := by
    refine ((hiota.add' hchi).mulB h.z_inv).of_abs_le fun n ω => ?_
    have hz := (h.frame n).z_pos ω
    have hM := (F n).Mlam_inv_opBound (E n) (z n ω) ω hz
    have h1 := hM.2 ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω)
    have h2 := vnorm_add_le ((F n).psiF (E n) (z n ω) ω) ((F n).chi (E n) (z n ω) ω)
    have h3 := FeedbackCltTc.psiF_le_iota (F n) (E n) (z n) ω
    have hw : 0 ≤ 1 / z n ω := (one_div_pos.2 hz).le
    refine SmallAux.abs_le_abs_of_le (vnorm_nonneg _) (h1.trans ?_)
    exact (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hw).trans_eq (mul_comm _ _)
  exact ⟨hchi, hrho, hiota, hgH, hgA, hvbar, hJT, SmallAux.J_m h,
    FeedbackCltTc.evalNoise_bigOP (fun n => (h.frame n).innov) h.sig2_const⟩

/-- `𝓛̂ − 𝓛̂_⊥ = o_p(1)` (Steps 1 and 3 of the proof of Proposition G.2;
`|𝓛̂ − 𝓛̂_⊥| ≤ J(2lb·gb·kp/(z√(mT)) + lb²gb²/(z²T))`, `FeedbackCltTc.lead_Lhat_le`). -/
theorem lead_Lhat [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) :
    LittleOP P (fun n ω =>
      (((leadE E F z n).withK (leadK E F z n)).sample ω).Lhat - ((leadE E F z n).sample ω).Lhat) := by
  obtain ⟨lb, gb, kp, kb, hlb, hgb, hkp, -, hb⟩ := hN.bounds
  obtain ⟨c, c', hc, hev⟩ := h.ratio
  have hW : BigOP P (fun n ω => 2 * lb n ω * gb n ω * kp n ω * (1 / z n ω) / Real.sqrt c
      + lb n ω ^ 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2) :=
    BigOP.of_abs_le' (((((hlb.mul' hgb).mul' hkp).mul' h.z_inv).mul'
      (BigOP.const' (2 / Real.sqrt c))).add' (((hlb.mul' hgb).mul' h.z_inv).mul'
        ((hlb.mul' hgb).mul' h.z_inv))) fun n ω => le_of_eq (by congr 1; ring)
  refine LittleOP.of_abs_le_ev ((LittleOP.of_tendsto_const hS.J_T).mulB hW) ?_
  filter_upwards [hev, h.T_tendsto.eventually_ge_atTop 1] with n hr hT
  intro ω
  obtain ⟨h0l, h0g, h0k, -, hΛ, hG, -, hK, -⟩ := hb n ω
  have hT0 : (0 : ℝ) < (E n).T := by
    have : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
    linarith
  have hcm : c * (E n).T ≤ (E n).m := (le_div_iff₀ hT0).1 hr.1
  have hf := h.frame n
  have hd := FeedbackCltTc.lead_Lhat_le (F n) (E n) (z n) ω (hf.z_pos ω) hf.U_orth
    (fun t => hf.perp t ω) hΛ hG hK
  have hreal := SmallAux.Lhat_real (J := (J n : ℝ)) (Nat.cast_nonneg _) h0l h0g h0k (hf.z_pos ω) hc
    hT0 hcm
  exact (hd.trans hreal).trans (le_abs_self _)

/-- `𝓑̂ − 𝓑̂_⊥ = o_p(1)` (Step 3 of the proof of Proposition G.2:
`−2ψ_f'M_Λ⁻¹G'g_⊥/m + ψ_f'M_Λ⁻¹ΥM_Λ⁻¹ψ_f`, at most `2ι²/z + gb²ι²/z²`). -/
theorem lead_Bhat [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) :
    LittleOP P (fun n ω =>
      (((leadE E F z n).withK (leadK E F z n)).sample ω).Bhat - ((leadE E F z n).sample ω).Bhat) := by
  obtain ⟨lb, gb, kp, kb, -, hgb, -, -, hb⟩ := hN.bounds
  have hW : BigOP P (fun n ω => 2 * (1 / z n ω) + gb n ω ^ 2 * (1 / z n ω) ^ 2) :=
    BigOP.of_abs_le' ((h.z_inv.mul' (BigOP.const' 2)).add'
      ((hgb.mul' h.z_inv).mul' (hgb.mul' h.z_inv))) fun n ω => le_of_eq (by congr 1; ring)
  refine (hS.iota.mulB (hS.iota.bigOP.mul' hW)).of_abs_le fun n ω => ?_
  obtain ⟨-, -, -, -, -, -, hΥ, -, -⟩ := hb n ω
  have hf := h.frame n
  exact (SmallAux.Bhat_pt (F n) (E n) (z n) ω (hf.z_pos ω) hf.U_orth (fun t => hf.perp t ω)
    hΥ).trans (le_abs_self _)

/-- `E_OOS[f(f − f̂^s)] − E_OOS[f(f − f̂^s_⊥)] = o_p(1)` (Step 3 of the proof of
Proposition G.2: `−f_O'GM_Λ⁻¹ψ_f/m`, at most `(‖f_O‖²/m)^{1/2}·gb·ι/z`). -/
theorem lead_fGap [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) :
    LittleOP P (fun n ω =>
      avgO (fun t => ((leadE E F z n).sample ω).fO t
          * ((leadE E F z n).withK (leadK E F z n)).gvec ω t)
        - avgO (fun t => ((leadE E F z n).sample ω).fO t * (leadE E F z n).gvec ω t)) := by
  obtain ⟨lb, gb, kp, kb, -, hgb, -, -, hb⟩ := hN.bounds
  refine (hS.iota.mulB ((h.fO.sqrt.mul' hgb).mul' h.z_inv)).of_abs_le fun n ω => ?_
  obtain ⟨-, h0g, -, -, -, hG, -, -, -⟩ := hb n ω
  have hf := h.frame n
  exact (SmallAux.fGap_pt (F n) (E n) (z n) ω (hf.z_pos ω) hf.U_orth (fun t => hf.perp t ω) h0g
    hG).trans (le_abs_self _)

/-- `E_OOS[y f̂] − E_OOS[y f̂_⊥] = o_p(1)` (Step 3 of the proof of Proposition G.2: `y_O'Gv̄/m`,
at most `(‖y_O‖²/m)^{1/2}·gb·‖v̄‖`, `y_O = f_O + η`). -/
theorem lead_yfhat [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) :
    LittleOP P (fun n ω =>
      avgO (fun t => ((leadE E F z n).sample ω).yO t
          * (((leadE E F z n).withK (leadK E F z n)).sample ω).fhat t)
        - avgO (fun t => ((leadE E F z n).sample ω).yO t * ((leadE E F z n).sample ω).fhat t)) := by
  obtain ⟨lb, gb, kp, kb, -, hgb, -, -, hb⟩ := hN.bounds
  refine (hS.vbar.mulB ((h.fO.sqrt.add' hS.eta.sqrt).mul' hgb)).of_abs_le fun n ω => ?_
  obtain ⟨-, h0g, -, -, -, hG, -, -, -⟩ := hb n ω
  have hf := h.frame n
  exact (SmallAux.yfhat_pt (F n) (E n) (z n) ω (hf.z_pos ω) hf.U_orth (fun t => hf.perp t ω) h0g
    hG).trans (le_abs_self _)

end SmallRates

/-! ## Adaptedness and `σ_I²`

`LeadMeas` is used for the evaluation martingale of the pivot (`lead_pivot`) and for `G'η/m`
(`lead_Qhat`). Step 2 of the proof of Proposition G.2 and Step 3 of the proof of
Proposition G.3: "`ψ_f`, `χ`, and `M_Λ` are determined by the end of training and the row of
`G = Λ_O − K_⊥Λ` for forecast origin `t` is `𝒢_t^Z`-measurable".
Proof: `coord t = coordH t + thetaEps t` (definition of `coordH`), `coordH` `𝓗_Z`-measurable
(`coordH_meas`), `thetaEps t` uses `ε_1, …, ε_t` (`Experiment.measurable_eps_G`); `K_⊥`, `H_⊥`
are `𝓗_Z`-measurable (`LowRankFrameHyp.Kperp_meas`; `FeedbackCltTc.MeasMat` toolkit); `f` is
`𝓗_Z`-measurable (`AssHetInnov`); `σ²_s` is `𝒢_{s−1}`-measurable.

`σ_I²` (Step 3 of the proofs of Propositions G.2 and G.3): with `σ_I = 2√T‖K'g‖/m` and the
exact identity `feedbackClt_Ktg_eq` (`K'g = K_⊥'g_⊥ − K_⊥'GM_Λ⁻¹ψ_f + Λ̌M_Λ⁻¹G'g/T`,
`G'g/m = G'g_⊥/m − ΥM_Λ⁻¹ψ_f`): `|σ_I − σ_{I,⊥}| ≤ 2√(T/m)·kp·gb·ι/z + 2lb·ι(1 + gb²/z)/z`
(`‖Λ̌‖_op ≤ ‖Λ‖_op`: `FeedbackFrame.Lcheck_opBound`), and `σ_I, σ_{I,⊥} = O_p(1)`
(`σ²_{I,⊥} ≤ 4T‖A_⊥‖_op𝓑̂_⊥`: `FeedbackCltAux.sigI2_le`, `aperp`, `Bperp`; `σ_I ≤ σ_{I,⊥} + o_p(1)`),
so `σ_I² − σ²_{I,⊥} = (σ_I − σ_{I,⊥})(σ_I + σ_{I,⊥}) = o_p(1)`.
-/

section AdaptedPart

namespace MeasAux

open FeedbackCltTc

variable {E₀ : Experiment Ω} {p₀ J₀ : ℕ} {F₀ : FeedbackFrame Ω p₀ J₀} {z₀ C₀ : Ω → ℝ}
  {s₀ : ℝ} {P₀ : Measure Ω}

/-- The feedback coordinates `U'S_t = Λ^𝓗_t + ∑_{j<t}Θ_jε_{t−j}` are `𝒢_t`-measurable. -/
theorem coord_meas (h : LowRankFrameHyp P₀ E₀ F₀ z₀ C₀ s₀) (t : ℕ) (i : Fin J₀) :
    Measurable[E₀.G t] (fun ω => F₀.coord t ω i) := by
  have e : (fun ω => F₀.coord t ω i)
      = fun ω => F₀.coordH E₀ t ω i + ∑ j ∈ Finset.range t, E₀.eps (t - j) ω * F₀.Θ j i := by
    funext ω
    simp only [FeedbackFrame.coordH, FeedbackFrame.thetaEps, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 : Measurable[E₀.G t] (fun ω => F₀.coordH E₀ t ω i) :=
    (h.coordH_meas t i).mono (E₀.H_le_G t) le_rfl
  have h2 : Measurable[E₀.G t]
      (fun ω => ∑ j ∈ Finset.range t, E₀.eps (t - j) ω * F₀.Θ j i) :=
    Finset.measurable_sum _ fun j hj => by
      have hj' := Finset.mem_range.1 hj
      exact (E₀.measurable_eps_G (by omega) (by omega)).mul_const _
  exact h1.add h2

/-- `Λ` (training rows `s < T`) is `𝒢_T`-measurable. -/
theorem Lam_meas (h : LowRankFrameHyp P₀ E₀ F₀ z₀ C₀ s₀) {t : ℕ} (ht : E₀.T ≤ t) :
    MeasMat (E₀.G t) (fun ω => F₀.Lam E₀ ω) := fun s i =>
  (coord_meas h s i).mono (E₀.G_mono (by omega)) le_rfl

/-- `K_⊥` is `𝒢_t`-measurable. -/
theorem Kperp_measG (h : LowRankFrameHyp P₀ E₀ F₀ z₀ C₀ s₀) (t : ℕ) :
    MeasMat (E₀.G t) (fun ω => F₀.Kperp E₀ (z₀ ω) ω) := fun r s =>
  (h.Kperp_meas r s).mono (E₀.H_le_G t) le_rfl

/-- `H_⊥` is `𝒢_t`-measurable. -/
theorem Hperp_measG (h : LowRankFrameHyp P₀ E₀ F₀ z₀ C₀ s₀) (t : ℕ) :
    MeasMat (E₀.G t) (fun ω => F₀.Hperp E₀ (z₀ ω) ω) := fun r s =>
  (h.Hperp_meas r s).mono (E₀.H_le_G t) le_rfl

/-- Row `t` of `G = Λ_O − K_⊥Λ` is `𝒢_{T+t}`-measurable. -/
theorem Gmat_row_meas (h : LowRankFrameHyp P₀ E₀ F₀ z₀ C₀ s₀) (t : Fin E₀.m) (i : Fin J₀) :
    Measurable[E₀.G (E₀.T + (t : ℕ))] (fun ω => F₀.Gmat E₀ (z₀ ω) ω t i) := by
  have hO : Measurable[E₀.G (E₀.T + (t : ℕ))] (fun ω => F₀.LamO E₀ ω t i) :=
    coord_meas h (E₀.T + (t : ℕ)) i
  have hKL := (Kperp_measG h (E₀.T + (t : ℕ))).mul (Lam_meas h (t := E₀.T + (t : ℕ)) (by omega))
  exact hO.sub (hKL t i)

/-- `v̄ = M_Λ⁻¹(ψ_f + χ)` is `𝒢_T`-measurable. -/
theorem vbar_meas (h : LowRankFrameHyp P₀ E₀ F₀ z₀ C₀ s₀) :
    MeasVec (E₀.G E₀.T) (fun ω =>
      (F₀.Mlam E₀ (z₀ ω) ω)⁻¹ *ᵥ (F₀.psiF E₀ (z₀ ω) ω + F₀.chi E₀ (z₀ ω) ω)) := by
  have hL := Lam_meas h (t := E₀.T) le_rfl
  have hI : MeasMat (E₀.G E₀.T) (fun ω => 1 - F₀.Hperp E₀ (z₀ ω) ω) :=
    (MeasMat.const 1).sub (Hperp_measG h E₀.T)
  have hLI : MeasMat (E₀.G E₀.T) (fun ω => (F₀.Lam E₀ ω)ᵀ * (1 - F₀.Hperp E₀ (z₀ ω) ω)) :=
    hL.transpose.mul hI
  have hz : Measurable[E₀.G E₀.T] z₀ := h.z_meas.mono (E₀.H_le_G _) le_rfl
  have hM : MeasMat (E₀.G E₀.T) (fun ω => F₀.Mlam E₀ (z₀ ω) ω) :=
    ((MeasMat.const 1).smul hz).add ((hLI.mul hL).smul measurable_const)
  have hf : MeasVec (E₀.G E₀.T) (fun ω (s : Fin E₀.T) => E₀.f s ω) := fun s =>
    (h.innov.f_meas s).mono (E₀.H_le_G _) le_rfl
  have he : MeasVec (E₀.G E₀.T) (fun ω (s : Fin E₀.T) => E₀.eps ((s : ℕ) + 1) ω) := fun s =>
    E₀.measurable_eps_G (by omega) (by omega)
  have hψ : MeasVec (E₀.G E₀.T) (fun ω => F₀.psiF E₀ (z₀ ω) ω) :=
    (hLI.mulVec hf).smul measurable_const
  have hχ : MeasVec (E₀.G E₀.T) (fun ω => F₀.chi E₀ (z₀ ω) ω) :=
    (hLI.mulVec he).smul measurable_const
  exact hM.inv.mulVec (hψ.add hχ)

/-- `|s²‖u‖² − s²‖v‖²| ≤ X(X + 2Y)` when `s‖u − v‖ ≤ X` and `s‖v‖ ≤ Y`. -/
theorem sq_diff_le {k : ℕ} (u v : Fin k → ℝ) {s X Y : ℝ} (hs : 0 ≤ s)
    (hX : s * vnorm (u - v) ≤ X) (hY : s * vnorm v ≤ Y) :
    |s ^ 2 * eucSq u - s ^ 2 * eucSq v| ≤ X * (X + 2 * Y) := by
  have h1 := abs_eucSq_sub_le u v
  have hu : vnorm u ≤ vnorm (u - v) + vnorm v := by
    have := vnorm_add_le (u - v) v; rwa [sub_add_cancel] at this
  have hd0 := vnorm_nonneg (u - v)
  have hv0 := vnorm_nonneg v
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have hX0 : 0 ≤ X := (mul_nonneg hs hd0).trans hX
  calc s ^ 2 * |eucSq u - eucSq v| ≤ s ^ 2 * (vnorm (u - v) * (vnorm u + vnorm v)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    _ ≤ s ^ 2 * (vnorm (u - v) * (vnorm (u - v) + 2 * vnorm v)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hd0) (sq_nonneg s)
        linarith
    _ = (s * vnorm (u - v)) * (s * vnorm (u - v) + 2 * (s * vnorm v)) := by ring
    _ ≤ X * (X + 2 * Y) := by
        refine mul_le_mul hX ?_ (by positivity) hX0
        linarith

/-- **`σ_I − σ_{I,⊥}`** (Step 3 of the proof of Proposition G.2): with `s = 2√T/m`,
`s‖K'g − K_⊥'g_⊥‖ ≤ ι(2c₁·kp·gb/z + 2lb(1 + gb²/z)/z)` whenever `√T/√m ≤ c₁`, from
`feedbackClt_Ktg_eq`, `‖M_Λ⁻¹‖ ≤ 1/z`, `‖Λ̌‖ ≤ ‖Λ‖`, `‖ψ_f‖ ≤ ι`, `‖G'g_⊥‖/m ≤ ι`. -/
theorem Ktg_diff_le (F₀ : FeedbackFrame Ω p₀ J₀) (E₀ : Experiment Ω) (z₀ : Ω → ℝ) (ω : Ω)
    (hz : 0 < z₀ ω) (hU : F₀.Uᵀ * F₀.U = 1)
    (hS : ∀ t, (1 - F₀.U * F₀.Uᵀ) *ᵥ F₀.S t ω = (1 - F₀.U * F₀.Uᵀ) *ᵥ F₀.Z t ω)
    {lb gb kp c₁ : ℝ} (hgb : 0 ≤ gb) (hkp : 0 ≤ kp)
    (hΛ : OpBound (F₀.Lam E₀ ω) (lb * Real.sqrt E₀.T))
    (hG : OpBound (F₀.Gmat E₀ (z₀ ω) ω) (gb * Real.sqrt E₀.m))
    (hΥ : OpBound (F₀.Ups E₀ (z₀ ω) ω) (gb ^ 2))
    (hK : OpBound (F₀.Kperp E₀ (z₀ ω) ω) kp)
    (hT : 0 < (E₀.T : ℝ)) (hm : 0 < (E₀.m : ℝ))
    (hc : Real.sqrt E₀.T / Real.sqrt E₀.m ≤ c₁) :
    2 * Real.sqrt E₀.T / E₀.m * vnorm ((F₀.Kfb E₀ (z₀ ω) ω)ᵀ
          *ᵥ RobustPieces.g E₀ (fun ω' => F₀.Kfb E₀ (z₀ ω') ω') ω
        - (F₀.Kperp E₀ (z₀ ω) ω)ᵀ *ᵥ F₀.gPerp E₀ (z₀ ω) ω)
      ≤ F₀.iota E₀ (z₀ ω) ω * (2 * c₁ * kp * gb * (1 / z₀ ω)
        + 2 * lb * (1 / z₀ ω) * (1 + gb ^ 2 * (1 / z₀ ω))) := by
  obtain ⟨h1, h2⟩ := feedbackClt_Ktg_eq F₀ E₀ z₀ ω hz hU hS
  have hι : 0 ≤ F₀.iota E₀ (z₀ ω) ω := iota_nonneg F₀ E₀ z₀ ω
  have hψι := psiF_le_iota F₀ E₀ z₀ ω
  have hGgι := Gg_le_iota F₀ E₀ z₀ ω
  have hMi : OpBound (F₀.Mlam E₀ (z₀ ω) ω)⁻¹ (1 / z₀ ω) := F₀.Mlam_inv_opBound E₀ (z₀ ω) ω hz
  have hL : OpBound ((1 - F₀.Hperp E₀ (z₀ ω) ω) * F₀.Lam E₀ ω) (lb * Real.sqrt E₀.T) :=
    F₀.Lcheck_opBound E₀ (z₀ ω) ω hz hΛ
  set ι := F₀.iota E₀ (z₀ ω) ω with hιd
  set Kp := F₀.Kperp E₀ (z₀ ω) ω with hKpd
  set G := F₀.Gmat E₀ (z₀ ω) ω with hGd
  set Mi := (F₀.Mlam E₀ (z₀ ω) ω)⁻¹ with hMid
  set ψ := F₀.psiF E₀ (z₀ ω) ω with hψd
  set L := (1 - F₀.Hperp E₀ (z₀ ω) ω) * F₀.Lam E₀ ω with hLd
  set g := RobustPieces.g E₀ (fun ω' => F₀.Kfb E₀ (z₀ ω') ω') ω with hgd
  set gp := F₀.gPerp E₀ (z₀ ω) ω with hgpd
  set zi := 1 / z₀ ω with hzid
  have hzi : 0 ≤ zi := by positivity
  have hw : vnorm (Mi *ᵥ ψ) ≤ zi * ι :=
    (hMi.2 ψ).trans (mul_le_mul_of_nonneg_left hψι hzi)
  have hA1 : vnorm (Kpᵀ *ᵥ (G *ᵥ (Mi *ᵥ ψ))) ≤ kp * (gb * Real.sqrt E₀.m * (zi * ι)) :=
    (hK.transpose.2 _).trans (mul_le_mul_of_nonneg_left
      ((hG.2 _).trans (mul_le_mul_of_nonneg_left hw hG.1)) hkp)
  have hGg : vnorm ((1 / (E₀.m : ℝ)) • (Gᵀ *ᵥ g)) ≤ ι + gb ^ 2 * (zi * ι) := by
    rw [h2]
    refine (vnorm_sub_le' _ _).trans (add_le_add ?_
      ((hΥ.2 _).trans (mul_le_mul_of_nonneg_left hw hΥ.1)))
    rw [vnorm_smul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    exact hGgι
  have hA2 : vnorm ((1 / (E₀.T : ℝ)) • (L *ᵥ (Mi *ᵥ (Gᵀ *ᵥ g))))
      ≤ ((E₀.m : ℝ) / E₀.T) * (lb * Real.sqrt E₀.T * (zi * (ι + gb ^ 2 * (zi * ι)))) := by
    have e : (1 / (E₀.T : ℝ)) • (L *ᵥ (Mi *ᵥ (Gᵀ *ᵥ g)))
        = ((E₀.m : ℝ) / E₀.T) • (L *ᵥ (Mi *ᵥ ((1 / (E₀.m : ℝ)) • (Gᵀ *ᵥ g)))) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
      congr 1
      field_simp
    rw [e, vnorm_smul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hL.2 _).trans (mul_le_mul_of_nonneg_left
      ((hMi.2 _).trans (mul_le_mul_of_nonneg_left hGg hzi)) hL.1)) (by positivity)
  have hdiff : (F₀.Kfb E₀ (z₀ ω) ω)ᵀ *ᵥ g - Kpᵀ *ᵥ gp
      = (1 / (E₀.T : ℝ)) • (L *ᵥ (Mi *ᵥ (Gᵀ *ᵥ g))) - Kpᵀ *ᵥ (G *ᵥ (Mi *ᵥ ψ)) := by
    rw [h1]; abel
  rw [hdiff]
  have hn := (vnorm_sub_le' _ _).trans (add_le_add hA2 hA1)
  have hs0 : 0 ≤ 2 * Real.sqrt E₀.T / E₀.m := by positivity
  refine (mul_le_mul_of_nonneg_left hn hs0).trans ?_
  have hsT := Real.sq_sqrt hT.le
  have hsm := Real.sq_sqrt hm.le
  have hsT0 : 0 < Real.sqrt E₀.T := Real.sqrt_pos.2 hT
  have hsm0 : 0 < Real.sqrt E₀.m := Real.sqrt_pos.2 hm
  set a := Real.sqrt E₀.T with had
  set b := Real.sqrt E₀.m with hbd
  have e2 : 2 * a / E₀.m * ((E₀.m / E₀.T) * (lb * a * (zi * (ι + gb ^ 2 * (zi * ι))))
      + kp * (gb * b * (zi * ι)))
      = ι * (2 * (a / b) * kp * gb * zi + 2 * lb * zi * (1 + gb ^ 2 * zi)) := by
    rw [← hsT, ← hsm]
    field_simp
    ring
  rw [e2]
  have hab : 2 * (a / b) * kp * gb * zi ≤ 2 * c₁ * kp * gb * zi := by
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hkp hgb) hzi)
    nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith) hι

end MeasAux

/-- **Adaptedness** (Step 2 of the proof of Proposition G.2, Step 3 of the proof of
Proposition G.3): `LeadMeas` from `LeadRates` (only `frame` is used). -/
theorem LeadRates.meas (h : LeadRates P E F z C sigLow sigEps) : LeadMeas E F z :=
  ⟨fun n t i => MeasAux.Gmat_row_meas (h.frame n) t i, fun n i => MeasAux.vbar_meas (h.frame n) i⟩

/-- `σ_I² − σ²_{I,⊥} = o_p(1)` (Step 3 of the proofs of Propositions G.2 and G.3): `σ_I` and
`σ_{I,⊥}` differ by `ι·O_p(1)` (`MeasAux.Ktg_diff_le`), `σ_{I,⊥}² ≤ 4T‖A_⊥‖𝓑̂_⊥ = O_p(1)`
(`sigI2_le`), so
`|σ_I² − σ_{I,⊥}²| ≤ X(X + 2σ_{I,⊥})` with `X = ι·O_p(1)` (`MeasAux.sq_diff_le`). -/
theorem lead_sigI2 [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) :
    LittleOP P (fun n ω =>
      ((leadE E F z n).withK (leadK E F z n)).sigI2 ω - (leadE E F z n).sigI2 ω) := by
  obtain ⟨lb, gb, kp, kb, hlb, hgb, hkp, -, hb⟩ := hN.bounds
  obtain ⟨c, c', hc, hev⟩ := h.ratio
  set c₁ : ℝ := 1 / Real.sqrt c with hc₁
  have hW : BigOP P (fun n ω => 2 * c₁ * kp n ω * gb n ω * (1 / z n ω)
      + 2 * lb n ω * (1 / z n ω) * (1 + gb n ω ^ 2 * (1 / z n ω))) :=
    BigOP.of_abs_le' (((((BigOP.const' (P := P) (2 * c₁)).mul' hkp).mul' hgb).mul' h.z_inv).add'
      ((((BigOP.const' (P := P) 2).mul' hlb).mul' h.z_inv).mul'
        ((BigOP.const' (P := P) 1).add' ((hgb.mul' hgb).mul' h.z_inv))))
      fun n ω => le_of_eq (by congr 1; ring)
  have hY : BigOP P (fun n ω => Real.sqrt (4 * (((E n).T : ℝ)
      * opNorm ((F n).Aperp (E n) (z n ω) ω))
      * ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat)) :=
    (((BigOP.const' (P := P) 4).mul' h.aperp).mul' h.Bperp).sqrt
  have hι := hS.iota
  refine LittleOP.of_abs_le_ev
    (hι.mulB (hW.mul' ((hι.bigOP.mul' hW).add' ((BigOP.const' (P := P) 2).mul' hY)))) ?_
  filter_upwards [hev, h.T_tendsto.eventually_ge_atTop 1] with n hn hT1
  intro ω
  have fr := h.frame n
  have hz := fr.z_pos ω
  obtain ⟨-, hgb0, hkp0, -, hΛ, hG, hΥ, hK, -⟩ := hb n ω
  have hT : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
  have hm : (0 : ℝ) < (E n).m := by
    rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
    · have := hn.1
      rw [h0, Nat.cast_zero, zero_div] at this
      linarith
    · exact_mod_cast h0
  have hcm : Real.sqrt (E n).T / Real.sqrt (E n).m ≤ c₁ := by
    have hsm0 : 0 < Real.sqrt (E n).m := Real.sqrt_pos.2 hm
    have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    rw [hc₁, div_le_div_iff₀ hsm0 hsc0, one_mul, ← Real.sqrt_mul hT.le]
    refine Real.sqrt_le_sqrt ?_
    have := hn.1
    rw [le_div_iff₀ hT] at this
    linarith
  have hX := MeasAux.Ktg_diff_le (F n) (E n) (z n) ω hz fr.U_orth (fun t => fr.perp t ω)
    hgb0 hkp0 hΛ hG hΥ hK hT hm hcm
  have hs0 : (0 : ℝ) ≤ 2 * Real.sqrt (E n).T / (E n).m := by positivity
  have hsq : (2 * Real.sqrt (E n).T / (E n).m) ^ 2 = 4 * ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hT.le]; ring
  have e1 : ((leadE E F z n).withK (leadK E F z n)).sigI2 ω
      = (2 * Real.sqrt (E n).T / (E n).m) ^ 2 * eucSq (((F n).Kfb (E n) (z n ω) ω)ᵀ
          *ᵥ RobustPieces.g (E n) (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω) := by
    rw [hsq]; rfl
  have e2 : (leadE E F z n).sigI2 ω
      = (2 * Real.sqrt (E n).T / (E n).m) ^ 2 * eucSq (((F n).Kperp (E n) (z n ω) ω)ᵀ
          *ᵥ (F n).gPerp (E n) (z n ω) ω) := by
    rw [hsq]; rfl
  have hY' : 2 * Real.sqrt (E n).T / (E n).m
      * vnorm (((F n).Kperp (E n) (z n ω) ω)ᵀ *ᵥ (F n).gPerp (E n) (z n ω) ω)
      ≤ Real.sqrt (4 * (((E n).T : ℝ) * opNorm ((F n).Aperp (E n) (z n ω) ω))
        * ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat) := by
    have h1 := FeedbackCltAux.sigI2_le (leadE E F z n) ω
    rw [e2] at h1
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, ← FeedbackCltTc.eucSq_eq_vnorm_sq]
    exact h1
  have hfin := MeasAux.sq_diff_le _ _ hs0 hX hY'
  rw [e1, e2]
  refine hfin.trans ((le_of_eq ?_).trans (le_abs_self _))
  ring

end AdaptedPart

/-! ## The pivot

Step 2 of the proof of Proposition G.2 and Step 3 of the proof of Proposition G.3:
`√T(𝖯(f̂) − 𝖯(f̂_⊥)) = o_p(1)` (the display of Proposition G.2).
Proof: `FeedbackCltTc.lead_pivot_le` (one `ω`) with `υ = gb²` (`hN : LeadNorms`) bounds
`|𝖯 − 𝖯_⊥ − 2E_OOS[(−Gv̄)η]|` by `C_Υ(‖χ‖ + ι)(‖χ‖ + ‖ϱ‖) + |σ_ε²||𝓛̂ − 𝓛̂_⊥|`,
`C_Υ = 2z⁻¹(1 + z⁻¹gb²)`; then
(a) the three-term bound: with `δ = ((J+1)/T)^{1/2}`, `a = √(T/(J+1))‖χ + γ_H‖`,
`b = √(T/(J+1))‖ϱ + γ_A‖` (`chi_rate`, `rho_rate`),
`√T(‖χ‖ + ι)(‖χ‖ + ‖ϱ‖) ≤ √T(‖γ_H‖ + ι)(‖γ_H‖ + ‖γ_A‖) + √(J+1)(a + b)(‖γ_H‖ + ι)
  + √(J+1)a(‖γ_H‖ + ‖γ_A‖) + ((J+1)/√T)a(a + b)` (`rate2`, `rate1`, `J_rate`);
(b) `√T|𝓛̂ − 𝓛̂_⊥| ≤ √T·J(2 lam gG kp/(zmT) + lam²gG²/(z²mT²))` (`FeedbackCltTc.lead_Lhat_le`,
`lam = lb√T`, `gG = gb√m`) `= O_p(J/√m + J/√T)`;
(c) the evaluation martingale `√T·E_OOS[(Gv̄)η]`: `FeedbackCltTc.evalMart_littleOP` with
`h_t = √T(Gv̄)_t` (`𝒢_{T+t}`-measurable: `hM.Gmat_row`, `hM.vbar`) and
`∑_t σ_ε² T (Gv̄)_t²/m² ≤ σ_ε²(T/m)gb²‖v̄‖² = o_p(1)` (`hS : LeadSmall`).
-/

section PivotPart

namespace PivotAux

/-- Real-variable form of the quadratic and `X₃` terms of `lead_pivot_le` (Step 2 of the proof of
Proposition G.2, Step 3 of the proof of Proposition G.3):
`(2z⁻¹rx + υz⁻²x²) + 2ι(z⁻¹(x + r) + υz⁻²x) ≤ C_Υ(x + ι)(x + r)`, `C_Υ = 2z⁻¹ + 2υz⁻²`. -/
theorem quad_le {z υ x r ι : ℝ} (hz : 0 < z) (hυ : 0 ≤ υ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hι : 0 ≤ ι) :
    (2 / z * r * x + υ / z ^ 2 * x ^ 2) + 2 * (ι * (1 / z * (x + r) + υ / z ^ 2 * x))
      ≤ (2 * (1 / z) + 2 * υ * (1 / z) ^ 2) * ((x + ι) * (x + r)) := by
  have e1 : 2 / z = 2 * (1 / z) := by ring
  have e2 : υ / z ^ 2 = υ * (1 / z) ^ 2 := by ring
  have hp : 0 ≤ 1 / z := by positivity
  rw [e1, e2]
  generalize 1 / z = p at hp ⊢
  have hq : 0 ≤ υ * p ^ 2 := by positivity
  have e : (2 * p + 2 * υ * p ^ 2) * ((x + ι) * (x + r))
      - ((2 * p * r * x + υ * p ^ 2 * x ^ 2) + 2 * (ι * (p * (x + r) + υ * p ^ 2 * x)))
      = 2 * p * x ^ 2 + (υ * p ^ 2) * x ^ 2 + 2 * (υ * p ^ 2) * x * r
        + 2 * (υ * p ^ 2) * ι * r := by ring
  have : 0 ≤ 2 * p * x ^ 2 + (υ * p ^ 2) * x ^ 2 + 2 * (υ * p ^ 2) * x * r
      + 2 * (υ * p ^ 2) * ι * r := by positivity
  linarith

/-- **Three-term bound** (Step 3 of the proof of Proposition G.3), real-variable form: with
`s = √T`, `j = √(J+1)`, `x ≤ g_H + ja/s`, `r ≤ g_A + jb/s`,
`s(x + ι)(x + r) ≤ s(g_H + ι)(g_H + g_A) + j(g_H + g_A + ι)(2a + b) + (j²/s)a(a + b)`. -/
theorem three_term {s j x r ι gH gA a b : ℝ} (hs : 0 < s) (hj : 0 ≤ j) (hx0 : 0 ≤ x)
    (hr0 : 0 ≤ r) (hι : 0 ≤ ι) (hgH : 0 ≤ gH) (hgA : 0 ≤ gA) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ gH + j * a / s) (hr : r ≤ gA + j * b / s) :
    s * ((x + ι) * (x + r))
      ≤ s * (gH + ι) * (gH + gA) + j * (gH + gA + ι) * (2 * a + b) + j ^ 2 / s * (a * (a + b)) := by
  have hu0 : 0 ≤ j * a / s := by positivity
  have hw0 : 0 ≤ j * b / s := by positivity
  have h1 : (x + ι) * (x + r) ≤ (gH + ι + j * a / s) * (gH + gA + (j * a / s + j * b / s)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : s * ((gH + ι + j * a / s) * (gH + gA + (j * a / s + j * b / s)))
      = s * (gH + ι) * (gH + gA) + (j * (gH + ι) * (a + b) + j * a * (gH + gA))
        + j ^ 2 / s * (a * (a + b)) := by
    field_simp
    ring
  have h3 : j * (gH + gA + ι) * (2 * a + b) - (j * (gH + ι) * (a + b) + j * a * (gH + gA))
      = j * (a * gA + a * ι + b * gA) := by ring
  have h4 : 0 ≤ j * (a * gA + a * ι + b * gA) := by positivity
  calc s * ((x + ι) * (x + r))
      ≤ s * ((gH + ι + j * a / s) * (gH + gA + (j * a / s + j * b / s))) :=
        mul_le_mul_of_nonneg_left h1 hs.le
    _ = _ := h2
    _ ≤ _ := by linarith

/-- The `𝓛̂` term (Step 2 of the proof of Proposition G.2, Step 3 of the proof of
Proposition G.3), real-variable form: with `lam = lb√T`, `gG = gb√m`,
`cT ≤ m`, `√T·J(2 lam gG kp/(zmT) + lam²gG²/(z²mT²)) ≤ ((J+1)/√T)(2lb gb kp z⁻¹c^{-1/2}
+ lb²gb²z⁻²)`. -/
theorem lhat_le {T m c Jr lb gb kp z : ℝ} (hT : 0 < T) (hm : 0 < m) (hc : 0 < c)
    (hcm : c * T ≤ m) (hJ : 0 ≤ Jr) (hlb : 0 ≤ lb) (hgb : 0 ≤ gb) (hkp : 0 ≤ kp) (hz : 0 < z) :
    Real.sqrt T * (Jr * (2 * (lb * Real.sqrt T) * (gb * Real.sqrt m) * kp / (z * m * T)
        + (lb * Real.sqrt T) ^ 2 * (gb * Real.sqrt m) ^ 2 / (z ^ 2 * m * T ^ 2)))
      ≤ (Jr + 1) / Real.sqrt T * (2 * lb * gb * kp * (1 / z) * (1 / Real.sqrt c)
        + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) := by
  have hsT := Real.sqrt_pos.2 hT
  have hsm := Real.sqrt_pos.2 hm
  have hsc := Real.sqrt_pos.2 hc
  have hT2 : T = Real.sqrt T ^ 2 := (Real.sq_sqrt hT.le).symm
  have hm2 : m = Real.sqrt m ^ 2 := (Real.sq_sqrt hm.le).symm
  have hc2 : c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
  generalize Real.sqrt T = s at hsT hT2 ⊢
  generalize Real.sqrt m = q at hsm hm2 ⊢
  generalize Real.sqrt c = k at hsc hc2 ⊢
  subst hT2 hm2 hc2
  have hks : k * s ≤ q := by
    have h1 : (k * s) ^ 2 ≤ q ^ 2 := by rw [mul_pow]; exact hcm
    exact (pow_le_pow_iff_left₀ (by positivity) hsm.le two_ne_zero).1 h1
  have e : s * (Jr * (2 * (lb * s) * (gb * q) * kp / (z * q ^ 2 * s ^ 2)
        + (lb * s) ^ 2 * (gb * q) ^ 2 / (z ^ 2 * q ^ 2 * (s ^ 2) ^ 2)))
      = Jr * (2 * lb * gb * kp * (1 / z)) * (1 / q) + Jr * (lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) / s := by
    field_simp
  have e' : (Jr + 1) / s * (2 * lb * gb * kp * (1 / z) * (1 / k) + lb ^ 2 * gb ^ 2 * (1 / z) ^ 2)
      = (Jr + 1) * (2 * lb * gb * kp * (1 / z)) * (1 / (k * s))
        + (Jr + 1) * (lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) / s := by
    field_simp
  rw [e, e']
  have hq1 : 1 / q ≤ 1 / (k * s) := one_div_le_one_div_of_le (by positivity) hks
  have c0 : 0 ≤ 2 * lb * gb * kp * (1 / z) := by positivity
  have c1 : 0 ≤ lb ^ 2 * gb ^ 2 * (1 / z) ^ 2 := by positivity
  have A : Jr * (2 * lb * gb * kp * (1 / z)) * (1 / q)
      ≤ (Jr + 1) * (2 * lb * gb * kp * (1 / z)) * (1 / (k * s)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) c0) hq1 (by positivity) (by positivity)
  have B : Jr * (lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) / s ≤ (Jr + 1) * (lb ^ 2 * gb ^ 2 * (1 / z) ^ 2) / s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) c1) hsT.le
  linarith

/-- `√(J+1)·√(T/(J+1)) = √T`. -/
theorem sqrt_mul_sqrt_div {Jr T : ℝ} (hJ : 0 < Jr) :
    Real.sqrt Jr * Real.sqrt (T / Jr) = Real.sqrt T := by
  rw [← Real.sqrt_mul hJ.le, mul_div_cancel₀ _ hJ.ne']

/-- **The pivot without the evaluation martingale** (Step 2 of the proof of Proposition G.2,
Step 3 of the proof of Proposition G.3):
`√T(𝖯(f̂) − 𝖯(f̂_⊥) − 2E_OOS[(−Gv̄)η]) = o_p(1)`, from `lead_pivot_le` (`υ = gb²`), the
three-term bound (`rate2`, `rate1`, `J_rate`, `chi_rate`, `rho_rate`) and `lead_Lhat_le`
(`√T|𝓛̂ − 𝓛̂_⊥| ≤ ((J+1)/√T)·O_p(1)` with `m/T ≥ c`). -/
theorem rest [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) :
    LittleOP P (fun n ω => Real.sqrt ((E n).T : ℝ) *
      (((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).Lhat)
        - (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat))
        - 2 * avgO (fun t => -((F n).Gmat (E n) (z n ω) ω *ᵥ (((F n).Mlam (E n) (z n ω) ω)⁻¹
            *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω))) t
            * (E n).eps ((E n).T + (t : ℕ) + 1) ω))) := by
  obtain ⟨lb, gb, kp, kb, hlb, hgb, hkp, _hkb, hb⟩ := hN.bounds
  obtain ⟨c, c', hc, hratio⟩ := h.ratio
  -- the dominating `o_p(1)` sequence
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → Ω → ℝ, Y = fun n ω =>
      (2 * (1 / z n ω) + 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2)
        * (Real.sqrt (E n).T
              * (vnorm ((F n).gammaH (E n) (z n ω) ω) + (F n).iota (E n) (z n ω) ω)
              * (vnorm ((F n).gammaH (E n) (z n ω) ω) + vnorm ((F n).gammaA (E n) (z n ω) ω))
          + Real.sqrt ((J n : ℝ) + 1)
              * (vnorm ((F n).gammaH (E n) (z n ω) ω) + vnorm ((F n).gammaA (E n) (z n ω) ω)
                + (F n).iota (E n) (z n ω) ω)
            * (2 * (Real.sqrt ((E n).T / ((J n : ℝ) + 1))
                  * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
              + Real.sqrt ((E n).T / ((J n : ℝ) + 1))
                  * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω))
          + ((J n : ℝ) + 1) / Real.sqrt (E n).T
            * ((Real.sqrt ((E n).T / ((J n : ℝ) + 1))
                  * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
              * (Real.sqrt ((E n).T / ((J n : ℝ) + 1))
                  * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω)
                + Real.sqrt ((E n).T / ((J n : ℝ) + 1))
                  * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω))))
      + |sigEps| * (((J n : ℝ) + 1) / Real.sqrt (E n).T
        * (2 * lb n ω * gb n ω * kp n ω * (1 / z n ω) * (1 / Real.sqrt c)
          + lb n ω ^ 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2)) := ⟨_, rfl⟩
  have hY : LittleOP P Y := by
    have hz := h.z_inv
    have ha := h.chi_rate
    have hb' := h.rho_rate
    have hd : LittleOP P (fun n (_ : Ω) => ((J n : ℝ) + 1) / Real.sqrt (E n).T) :=
      LittleOP.of_tendsto_const h.J_rate
    have hCz : BigOP P (fun n ω => 2 * (1 / z n ω) + 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2) :=
      ((BigOP.const' 2).mul' hz).add'
        (BigOP.of_abs_le' (((BigOP.const' 2).mul' (hgb.mul' hgb)).mul' (hz.mul' hz))
          fun n ω => le_of_eq (by ring_nf))
    have hab : BigOP P (fun n ω => 2 * (Real.sqrt ((E n).T / ((J n : ℝ) + 1))
          * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
        + Real.sqrt ((E n).T / ((J n : ℝ) + 1))
          * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω)) :=
      ((BigOP.const' 2).mul' ha).add' hb'
    have haa : BigOP P (fun n ω => (Real.sqrt ((E n).T / ((J n : ℝ) + 1))
          * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω))
        * (Real.sqrt ((E n).T / ((J n : ℝ) + 1))
          * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω)
          + Real.sqrt ((E n).T / ((J n : ℝ) + 1))
          * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω))) :=
      ha.mul' (ha.add' hb')
    have hW : BigOP P (fun n ω => 2 * lb n ω * gb n ω * kp n ω * (1 / z n ω)
        * (1 / Real.sqrt c) + lb n ω ^ 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2) :=
      (((((BigOP.const' 2).mul' hlb).mul' hgb).mul' hkp).mul' hz |>.mul'
        (BigOP.const' (1 / Real.sqrt c))).add'
        (BigOP.of_abs_le' (((hlb.mul' hlb).mul' (hgb.mul' hgb)).mul' (hz.mul' hz))
          fun n ω => le_of_eq (by ring_nf))
    rw [hYd]
    exact (LittleOP.Bmul hCz ((h.rate2.add' (h.rate1.mulB hab)).add' (hd.mulB haa))).add'
      (LittleOP.const_mul |sigEps| (hd.mulB hW))
  refine LittleOP.of_abs_le_ev hY ?_
  filter_upwards [hratio, h.T_tendsto.eventually_ge_atTop 1] with n hn hT1
  intro ω
  obtain ⟨hlb0, hgb0, hkp0, -, hL, hG, hU, hK, -⟩ := hb n ω
  have hz := (h.frame n).z_pos ω
  have hO := (h.frame n).U_orth
  have hP : ∀ t, (1 - (F n).U * (F n).Uᵀ) *ᵥ (F n).S t ω
      = (1 - (F n).U * (F n).Uᵀ) *ᵥ (F n).Z t ω := fun t => (h.frame n).perp t ω
  have hpl := FeedbackCltTc.lead_pivot_le (F n) (E n) (z n) ω hz hO hP sigEps hU
  have hLh := FeedbackCltTc.lead_Lhat_le (F n) (E n) (z n) ω hz hO hP hL hG hK
  have hT0 : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
  have hcm : c * (E n).T ≤ (E n).m := by
    have := hn.1
    rwa [le_div_iff₀ hT0] at this
  have hm0 : (0 : ℝ) < (E n).m := lt_of_lt_of_le (by positivity) hcm
  have hsT := Real.sqrt_pos.2 hT0
  have hJ1 : (0 : ℝ) < (J n : ℝ) + 1 := by positivity
  have hja : ∀ v : ℝ, Real.sqrt ((J n : ℝ) + 1) * (Real.sqrt ((E n).T / ((J n : ℝ) + 1)) * v)
      / Real.sqrt (E n).T = v := by
    intro v
    rw [← mul_assoc, sqrt_mul_sqrt_div hJ1, mul_div_cancel_left₀ _ hsT.ne']
  -- abbreviations
  set x := vnorm ((F n).chi (E n) (z n ω) ω) with hxd
  set r := vnorm ((F n).rho (E n) (z n ω) ω) with hrd
  set ι := (F n).iota (E n) (z n ω) ω with hιd
  set gH := vnorm ((F n).gammaH (E n) (z n ω) ω) with hgHd
  set gA := vnorm ((F n).gammaA (E n) (z n ω) ω) with hgAd
  set a := Real.sqrt ((E n).T / ((J n : ℝ) + 1))
    * vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω) with had
  set b := Real.sqrt ((E n).T / ((J n : ℝ) + 1))
    * vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω) with hbd
  set j := Real.sqrt ((J n : ℝ) + 1) with hjd
  set s := Real.sqrt ((E n).T : ℝ) with hsd
  set L := ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).Lhat
      - ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat with hLd
  have hx0 : 0 ≤ x := vnorm_nonneg _
  have hr0 : 0 ≤ r := vnorm_nonneg _
  have hι0 : 0 ≤ ι := FeedbackCltTc.iota_nonneg (F n) (E n) (z n) ω
  have hgH0 : 0 ≤ gH := vnorm_nonneg _
  have hgA0 : 0 ≤ gA := vnorm_nonneg _
  have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _)
  have hj0 : 0 ≤ j := Real.sqrt_nonneg _
  have hj2 : j ^ 2 = (J n : ℝ) + 1 := Real.sq_sqrt hJ1.le
  have hxb : x ≤ gH + j * a / s := by
    rw [had, hja]
    have := vnorm_le_add_sub ((F n).chi (E n) (z n ω) ω) ((F n).gammaH (E n) (z n ω) ω)
    linarith
  have hrb : r ≤ gA + j * b / s := by
    rw [hbd, hja]
    have := vnorm_le_add_sub ((F n).rho (E n) (z n ω) ω) ((F n).gammaA (E n) (z n ω) ω)
    linarith
  have h3 := three_term hsT hj0 hx0 hr0 hι0 hgH0 hgA0 ha0 hb0 hxb hrb
  rw [hj2] at h3
  have hq := quad_le (υ := gb n ω ^ 2) hz (sq_nonneg _) hx0 hr0 hι0
  have hl := lhat_le hT0 hm0 hc hcm (Nat.cast_nonneg (J n)) hlb0 hgb0 hkp0 hz
  have hCz0 : 0 ≤ 2 * (1 / z n ω) + 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2 := by positivity
  have hY0 : 0 ≤ Y n ω := by
    rw [hYd]
    have : 0 ≤ ((J n : ℝ) + 1) / s * (2 * lb n ω * gb n ω * kp n ω * (1 / z n ω)
        * (1 / Real.sqrt c) + lb n ω ^ 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2) := by positivity
    have : 0 ≤ s * (gH + ι) * (gH + gA) + j * (gH + gA + ι) * (2 * a + b)
        + ((J n : ℝ) + 1) / s * (a * (a + b)) := by positivity
    positivity
  rw [abs_of_nonneg hY0, abs_mul, abs_of_nonneg hsT.le]
  -- `√T|D| ≤ √T(quad + |σ||L| + X₃) ≤ Y`
  have hLs : s * (|sigEps| * |L|) ≤ |sigEps| * (((J n : ℝ) + 1) / s
      * (2 * lb n ω * gb n ω * kp n ω * (1 / z n ω) * (1 / Real.sqrt c)
        + lb n ω ^ 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2)) := by
    calc s * (|sigEps| * |L|) = |sigEps| * (s * |L|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hLh hsT.le).trans hl)
          (abs_nonneg _)
  have hQs : s * ((2 / z n ω * r * x + gb n ω ^ 2 / z n ω ^ 2 * x ^ 2)
      + 2 * (ι * (1 / z n ω * (x + r) + gb n ω ^ 2 / z n ω ^ 2 * x)))
      ≤ (2 * (1 / z n ω) + 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2)
        * (s * (gH + ι) * (gH + gA) + j * (gH + gA + ι) * (2 * a + b)
          + ((J n : ℝ) + 1) / s * (a * (a + b))) := by
    calc _ ≤ s * ((2 * (1 / z n ω) + 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2) * ((x + ι) * (x + r))) :=
          mul_le_mul_of_nonneg_left hq hsT.le
      _ = (2 * (1 / z n ω) + 2 * gb n ω ^ 2 * (1 / z n ω) ^ 2) * (s * ((x + ι) * (x + r))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hCz0
  have hmain := mul_le_mul_of_nonneg_left hpl hsT.le
  rw [hYd]
  beta_reduce
  refine hmain.trans (le_of_eq_of_le (by ring) (add_le_add hQs hLs))

/-- **The evaluation martingale** (Step 2 of the proof of Proposition G.2, Step 3 of the proof
of Proposition G.3): `√T·2E_OOS[(−Gv̄)η] = o_p(1)`, by
`evalMart_littleOP` with `h_t = −2√T(Gv̄)_t` (`𝒢_{T+t}`-measurable: `hM`) and
`∑_t σ_ε²h_t²/m² ≤ 4|σ_ε²|(T/m)gb²‖v̄‖² ≤ 4|σ_ε²|gb²‖v̄‖²/c` (`‖G‖_op ≤ gb√m`, `m/T ≥ c`,
`‖v̄‖ = o_p(1)`). -/
theorem mart [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) (hM : LeadMeas E F z) :
    LittleOP P (fun n ω => Real.sqrt ((E n).T : ℝ) * (2 * avgO (fun t =>
      -((F n).Gmat (E n) (z n ω) ω *ᵥ (((F n).Mlam (E n) (z n ω) ω)⁻¹
        *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω))) t
        * (E n).eps ((E n).T + (t : ℕ) + 1) ω))) := by
  obtain ⟨lb, gb, kp, kb, _hlb, hgb, _hkp, _hkb, hb⟩ := hN.bounds
  obtain ⟨c, c', hc, hratio⟩ := h.ratio
  obtain ⟨hh, hhd⟩ : ∃ hh : ∀ n, Fin (E n).m → Ω → ℝ, hh = fun n t ω =>
      -(2 * Real.sqrt ((E n).T : ℝ)) * ∑ i, (F n).Gmat (E n) (z n ω) ω t i
        * (((F n).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω)) i := ⟨_, rfl⟩
  have hmeas : ∀ n (t : Fin (E n).m), Measurable[(E n).G ((E n).T + (t : ℕ))] (hh n t) := by
    intro n t
    rw [hhd]
    beta_reduce
    refine Measurable.mul measurable_const ?_
    refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin (J n))) fun i _ => ?_
    exact (hM.Gmat_row n t i).mul ((hM.vbar n i).mono ((E n).G_mono (by omega)) le_rfl)
  have hsum : LittleOP P (fun n ω => ∑ t : Fin (E n).m,
      (E n).sig2 ((E n).T + (t : ℕ) + 1) ω * hh n t ω ^ 2 / ((E n).m : ℝ) ^ 2) := by
    have hQ : BigOP P (fun n ω => vnorm (((F n).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω))
        * (4 * |sigEps| * gb n ω ^ 2 / c)) :=
      hS.vbar.bigOP.mul' (BigOP.of_abs_le' (((BigOP.const' (4 * |sigEps|)).mul' (hgb.mul' hgb)).mul'
        (BigOP.const' (1 / c))) fun n ω => le_of_eq (by ring_nf))
    refine LittleOP.of_abs_le_ev (hS.vbar.mulB hQ) ?_
    filter_upwards [hratio, h.T_tendsto.eventually_ge_atTop 1] with n hn hT1
    intro ω
    obtain ⟨-, hgb0, -, -, -, hG, -, -, -⟩ := hb n ω
    have hT0 : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
    have hcm : c * (E n).T ≤ (E n).m := by
      have := hn.1
      rwa [le_div_iff₀ hT0] at this
    have hm0 : (0 : ℝ) < (E n).m := lt_of_lt_of_le (by positivity) hcm
    have hsig : ∀ t : Fin (E n).m, (E n).sig2 ((E n).T + (t : ℕ) + 1) ω = sigEps := fun t =>
      h.sig2_const n _ ω
    simp only [hsig]
    set Gm := (F n).Gmat (E n) (z n ω) ω with hGm
    set v := ((F n).Mlam (E n) (z n ω) ω)⁻¹
      *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω) with hv
    have e1 : ∑ t : Fin (E n).m, sigEps * hh n t ω ^ 2 / ((E n).m : ℝ) ^ 2
        = sigEps * (4 * (E n).T) * vnorm (Gm *ᵥ v) ^ 2 / ((E n).m : ℝ) ^ 2 := by
      rw [vnorm_sq]
      simp only [dotProduct]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hhd]
      change sigEps * (-(2 * Real.sqrt ((E n).T : ℝ)) * (Gm *ᵥ v) t) ^ 2 / ((E n).m : ℝ) ^ 2 = _
      rw [mul_pow, neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [e1]
    have hGv : vnorm (Gm *ᵥ v) ≤ gb n ω * Real.sqrt (E n).m * vnorm v := hG.2 v
    have hGv2 : vnorm (Gm *ᵥ v) ^ 2 ≤ gb n ω ^ 2 * (E n).m * vnorm v ^ 2 := by
      calc vnorm (Gm *ᵥ v) ^ 2 ≤ (gb n ω * Real.sqrt (E n).m * vnorm v) ^ 2 :=
            pow_le_pow_left₀ (vnorm_nonneg _) hGv 2
        _ = gb n ω ^ 2 * (E n).m * vnorm v ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hv0 := vnorm_nonneg v
    have hR : 0 ≤ vnorm v * (vnorm v * (4 * |sigEps| * gb n ω ^ 2 / c)) := by positivity
    rw [abs_of_nonneg hR, abs_div, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * (E n).T),
      abs_of_nonneg (sq_nonneg (vnorm (Gm *ᵥ v))), abs_of_pos (by positivity : (0 : ℝ) < ((E n).m : ℝ) ^ 2)]
    calc |sigEps| * (4 * (E n).T) * vnorm (Gm *ᵥ v) ^ 2 / ((E n).m : ℝ) ^ 2
        ≤ |sigEps| * (4 * (E n).T) * (gb n ω ^ 2 * (E n).m * vnorm v ^ 2)
          / ((E n).m : ℝ) ^ 2 := by
          gcongr
      _ = 4 * |sigEps| * gb n ω ^ 2 * vnorm v ^ 2 * ((E n).T / (E n).m) := by
          field_simp
      _ ≤ 4 * |sigEps| * gb n ω ^ 2 * vnorm v ^ 2 * (1 / c) := by
          have hTm : ((E n).T : ℝ) / (E n).m ≤ 1 / c := by
            rw [div_le_div_iff₀ hm0 hc, one_mul]
            linarith
          exact mul_le_mul_of_nonneg_left hTm (by positivity)
      _ = vnorm v * (vnorm v * (4 * |sigEps| * gb n ω ^ 2 / c)) := by ring
  have key := FeedbackCltTc.evalMart_littleOP E C sigLow (fun n => (h.frame n).innov) hh
    hmeas hsum
  refine LittleOP.congr_eventually key (Eventually.of_forall fun n ω => ?_)
  rw [hhd]
  simp only [avgO, Matrix.mulVec, dotProduct]
  rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

end PivotAux

/-- **The pivot, leading directions** (Step 2 of the proof of Proposition G.2, Step 3 of the
proof of Proposition G.3): `√T(𝖯(f̂) − 𝖯(f̂_⊥)) = o_p(1)`, `𝖯 = MSE_OOS − 𝓑̂ − σ_ε²(1 + 𝓛̂)`. -/
theorem lead_pivot [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) (hM : LeadMeas E F z) :
    LittleOP P (fun n ω => Real.sqrt ((leadE E F z n).T : ℝ)
      * ((((leadE E F z n).withK (leadK E F z n)).sample ω).mse
          - (((leadE E F z n).withK (leadK E F z n)).sample ω).Bhat
          - sigEps * (1 + (((leadE E F z n).withK (leadK E F z n)).sample ω).Lhat)
        - (((leadE E F z n).sample ω).mse - ((leadE E F z n).sample ω).Bhat
          - sigEps * (1 + ((leadE E F z n).sample ω).Lhat)))) := by
  refine LittleOP.congr_eventually ((PivotAux.rest h hN).add' (PivotAux.mart h hN hS hM))
    (Eventually.of_forall fun n ω => ?_)
  show _ = Real.sqrt ((E n).T : ℝ)
      * (((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).Lhat)
        - (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat)))
  ring

end PivotPart

/-! ## `Q̂`

Step 3 of the proofs of Propositions G.2 and G.3. `Q̂ = T‖q̂‖²/m²`, `q̂ = K'(f̂ − y_O)`. With
`d = q̂ − q̂_⊥ = K'Gv̄ − Λ̌M_Λ⁻¹G'(e_⊥ + η)/T` (`feedbackClt_qhat_diff`),
`Q̂ − Q̂_⊥ = (T/m²)(‖d‖² + 2q̂_⊥'d)`, and it suffices that `√T‖d‖/m = o_p(1)` and
`√T‖q̂_⊥‖/m = O_p(1)`:
* `√T‖K'Gv̄‖/m ≤ √(T/m)·kb·gb·‖v̄‖`;
* `√T‖Λ̌M_Λ⁻¹G'x/T‖/m ≤ (lb/z)‖G'x‖/m`, with `G'e_⊥/m = G'g_⊥/m − ϱ` (so `≤ ι + ‖ϱ‖`, since
  `ϱ = G'K_⊥ε/m`) and the evaluation martingale `‖G'η‖/m = o_p(1)`: rows of `G` adapted
  (`hM.Gmat_row`), conditional second moment `σ_ε²‖G‖_F²/m² ≤ σ_ε²J·gb²/m`
  (`‖G‖_F² ≤ J‖G‖_op²`), Lenglart's inequality in vector form (`Gteta_littleOP`: split
  `‖∑_t G_tη_t‖²` into `∑_t η_t²‖G_t‖²` (`LittleOP.of_lenglart`) and the martingale
  `2∑_t η_t(∑_{s<t}η_sG_s)·G_t`);
* `√T‖q̂_⊥‖/m ≤ √(T/m)·kp·((𝓑̂_⊥)^{1/2} + (T‖A_⊥‖_op·‖ε‖²/T)^{1/2} + (E_OOS[η²])^{1/2})`
  (`q̂_⊥ = −K_⊥'(e_⊥ + η)`, `‖K_⊥ε‖² = m·ε'A_⊥ε`).
-/

section QhatPart

namespace QhatAux

open FeedbackCltTc

omit mΩ in
/-- `‖∑_{i<N} a_i‖² = ∑_{i<N} (‖a_i‖² + 2(∑_{j<i} a_j)'a_i)`. -/
theorem sq_sum_range {k : ℕ} (a : ℕ → Fin k → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i) ⬝ᵥ (∑ i ∈ Finset.range N, a i)
      = ∑ i ∈ Finset.range N, (a i ⬝ᵥ a i + 2 * ((∑ j ∈ Finset.range i, a j) ⬝ᵥ a i)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm (a N) (∑ i ∈ Finset.range N, a i)]
    ring

omit mΩ in
/-- `∑_{j<t} f_j = ∑_{s : Fin m} 1{s < t} f_s` for `t ≤ m`. -/
theorem sum_range_eq_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) {t m : ℕ} (ht : t ≤ m) :
    ∑ j ∈ Finset.range t, f j = ∑ s : Fin m, if (s : ℕ) < t then f s else 0 := by
  rw [← Finset.sum_range (fun j => if j < t then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

omit mΩ in
/-- `G'η = ∑_t η_t G_t` (rows `G_t`), in `ℕ`-indexed form. -/
theorem transpose_mulVec_eq_sum {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) (η : Fin m → ℝ) :
    Gᵀ *ᵥ η = ∑ i ∈ Finset.range m, (if h : i < m then η ⟨i, h⟩ • G ⟨i, h⟩ else 0) := by
  rw [Finset.sum_range (fun i => if h : i < m then η ⟨i, h⟩ • G ⟨i, h⟩ else 0)]
  funext l
  simp only [Fin.is_lt, dif_pos, Fin.eta, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit mΩ in
/-- The partial sums `∑_{j<t} η_j G_j = G'(1{· < t}η)`. -/
theorem partial_eq {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) (η : Fin m → ℝ) {t : ℕ}
    (ht : t ≤ m) :
    ∑ j ∈ Finset.range t, (if h : j < m then η ⟨j, h⟩ • G ⟨j, h⟩ else 0)
      = Gᵀ *ᵥ (fun s => if (s : ℕ) < t then η s else 0) := by
  rw [sum_range_eq_fin _ ht]
  funext l
  simp only [Fin.is_lt, dif_pos, Fin.eta, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [mul_comm]

omit mΩ in
theorem vnorm_trunc_le {m : ℕ} (η : Fin m → ℝ) (t : ℕ) :
    vnorm (fun s : Fin m => if (s : ℕ) < t then η s else 0) ≤ vnorm η := by
  unfold vnorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
  dsimp only
  split_ifs <;> simp [mul_self_nonneg]

omit mΩ in
/-- `∑_t ‖G_t‖² = ‖G‖_F² ≤ J c²` for `‖G‖_op ≤ c`. -/
theorem sum_rows_le {m k : ℕ} {G : Matrix (Fin m) (Fin k) ℝ} {c : ℝ} (hG : OpBound G c) :
    ∑ t, G t ⬝ᵥ G t ≤ k * c ^ 2 := by
  have h := frob_sq_le_of_opBound hG
  rw [frob_sq] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun t _ => ?_) h
  simp [dotProduct, sq]

omit mΩ in
/-- `x = √K √(x²/K)` for `x ≥ 0`, `K > 0`. -/
theorem eq_sqrt_mul_sqrt {x K : ℝ} (hx : 0 ≤ x) (hK : 0 < K) :
    x = Real.sqrt K * Real.sqrt (x ^ 2 / K) := by
  rw [← Real.sqrt_mul hK.le, mul_div_cancel₀ _ hK.ne', Real.sqrt_sq hx]

/-- **Evaluation vector martingale** (Step 3 of the proofs of Propositions G.2 and G.3;
`‖G'η‖/m = O_p((J/m)^{1/2})` in the latter): for
`m × J` matrices `G` whose row `t` is `𝒢_{T+t}`-measurable, with `‖G‖_op ≤ b√m`, `b = O_p(1)`,
`(J + 1)/m → 0`, `σ²_{t+1} = σ_ε²` and `E_OOS[η²] = O_p(1)`, `‖G'η‖/m = o_p(1)`.
Split `‖∑_t η_tG_t‖² = ∑_t η_t²‖G_t‖² + 2∑_t η_t(∑_{s<t}η_sG_s)'G_t`: Lenglart for the first
sum (compensator `σ_ε²‖G‖_F²/m² ≤ σ_ε²Jb²/m`), the evaluation martingale for the second
(`|(∑_{s<t}η_sG_s)'G_t| ≤ ‖G‖_op‖η‖‖G_t‖`, quadratic variation `≤ 4σ_ε²b⁴(J/m)E_OOS[η²]`). -/
theorem Gteta_littleOP [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (hA : ∀ n, AssHetInnov P (E n) (C n) sigLow)
    (hsig : ∀ n t ω, (E n).sig2 (t + 1) ω = sigEps) {J : ℕ → ℕ}
    (G : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (J n)) ℝ)
    (hG : ∀ n (t : Fin (E n).m) (i : Fin (J n)),
      Measurable[(E n).G ((E n).T + (t : ℕ))] (fun ω => G n ω t i))
    (gb : ℕ → Ω → ℝ) (hgb : BigOP P gb)
    (hGb : ∀ n ω, OpBound (G n ω) (gb n ω * Real.sqrt (E n).m))
    (hJm : Tendsto (fun n => ((J n : ℝ) + 1) / (E n).m) atTop (𝓝 0))
    (heta : BigOP P (fun n ω =>
      (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m)) :
    LittleOP P (fun n ω => vnorm ((G n ω)ᵀ *ᵥ
      (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω)) / (E n).m) := by
  classical
  have hGle : ∀ n t, (E n).G t ≤ mΩ := fun n t =>
    sup_le (hA n).H_le (iSup₂_le fun i _ => measurable_iff_comap_le.1 ((hA n).eps_meas i))
  -- the increments `a_i = η_i G_i` (`ℕ`-indexed)
  obtain ⟨a, had⟩ : ∃ a : (n : ℕ) → ℕ → Ω → Fin (J n) → ℝ, a = fun n i ω =>
      if h : i < (E n).m then (E n).eps ((E n).T + i + 1) ω • G n ω ⟨i, h⟩ else 0 :=
    ⟨_, rfl⟩
  have ham : ∀ n j t, j < t → ∀ l,
      Measurable[(E n).G ((E n).T + t)] (fun ω => a n j ω l) := by
    intro n j t hjt l
    rw [had]
    by_cases hj : j < (E n).m
    · simp only [dif_pos hj, Pi.smul_apply, smul_eq_mul]
      exact ((E n).measurable_eps_G (by omega) (by omega)).mul
        ((hG n ⟨j, hj⟩ l).mono ((E n).G_mono (Nat.add_le_add_left hjt.le _)) le_rfl)
    · simp only [dif_neg hj, Pi.zero_apply]
      exact measurable_const
  have hsum_a : ∀ n ω, (G n ω)ᵀ *ᵥ (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω) = ∑ i ∈ Finset.range (E n).m, a n i ω := by
    intro n ω
    rw [had, transpose_mulVec_eq_sum]
  have hpart : ∀ n ω (t : Fin (E n).m), ∑ j ∈ Finset.range t, a n j ω
      = (G n ω)ᵀ *ᵥ (fun s => if (s : ℕ) < t then (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω) s else 0) := by
    intro n ω t
    rw [had]
    exact partial_eq (G n ω) ((fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω)) t.isLt.le
  -- norms
  have hηsq : ∀ n ω, (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω) ⬝ᵥ (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω)
      = (E n).m * ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m) := by
    intro n ω
    rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
    · simp only [dotProduct]
      rw [Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)]
      simp [h0]
    · rw [mul_div_cancel₀ _ (by exact_mod_cast h0.ne')]
      simp only [dotProduct, sq]
  -- (1) the diagonal sum, by Lenglart
  have hQ1 : LittleOP P (fun n ω => ∑ i ∈ Finset.range (E n).m,
      a n i ω ⬝ᵥ a n i ω / ((E n).m : ℝ) ^ 2) := by
    refine LittleOP.of_lenglart (F := fun n i => (E n).G ((E n).T + i)) (fun n i => hGle n _)
      (fun n i => (E n).G_mono (by omega)) (fun n => (E n).m)
      (A := fun n i ω => if h : i < (E n).m then
        (E n).sig2 ((E n).T + i + 1) ω * (G n ω ⟨i, h⟩ ⬝ᵥ G n ω ⟨i, h⟩) / ((E n).m : ℝ) ^ 2
        else 0) ?_ ?_ ?_ ?_ ?_ ?_
    · intro n i
      have h1 : Measurable[(E n).G ((E n).T + (i + 1))] (fun ω => a n i ω ⬝ᵥ a n i ω) :=
        MeasVec.dot (fun l => ham n i (i + 1) (Nat.lt_succ_self i) l)
          (fun l => ham n i (i + 1) (Nat.lt_succ_self i) l)
      exact (h1.mono (hGle n _) le_rfl).div_const _
    · intro n i ω
      exact div_nonneg (dot_self_nonneg' _) (sq_nonneg _)
    · intro n i
      by_cases hi : i < (E n).m
      · simp only [dif_pos hi]
        exact (((hA n).sig2_meas ((E n).T + i)).mul
          (MeasVec.dot (fun l => hG n ⟨i, hi⟩ l) (fun l => hG n ⟨i, hi⟩ l))).div_const _
      · simp only [dif_neg hi]
        exact measurable_const
    · intro n i ω
      by_cases hi : i < (E n).m
      · simp only [dif_pos hi]
        exact div_nonneg (mul_nonneg ((hA n).sig2_nonneg _ ω) (dot_self_nonneg' _))
          (sq_nonneg _)
      · simp only [dif_neg hi, le_refl]
    · intro n i
      by_cases hi : i < (E n).m
      · have hg : Measurable[(E n).G ((E n).T + i)]
            (fun ω => G n ω ⟨i, hi⟩ ⬝ᵥ G n ω ⟨i, hi⟩ / ((E n).m : ℝ) ^ 2) :=
          (MeasVec.dot (fun l => hG n ⟨i, hi⟩ l) (fun l => hG n ⟨i, hi⟩ l)).div_const _
        have key := CondEq.mul_left (hGle n _) ((hA n).sig2_def ((E n).T + i))
          (((hA n).eps_meas _).pow_const 2)
          (((hA n).sig2_meas _).mono (hGle n _) le_rfl) hg
          (fun ω => div_nonneg (dot_self_nonneg' _) (sq_nonneg _))
        refine key.condLE.mono (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_)
        · simp only [had, dif_pos hi, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        · simp only [dif_pos hi]
          ring
      · intro B _
        simp [had, hi]
    · have hb2 : BigOP P (fun n ω => |sigEps| * gb n ω ^ 2) :=
        (BigOP.const' |sigEps|).mul' (hgb.mul' hgb |>.of_abs_le' fun n ω => by rw [sq])
      refine (LittleOP.Bmul hb2 (LittleOP.of_tendsto_const hJm)).of_abs_le fun n ω => ?_
      rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
      · simp [h0]
      have hm : (0 : ℝ) < (E n).m := by exact_mod_cast h0
      have e : ∑ i ∈ Finset.range (E n).m, (if h : i < (E n).m then
          (E n).sig2 ((E n).T + i + 1) ω * (G n ω ⟨i, h⟩ ⬝ᵥ G n ω ⟨i, h⟩)
            / ((E n).m : ℝ) ^ 2 else 0)
          = sigEps * (∑ t, G n ω t ⬝ᵥ G n ω t) / ((E n).m : ℝ) ^ 2 := by
        rw [Finset.sum_range (fun i => if h : i < (E n).m then
          (E n).sig2 ((E n).T + i + 1) ω * (G n ω ⟨i, h⟩ ⬝ᵥ G n ω ⟨i, h⟩)
            / ((E n).m : ℝ) ^ 2 else 0), Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Fin.is_lt, dif_pos, Fin.eta, hsig]
      rw [e]
      have hs := sum_rows_le (hGb n ω)
      have hs0 : 0 ≤ ∑ t, G n ω t ⬝ᵥ G n ω t := Finset.sum_nonneg fun t _ => dot_self_nonneg' _
      have hgm : (gb n ω * Real.sqrt (E n).m) ^ 2 = gb n ω ^ 2 * (E n).m := by
        rw [mul_pow, Real.sq_sqrt hm.le]
      rw [hgm] at hs
      rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos (by positivity : (0 : ℝ) < _ ^ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |sigEps| * gb n ω ^ 2 * (((J n : ℝ) + 1)
          / (E n).m))]
      rw [div_le_iff₀ (by positivity)]
      have : |sigEps| * (∑ t, G n ω t ⬝ᵥ G n ω t)
          ≤ |sigEps| * (J n * (gb n ω ^ 2 * (E n).m)) :=
        mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      calc |sigEps| * (∑ t, G n ω t ⬝ᵥ G n ω t)
          ≤ |sigEps| * (J n * (gb n ω ^ 2 * (E n).m)) := this
        _ ≤ |sigEps| * (((J n : ℝ) + 1) * (gb n ω ^ 2 * (E n).m)) := by
            gcongr
            linarith
        _ = |sigEps| * gb n ω ^ 2 * (((J n : ℝ) + 1) / (E n).m) * ((E n).m : ℝ) ^ 2 := by
            field_simp
  -- (2) the off-diagonal martingale
  set hw : (n : ℕ) → Fin (E n).m → Ω → ℝ := fun n t ω =>
    2 * ((∑ j ∈ Finset.range t, a n j ω) ⬝ᵥ G n ω t) / (E n).m with hwd
  have hQ2 : LittleOP P (fun n ω =>
      (∑ t : Fin (E n).m, hw n t ω * (E n).eps ((E n).T + (t : ℕ) + 1) ω) / (E n).m) := by
    refine evalMart_littleOP E C sigLow hA hw (fun n t => ?_) ?_
    · have hM : MeasVec ((E n).G ((E n).T + (t : ℕ)))
          (fun ω => ∑ j ∈ Finset.range t, a n j ω) := by
        intro l
        simp only [Finset.sum_apply]
        exact Finset.measurable_sum _ fun j hj => ham n j t (Finset.mem_range.1 hj) l
      exact ((MeasVec.dot hM (fun l => hG n t l)).const_mul 2).div_const _
    · have hb4 : BigOP P (fun n ω => 4 * |sigEps| * gb n ω ^ 4 *
          ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m)) := by
        refine ((BigOP.const' (4 * |sigEps|)).mul' ?_).mul' heta
        exact ((hgb.mul' hgb).mul' (hgb.mul' hgb)).of_abs_le' fun n ω => le_of_eq (by ring_nf)
      refine (LittleOP.Bmul hb4 (LittleOP.of_tendsto_const hJm)).of_abs_le fun n ω => ?_
      rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
      · rw [Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega), abs_zero]
        exact abs_nonneg _
      have hm : (0 : ℝ) < (E n).m := by exact_mod_cast h0
      have hgb0 : 0 ≤ gb n ω * Real.sqrt (E n).m := (hGb n ω).1
      set ee := (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω) with hee
      have hMt : ∀ t : Fin (E n).m, ((∑ j ∈ Finset.range t, a n j ω) ⬝ᵥ G n ω t) ^ 2
          ≤ gb n ω ^ 2 * (E n).m * (ee ⬝ᵥ ee) * (G n ω t ⬝ᵥ G n ω t) := by
        intro t
        have h1 := abs_dot_le (∑ j ∈ Finset.range t, a n j ω) (G n ω t)
        have h2 : vnorm (∑ j ∈ Finset.range t, a n j ω)
            ≤ gb n ω * Real.sqrt (E n).m * vnorm ee := by
          rw [hpart]
          exact ((hGb n ω).transpose.2 _).trans
            (mul_le_mul_of_nonneg_left (vnorm_trunc_le _ _) hgb0)
        have h3 : ((∑ j ∈ Finset.range t, a n j ω) ⬝ᵥ G n ω t) ^ 2
            ≤ (gb n ω * Real.sqrt (E n).m * vnorm ee * vnorm (G n ω t)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (h1.trans (mul_le_mul_of_nonneg_right h2 (vnorm_nonneg _))) 2
        refine h3.trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le, vnorm_sq, vnorm_sq]
      set cc := 4 * |sigEps| * gb n ω ^ 2 * (ee ⬝ᵥ ee) / ((E n).m : ℝ) ^ 3 with hcc
      have hcc0 : 0 ≤ cc := by
        have := dot_self_nonneg' ee
        positivity
      have hterm : ∀ t : Fin (E n).m, |(E n).sig2 ((E n).T + (t : ℕ) + 1) ω * hw n t ω ^ 2
          / ((E n).m : ℝ) ^ 2| ≤ cc * (G n ω t ⬝ᵥ G n ω t) := by
        intro t
        have hX := hMt t
        rw [hsig]
        have e1 : |sigEps * hw n t ω ^ 2 / ((E n).m : ℝ) ^ 2|
            = |sigEps| * (4 * ((∑ j ∈ Finset.range t, a n j ω) ⬝ᵥ G n ω t) ^ 2)
              / ((E n).m : ℝ) ^ 4 := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (hw n t ω)),
            abs_of_pos (by positivity : (0 : ℝ) < ((E n).m : ℝ) ^ 2), hwd]
          field_simp
          ring
        rw [e1]
        calc |sigEps| * (4 * ((∑ j ∈ Finset.range t, a n j ω) ⬝ᵥ G n ω t) ^ 2)
              / ((E n).m : ℝ) ^ 4
            ≤ |sigEps| * (4 * (gb n ω ^ 2 * (E n).m * (ee ⬝ᵥ ee) * (G n ω t ⬝ᵥ G n ω t)))
              / ((E n).m : ℝ) ^ 4 := by gcongr
          _ = cc * (G n ω t ⬝ᵥ G n ω t) := by
              rw [hcc]
              field_simp
      have hs := sum_rows_le (hGb n ω)
      rw [mul_pow, Real.sq_sqrt hm.le] at hs
      have hη2 := hηsq n ω
      have heta0 : 0 ≤ (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m :=
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm.le
      calc |∑ t : Fin (E n).m, (E n).sig2 ((E n).T + (t : ℕ) + 1) ω * hw n t ω ^ 2
            / ((E n).m : ℝ) ^ 2|
          ≤ ∑ t : Fin (E n).m, |(E n).sig2 ((E n).T + (t : ℕ) + 1) ω * hw n t ω ^ 2
            / ((E n).m : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin (E n).m, cc * (G n ω t ⬝ᵥ G n ω t) := Finset.sum_le_sum fun t _ => hterm t
        _ = cc * ∑ t : Fin (E n).m, G n ω t ⬝ᵥ G n ω t := (Finset.mul_sum _ _ _).symm
        _ ≤ cc * (J n * (gb n ω ^ 2 * (E n).m)) := mul_le_mul_of_nonneg_left hs hcc0
        _ ≤ 4 * |sigEps| * gb n ω ^ 4 *
              ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m)
              * (((J n : ℝ) + 1) / (E n).m) := by
            rw [hcc, hη2]
            have e3 : 4 * |sigEps| * gb n ω ^ 2 * (((E n).m : ℝ) *
                ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m))
                / ((E n).m : ℝ) ^ 3 * (J n * (gb n ω ^ 2 * (E n).m))
                = 4 * |sigEps| * gb n ω ^ 4 *
                  ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m)
                  * ((J n : ℝ) / (E n).m) := by
              field_simp
            rw [e3]
            gcongr
            linarith
        _ ≤ _ := le_abs_self _
  -- (3) assemble: `‖G'η‖²/m² = (1) + (2)`
  have e2 : ∀ n ω, ∑ i ∈ Finset.range (E n).m,
      2 * ((∑ j ∈ Finset.range i, a n j ω) ⬝ᵥ a n i ω) / ((E n).m : ℝ) ^ 2
      = (∑ t : Fin (E n).m, hw n t ω * (E n).eps ((E n).T + (t : ℕ) + 1) ω) / (E n).m := by
    intro n ω
    rw [Finset.sum_range (fun i => 2 * ((∑ j ∈ Finset.range i, a n j ω) ⬝ᵥ a n i ω)
      / ((E n).m : ℝ) ^ 2), Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hm : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := t.isLt; omega)
    have ha : a n t ω = (E n).eps ((E n).T + (t : ℕ) + 1) ω • G n ω t := by
      rw [had]
      simp only [Fin.is_lt, dif_pos, Fin.eta]
    rw [ha, dotProduct_smul, smul_eq_mul, hwd]
    field_simp
  refine LittleOP.of_sq_le (hQ1.add hQ2) fun n ω => le_of_eq_of_le ?_ (le_abs_self _)
  simp only [Pi.add_apply]
  rw [div_pow, vnorm_sq, hsum_a, sq_sum_range, Finset.sum_div, ← e2 n ω,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


omit mΩ in
/-- Real-variable core of the `Q̂` comparison: `(T/m²)x(x + 2y) ≤ A(A + 2B)` when
`√T x/m ≤ A` and `√T y/m ≤ B` (`x = ‖q̂ − q̂_⊥‖`, `y = ‖q̂_⊥‖`). -/
theorem qhat_real {x y A B T m : ℝ} (hT : 0 < T) (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : Real.sqrt T * x / m ≤ A) (hB : Real.sqrt T * y / m ≤ B) :
    T / m ^ 2 * (x * (x + 2 * y)) ≤ A * (A + 2 * B) := by
  have hu : 0 ≤ Real.sqrt T * x / m := by positivity
  have hv : 0 ≤ Real.sqrt T * y / m := by positivity
  have e : T / m ^ 2 * (x * (x + 2 * y))
      = (Real.sqrt T * x / m) * (Real.sqrt T * x / m + 2 * (Real.sqrt T * y / m)) := by
    have h1 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT.le).symm
    generalize Real.sqrt T = r at h1 ⊢
    subst h1
    ring
  rw [e]
  exact mul_le_mul hA (by linarith) (by positivity) (hu.trans hA)

omit mΩ in
/-- Real-variable form of `√T‖q̂ − q̂_⊥‖/m ≤ √(T/m)·kb·gb·‖v̄‖ + (lb/z)(ι + ‖ϱ‖ + ‖G'η‖/m)`. -/
theorem dA_real {nd kb gb v lb zi io rho W T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hd : nd ≤ kb * (gb * Real.sqrt m * v)
      + 1 / T * (lb * Real.sqrt T * (zi * (m * io + m * rho + m * W)))) :
    Real.sqrt T * nd / m
      ≤ Real.sqrt T / Real.sqrt m * kb * gb * v + lb * zi * (io + rho + W) := by
  have hsT := Real.sqrt_pos.2 hT
  have hsm := Real.sqrt_pos.2 hm
  calc Real.sqrt T * nd / m
      ≤ Real.sqrt T * (kb * (gb * Real.sqrt m * v)
        + 1 / T * (lb * Real.sqrt T * (zi * (m * io + m * rho + m * W)))) / m := by gcongr
    _ = _ := by
      have h1 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT.le).symm
      have h2 : m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
      generalize Real.sqrt T = r at h1 hsT ⊢
      generalize Real.sqrt m = q at h2 hsm ⊢
      subst h1 h2
      field_simp

omit mΩ in
/-- Real-variable form of `√T‖q̂_⊥‖/m ≤ kp(√(T/m)𝓑̂_⊥^{1/2} + kp(T/m)(‖ε‖²/T)^{1/2}
+ √(T/m)E_OOS[η²]^{1/2})`. -/
theorem qperp_real {nq kp Bp eT et T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hq : nq ≤ kp * (Real.sqrt m * Real.sqrt Bp + kp * (Real.sqrt T * Real.sqrt eT)
      + Real.sqrt m * Real.sqrt et)) :
    Real.sqrt T * nq / m ≤ kp * (Real.sqrt T / Real.sqrt m * Real.sqrt Bp
      + kp * (T / m) * Real.sqrt eT + Real.sqrt T / Real.sqrt m * Real.sqrt et) := by
  have hsT := Real.sqrt_pos.2 hT
  have hsm := Real.sqrt_pos.2 hm
  calc Real.sqrt T * nq / m
      ≤ Real.sqrt T * (kp * (Real.sqrt m * Real.sqrt Bp + kp * (Real.sqrt T * Real.sqrt eT)
        + Real.sqrt m * Real.sqrt et)) / m := by gcongr
    _ = _ := by
      have h1 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT.le).symm
      have h2 : m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
      generalize Real.sqrt T = r at h1 hsT ⊢
      generalize Real.sqrt m = q at h2 hsm ⊢
      subst h1 h2
      field_simp

omit mΩ in
theorem Qhat_K (n : ℕ) (ω : Ω) :
    ((leadE E F z n).withK (leadK E F z n)).Qhat ω
      = ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (((F n).Kfb (E n) (z n ω) ω)ᵀ *ᵥ
        (((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).fhat
          - ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).yO)) := rfl

omit mΩ in
theorem Qhat_Kperp (n : ℕ) (ω : Ω) :
    (leadE E F z n).Qhat ω
      = ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (((F n).Kperp (E n) (z n ω) ω)ᵀ *ᵥ
        (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).fhat
          - ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).yO)) := rfl

end QhatAux

/-- `T T_OOS⁻²(‖q̂_OOS‖² − ‖q̂_OOS,⊥‖²) = o_p(1)` (Step 3 of the proofs of Propositions G.2 and
G.3). -/
theorem lead_Qhat [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps)
    (hN : LeadNorms P E F z) (hS : LeadSmall P E F z) (hM : LeadMeas E F z) :
    LittleOP P (fun n ω =>
      ((leadE E F z n).withK (leadK E F z n)).Qhat ω - (leadE E F z n).Qhat ω) := by
  obtain ⟨lb, gb, kp, kb, hlb, hgb, hkp, hkb, hb⟩ := hN.bounds
  obtain ⟨c, c', hc, hratio⟩ := h.ratio
  -- the evaluation vector martingale `‖G'η‖/m = o_p(1)`
  have hW := QhatAux.Gteta_littleOP (P := P) E C sigLow sigEps (fun n => (h.frame n).innov)
    h.sig2_const (fun n ω => (F n).Gmat (E n) (z n ω) ω) hM.Gmat_row gb hgb
    (fun n ω => (hb n ω).2.2.2.2.2.1) hS.J_m hS.eta
  -- eventually `T, m > 0` and `T/m ≤ 1/c`
  have hev : ∀ᶠ n in atTop, (0 : ℝ) < (E n).T ∧ (0 : ℝ) < (E n).m
      ∧ ((E n).T : ℝ) / (E n).m ≤ 1 / c := by
    filter_upwards [h.T_tendsto.eventually_ge_atTop 1, hratio] with n hT1 hr
    have hT : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
    have hcm : c * (E n).T ≤ (E n).m := (le_div_iff₀ hT).1 hr.1
    have hm : (0 : ℝ) < (E n).m := lt_of_lt_of_le (mul_pos hc hT) hcm
    refine ⟨hT, hm, ?_⟩
    rw [div_le_div_iff₀ hm hc]
    linarith
  have hr1 : BigOP P (fun n (_ : Ω) => Real.sqrt (E n).T / Real.sqrt (E n).m) := by
    refine BigOP.of_bigO1 ⟨Real.sqrt (1 / c), ?_⟩
    filter_upwards [hev] with n hn
    obtain ⟨hT, hm, hr⟩ := hn
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_div' _ hm.le]
    exact Real.sqrt_le_sqrt hr
  have hr2 : BigOP P (fun n (_ : Ω) => ((E n).T : ℝ) / (E n).m) := by
    refine BigOP.of_bigO1 ⟨1 / c, ?_⟩
    filter_upwards [hev] with n hn
    obtain ⟨hT, hm, hr⟩ := hn
    rwa [abs_of_nonneg (by positivity)]
  -- `√T‖q̂ − q̂_⊥‖/m ≤ A = o_p(1)`
  have hA : LittleOP P (fun n ω => Real.sqrt (E n).T / Real.sqrt (E n).m * kb n ω * gb n ω
      * vnorm (((F n).Mlam (E n) (z n ω) ω)⁻¹
        *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω))
      + lb n ω * (1 / z n ω) * ((F n).iota (E n) (z n ω) ω + vnorm ((F n).rho (E n) (z n ω) ω)
        + vnorm (((F n).Gmat (E n) (z n ω) ω)ᵀ
          *ᵥ (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω)) / (E n).m)) :=
    LittleOP.add' (LittleOP.Bmul ((hr1.mul' hkb).mul' hgb) hS.vbar)
      (LittleOP.Bmul (hlb.mul' h.z_inv) ((hS.iota.add' hS.rho).add' hW))
  -- `√T‖q̂_⊥‖/m ≤ B = O_p(1)`
  have hB : BigOP P (fun n ω => kp n ω * (Real.sqrt (E n).T / Real.sqrt (E n).m
      * Real.sqrt (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat)
      + kp n ω * (((E n).T : ℝ) / (E n).m) * Real.sqrt (vnorm ((E n).epsV ω) ^ 2 / (E n).T)
      + Real.sqrt (E n).T / Real.sqrt (E n).m
        * Real.sqrt ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m))) :=
    hkp.mul' (((hr1.mul' h.Bperp.sqrt).add' ((hkp.mul' hr2).mul' h.epsT.sqrt)).add'
      (hr1.mul' hS.eta.sqrt))
  refine LittleOP.of_abs_le_ev (LittleOP.mulB hA (hA.bigOP.add' ((BigOP.const' 2).mul' hB))) ?_
  filter_upwards [hev] with n hn
  obtain ⟨hT, hm, -⟩ := hn
  intro ω
  obtain ⟨hlb0, hgb0, hkp0, hkb0, hL, hG, -, hKp, hKb⟩ := hb n ω
  have hz := (h.frame n).z_pos ω
  have hdiff := feedbackClt_qhat_diff (F n) (E n) (z n) ω hz (h.frame n).U_orth
    (fun t => (h.frame n).perp t ω)
  show |((leadE E F z n).withK (leadK E F z n)).Qhat ω - (leadE E F z n).Qhat ω| ≤ _
  rw [QhatAux.Qhat_K, QhatAux.Qhat_Kperp]
  set G := (F n).Gmat (E n) (z n ω) ω with hGd
  set Kp := (F n).Kperp (E n) (z n ω) ω with hKpd
  set ε : Fin (E n).T → ℝ := fun s => (E n).eps ((s : ℕ) + 1) ω with hεd
  set η : Fin (E n).m → ℝ := fun t => (E n).eps ((E n).T + (t : ℕ) + 1) ω with hηd
  set q := ((F n).Kfb (E n) (z n ω) ω)ᵀ *ᵥ
    (((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).fhat
      - ((E n).sampleK (fun ω' => (F n).Kfb (E n) (z n ω') ω') ω).yO) with hqd
  set qp := Kpᵀ *ᵥ
    (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).fhat
      - ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).yO) with hqpd
  -- (i) `‖q̂ − q̂_⊥‖`
  have hy : vnorm (Gᵀ *ᵥ (((F n).gPerp (E n) (z n ω) ω - Kp *ᵥ ε) + η))
      ≤ (E n).m * (F n).iota (E n) (z n ω) ω + (E n).m * vnorm ((F n).rho (E n) (z n ω) ω)
        + (E n).m * (vnorm (Gᵀ *ᵥ η) / (E n).m) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub]
    have h1 : vnorm (Gᵀ *ᵥ (F n).gPerp (E n) (z n ω) ω)
        ≤ (E n).m * (F n).iota (E n) (z n ω) ω := by
      have hi : (F n).iota (E n) (z n ω) ω = vnorm ((F n).psiF (E n) (z n ω) ω)
          + vnorm (Gᵀ *ᵥ (F n).gPerp (E n) (z n ω) ω) / (E n).m := rfl
      rw [hi, mul_add, mul_div_cancel₀ _ hm.ne']
      have := vnorm_nonneg ((F n).psiF (E n) (z n ω) ω)
      nlinarith
    have h2 : vnorm (Gᵀ *ᵥ (Kp *ᵥ ε)) = (E n).m * vnorm ((F n).rho (E n) (z n ω) ω) := by
      have hr : (F n).rho (E n) (z n ω) ω = (1 / ((E n).m : ℝ)) • (Gᵀ *ᵥ (Kp *ᵥ ε)) := by
        rw [Matrix.mulVec_mulVec]
        rfl
      rw [hr, vnorm_smul, abs_of_pos (by positivity), ← mul_assoc, mul_one_div_cancel hm.ne',
        one_mul]
    have h3 : vnorm (Gᵀ *ᵥ η) = (E n).m * (vnorm (Gᵀ *ᵥ η) / (E n).m) := by
      rw [mul_div_cancel₀ _ hm.ne']
    calc vnorm (Gᵀ *ᵥ (F n).gPerp (E n) (z n ω) ω - Gᵀ *ᵥ (Kp *ᵥ ε) + Gᵀ *ᵥ η)
        ≤ vnorm (Gᵀ *ᵥ (F n).gPerp (E n) (z n ω) ω - Gᵀ *ᵥ (Kp *ᵥ ε)) + vnorm (Gᵀ *ᵥ η) :=
          vnorm_add_le _ _
      _ ≤ vnorm (Gᵀ *ᵥ (F n).gPerp (E n) (z n ω) ω) + vnorm (Gᵀ *ᵥ (Kp *ᵥ ε))
          + vnorm (Gᵀ *ᵥ η) := by gcongr; exact vnorm_sub_le' _ _
      _ ≤ _ := by rw [h2, ← h3]; linarith
  have hd : vnorm (q - qp) ≤ kb n ω * (gb n ω * Real.sqrt (E n).m
        * vnorm (((F n).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ ((F n).psiF (E n) (z n ω) ω + (F n).chi (E n) (z n ω) ω)))
      + 1 / ((E n).T : ℝ) * (lb n ω * Real.sqrt (E n).T * (1 / z n ω
        * ((E n).m * (F n).iota (E n) (z n ω) ω + (E n).m * vnorm ((F n).rho (E n) (z n ω) ω)
          + (E n).m * (vnorm (Gᵀ *ᵥ η) / (E n).m)))) := by
    rw [hdiff]
    refine (vnorm_sub_le' _ _).trans (add_le_add ?_ ?_)
    · exact (hKb.transpose.2 _).trans (mul_le_mul_of_nonneg_left (hG.2 _) hkb0)
    · rw [vnorm_smul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hLc := FeedbackFrame.Lcheck_opBound (F n) (E n) (z n ω) ω hz hL
      have hMi := FeedbackFrame.Mlam_inv_opBound (F n) (E n) (z n ω) ω hz
      refine (hLc.2 _).trans (mul_le_mul_of_nonneg_left ((hMi.2 _).trans ?_) hLc.1)
      exact mul_le_mul_of_nonneg_left hy hMi.1
  -- (ii) `‖q̂_⊥‖`
  have hgp : vnorm ((F n).gPerp (E n) (z n ω) ω) = Real.sqrt (E n).m
      * Real.sqrt (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat) := by
    have hB : ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat
        = vnorm ((F n).gPerp (E n) (z n ω) ω) ^ 2 / (E n).m := by
      rw [vnorm_sq, ← FeedbackCltAux.g_Kperp (F n) (E n) ω (z n)]
      simp only [Sample.Bhat, avgO, dotProduct, sq]
      rfl
    rw [hB]
    exact QhatAux.eq_sqrt_mul_sqrt (vnorm_nonneg _) hm
  have hεn : vnorm ε = Real.sqrt (E n).T * Real.sqrt (vnorm ((E n).epsV ω) ^ 2 / (E n).T) :=
    QhatAux.eq_sqrt_mul_sqrt (vnorm_nonneg _) hT
  have hηn : vnorm η = Real.sqrt (E n).m
      * Real.sqrt ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m) := by
    have e : (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) = vnorm η ^ 2 := by
      rw [vnorm_sq]
      simp only [hηd, dotProduct, sq]
    rw [e]
    exact QhatAux.eq_sqrt_mul_sqrt (vnorm_nonneg _) hm
  have hqp : vnorm qp ≤ kp n ω * (Real.sqrt (E n).m
        * Real.sqrt (((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat)
      + kp n ω * (Real.sqrt (E n).T * Real.sqrt (vnorm ((E n).epsV ω) ^ 2 / (E n).T))
      + Real.sqrt (E n).m
        * Real.sqrt ((∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m)) := by
    have hx : ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).fhat
        - ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).yO
        = -(((F n).gPerp (E n) (z n ω) ω - Kp *ᵥ ε) + η) :=
      FeedbackCltAux.fhat_sub_yO (E n) ω _
    rw [hqpd, hx]
    refine (hKp.transpose.2 _).trans (mul_le_mul_of_nonneg_left ?_ hkp0)
    rw [vnorm_neg', ← hgp, ← hεn, ← hηn]
    calc vnorm ((F n).gPerp (E n) (z n ω) ω - Kp *ᵥ ε + η)
        ≤ vnorm ((F n).gPerp (E n) (z n ω) ω - Kp *ᵥ ε) + vnorm η := vnorm_add_le _ _
      _ ≤ vnorm ((F n).gPerp (E n) (z n ω) ω) + vnorm (Kp *ᵥ ε) + vnorm η := by
          gcongr; exact vnorm_sub_le' _ _
      _ ≤ _ := by have := hKp.2 ε; linarith
  -- (iii) combine
  have hA' := QhatAux.dA_real hT hm hd
  have hB' := QhatAux.qperp_real hT hm hqp
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (E n).T / ((E n).m : ℝ) ^ 2)]
  have hqq : vnorm q ≤ vnorm (q - qp) + vnorm qp := by
    have := vnorm_add_le (q - qp) qp
    rwa [sub_add_cancel] at this
  have hmain : ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * |eucSq q - eucSq qp|
      ≤ ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * (vnorm (q - qp) * (vnorm (q - qp) + 2 * vnorm qp)) := by
    refine mul_le_mul_of_nonneg_left ((FeedbackCltTc.abs_eucSq_sub_le q qp).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (vnorm_nonneg _)
  refine hmain.trans ((QhatAux.qhat_real hT hm (vnorm_nonneg _) (vnorm_nonneg _) hA' hB').trans ?_)
  exact le_abs_self _

end QhatPart

/-! ## The core -/

/-- **Leading-direction core** (the proof of Proposition G.2; Steps 1–3 of the proof of
Proposition G.3): under `LeadRates`, the comparison `FeedbackCltConclusion` (the display of
Proposition G.2 and the `o_p(1)` differences) holds between `f̂_⊥` (ridge on `(I − UU')Z_t`) and
`f̂` (ridge on `S_t`) of the frames `F n`, with constants free of `J` except through the
factor `J`. -/
theorem leading_core [IsProbabilityMeasure P] (h : LeadRates P E F z C sigLow sigEps) :
    FeedbackCltConclusion P (leadE E F z) (leadK E F z) sigEps :=
  have hN := h.norms
  have hS := h.small
  have hM := h.meas
  ⟨lead_pivot h hN hS hM, lead_Lhat h hN hS, lead_Bhat h hN hS, lead_sigV2 h hN hS,
    lead_sigI2 h hN hS, lead_Qhat h hN hS hM, lead_fGap h hN hS, lead_yfhat h hN hS⟩

/-! ## Rates for Proposition G.2

The rates for `paper_prop_feedback_clt`: under Assumption 8 (`AssFeedbackClt`) at grid point `u`
(lowrank design, fixed `J`, frame `(D n).frame (E n)`, penalty `zg u`) and the two-sided ratio
condition of case (a) of Theorem I.1 for `f̂_⊥` (`MainCaseAConditions.hratio`, `c ≤ T/m ≤ C`;
Step 1 of the proof of Proposition G.2 uses the resulting bound `m/T = O(1)` in
`‖K_⊥‖_op² = m‖A_⊥‖_op = O_p(1)` and `‖Δ‖_op ≤ ‖G‖_F‖Λ‖_F/(zT) = O_p(1)`), `LeadRates` holds;
the argument follows Step 1 of the proof of Proposition G.2 and Steps 1 and 2 of the proof of
Theorem G.2. Proof (field by field; `hL := hA.lowrank u`):
* `frame`: `LowRankFrameHyp` for `(D n).frame (E n)`: `innov`, `Z_meas`,
  `z_meas`, `z_pos`, `U_orth` from `hL`; `coordH t = U'Z_t + c_t + ∑_{j<t} f_{t−j−1}Θ_j`
  (`U'U = I`), `𝓗_Z`-measurable (`Z_meas`, `c_meas`, `f` from `AssHetInnov`);
  `perp`: `(I − UU')U = 0`;
* `sig2_const`, `T_tendsto`, `z_inv`, `aperp` (`hA.opAperp u`), `Lperp`, `Bperp` directly;
  `ratio` from `hL.ratio` and `hratio`; `J_rate`: `J` fixed, `T → ∞`; `rate1`, `rate2` from
  `hA.rate1 u`, `hA.rate2 u` (`√(J+1)` is a constant);
* `fO` from `hL.a` (`‖f_O‖²/m = a`); `epsT` by conditional Markov (`BigOP.of_condLE`,
  `E[ε² | 𝓗_Z] ≤ C^{1/2}`, as `FeedbackCltTc.evalNoise_bigOP`);
* `lamB`, `gB`: `‖Λ‖_op ≤ ‖Λ‖_F`, `‖G‖_op ≤ ‖G‖_F` (`opBound_frob`) and `lowrank_lam_bigOP`
  (inputs: `Θ` fixed with `∑(1+j)‖Θ_j‖ < ∞`, the response bounds `sum_frob_thTr_le`,
  `sum_frob_thO_le`, `sum_sq_abs_theta_le`;
  `‖Λ^𝓗‖_F²/T`, `‖Λ_O^𝓗‖_F²/m` from `UZ`, `c2`, `UZO`, `cO`, `f4`, `a` and the Young bound
  of the convolution `∑_jΘ_j f_{t−j−1}` (`causalConv_opBound`); `hKLH` = `hL.KLamH`;
  `∑_i‖K_⊥𝚯^{(i)}‖_F²/m ≤ θ̄²𝓛̂_⊥`);
* `chi_rate`, `rho_rate`: `lead_chi_rho_rates` with the same inputs (`J + 1` constant).
-/

section RatesFixedJ


set_option maxHeartbeats 1000000 in
/-- The norm inputs of `LeadRates` for the lowrank design (Step 2 of the proof of Theorem G.2;
Step 1 of the proof of Proposition G.2; the same argument as the first part of `lowrank_inputs`,
LowRankFeedback.lean): `‖Λ‖_F²/T`, `‖G‖_F²/m`,
`‖Λ^𝓗‖_F²/T`, `‖Λ_O^𝓗‖_F²/m` are `O_p(1)`, and the response bounds of `lead_chi_rho_rates`. -/
private lemma fixedJ_lowrank_inputs [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {J : ℕ} {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hL : LowRankHyp P E D z C sigLow) :
    BigOP P (fun n ω => frob (((D n).frame (E n)).Lam (E n) ω) ^ 2 / (E n).T)
      ∧ BigOP P (fun n ω => frob (((D n).frame (E n)).Gmat (E n) (z n ω) ω) ^ 2 / (E n).m)
      ∧ BigOP P (fun n ω => frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 / (E n).T)
      ∧ BigOP P (fun n ω => frob (((D n).frame (E n)).LamHO (E n) ω) ^ 2 / (E n).m)
      ∧ ∃ B : ℝ, ∀ n, ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2 ≤ (E n).T * B
          ∧ ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2 ≤ B
          ∧ ∑ i, (∑ k ∈ Finset.range (E n).m, |((D n).frame (E n)).Θ k i|) ^ 2 ≤ B := by
  have hF := frameHyp hL
  have hi := hL.innov
  obtain ⟨c, hc0, hc⟩ := hL.ratio
  have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hc, hL.T_tendsto.eventually_gt_atTop 0] with n hn hT
    refine ⟨hT, ?_⟩
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
    exact_mod_cast (div_pos_iff_of_pos_right hT').1 (lt_of_lt_of_le hc0 hn)
  have hTr : Tendsto (fun n => ((E n).T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL.T_tendsto
  have hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hTr)
  have hTi' : Tendsto (fun n => 1 / ((E n).T : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hTr
  have hmi : Tendsto (fun n => 1 / ((E n).m : ℝ)) atTop (𝓝 0) := by
    have hmr : Tendsto (fun n => ((E n).m : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hTr.const_mul_atTop hc0)
      filter_upwards [hc, hpos] with n hn hp
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hp.1
      rw [le_div_iff₀ hT'] at hn
      linarith
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hmr
  -- the responses
  obtain ⟨θb, θb1, hθb0, hθb10, hcoord, hsq, hlag, -⟩ := theta_facts ((D 0).Θ) hL.Θ_summable
  have hΘ : ∀ n k, (D n).Θ k = (D 0).Θ k := hL.Θ_fixed
  have hopTr : ∀ n i, OpBound (((D n).frame (E n)).thTr (E n) i) θb := fun n i =>
    (causalConv_opBound _ 0 (E n).T (E n).T).mono (by
      simp only [LowRankDesign.frame, hΘ n]; exact hcoord _ i)
  have hopO : ∀ n i, OpBound (((D n).frame (E n)).thO (E n) i) θb := fun n i =>
    (causalConv_opBound _ (E n).T (E n).m (E n).T).mono (by
      simp only [LowRankDesign.frame, hΘ n]; exact hcoord _ i)
  have hopOO : ∀ n i, OpBound (((D n).frame (E n)).thOO (E n) i) θb := fun n i =>
    (causalConv_opBound _ 0 (E n).m (E n).m).mono (by
      simp only [LowRankDesign.frame, hΘ n]; exact hcoord _ i)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  -- `∑ᵢ‖𝚯^{(i)}‖_F² ≤ Tθ̄²` etc.
  have hcol : ∀ n N, ∑ i : Fin J, ∑ k ∈ Finset.range N, ((D n).Θ k i) ^ 2 ≤ θb ^ 2 := by
    intro n N
    rw [Finset.sum_comm]
    simp only [hΘ n, ← vnorm_sq_eq_sum]
    exact hsq N
  have hcolLag : ∀ n N, ∑ i : Fin J, ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((D n).Θ k i) ^ 2
      ≤ θb1 * θb := by
    intro n N
    rw [Finset.sum_comm]
    simp only [hΘ n, ← Finset.mul_sum, ← vnorm_sq_eq_sum]
    exact hlag N
  set B := θb ^ 2 + θb1 * θb with hBdef
  have hθ : ∃ B' : ℝ, ∀ n, ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2 ≤ (E n).T * B'
      ∧ ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2 ≤ (E n).m * B'
      ∧ ∑ i, frob (((D n).frame (E n)).thOO (E n) i) ^ 2 ≤ (E n).m * B' := by
    refine ⟨B, fun n => ⟨?_, ?_, ?_⟩⟩
    · calc ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2
          ≤ ∑ i : Fin J, ((E n).T : ℝ) * ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 :=
            Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ 0 _ _
        _ = (E n).T * ∑ i : Fin J, ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (E n).T * B := mul_le_mul_of_nonneg_left ((hcol n _).trans (by
            rw [hBdef]; nlinarith [mul_nonneg hθb10 hθb0])) (Nat.cast_nonneg _)
    · rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
      · have : IsEmpty (Fin (E n).m) := by rw [h0]; infer_instance
        simp [frob, h0]
      · have hm1 : (1 : ℝ) ≤ (E n).m := by exact_mod_cast h0
        calc ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2
            ≤ ∑ i : Fin J, ∑ k ∈ Finset.range ((E n).T + (E n).m),
                ((k : ℝ) + 1) * ((D n).Θ k i) ^ 2 :=
              Finset.sum_le_sum fun i _ => causalConv_frob_sq_le_lag _ _ _
          _ ≤ θb1 * θb := hcolLag n _
          _ ≤ 1 * B := by rw [hBdef]; nlinarith [sq_nonneg θb]
          _ ≤ (E n).m * B := mul_le_mul_of_nonneg_right hm1 (by positivity)
    · calc ∑ i, frob (((D n).frame (E n)).thOO (E n) i) ^ 2
          ≤ ∑ i : Fin J, ((E n).m : ℝ) * ∑ k ∈ Finset.range (0 + (E n).m), ((D n).Θ k i) ^ 2 :=
            Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ 0 _ _
        _ = (E n).m * ∑ i : Fin J, ∑ k ∈ Finset.range (0 + (E n).m), ((D n).Θ k i) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (E n).m * B := mul_le_mul_of_nonneg_left ((hcol n _).trans (by
            rw [hBdef]; nlinarith [mul_nonneg hθb10 hθb0])) (Nat.cast_nonneg _)
  -- `‖𝚯^{(i)} v‖ ≤ θ̄‖v‖` summed over `i`
  have hsumop : ∀ {a b : ℕ} (M : Fin J → Matrix (Fin a) (Fin b) ℝ), (∀ i, OpBound (M i) θb) →
      ∀ v, ∑ i, vnorm (M i *ᵥ v) ^ 2 ≤ J * θb ^ 2 * vnorm v ^ 2 := by
    intro a b M hM v
    calc ∑ i, vnorm (M i *ᵥ v) ^ 2 ≤ ∑ _i : Fin J, θb ^ 2 * vnorm v ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nonneg _) ((hM i).2 v) 2
      _ = J * θb ^ 2 * vnorm v ^ 2 := by simp [Finset.sum_const]; ring
  have hfT : BigOP P (fun n ω => vnorm ((E n).fV ω) ^ 2 / (E n).T) :=
    BigOP.of_abs_le_ev hL.f4.sqrt (Eventually.of_forall fun n ω => by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
      exact (vnorm_sq_div_le _).trans (le_abs_self _))
  have hLH : BigOP P (fun n ω => frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 / (E n).T) := by
    have hY := ((BigOP.const_mul 3 hL.UZ).add (BigOP.const_mul 3 hL.c2)).add
      (BigOP.const_mul (3 * J * θb ^ 2) hfT)
    refine BigOP.of_abs_le_ev hY (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    have h3 := frob_sq_le3 (((D n).frame (E n)).LamH (E n) ω)
      (fun s => (D n).Uᵀ *ᵥ (D n).Z s ω) (fun s => (D n).c s ω)
      (fun i => ((D n).frame (E n)).thTr (E n) i *ᵥ (E n).fV ω)
      (fun s i => LamH_design (D n) (E n) (hL.U_orth n) ω s i)
    have h4 := hsumop _ (hopTr n) ((E n).fV ω)
    calc frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 / (E n).T
        ≤ (3 * ∑ s : Fin (E n).T, vnorm ((D n).Uᵀ *ᵥ (D n).Z s ω) ^ 2
          + 3 * ∑ s : Fin (E n).T, vnorm ((D n).c s ω) ^ 2
          + 3 * (J * θb ^ 2 * vnorm ((E n).fV ω) ^ 2)) / (E n).T :=
          div_le_div_of_nonneg_right (h3.trans (by linarith)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hLHO : BigOP P (fun n ω => frob (((D n).frame (E n)).LamHO (E n) ω) ^ 2 / (E n).m) := by
    have hY := (((BigOP.const_mul 4 hL.UZO).add (BigOP.const_mul 4 hL.cO)).add
      (BigOP.const_mul (4 * J * θb ^ 2 / c) hfT)).add (BigOP.const_mul (4 * J * θb ^ 2) hL.a)
    refine BigOP.of_abs_le_ev hY ?_
    filter_upwards [hc, hpos] with n hn hp ω
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hp.1
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hp.2
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    have h4 := frob_sq_le4 (((D n).frame (E n)).LamHO (E n) ω)
      (fun t => (D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) (fun t => (D n).c ((E n).T + t) ω)
      (fun i => ((D n).frame (E n)).thO (E n) i *ᵥ (E n).fV ω)
      (fun i => ((D n).frame (E n)).thOO (E n) i *ᵥ (E n).fOV ω)
      (fun t i => LamHO_design (D n) (E n) (hL.U_orth n) ω t i)
    have h5 := hsumop _ (hopO n) ((E n).fV ω)
    have h6 := hsumop _ (hopOO n) ((E n).fOV ω)
    have ha : ((E n).sample ω).a = vnorm ((E n).fOV ω) ^ 2 / (E n).m := by
      rw [vnorm_sq]; simp only [Sample.a, avgO, Experiment.sample, Experiment.fOV, dotProduct, sq]
    have hTm : vnorm ((E n).fV ω) ^ 2 / (E n).m ≤ vnorm ((E n).fV ω) ^ 2 / (E n).T / c := by
      rw [div_div, div_le_div_iff₀ hm' (mul_pos hT' hc0)]
      rw [le_div_iff₀ hT'] at hn
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    rw [ha]
    calc frob (((D n).frame (E n)).LamHO (E n) ω) ^ 2 / (E n).m
        ≤ (4 * ∑ t : Fin (E n).m, vnorm ((D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) ^ 2
          + 4 * ∑ t : Fin (E n).m, vnorm ((D n).c ((E n).T + t) ω) ^ 2
          + 4 * (J * θb ^ 2 * vnorm ((E n).fV ω) ^ 2)
          + 4 * (J * θb ^ 2 * vnorm ((E n).fOV ω) ^ 2)) / (E n).m :=
          div_le_div_of_nonneg_right (h4.trans (by linarith)) (Nat.cast_nonneg _)
      _ = 4 * ((∑ t : Fin (E n).m, vnorm ((D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) ^ 2) / (E n).m)
          + 4 * ((∑ t : Fin (E n).m, vnorm ((D n).c ((E n).T + t) ω) ^ 2) / (E n).m)
          + 4 * J * θb ^ 2 * (vnorm ((E n).fV ω) ^ 2 / (E n).m)
          + 4 * J * θb ^ 2 * (vnorm ((E n).fOV ω) ^ 2 / (E n).m) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hTm (by positivity : (0 : ℝ) ≤ 4 * J * θb ^ 2)
          have e : 4 * J * θb ^ 2 / c * (vnorm ((E n).fV ω) ^ 2 / (E n).T)
              = 4 * J * θb ^ 2 * (vnorm ((E n).fV ω) ^ 2 / (E n).T / c) := by ring
          linarith
  have hKθ : BigOP P (fun n ω => (∑ i, frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω
      * ((D n).frame (E n)).thTr (E n) i) ^ 2) / (E n).m) := by
    refine BigOP.of_abs_le_ev (BigOP.const_mul (J * θb ^ 2) hL.Lperp)
      (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    rw [lhat_eq]
    calc (∑ i, frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω
          * ((D n).frame (E n)).thTr (E n) i) ^ 2) / (E n).m
        ≤ (∑ _i : Fin J, θb ^ 2 * frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω) ^ 2)
          / (E n).m := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          rw [mul_comm (θb ^ 2), ← mul_pow]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (frob_mul_le_right _ (hopTr n i)) 2
      _ = _ := by simp [Finset.sum_const]; ring
  obtain ⟨hLam, hLamO, hGm⟩ := lowrank_lam_bigOP (P := P) hF hL.C_bigOP hθ hLH hLHO hL.KLamH hKθ
  refine ⟨hLam, hGm, hLH, hLHO, θb ^ 2 + θb1 * θb + J * θb ^ 2, fun n => ⟨?_, ?_, ?_⟩⟩
  · calc ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2
        ≤ ∑ i : Fin J, ((E n).T : ℝ) * ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 :=
          Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ 0 _ _
      _ = (E n).T * ∑ i : Fin J, ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (E n).T * (θb ^ 2 + θb1 * θb + J * θb ^ 2) :=
          mul_le_mul_of_nonneg_left ((hcol n _).trans (by
            nlinarith [mul_nonneg hθb10 hθb0, mul_nonneg hJ0 (sq_nonneg θb)])) (Nat.cast_nonneg _)
  · calc ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2
        ≤ ∑ i : Fin J, ∑ k ∈ Finset.range ((E n).T + (E n).m),
            ((k : ℝ) + 1) * ((D n).Θ k i) ^ 2 :=
          Finset.sum_le_sum fun i _ => causalConv_frob_sq_le_lag _ _ _
      _ ≤ θb1 * θb := hcolLag n _
      _ ≤ _ := by nlinarith [sq_nonneg θb, mul_nonneg hJ0 (sq_nonneg θb)]
  · calc ∑ i, (∑ k ∈ Finset.range (E n).m, |((D n).frame (E n)).Θ k i|) ^ 2
        ≤ ∑ _i : Fin J, θb ^ 2 := Finset.sum_le_sum fun i _ => by
          simp only [LowRankDesign.frame, hΘ n]
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hcoord _ i) 2
      _ = J * θb ^ 2 := by simp
      _ ≤ _ := by nlinarith [sq_nonneg θb, mul_nonneg hθb10 hθb0]

/-- `‖M‖_F = (‖M‖_F²/a)^{1/2}·√a` for an `a`-row matrix (both sides `0` when `a = 0`). -/
private lemma fixedJ_frob_eq_sqrt {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    frob M = Real.sqrt (frob M ^ 2 / a) * Real.sqrt a := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp [frob]
  · have ha : (a : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [← Real.sqrt_mul (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)), div_mul_cancel₀ _ ha,
      Real.sqrt_sq (frob_nonneg _)]

omit mΩ in
/-- `a = ‖f_O‖²/m`. -/
private lemma fixedJ_a_eq (E : Experiment Ω) (ω : Ω) :
    (E.sample ω).a = vnorm (E.fOV ω) ^ 2 / E.m := by
  rw [vnorm_sq]; simp only [Sample.a, avgO, Experiment.sample, Experiment.fOV, dotProduct, sq]

/-- **Rates for Proposition G.2** (Step 1 of its proof): Assumption 8 (`AssFeedbackClt`) at grid
point `u` and the ratio condition of case (a) of Theorem I.1 for `f̂_⊥` give `LeadRates` for the
lowrank frames at `zg u`. -/
theorem leadRates_feedbackClt {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} {J : ℕ} (D : (n : ℕ) → LowRankDesign Ω (Pd n) J)
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hA : AssFeedbackClt P E D zg C sigLow sigEps) (u : ι)
    (hratio : ∃ c C' : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((E n).T : ℝ) / (E n).m ∧ ((E n).T : ℝ) / (E n).m ≤ C') :
    LeadRates P E (J := fun _ => J) (fun n => (D n).frame (E n)) (zg u) C sigLow sigEps := by
  have hL := hA.lowrank u
  have hF := frameHyp hL
  obtain ⟨hLam, hGm, hLH, hLHO, hθ⟩ := fixedJ_lowrank_inputs hL
  have hTr : Tendsto (fun n => ((E n).T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL.T_tendsto
  have hLH' : BigOP P (fun n ω =>
      frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 / ((E n).T * ((J : ℝ) + 1))) :=
    BigOP.of_abs_le_ev (BigOP.const_mul (1 / ((J : ℝ) + 1)) hLH)
      (Eventually.of_forall fun n ω => le_of_eq (by congr 1; rw [← div_div]; ring))
  have hLHO' : BigOP P (fun n ω =>
      frob (((D n).frame (E n)).LamHO (E n) ω) ^ 2 / ((E n).m * ((J : ℝ) + 1))) :=
    BigOP.of_abs_le_ev (BigOP.const_mul (1 / ((J : ℝ) + 1)) hLHO)
      (Eventually.of_forall fun n ω => le_of_eq (by congr 1; rw [← div_div]; ring))
  have hrates := lead_chi_rho_rates (J := fun _ => J) (F := fun n => (D n).frame (E n))
    hF hL.C_bigOP hL.ratio (hA.opAperp u) hL.Lperp hLH' hLHO' hθ
  refine
    { frame := hF
      sig2_const := hA.sig2_const
      T_tendsto := hL.T_tendsto
      ratio := ?_
      J_rate := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hTr)
      z_inv := hL.z_inv
      lamB := ⟨fun n ω => Real.sqrt (frob (((D n).frame (E n)).Lam (E n) ω) ^ 2 / (E n).T),
        hLam.sqrt, fun n ω => (opBound_frob _).mono (le_of_eq (fixedJ_frob_eq_sqrt _))⟩
      gB := ⟨fun n ω => Real.sqrt (frob (((D n).frame (E n)).Gmat (E n) (zg u n ω) ω) ^ 2
          / (E n).m), hGm.sqrt, fun n ω => (opBound_frob _).mono (le_of_eq (fixedJ_frob_eq_sqrt _))⟩
      aperp := hA.opAperp u
      Lperp := hL.Lperp
      Bperp := hL.Bperp
      fO := BigOP.of_abs_le_ev hL.a
        (Eventually.of_forall fun n ω => le_of_eq (by rw [fixedJ_a_eq]))
      epsT := bigOP_eps_sq hL.innov hL.C_bigOP
      chi_rate := hrates.1
      rho_rate := hrates.2
      rate1 := (hA.rate1 u).const_mul _
      rate2 := hA.rate2 u }
  obtain ⟨c, hc0, hc⟩ := hL.ratio
  obtain ⟨c2, C', hc2, h2⟩ := hratio
  refine ⟨c, 1 / c2, hc0, ?_⟩
  filter_upwards [hc, h2] with n hn hn2
  refine ⟨hn, ?_⟩
  have hT : (0 : ℝ) < (E n).T := by
    rcases (Nat.cast_nonneg (E n).T : (0 : ℝ) ≤ (E n).T).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hn; linarith
  have hm : (0 : ℝ) < (E n).m := (div_pos_iff_of_pos_right hT).1 (lt_of_lt_of_le hc0 hn)
  rw [div_le_div_iff₀ hT hc2, one_mul]
  rw [le_div_iff₀ hm] at hn2
  linarith [hn2.1]

end RatesFixedJ

/-! ## Rates for Proposition G.3

The rates for `feedbackCltTc_leading`: under Assumption 9 (`AssFeedbackCltTc`) at grid point
`u` (general design, `J = J_n`, frame `(D n).frameJ (E n) (UJ n)` of `S^J = Z + FΠ_J`, penalty
`zg u`) and the two-sided ratio condition of case (a) of Theorem I.1 for `f̂_⊥`, `LeadRates`
holds; the argument follows Steps 1 and 2 of the proof of Proposition G.3. `frame` and `frameJ`
share `Z`, `U`, `Θ`, hence `K_⊥, H_⊥, A_⊥, γ_H, γ_A, g_⊥` (definitional), and
`U'S^J_t = U'S_t` (`frameJ_coord`), so `Λ, Λ_O, G, M_Λ, ψ_f, Υ, ι` agree (`frame_Lam_eq`,
`frame_Gmat_eq`, `frame_psiF_eq`, …, GeneralFeedback.lean); `rate1`, `rate2` of
`AssFeedbackCltTc` (stated for `frame`) transfer.
Proof (field by field; `hG := hA.general u`, `sb` from `general_step1_norms_of_bounded_ratio hG`):
* `frame`: `general_frameJ_hyp_of_bounded_ratio hG n (UJ n) (hA.frame n)`;
* `sig2_const`, `T_tendsto`, `z_inv` directly; `ratio` from `hG.ratio` and `hratio`;
  `J_rate` from `hA.J_rate` and `T → ∞`;
* `lamB`, `gB`: `‖Λ‖ ≤ ‖S‖`, `‖G‖ ≤ ‖S_O‖ + ‖K_⊥‖‖S‖` (Step 1 of the proof of
  Proposition G.3; `lam_bound`, `gmat_bound`);
* `aperp`, `Lperp`: `ridgeKernel_A_bounds` on `(I − UU')Z` with `‖Z⊥_O‖_op ≤ ‖Z_O‖_op ≤ sb√m`
  and `P/T = O(1)` (`hG.PT`); `Bperp`: `‖g_⊥‖² ≤ 2(‖f_O‖² + ‖K_⊥‖²‖f‖²)`; `fO`, `epsT` from
  `general_step1_norms_of_bounded_ratio` and `FeedbackCltTc.disc_norms`;
* `rate1`: `√(J+1)x ≤ 2√J·x` for the `J`-vectors' norms (`x = 0` when `J = 0`:
  `FeedbackCltTc.vnorm_le_sqrt_mul`, `vnorm_fin_zero`), and the frame rewrite; `rate2`: frame
  rewrite;
* `chi_rate`, `rho_rate`: `lead_chi_rho_rates` with `Λ^𝓗 = ZU_J` (`frameJ_LamH`,
  `frameJ_LamHO`: `‖Λ^𝓗‖_F² ≤ J‖Z‖_op² ≤ J sb²T`), `Θ_k = U_J'φ_k` (`‖Θ_k‖ ≤ ‖φ_k‖`), and
  `φ̄` (`hA.phibar`): `∑‖Θ_k‖² ≤ φ̄²`, `∑(1+k)‖Θ_k‖² ≤ φ̄²`, `∑‖Θ_k‖ ≤ φ̄`.
-/

section RatesTc

namespace TcAux

/-! Helpers: deterministic bounds for one design `Dg`, one experiment `Ex` and one orthonormal
frame `U` (`U'U = I`), with a single constant `s ≥ 0` from Step 1 of the proof of
Proposition G.3 (`‖S‖, ‖Z‖ ≤ s√T`, `‖S_O‖, ‖Z_O‖ ≤ s√m`, `‖f‖² ≤ sT`, `‖f_O‖² ≤ sm`). -/

/-- Partial sums under `φ̄` (Assumption 9; Step 1 of the proof of Proposition G.3): for
`x_k ≥ 0` with `∑(1 + k)x_k ≤ B`,
`∑_{k<N} x_k ≤ B` and `∑_{k<N} (k + 1)x_k² ≤ B²`. -/
theorem phibar_sums {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {B : ℝ}
    (hs : Summable (fun j : ℕ => (1 + (j : ℝ)) * x j))
    (hB : ∑' j : ℕ, (1 + (j : ℝ)) * x j ≤ B) (N : ℕ) :
    ∑ k ∈ Finset.range N, x k ≤ B
      ∧ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * x k ^ 2 ≤ B ^ 2 := by
  have hy : ∀ k : ℕ, 0 ≤ (1 + (k : ℝ)) * x k := fun k => mul_nonneg (by positivity) (hx k)
  have hS : ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k ≤ B :=
    (hs.sum_le_tsum _ (fun i _ => hy i)).trans hB
  have hS0 : 0 ≤ ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k :=
    Finset.sum_nonneg fun k _ => hy k
  constructor
  · refine le_trans (Finset.sum_le_sum fun k _ => ?_) hS
    have h1 := hx k
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · calc ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * x k ^ 2
        ≤ ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k
            * ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k :=
          Finset.sum_le_sum fun k hk => by
            have h1 : (1 + (k : ℝ)) * x k ≤ ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k :=
              Finset.single_le_sum (fun i _ => hy i) hk
            have h2 := hx k
            have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have h4 : ((k : ℝ) + 1) * x k ^ 2 ≤ (1 + (k : ℝ)) * x k * ((1 + (k : ℝ)) * x k) := by
              nlinarith [mul_nonneg h3 (sq_nonneg (x k)), mul_nonneg (mul_nonneg h3 h3) (sq_nonneg (x k))]
            exact h4.trans (mul_le_mul_of_nonneg_left h1 (hy k))
      _ = (∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k)
            * ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * x k := by rw [Finset.sum_mul]
      _ ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hS hS hS0 (hS0.trans hS)

/-- The response bounds `hθ` of `lead_chi_rho_rates` for the frame of `S^J` (Step 1 of the proof
of Proposition G.3): `Θ_k = U'φ_k`, `‖Θ_k‖ ≤ ‖φ_k‖`, and `φ̄ ≤ B` give `∑_i‖𝚯^{(i)}‖_F² ≤ TB²`,
`∑_i‖𝚯_O^{(i)}‖_F² ≤ B²` (counting bound), `∑_i(∑_{k<m}|Θ_{k,i}|)² ≤ B²` (Minkowski). -/
theorem theta_bounds {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) {B : ℝ}
    (hs : Summable (fun j : ℕ => (1 + (j : ℝ)) * vnorm (Dg.φ j)))
    (hB : ∑' j : ℕ, (1 + (j : ℝ)) * vnorm (Dg.φ j) ≤ B) :
    ∑ i, frob ((Dg.frameJ Ex U).thTr Ex i) ^ 2 ≤ Ex.T * B ^ 2
      ∧ ∑ i, frob ((Dg.frameJ Ex U).thO Ex i) ^ 2 ≤ B ^ 2
      ∧ ∑ i, (∑ k ∈ Finset.range Ex.m, |(Dg.frameJ Ex U).Θ k i|) ^ 2 ≤ B ^ 2 := by
  have hΘ : ∀ k, vnorm ((Dg.frameJ Ex U).Θ k) ≤ vnorm (Dg.φ k) := fun k => by
    have h := (opBound_orthonormal hU).transpose.2 (Dg.φ k)
    rw [one_mul] at h
    exact h
  have hΘ2 : ∀ k, vnorm ((Dg.frameJ Ex U).Θ k) ^ 2 ≤ vnorm (Dg.φ k) ^ 2 := fun k =>
    pow_le_pow_left₀ (vnorm_nonneg _) (hΘ k) 2
  have hsum := phibar_sums (x := fun k => vnorm (Dg.φ k)) (fun k => vnorm_nonneg (Dg.φ k)) hs hB
  refine ⟨?_, ?_, ?_⟩
  · refine (sum_frob_thTr_le (Dg.frameJ Ex U) Ex).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hsum Ex.T).2
    have h1 := hΘ2 k
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 := sq_nonneg (vnorm (Dg.φ k))
    nlinarith
  · refine (sum_frob_thO_le (Dg.frameJ Ex U) Ex).trans ?_
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hsum (Ex.T + Ex.m)).2
    exact mul_le_mul_of_nonneg_left (hΘ2 k) (by positivity)
  · refine (sum_sq_abs_theta_le (Dg.frameJ Ex U) Ex.m).trans ?_
    have h0 : 0 ≤ ∑ k ∈ Finset.range Ex.m, vnorm ((Dg.frameJ Ex U).Θ k) :=
      Finset.sum_nonneg fun k _ => vnorm_nonneg _
    have h1 : ∑ k ∈ Finset.range Ex.m, vnorm ((Dg.frameJ Ex U).Θ k) ≤ B :=
      (Finset.sum_le_sum fun k _ => hΘ k).trans (hsum Ex.m).1
    exact pow_le_pow_left₀ h0 h1 2

/-- `‖Λ‖_op ≤ ‖S‖_op` (Step 1 of the proof of Proposition G.3: `Λ = S^JU_J = SU_J`). -/
theorem lam_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {s : ℝ}
    (bS : OpBound (sigTrain (fun t => Dg.sig Ex t ω) Ex.T) (s * Real.sqrt Ex.T)) :
    OpBound ((Dg.frameJ Ex U).Lam Ex ω) (s * Real.sqrt Ex.T) := by
  rw [frameJ_Lam Dg Ex ω hU]
  exact (bS.mul (opBound_orthonormal hU)).mono (le_of_eq (mul_one _))

/-- `‖Λ_O‖_op ≤ ‖S_O‖_op`. -/
theorem lamO_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {s : ℝ}
    (bSO : OpBound (sigEval (fun t => Dg.sig Ex t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m)) :
    OpBound ((Dg.frameJ Ex U).LamO Ex ω) (s * Real.sqrt Ex.m) := by
  rw [frameJ_LamO Dg Ex ω hU]
  exact (bSO.mul (opBound_orthonormal hU)).mono (le_of_eq (mul_one _))

omit mΩ in
/-- `‖K_⊥‖_op ≤ (s/√z)√m/√T` (ridge weights on `(I − UU')Z`, `‖(I − UU')Z_O‖ ≤ ‖Z_O‖`). -/
theorem kperp_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {z s : ℝ} (hz : 0 < z)
    (hs : 0 ≤ s) (bZO : OpBound (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m)) :
    OpBound ((Dg.frameJ Ex U).Kperp Ex z ω) (s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T) :=
  FeedbackCltTc.ridgeKernel_opBound' _ hz hs _ _ (FeedbackCltTc.opBound_sigEval_proj hU bZO)

theorem sqrt_div_mul_le (a b : ℝ) : Real.sqrt a / Real.sqrt b * Real.sqrt b ≤ Real.sqrt a := by
  by_cases h : Real.sqrt b = 0
  · rw [h, div_zero, zero_mul]; exact Real.sqrt_nonneg _
  · rw [div_mul_cancel₀ _ h]

/-- `T((s/√z)√m/√T)² ≤ (s²/z)m`. -/
theorem k_sq_le (s : ℝ) {z : ℝ} (hz : 0 < z) (T m : ℕ) :
    (T : ℝ) * (s / Real.sqrt z * Real.sqrt m / Real.sqrt T) ^ 2 ≤ s ^ 2 / z * m := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    rw [Nat.cast_zero, zero_mul]
    positivity
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hT'.le]
    apply le_of_eq
    field_simp

/-- `‖G‖_op ≤ ‖S_O‖_op + ‖K_⊥‖_op‖S‖_op ≤ s(1 + s/√z)√m` (Step 1 of the proof of
Proposition G.3). -/
theorem gmat_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {z s : ℝ} (hz : 0 < z)
    (hs : 0 ≤ s) (bS : OpBound (sigTrain (fun t => Dg.sig Ex t ω) Ex.T) (s * Real.sqrt Ex.T))
    (bSO : OpBound (sigEval (fun t => Dg.sig Ex t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m))
    (bZO : OpBound (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m)) :
    OpBound ((Dg.frameJ Ex U).Gmat Ex z ω) (s * (1 + s * (1 / Real.sqrt z)) * Real.sqrt Ex.m) := by
  have hL := lam_bound Dg Ex hU ω bS
  have hLO := lamO_bound Dg Ex hU ω bSO
  have hK := kperp_bound Dg Ex hU ω hz hs bZO
  have h : OpBound ((Dg.frameJ Ex U).LamO Ex ω
      - (Dg.frameJ Ex U).Kperp Ex z ω * (Dg.frameJ Ex U).Lam Ex ω)
      (s * Real.sqrt Ex.m
        + s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T * (s * Real.sqrt Ex.T)) :=
    opBound_sub' hLO (hK.mul hL)
  have hk := sqrt_div_mul_le (Ex.m : ℝ) (Ex.T : ℝ)
  have hsz : 0 ≤ s / Real.sqrt z * s := by positivity
  refine h.mono ?_
  calc s * Real.sqrt Ex.m
        + s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T * (s * Real.sqrt Ex.T)
      = s * Real.sqrt Ex.m
        + s / Real.sqrt z * s * (Real.sqrt Ex.m / Real.sqrt Ex.T * Real.sqrt Ex.T) := by ring
    _ ≤ s * Real.sqrt Ex.m + s / Real.sqrt z * s * Real.sqrt Ex.m := by
        have := mul_le_mul_of_nonneg_left hk hsz
        linarith
    _ = s * (1 + s * (1 / Real.sqrt z)) * Real.sqrt Ex.m := by ring

omit mΩ in
/-- `T‖A_⊥‖_op ≤ s²/z` (Step 1 of the proof of Proposition G.3; `ridgeKernel_A_bounds` in
operator form). -/
theorem aperp_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {z s : ℝ} (hz : 0 < z)
    (hs : 0 ≤ s) (bZO : OpBound (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m)) :
    |(Ex.T : ℝ) * opNorm ((Dg.frameJ Ex U).Aperp Ex z ω)| ≤ s * s * (1 / z) := by
  have hK := kperp_bound Dg Ex hU ω hz hs bZO
  have h2 := k_sq_le s hz Ex.T Ex.m
  have hA : OpBound ((Dg.frameJ Ex U).Aperp Ex z ω)
      (|1 / (Ex.m : ℝ)| * (s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T
        * (s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T))) :=
    (hK.transpose.mul hK).smul _
  have h1 := opNorm_le_of_opBound hA
  have hT0 : (0 : ℝ) ≤ Ex.T := Nat.cast_nonneg _
  have hn0 : 0 ≤ opNorm ((Dg.frameJ Ex U).Aperp Ex z ω) := norm_nonneg _
  rw [abs_of_nonneg (mul_nonneg hT0 hn0)]
  refine (mul_le_mul_of_nonneg_left h1 hT0).trans ?_
  set k := s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T
  rcases Nat.eq_zero_or_pos Ex.m with hm | hm
  · have : (Ex.m : ℝ) = 0 := by exact_mod_cast hm
    rw [this, div_zero, abs_zero, zero_mul, mul_zero]
    positivity
  · have hm' : (0 : ℝ) < Ex.m := by exact_mod_cast hm
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / Ex.m)]
    calc (Ex.T : ℝ) * (1 / Ex.m * (k * k)) = 1 / Ex.m * (Ex.T * k ^ 2) := by ring
      _ ≤ 1 / Ex.m * (s ^ 2 / z * Ex.m) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = s * s * (1 / z) := by field_simp

omit mΩ in
/-- `𝓑̂ = ‖f_O − Kf‖²/m` for the sample with weights `K`. -/
theorem bhat_eq (Ex : Experiment Ω) (K : Ω → Matrix (Fin Ex.m) (Fin Ex.T) ℝ) (ω : Ω) :
    (Ex.sampleK K ω).Bhat = vnorm (Ex.fOV ω - K ω *ᵥ Ex.fV ω) ^ 2 / Ex.m := by
  rw [vnorm_sq]
  simp only [Sample.Bhat, avgO, Experiment.sampleK, Sample.fs, Experiment.fOV,
    dotProduct, Pi.sub_apply, sq]
  rfl

omit mΩ in
/-- `𝓛̂_⊥ ≤ ‖K_⊥‖_F²/m ≤ T‖K_⊥‖_op²/m ≤ s²/z` (Step 1 of the proof of Proposition G.3). -/
theorem lperp_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {z : Ω → ℝ} {s : ℝ}
    (hz : 0 < z ω) (hs : 0 ≤ s)
    (bZO : OpBound (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m)) :
    |(Ex.sampleK (fun ω' => (Dg.frameJ Ex U).Kperp Ex (z ω') ω') ω).Lhat|
      ≤ s * s * (1 / z ω) := by
  have hK := kperp_bound Dg Ex hU ω hz hs bZO
  have h2 := k_sq_le s hz Ex.T Ex.m
  have hF := frob_sq_le_of_opBound hK
  rw [lhat_eq]
  have hm0 : (0 : ℝ) ≤ Ex.m := Nat.cast_nonneg _
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  rcases Nat.eq_zero_or_pos Ex.m with hm | hm
  · have : (Ex.m : ℝ) = 0 := by exact_mod_cast hm
    rw [this, div_zero, zero_mul]
    positivity
  · have hm' : (0 : ℝ) < Ex.m := by exact_mod_cast hm
    calc 1 / (Ex.m : ℝ) * frob ((Dg.frameJ Ex U).Kperp Ex (z ω) ω) ^ 2
        ≤ 1 / Ex.m * (Ex.T * (s / Real.sqrt (z ω) * Real.sqrt Ex.m / Real.sqrt Ex.T) ^ 2) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ ≤ 1 / Ex.m * (s ^ 2 / z ω * Ex.m) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = s * s * (1 / z ω) := by field_simp

/-- Real arithmetic of the `𝓑̂_⊥` bound: `v ≤ a + kb`, `a² ≤ sm`, `b² ≤ sT`, `Tk² ≤ (s²/z)m`
give `v²/m ≤ 2s + 2s³/z`. -/
theorem bhat_arith {v a b k s z T m : ℝ} (hs : 0 ≤ s) (hz : 0 < z) (hm : 0 ≤ m) (hv0 : 0 ≤ v)
    (hv : v ≤ a + k * b) (ha : a ^ 2 ≤ s * m) (hb : b ^ 2 ≤ s * T)
    (hk : T * k ^ 2 ≤ s ^ 2 / z * m) :
    |v ^ 2 / m| ≤ 2 * s + 2 * (s * s * s * (1 / z)) := by
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hm)]
  have hv2 := pow_le_pow_left₀ hv0 hv 2
  have hsq : v ^ 2 ≤ 2 * a ^ 2 + 2 * (k ^ 2 * b ^ 2) := by
    nlinarith [sq_nonneg (a - k * b)]
  have h3 : k ^ 2 * b ^ 2 ≤ k ^ 2 * (s * T) := mul_le_mul_of_nonneg_left hb (sq_nonneg k)
  have h4 : s * (T * k ^ 2) ≤ s * (s ^ 2 / z * m) := mul_le_mul_of_nonneg_left hk hs
  rcases hm.eq_or_lt with hm0 | hm0
  · rw [← hm0, div_zero]
    positivity
  · rw [div_le_iff₀ hm0]
    have e1 : k ^ 2 * (s * T) = s * (T * k ^ 2) := by ring
    have e2 : (2 * s + 2 * (s * s * s * (1 / z))) * m
        = 2 * (s * m) + 2 * (s * (s ^ 2 / z * m)) := by ring
    rw [e2]
    linarith

omit mΩ in
/-- `𝓑̂ ≤ 2s + 2s³/z` for any weights `K` with `‖K‖_op ≤ (s/√z)√m/√T`. -/
theorem bhat_le_of_opBound (Ex : Experiment Ω) (K : Ω → Matrix (Fin Ex.m) (Fin Ex.T) ℝ) (ω : Ω)
    {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s)
    (hK : OpBound (K ω) (s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T))
    (bf : vnorm (Ex.fV ω) ^ 2 ≤ s * Ex.T) (bfO : vnorm (Ex.fOV ω) ^ 2 ≤ s * Ex.m) :
    |(Ex.sampleK K ω).Bhat| ≤ 2 * s + 2 * (s * s * s * (1 / z)) := by
  rw [bhat_eq]
  have hv1 : vnorm (Ex.fOV ω - K ω *ᵥ Ex.fV ω) ≤ vnorm (Ex.fOV ω) + vnorm (K ω *ᵥ Ex.fV ω) :=
    vnorm_sub_le' _ _
  have hv2 : vnorm (K ω *ᵥ Ex.fV ω)
      ≤ s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T * vnorm (Ex.fV ω) := hK.2 _
  have hv : vnorm (Ex.fOV ω - K ω *ᵥ Ex.fV ω)
      ≤ vnorm (Ex.fOV ω) + s / Real.sqrt z * Real.sqrt Ex.m / Real.sqrt Ex.T * vnorm (Ex.fV ω) := by
    linarith
  have hm0 : (0 : ℝ) ≤ (Ex.m : ℝ) := Nat.cast_nonneg _
  exact bhat_arith hs hz hm0 (vnorm_nonneg _) hv bfO bf (k_sq_le s hz Ex.T Ex.m)

omit mΩ in
/-- `𝓑̂_⊥ = ‖g_⊥‖²/m ≤ 2(‖f_O‖² + ‖K_⊥‖²‖f‖²)/m ≤ 2s + 2s³/z` (Step 1 of the proof of
Proposition G.3). -/
theorem bperp_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {z : Ω → ℝ} {s : ℝ}
    (hz : 0 < z ω) (hs : 0 ≤ s)
    (bZO : OpBound (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m))
    (bf : vnorm (Ex.fV ω) ^ 2 ≤ s * Ex.T) (bfO : vnorm (Ex.fOV ω) ^ 2 ≤ s * Ex.m) :
    |(Ex.sampleK (fun ω' => (Dg.frameJ Ex U).Kperp Ex (z ω') ω') ω).Bhat|
      ≤ 2 * s + 2 * (s * s * s * (1 / z ω)) :=
  bhat_le_of_opBound Ex _ ω hz hs (kperp_bound Dg Ex hU ω hz hs bZO) bf bfO

/-- `x²/n ≤ s` from `x² ≤ sn` (with `x²/0 = 0`). -/
theorem sq_div_le {k : ℕ} (v : Fin k → ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (h : vnorm v ^ 2 ≤ s * n) : |vnorm v ^ 2 / n| ≤ s := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hn0)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : (n : ℝ) = 0 := by exact_mod_cast hn
    rw [this, div_zero]; exact hs
  · rw [div_le_iff₀ (by exact_mod_cast hn)]; exact h

/-- `‖ZU‖_F² ≤ ‖Z‖_op²‖U‖_F² ≤ s²TJ` (Step 1 of the proof of Proposition G.3:
`‖Λ^𝓗‖_F² ≤ J‖Z‖_op²`), divided by `T(J + 1)`. -/
theorem lamH_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {s : ℝ} (hs : 0 ≤ s)
    (bZ : OpBound (sigTrain (fun t => Dg.Z t ω) Ex.T) (s * Real.sqrt Ex.T)) :
    |frob ((Dg.frameJ Ex U).LamH Ex ω) ^ 2 / (Ex.T * ((J0 : ℝ) + 1))| ≤ s * s := by
  rw [frameJ_LamH Dg Ex ω hU]
  have h1 := frob_mul_le_left bZ U
  have hf0 : 0 ≤ frob (sigTrain (fun t => Dg.Z t ω) Ex.T * U) := Real.sqrt_nonneg _
  have hT0 : (0 : ℝ) ≤ Ex.T := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J0 := Nat.cast_nonneg _
  have h2 : frob (sigTrain (fun t => Dg.Z t ω) Ex.T * U) ^ 2 ≤ s ^ 2 * Ex.T * J0 := by
    calc frob (sigTrain (fun t => Dg.Z t ω) Ex.T * U) ^ 2
        ≤ (s * Real.sqrt Ex.T * frob U) ^ 2 := pow_le_pow_left₀ hf0 h1 2
      _ = s ^ 2 * Ex.T * J0 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hT0, frob_orthonormal_sq hU]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
  rcases Nat.eq_zero_or_pos Ex.T with hT | hT
  · have : (Ex.T : ℝ) = 0 := by exact_mod_cast hT
    rw [this, zero_mul, div_zero]
    positivity
  · have hT' : (0 : ℝ) < Ex.T := by exact_mod_cast hT
    rw [div_le_iff₀ (by positivity)]
    have h3 : s ^ 2 * Ex.T * J0 ≤ s * s * (Ex.T * ((J0 : ℝ) + 1)) := by
      nlinarith [mul_nonneg (sq_nonneg s) hT'.le]
    linarith

/-- `‖Z_OU‖_F² ≤ s²mJ`, divided by `m(J + 1)`. -/
theorem lamHO_bound {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {s : ℝ} (hs : 0 ≤ s)
    (bZO : OpBound (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m) (s * Real.sqrt Ex.m)) :
    |frob ((Dg.frameJ Ex U).LamHO Ex ω) ^ 2 / (Ex.m * ((J0 : ℝ) + 1))| ≤ s * s := by
  rw [frameJ_LamHO Dg Ex ω hU]
  have h1 := frob_mul_le_left bZO U
  have hf0 : 0 ≤ frob (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m * U) := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ Ex.m := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J0 := Nat.cast_nonneg _
  have h2 : frob (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m * U) ^ 2 ≤ s ^ 2 * Ex.m * J0 := by
    calc frob (sigEval (fun t => Dg.Z t ω) Ex.T Ex.m * U) ^ 2
        ≤ (s * Real.sqrt Ex.m * frob U) ^ 2 := pow_le_pow_left₀ hf0 h1 2
      _ = s ^ 2 * Ex.m * J0 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm0, frob_orthonormal_sq hU]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
  rcases Nat.eq_zero_or_pos Ex.m with hm | hm
  · have : (Ex.m : ℝ) = 0 := by exact_mod_cast hm
    rw [this, zero_mul, div_zero]
    positivity
  · have hm' : (0 : ℝ) < Ex.m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity)]
    have h3 : s ^ 2 * Ex.m * J0 ≤ s * s * (Ex.m * ((J0 : ℝ) + 1)) := by
      nlinarith [mul_nonneg (sq_nonneg s) hm'.le]
    linarith

/-- `ι` agrees for `frame` and `frameJ` (`ψ_f`, `G` by `frame_psiF_eq`, `frame_Gmat_eq`;
`g_⊥` by definition). -/
theorem iota_eq {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (z : ℝ) (ω : Ω) :
    (Dg.frameJ Ex U).iota Ex z ω = (Dg.frame Ex U).iota Ex z ω := by
  unfold FeedbackFrame.iota
  rw [frame_psiF_eq Dg Ex ω z hU, frame_Gmat_eq Dg Ex ω z hU]
  rfl

omit mΩ in
/-- `x ≤ √J x` for `x = ‖γ_H‖ + ‖γ_A‖ + ι` (all `J`-vectors; `x = 0` when `J = 0`). -/
theorem x_le {P0 J0 : ℕ} (F0 : FeedbackFrame Ω P0 J0) (Ex : Experiment Ω) (z : ℝ) (ω : Ω) :
    0 ≤ vnorm (F0.gammaH Ex z ω) + vnorm (F0.gammaA Ex z ω) + F0.iota Ex z ω
      ∧ vnorm (F0.gammaH Ex z ω) + vnorm (F0.gammaA Ex z ω) + F0.iota Ex z ω
        ≤ Real.sqrt J0 * (vnorm (F0.gammaH Ex z ω) + vnorm (F0.gammaA Ex z ω)
          + F0.iota Ex z ω) := by
  have h1 := FeedbackCltTc.vnorm_le_sqrt_mul (F0.gammaH Ex z ω)
  have h2 := FeedbackCltTc.vnorm_le_sqrt_mul (F0.gammaA Ex z ω)
  have h3 := FeedbackCltTc.vnorm_le_sqrt_mul (F0.psiF Ex z ω)
  have h4 := FeedbackCltTc.vnorm_le_sqrt_mul ((F0.Gmat Ex z ω)ᵀ *ᵥ F0.gPerp Ex z ω)
  have hm : (0 : ℝ) ≤ Ex.m := Nat.cast_nonneg _
  have h4' := div_le_div_of_nonneg_right h4 hm
  unfold FeedbackFrame.iota
  constructor
  · exact add_nonneg (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
      (add_nonneg (vnorm_nonneg _) (div_nonneg (vnorm_nonneg _) hm))
  · have e : Real.sqrt J0 * (vnorm (F0.gammaH Ex z ω) + vnorm (F0.gammaA Ex z ω)
        + (vnorm (F0.psiF Ex z ω) + vnorm ((F0.Gmat Ex z ω)ᵀ *ᵥ F0.gPerp Ex z ω) / Ex.m))
        = Real.sqrt J0 * vnorm (F0.gammaH Ex z ω) + Real.sqrt J0 * vnorm (F0.gammaA Ex z ω)
          + Real.sqrt J0 * vnorm (F0.psiF Ex z ω)
          + Real.sqrt J0 * vnorm ((F0.Gmat Ex z ω)ᵀ *ᵥ F0.gPerp Ex z ω) / Ex.m := by ring
    rw [e]
    linarith

/-- `√(J + 1)x ≤ 2√Jx` when `0 ≤ x ≤ √Jx`. -/
theorem sqrt_succ_mul_le {J0 : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.sqrt J0 * x) :
    Real.sqrt ((J0 : ℝ) + 1) * x ≤ 2 * (Real.sqrt J0 * x) := by
  rcases Nat.eq_zero_or_pos J0 with h0 | h0
  · subst h0
    have hx' : x ≤ 0 := by simpa using hx
    have : x = 0 := le_antisymm hx' hx0
    subst this
    simp
  · have hJ : (1 : ℝ) ≤ J0 := by exact_mod_cast h0
    have hs : Real.sqrt ((J0 : ℝ) + 1) ≤ 2 * Real.sqrt J0 := by
      have h2 : (2 * Real.sqrt J0) ^ 2 = 4 * J0 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      calc Real.sqrt ((J0 : ℝ) + 1) ≤ Real.sqrt ((2 * Real.sqrt J0) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [h2]; linarith)
        _ = 2 * Real.sqrt J0 := Real.sqrt_sq (by positivity)
    calc Real.sqrt ((J0 : ℝ) + 1) * x ≤ 2 * Real.sqrt J0 * x := mul_le_mul_of_nonneg_right hs hx0
      _ = 2 * (Real.sqrt J0 * x) := by ring

/-- The `rate1` transfer (the rate condition `√J(‖γ_H‖ + ‖γ_A‖ + ι) = o_p(1)` of Assumption 9):
`√(J+1)(‖γ_H‖ + ‖γ_A‖ + ι)` of `frameJ` is at most twice
`√J(‖γ_H‖ + ‖γ_A‖ + ι)` of `frame`. -/
theorem rate1_le {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (z : ℝ) (ω : Ω) :
    |Real.sqrt ((J0 : ℝ) + 1) * (vnorm ((Dg.frameJ Ex U).gammaH Ex z ω)
        + vnorm ((Dg.frameJ Ex U).gammaA Ex z ω) + (Dg.frameJ Ex U).iota Ex z ω)|
      ≤ |2 * (Real.sqrt J0 * (vnorm ((Dg.frame Ex U).gammaH Ex z ω)
        + vnorm ((Dg.frame Ex U).gammaA Ex z ω) + (Dg.frame Ex U).iota Ex z ω))| := by
  rw [iota_eq Dg Ex hU z ω, ← frame_gammaH_eq Dg Ex ω z, ← frame_gammaA_eq Dg Ex ω z]
  obtain ⟨h0, h1⟩ := x_le (Dg.frame Ex U) Ex z ω
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h0),
    abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) h0))]
  exact sqrt_succ_mul_le h0 h1

/-- The `rate2` transfer: the expression of `frameJ` equals that of `frame`. -/
theorem rate2_le {P0 J0 : ℕ} (Dg : GeneralDesign Ω P0) (Ex : Experiment Ω)
    {U : Matrix (Fin P0) (Fin J0) ℝ} (hU : Uᵀ * U = 1) (z : ℝ) (ω : Ω) :
    |Real.sqrt Ex.T * (vnorm ((Dg.frameJ Ex U).gammaH Ex z ω) + (Dg.frameJ Ex U).iota Ex z ω)
        * (vnorm ((Dg.frameJ Ex U).gammaH Ex z ω) + vnorm ((Dg.frameJ Ex U).gammaA Ex z ω))|
      ≤ |Real.sqrt Ex.T * (vnorm ((Dg.frame Ex U).gammaH Ex z ω) + (Dg.frame Ex U).iota Ex z ω)
        * (vnorm ((Dg.frame Ex U).gammaH Ex z ω) + vnorm ((Dg.frame Ex U).gammaA Ex z ω))| := by
  rw [iota_eq Dg Ex hU z ω, ← frame_gammaH_eq Dg Ex ω z, ← frame_gammaA_eq Dg Ex ω z]

end TcAux

/-- **Rates for Proposition G.3, leading directions** (Steps 1 and 2 of its proof):
Assumption 9 (`AssFeedbackCltTc`) at grid point `u` and the ratio condition of case (a) of
Theorem I.1 for `f̂_⊥` give `LeadRates` for the frames of `S^J` at `zg u`, with `J = J_n`. -/
theorem leadRates_feedbackCltTc {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι)
    (hratio : ∃ c C' : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((E n).T : ℝ) / (E n).m ∧ ((E n).T : ℝ) / (E n).m ≤ C') :
    LeadRates P E (fun n => (D n).frameJ (E n) (UJ n)) (zg u) C sigLow sigEps := by
  have hG := hA.general u
  have hU := hA.frame
  -- Step 1 norms (proof of Proposition G.3), one `O_p(1)` constant `s = s₀ + |sb|`
  obtain ⟨s₀, hs₀, hb0⟩ := FeedbackCltTc.disc_norms hG UJ hU
  obtain ⟨sb, hsb, hb1⟩ := general_step1_norms_of_bounded_ratio hG
  set s : ℕ → Ω → ℝ := fun n ω => s₀ n ω + |sb n ω| with hsdef
  have hsO : BigOP P s := hs₀.add' hsb.abs
  have hzi : BigOP P (fun n ω => 1 / zg u n ω) := hG.z_inv
  have hzs : BigOP P (fun n ω => 1 / Real.sqrt (zg u n ω)) := FeedbackCltTc.inv_sqrt_z_bigOP hG
  have hb : ∀ n ω, 0 ≤ s n ω
      ∧ OpBound (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T) (s n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
          (s n ω * Real.sqrt (E n).m)
      ∧ OpBound (sigTrain (fun t => (D n).Z t ω) (E n).T) (s n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m) (s n ω * Real.sqrt (E n).m)
      ∧ vnorm ((E n).fV ω) ^ 2 ≤ s n ω * (E n).T
      ∧ vnorm ((E n).epsV ω) ^ 2 ≤ s n ω * (E n).T
      ∧ vnorm ((E n).fOV ω) ^ 2 ≤ s n ω * (E n).m := by
    intro n ω
    obtain ⟨h0, hS, hSO, -, -, hf2, he2, hfO2⟩ := hb0 n ω
    obtain ⟨-, -, -, -, hZ, hZO, -⟩ := hb1 n ω
    have h1 : s₀ n ω ≤ s n ω := le_add_of_nonneg_right (abs_nonneg _)
    have h2 : sb n ω ≤ s n ω := (le_abs_self _).trans (le_add_of_nonneg_left h0)
    have sT := Real.sqrt_nonneg ((E n).T : ℝ)
    have sM := Real.sqrt_nonneg ((E n).m : ℝ)
    have cT : (0 : ℝ) ≤ (E n).T := Nat.cast_nonneg _
    have cM : (0 : ℝ) ≤ (E n).m := Nat.cast_nonneg _
    exact ⟨add_nonneg h0 (abs_nonneg _), hS.mono (mul_le_mul_of_nonneg_right h1 sT),
      hSO.mono (mul_le_mul_of_nonneg_right h1 sM), hZ.mono (mul_le_mul_of_nonneg_right h2 sT),
      hZO.mono (mul_le_mul_of_nonneg_right h2 sM), hf2.trans (mul_le_mul_of_nonneg_right h1 cT),
      he2.trans (mul_le_mul_of_nonneg_right h1 cT), hfO2.trans (mul_le_mul_of_nonneg_right h1 cM)⟩
  -- `frame`, `ratio`, `J_rate`
  have hframe : ∀ n, LowRankFrameHyp P (E n) ((D n).frameJ (E n) (UJ n)) (zg u n) (C n) sigLow :=
    fun n => general_frameJ_hyp_of_bounded_ratio hG n (UJ n) (hU n)
  have hratio' : ∃ c c' : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((E n).m : ℝ) / (E n).T ∧ ((E n).m : ℝ) / (E n).T ≤ c' := by
    obtain ⟨c, hc, h1⟩ := hG.ratio
    obtain ⟨c2, C', hc2, h2⟩ := hratio
    refine ⟨c, 1 / c2, hc, ?_⟩
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hn1, ?_⟩
    rw [← inv_div, one_div]
    exact inv_anti₀ hc2 hn2.1
  have hJr : Tendsto (fun n => ((J n : ℝ) + 1) / Real.sqrt (E n).T) atTop (𝓝 0) := by
    have h := hA.J_rate.add (tendsto_inv_sqrtT_of_bounded_ratio hG)
    rw [add_zero] at h
    exact h.congr fun n => by rw [add_div]
  -- Step 1 norms of the frame (proof of Proposition G.3)
  have hlamB : ∃ b : ℕ → Ω → ℝ, BigOP P b ∧ ∀ n ω,
      OpBound (((D n).frameJ (E n) (UJ n)).Lam (E n) ω) (b n ω * Real.sqrt (E n).T) :=
    ⟨s, hsO, fun n ω => TcAux.lam_bound (D n) (E n) (hU n) ω (hb n ω).2.1⟩
  have hgB : ∃ b : ℕ → Ω → ℝ, BigOP P b ∧ ∀ n ω,
      OpBound (((D n).frameJ (E n) (UJ n)).Gmat (E n) (zg u n ω) ω)
        (b n ω * Real.sqrt (E n).m) :=
    ⟨fun n ω => s n ω * (1 + s n ω * (1 / Real.sqrt (zg u n ω))),
      hsO.mul' ((BigOP.const' 1).add' (hsO.mul' hzs)),
      fun n ω => TcAux.gmat_bound (D n) (E n) (hU n) ω (hG.z_pos n ω) (hb n ω).1 (hb n ω).2.1
        (hb n ω).2.2.1 (hb n ω).2.2.2.2.1⟩
  have haperp : BigOP P (fun n ω =>
      ((E n).T : ℝ) * opNorm (((D n).frameJ (E n) (UJ n)).Aperp (E n) (zg u n ω) ω)) :=
    bigOP_of_ev_le ((hsO.mul' hsO).mul' hzi) (Eventually.of_forall fun n ω =>
      TcAux.aperp_bound (D n) (E n) (hU n) ω (hG.z_pos n ω) (hb n ω).1 (hb n ω).2.2.2.2.1)
  have hLperp : BigOP P (fun n ω => ((E n).sampleK (fun ω' =>
      ((D n).frameJ (E n) (UJ n)).Kperp (E n) (zg u n ω') ω') ω).Lhat) :=
    bigOP_of_ev_le ((hsO.mul' hsO).mul' hzi) (Eventually.of_forall fun n ω =>
      TcAux.lperp_bound (D n) (E n) (hU n) ω (hG.z_pos n ω) (hb n ω).1 (hb n ω).2.2.2.2.1)
  have hBperp : BigOP P (fun n ω => ((E n).sampleK (fun ω' =>
      ((D n).frameJ (E n) (UJ n)).Kperp (E n) (zg u n ω') ω') ω).Bhat) :=
    bigOP_of_ev_le ((BigOP.const' 2).mul' hsO |>.add' ((BigOP.const' 2).mul'
      (((hsO.mul' hsO).mul' hsO).mul' hzi))) (Eventually.of_forall fun n ω =>
      TcAux.bperp_bound (D n) (E n) (hU n) ω (hG.z_pos n ω) (hb n ω).1 (hb n ω).2.2.2.2.1
        (hb n ω).2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2)
  have hfO : BigOP P (fun n ω => vnorm ((E n).fOV ω) ^ 2 / (E n).m) :=
    bigOP_of_ev_le hsO (Eventually.of_forall fun n ω =>
      TcAux.sq_div_le _ _ (hb n ω).1 (hb n ω).2.2.2.2.2.2.2)
  have heps : BigOP P (fun n ω => vnorm ((E n).epsV ω) ^ 2 / (E n).T) :=
    bigOP_of_ev_le hsO (Eventually.of_forall fun n ω =>
      TcAux.sq_div_le _ _ (hb n ω).1 (hb n ω).2.2.2.2.2.2.1)
  -- Step 2 rates for `χ`, `ϱ` (proof of Proposition G.3), through `lead_chi_rho_rates`
  have hLH : BigOP P (fun n ω => frob (((D n).frameJ (E n) (UJ n)).LamH (E n) ω) ^ 2
      / ((E n).T * ((J n : ℝ) + 1))) :=
    bigOP_of_ev_le (hsO.mul' hsO) (Eventually.of_forall fun n ω =>
      TcAux.lamH_bound (D n) (E n) (hU n) ω (hb n ω).1 (hb n ω).2.2.2.1)
  have hLHO : BigOP P (fun n ω => frob (((D n).frameJ (E n) (UJ n)).LamHO (E n) ω) ^ 2
      / ((E n).m * ((J n : ℝ) + 1))) :=
    bigOP_of_ev_le (hsO.mul' hsO) (Eventually.of_forall fun n ω =>
      TcAux.lamHO_bound (D n) (E n) (hU n) ω (hb n ω).1 (hb n ω).2.2.2.2.1)
  obtain ⟨B, hB⟩ := hA.phibar
  have hθ : ∃ B : ℝ, ∀ n, ∑ i, frob (((D n).frameJ (E n) (UJ n)).thTr (E n) i) ^ 2 ≤ (E n).T * B
      ∧ ∑ i, frob (((D n).frameJ (E n) (UJ n)).thO (E n) i) ^ 2 ≤ B
      ∧ ∑ i, (∑ k ∈ Finset.range (E n).m, |((D n).frameJ (E n) (UJ n)).Θ k i|) ^ 2 ≤ B :=
    ⟨B ^ 2, fun n => TcAux.theta_bounds (D n) (E n) (hU n) (hB n).1 (hB n).2⟩
  obtain ⟨hchi, hrho⟩ := lead_chi_rho_rates (P := P) (E := E) (Pd := Pd) (J := J)
    (F := fun n => (D n).frameJ (E n) (UJ n)) (z := zg u) (C := C) (sigLow := sigLow)
    hframe hG.C_bigOP hG.ratio haperp hLperp hLH hLHO hθ
  -- the rate conditions of Assumption 9, transferred from `frame` to `frameJ`
  have hr1 : LittleOP P (fun n ω => Real.sqrt ((J n : ℝ) + 1)
      * (vnorm (((D n).frameJ (E n) (UJ n)).gammaH (E n) (zg u n ω) ω)
        + vnorm (((D n).frameJ (E n) (UJ n)).gammaA (E n) (zg u n ω) ω)
        + ((D n).frameJ (E n) (UJ n)).iota (E n) (zg u n ω) ω)) :=
    LittleOP.of_abs_le (LittleOP.const_mul 2 (hA.rate1 u))
      (fun n ω => TcAux.rate1_le (D n) (E n) (hU n) (zg u n ω) ω)
  have hr2 : LittleOP P (fun n ω => Real.sqrt (E n).T
      * (vnorm (((D n).frameJ (E n) (UJ n)).gammaH (E n) (zg u n ω) ω)
        + ((D n).frameJ (E n) (UJ n)).iota (E n) (zg u n ω) ω)
      * (vnorm (((D n).frameJ (E n) (UJ n)).gammaH (E n) (zg u n ω) ω)
        + vnorm (((D n).frameJ (E n) (UJ n)).gammaA (E n) (zg u n ω) ω))) :=
    LittleOP.of_abs_le (hA.rate2 u)
      (fun n ω => TcAux.rate2_le (D n) (E n) (hU n) (zg u n ω) ω)
  exact
    { frame := hframe
      sig2_const := hA.sig2_const
      T_tendsto := hG.T_tendsto
      ratio := hratio'
      J_rate := hJr
      z_inv := hzi
      lamB := hlamB
      gB := hgB
      aperp := haperp
      Lperp := hLperp
      Bperp := hBperp
      fO := hfO
      epsT := heps
      chi_rate := hchi
      rho_rate := hrho
      rate1 := hr1
      rate2 := hr2 }

end RatesTc

end FeedbackCltLead

end LimitsToLearning
