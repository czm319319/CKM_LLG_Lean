import LimitsToLearning.GeneralFeedback
import LimitsToLearning.Feedback

/-!
# Case (b) of Theorem 1 and the expansion (G.12)

This file proves the expansion (G.12) of the out-of-sample MSE under feedback
(`llg1_feedback_expansion`), the bound (23) whenever `Ξ ≤ o_p(1)` (`llg1_case_b_of_xi`), and
case (b) of Theorem 1 (`paper_llg1_case_b`). Both (G.12) and Assumption 7 take the hypotheses
of Theorem G.3 together with `P/T = O(1)`; in Lean these are `GeneralHypRatio` (FeedbackSetup.lean).
Case (b) of Theorem 2, whose Assumption 6 takes the hypotheses of Theorem G.3 alone, is proved in
GeneralFeedbackHighDim.lean.

Setting (all statements): a sequence of experiments `E n` whose `𝓗` is the paper's `𝓗_Z`
(so `(E n).G t = 𝒢_t^Z`), general feedback designs `D n` (G.6), penalties
`z n` (`𝓗_Z`-measurable, `z > 0`) and fourth-moment bounds `C n = C_Z`. The forecast is ridge
regression (12) on the actual signals `S_t = Z_t + ∑_{j<t} φ_j ε_{t−j}`: hypothesis `hK`,
`(E n).K ω = ridgeKernel S (z n ω) T m` (this is `FeedbackFrame.Kfb` of any frame of `D n`).
The weights are functions of the training innovations, so no `𝓗`-measurability of `(E n).K` is
assumed.

**Targets are `𝒢^Z`-conditional.** `f_t`, `ε_{t+1}`, `σ²_{t+1}` (hence `b` and `R̃²_*`,
`Experiment.Rstar2`, (32)) are the conditional mean, innovation and variance given
`𝒢_t^Z = 𝓗_Z ∨ σ(ε_1, …, ε_t)` (Assumptions 6 and 7), not given the full
signal path: the bounds concern predictability given more than the signals. In Theorem 1(b),
`σ_ε²` is instead the variance given the exogenous paths alone, `E[ε²_{t+1} | 𝓗_Z] = σ_ε²`
(Assumption 7); `σ²_{t+1}` may respond to past shocks.

`T, T_OOS → ∞` and `T/T_OOS = O(1)` (Theorem 1) are not separate hypotheses: `GeneralHypRatio`
contains `T → ∞` and `m/T` bounded away from zero, which give both.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## Helpers -/

omit mΩ in
/-- With ridge weights on the actual signals (`hK`), the realized sample is that of
`sampleK` with the kernel `ω ↦ (D n).Kfb (E n) (z n ω) ω`. -/
lemma caseB_sample_eq {E : Experiment Ω} {Pd : ℕ} {D : GeneralDesign Ω Pd} {z : Ω → ℝ}
    (hK : ∀ ω, E.K ω = ridgeKernel (fun t => D.sig E t ω) (z ω) E.T E.m) (ω : Ω) :
    E.sample ω = E.sampleK (fun ω' => D.Kfb E (z ω') ω') ω := by
  have : E.K = fun ω' => D.Kfb E (z ω') ω' := funext hK
  rw [Experiment.sample_eq_sampleK, this]

omit mΩ in
/-- `sampleK` depends on the kernel only through its value at `ω`. -/
lemma sampleK_congr (E : Experiment Ω) {T' : ℕ} {K K' : Ω → Matrix (Fin E.m) (Fin T') ℝ}
    {ω : Ω} (h : K ω = K' ω) : E.sampleK K ω = E.sampleK K' ω := by
  unfold Experiment.sampleK
  rw [h]

omit mΩ in
/-- `Ξ` (G.1) depends on the kernel only through its value at `ω` (avoids `rfl`
on ridge kernels, which times out). -/
lemma feedbackXi_congr (E : Experiment Ω) {T' : ℕ} {K K' : Ω → Matrix (Fin E.m) (Fin T') ℝ}
    {ω : Ω} (h : K ω = K' ω) : feedbackXi E K ω = feedbackXi E K' ω := by
  have hg : RobustPieces.g E K ω = RobustPieces.g E K' ω := by
    funext t
    simp only [RobustPieces.g, sampleK_congr E h]
  simp only [feedbackXi, RobustPieces.Ncross, RobustPieces.Ooff, RobustPieces.Ytr,
    RobustPieces.Z2, hg, sampleK_congr E h, h]

omit mΩ in
/-- `(D n).xi` is `feedbackXi` of the kernel function `ω ↦ Kfb (z ω) ω`. -/
lemma GeneralDesign.xi_eq_feedbackXi {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) :
    D.xi E (z ω) ω = feedbackXi E (fun ω' => D.Kfb E (z ω') ω') ω :=
  feedbackXi_congr E rfl

omit mΩ in
/-- `X₁ = 0` if `f ≡ 0`. -/
lemma feedbackX1_eq_zero {E : Experiment Ω} {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : feedbackX1 E K ω = 0 := by
  simp [feedbackX1, hf]

omit mΩ in
/-- `X₃ = 0` if `f ≡ 0` (`g = 0`). -/
lemma feedbackX3_eq_zero {E : Experiment Ω} {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : feedbackX3 E K ω = 0 := by
  have h : RobustPieces.g E K ω = 0 := funext (RobustPieces.g_eq_zero hf ω)
  simp [feedbackX3, h]

/-! ## Helpers for Theorem 1(b) and (G.12)

They live in the namespace `CaseBAux` to avoid name clashes with other modules. -/

namespace CaseBAux

/-! ### Deterministic helpers -/

/-- The experiment `E` with zero forecast weights. Its kernel is `𝓗`-measurable, so the
kernel-free innovation bundle gives `AssHet` for it, and the conditional-moment lemmas under
`AssHet` apply to every quantity that does not involve the forecast. -/
def zeroK (E : Experiment Ω) : Experiment Ω := { E with K := fun _ => 0 }

/-- `AssHetInnov` gives `AssHet` for the zero-kernel experiment. -/
theorem assHet_zeroK {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) : AssHet P (zeroK E) C sigLow :=
  ⟨h.H_le, h.f_meas, fun _ _ => measurable_const, h.C_meas, h.eps_meas, h.sig2_meas,
    h.sig2_nonneg, h.mds, h.sig2_def, h.sigLow_pos, h.sig2_low, h.fourth⟩

theorem volMixing_zeroK {P : Measure Ω} {E : Experiment Ω} {C C' : Ω → ℝ} {sigEps : ℝ}
    (h : VolMixing P E C C' sigEps) : VolMixing P (zeroK E) C C' sigEps :=
  ⟨h.C'_meas, h.integrable, h.bound⟩

/-- `U'U = I` gives `‖I − UU'‖ ≤ 1`. -/
theorem opBound_proj {P n : ℕ} {U : Matrix (Fin P) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    OpBound (1 - U * Uᵀ) 1 := by
  refine OpBound.of_sq zero_le_one fun v => ?_
  have hsym : (1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      show U * Uᵀ * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one]
    abel
  have hw : ((U * Uᵀ) *ᵥ v) ⬝ᵥ v = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hsym,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct, hw]
  have := dot_self_nonneg' (Uᵀ *ᵥ v)
  nlinarith [dot_self_nonneg' v]

theorem sigTrain_mulVec {P Q : ℕ} (M : Matrix (Fin Q) (Fin P) ℝ) (x : ℕ → Fin P → ℝ) (T : ℕ) :
    sigTrain (fun t => M *ᵥ x t) T = sigTrain x T * Mᵀ := by
  ext τ i
  simp [sigTrain, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem sigEval_mulVec {P Q : ℕ} (M : Matrix (Fin Q) (Fin P) ℝ) (x : ℕ → Fin P → ℝ) (T m : ℕ) :
    sigEval (fun t => M *ᵥ x t) T m = sigEval x T m * Mᵀ := by
  ext τ i
  simp [sigEval, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

omit mΩ in
/-- Ridge weights computed from `m0`-measurable signals at an `m0`-measurable penalty are
`m0`-measurable (cf. `NtkFeatures.measurable_K`). -/
theorem measurable_ridgeKernel {m0 : MeasurableSpace Ω} {P : ℕ} (Sg : ℕ → Ω → Fin P → ℝ)
    (hS : ∀ t i, Measurable[m0] (fun ω => Sg t ω i)) {z : Ω → ℝ} (hz : Measurable[m0] z)
    (T m : ℕ) (i : Fin m) (j : Fin T) :
    Measurable[m0] (fun ω => ridgeKernel (fun t => Sg t ω) (z ω) T m i j) := by
  let _ : MeasurableSpace Ω := m0
  have hinv : Measurable (fun A : Matrix (Fin P) (Fin P) ℝ => A⁻¹) := by
    have : (fun A : Matrix (Fin P) (Fin P) ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
      funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hM : Measurable (fun ω => z ω • (1 : Matrix (Fin P) (Fin P) ℝ)
      + psiHat (sigTrain (fun t => Sg t ω) T)) := by
    refine Measurable.of_eval_matrix _ fun a c => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, psiHat, Matrix.mul_apply,
      Matrix.transpose_apply, sigTrain, Matrix.of_apply, smul_eq_mul]
    exact (hz.mul measurable_const).add (Measurable.const_mul
      (Finset.measurable_sum _ fun k _ => (hS _ _).mul (hS _ _)) _)
  have hR : Measurable (fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (fun t => Sg t ω) T))) :=
    hinv.comp hM
  have hK : Measurable (fun ω => ridgeKernel (fun t => Sg t ω) (z ω) T m) := by
    refine Measurable.of_eval_matrix _ fun a c => ?_
    simp only [ridgeKernel, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, sigEval,
      sigTrain, Matrix.of_apply, smul_eq_mul]
    exact Measurable.const_mul (Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_sum _ fun l _ => (hS _ _).mul hR.eval_matrix).mul (hS _ _)) _
  exact hK.eval_matrix

/-- `x.D = a + 2E_OOS[fη] + E_OOS[η²]`. -/
theorem Sample_D_eq {T m : ℕ} (x : Sample T m) :
    x.D = x.a + 2 * avgO (fun t => x.fO t * x.eO t) + avgO (fun t => x.eO t ^ 2) := by
  simp only [Sample.D, Sample.a, avgO, Sample.yO, Pi.add_apply]
  rw [← mul_div_assoc, ← add_div, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

/-- `N̂ = q + 2∑ w_s f_{s−1}ε_s + ∑ w_s ε_s²`. -/
theorem Sample_Nhat_eq {T m : ℕ} (x : Sample T m) :
    x.Nhat = x.q + 2 * ∑ s, x.w s * x.fIS s * x.eIS s + ∑ s, x.w s * x.eIS s ^ 2 := by
  simp only [Sample.Nhat, Sample.q, Sample.yIS, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The identity behind (G.12), for any real `Ξ`:
`MSE − σ²(1 + L̂) − B̂ + Ξ = 2E_OOS[fη] + (E_OOS[η²] − σ²) + (2X₁ + ∑wε² − σ²L̂) − I` with
`I = D − MSE + N̂ − (a + q − B̂ + Ξ)` (the `o_p(1)` of (G.2)). -/
theorem Sample_identity {T m : ℕ} (x : Sample T m) (σ Ξ : ℝ) :
    x.mse - σ * (1 + x.Lhat) - x.Bhat + Ξ
      = 2 * avgO (fun t => x.fO t * x.eO t) + (avgO (fun t => x.eO t ^ 2) - σ)
        + (2 * ∑ s, x.w s * x.fIS s * x.eIS s + (∑ s, x.w s * x.eIS s ^ 2 - σ * x.Lhat))
        - (x.D - x.mse + x.Nhat - (x.a + x.q - x.Bhat + Ξ)) := by
  rw [Sample_D_eq, Sample_Nhat_eq]
  ring

/-- Recombination of three weight vectors. -/
theorem sum_comb {T : ℕ} (w1 w2 f e : Fin T → ℝ) (σ : ℝ) :
    2 * (∑ s, w1 s * f s * e s - ∑ s, w2 s * f s * e s)
        + (∑ s, w1 s * e s ^ 2 - ∑ s, w2 s * e s ^ 2) - σ * (∑ s, w1 s - ∑ s, w2 s)
      = ∑ s, (2 * (f s * e s) + e s ^ 2 - σ) * (w1 s - w2 s) := by
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- `q ≤ ‖A‖_op ∑ f²`. -/
theorem Sample_q_le {T m : ℕ} (x : Sample T m) : x.q ≤ opNorm x.A * ∑ s, x.fIS s ^ 2 := by
  rw [Sample.q, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (x.w_le_opNorm s) (sq_nonneg _)

theorem Sample_q_nonneg {T m : ℕ} (x : Sample T m) : 0 ≤ x.q :=
  Finset.sum_nonneg fun s _ => mul_nonneg (x.w_nonneg s) (sq_nonneg _)

/-- `(u√m)²c/(4zmT) ≤ u²z⁻¹/4 · c/T` (`c = 1` or `P`; also when `m = 0` or `T = 0`). -/
theorem so_bound {u z m T c : ℝ} (hz : 0 < z) (hm : 0 ≤ m) (hT : 0 ≤ T) (hc : 0 ≤ c) :
    (u * Real.sqrt m) ^ 2 * c / (4 * z * m * T) ≤ u ^ 2 * (1 / z) / 4 * (c / T) := by
  rw [mul_pow, Real.sq_sqrt hm]
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    simp only [mul_zero, zero_mul, zero_div]
    positivity
  · rcases hT.eq_or_lt with hT0 | hT0
    · rw [← hT0]; simp
    · apply le_of_eq
      field_simp

/-! ### Stochastic-order helpers -/

section Prob

variable {P : Measure Ω}

/-- Uniform tightness gives `O_p(1)` for each fixed `J`. -/
theorem unifTight_bigOP {Cb : ℕ → ℕ → Ω → ℝ} (h : UnifTight P Cb)
    (hC : ∀ J n ω, 0 ≤ Cb J n ω) {J : ℕ} (hJ : 1 ≤ J) : BigOP P (Cb J) := by
  intro ε hε
  obtain ⟨κ, hκ⟩ := h (ε / 2) (half_pos hε)
  refine ⟨κ, (eventually_le_of_limsup_le (hκ J hJ) (by linarith) hε).mono fun n hn => ?_⟩
  refine le_trans (measure_mono fun ω hω => ?_) hn
  have hω' : κ < |Cb J n ω| := hω
  rw [abs_of_nonneg (hC J n ω)] at hω'
  exact hω'

/-- Products of uniformly tight families are uniformly tight. -/
theorem unifTight_mul {C1 C2 : ℕ → ℕ → Ω → ℝ} (h1 : UnifTight P C1) (h2 : UnifTight P C2)
    (_hC1 : ∀ J n ω, 0 ≤ C1 J n ω) (hC2 : ∀ J n ω, 0 ≤ C2 J n ω) (k : ℝ) (hk : 0 ≤ k) :
    UnifTight P (fun J n ω => k * C1 J n ω * C2 J n ω) := by
  intro ε hε
  obtain ⟨κ1, hκ1⟩ := h1 (ε / 4) (by positivity)
  obtain ⟨κ2, hκ2⟩ := h2 (ε / 4) (by positivity)
  refine ⟨k * max κ1 0 * max κ2 0, fun J hJ => ?_⟩
  have hsub : ∀ n, {ω | k * max κ1 0 * max κ2 0 < k * C1 J n ω * C2 J n ω}
      ⊆ {ω | κ1 < C1 J n ω} ∪ {ω | κ2 < C2 J n ω} := by
    intro n ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
    have h1' : C1 J n ω ≤ max κ1 0 := hc.1.trans (le_max_left _ _)
    have h2' : C2 J n ω ≤ max κ2 0 := hc.2.trans (le_max_left _ _)
    have h3 := mul_le_mul h1' h2' (hC2 J n ω) (le_max_right _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 hk
    rw [← mul_assoc, ← mul_assoc] at h4
    linarith
  exact limsup_le_of_union hsub hε (hκ1 J hJ)
    (eventually_le_of_limsup_le (hκ2 J hJ) (by linarith) (by positivity))

/-- The diagonal argument of Step 4 of the proof of Theorem G.3, when the scale `d_J` is only
known to be uniformly small for some `J` at each level (`τ̄_J → 0` in the form of
`thm_general_feedback_tau_of_bounded_ratio`). -/
theorem littleOP_of_bigOPu_small {X : ℕ → Ω → ℝ} {d : ℕ → ℕ → Ω → ℝ}
    (h : BigOPu P (fun _ => X) d)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ J, 1 ≤ J ∧ ∀ n ω, |d J n ω| ≤ ε) : LittleOP P X := by
  choose Jf hJf1 hJf using fun k : ℕ => hd (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨C, r, hC, hb, ht, hr⟩ := h
  refine LittleOP.of_bigOPu (d := fun k n ω => d (Jf k) n ω)
    ⟨fun k => C (Jf k), fun k => r (Jf k), fun k => hC (Jf k),
      fun k _ n ω => hb (Jf k) (hJf1 k) n ω, fun ε hε => ?_, fun k _ => hr (Jf k) (hJf1 k)⟩
    (fun k => 1 / ((k : ℝ) + 1)) (fun k n ω => hJf k n ω) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨κ, hκ⟩ := ht ε hε
  exact ⟨κ, fun k _ => hκ (Jf k) (hJf1 k)⟩

/-- `1/√T_n → 0` as a deterministic `o_p(1)` sequence. -/
theorem littleOP_inv_sqrt {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    LittleOP P (fun n (_ : Ω) => 1 / Real.sqrt (T n)) := by
  refine LittleOP.of_tendsto_const ?_
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hT))

theorem littleOP_inv {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    LittleOP P (fun n (_ : Ω) => 1 / (T n : ℝ)) := by
  refine LittleOP.of_tendsto_const ?_
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hT)

end Prob

/-! ### The three pieces of (G.12) that do not involve the feedback -/

section Pieces

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E_OOS[fη] = o_p(1)`: a martingale sum with `𝓗_Z`-measurable coefficients
`f_{T+t}/m`, conditional second moment `≤ C_Z^{1/2} a/m`. -/
theorem fEta_piece (E : ℕ → Experiment Ω) (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop) (hA : ∀ n, AssHetInnov P (E n) (C n) sigLow)
    (hC : BigOP P C)
    (ha : BigOP P (fun n ω => avgO (fun t : Fin (E n).m => (E n).f ((E n).T + (t : ℕ)) ω ^ 2))) :
    LittleOP P (fun n ω => avgO (fun t : Fin (E n).m =>
      (E n).f ((E n).T + (t : ℕ)) ω * (E n).eps ((E n).T + (t : ℕ) + 1) ω)) := by
  have hH : ∀ n, AssHet P (zeroK (E n)) (C n) sigLow := fun n => assHet_zeroK (hA n)
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have key : ∀ n, CondLE P (E n).H
      (fun ω => (∑ i : Fin (E n).m, (E n).eps ((E n).T + (i : ℕ) + 1) ω
        * ((E n).f ((E n).T + (i : ℕ)) ω / (E n).m)) ^ 2)
      (fun ω => √(C n ω) * ∑ i : Fin (E n).m, √(((E n).f ((E n).T + (i : ℕ)) ω / (E n).m) ^ 4)) :=
    fun n => (hH n).garch_cs_fin (E n).T Finset.univ
      (fun i ω => (E n).f ((E n).T + (i : ℕ)) ω / (E n).m)
      (fun i ω => ((E n).f ((E n).T + (i : ℕ)) ω / (E n).m) ^ 4)
      (fun i _ => (((hA n).f_meas _).mono ((zeroK (E n)).H_le_G _) le_rfl).div_const _)
      (fun i _ => (((hA n).f_meas _).div_const _).pow_const 4)
      (fun i _ A _ => le_rfl)
  have h0 : LittleOP P (fun n ω => ∑ i : Fin (E n).m, (E n).eps ((E n).T + (i : ℕ) + 1) ω
      * ((E n).f ((E n).T + (i : ℕ)) ω / (E n).m)) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => Finset.measurable_sum _ fun i _ => ((hA n).eps_meas _).mul
        ((((hA n).f_meas _).mono (hA n).H_le le_rfl).div_const _))
      (fun n => ((hA n).C_meas.sqrt).mul
        (Finset.measurable_sum _ fun i _ => ((((hA n).f_meas _).div_const _).pow_const 4).sqrt))
      key (LittleOP.of_abs_le (hminv.mul_bigOP (hC.sqrt.mul ha)) fun n ω => le_of_eq ?_)
    congr 1
    simp only [Pi.mul_apply, sqrt_pow_four]
    simp only [avgO, div_pow]
    rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
    · simp [h0]
    · rw [← Finset.sum_div]
      field_simp
  refine LittleOP.of_abs_le h0 fun n ω => le_of_eq (congrArg abs ?_)
  simp only [avgO, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `E_OOS[η²] − σ_ε² = o_p(1)`: the noise step and (A.1), as in
`llg1_case_a_causal`. -/
theorem noise_piece (E : ℕ → Experiment Ω) (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop) (hA : ∀ n, AssHetInnov P (E n) (C n) sigLow)
    (hC : BigOP P C) (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C') :
    LittleOP P (fun n ω => avgO (fun t : Fin (E n).m =>
      (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) - sigEps) := by
  have hH : ∀ n, AssHet P (zeroK (E n)) (C n) sigLow := fun n => assHet_zeroK (hA n)
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hnoise : LittleOP P (fun n ω =>
      avgO (fun t => ((zeroK (E n)).sample ω).eO t ^ 2) - (zeroK (E n)).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
      (fun n => RobustPieces.meas_noise (hH n)) (fun n => (hH n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hH n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    congr 1
    simp only [Pi.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    show C n ω * (((E n).m : ℝ) * (((E n).m : ℝ)⁻¹) ^ 2) = ((E n).m : ℝ)⁻¹ * C n ω
    rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hbvol : LittleOP P (fun n ω => (zeroK (E n)).b ω - sigEps) := by
    have h0 : LittleOP P (fun n ω => RobustPieces.bvol (zeroK (E n)) sigEps ω) := by
      refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
        (fun n => Finset.measurable_sum _ fun t _ =>
          measurable_const.mul (((hH n).meas_sig2 _).sub_const _))
        (fun n => ((hmix n).C'_meas.max measurable_const).mul measurable_const)
        (fun n => (volMixing_zeroK (hmix n)).condLE_sum_fin (hH n) (E n).T Finset.univ
          (fun _ _ => ((E n).m : ℝ)⁻¹) (fun _ _ => measurable_const))
        (LittleOP.of_abs_le (hminv.mul_bigOP hC'.abs) fun n ω => ?_)
      have : ∑ _t : Fin (zeroK (E n)).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        show ((E n).m : ℝ) * (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹
        rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
        · simp [h0]
        · field_simp
      simp only [Pi.mul_apply]
      rw [this, abs_of_nonneg (mul_nonneg (le_max_right _ _) (inv_nonneg.2 (Nat.cast_nonneg _))),
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (abs_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
        (inv_nonneg.2 (Nat.cast_nonneg _))
    refine h0.congr_eventually ?_
    filter_upwards [hm.eventually_ge_atTop 1] with n hn ω
    exact RobustPieces.bvol_eq sigEps (by simp only [zeroK]; omega) ω
  refine LittleOP.of_abs_le (hnoise.add hbvol) fun n ω => le_of_eq (congrArg abs ?_)
  have e : avgO (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2)
      = avgO (fun t => ((zeroK (E n)).sample ω).eO t ^ 2) := rfl
  rw [e]
  simp only [Pi.add_apply]
  ring

/-- For `𝓗_Z`-measurable weights `K_⊥` with `L̂_⊥, q_⊥ = O_p(1)` and `‖A_⊥‖_op = o_p(1)`:
`N̂_⊥ − q_⊥ − σ_ε²L̂_⊥ = 2X₁^⊥ + ∑w^⊥ε² − σ_ε²L̂_⊥ = o_p(1)` (`robust_pieces_causal`
for `N̂_⊥ − N_⊥ − q_⊥` and (A.1) for `N_⊥ − σ_ε²L̂_⊥`). -/
theorem perp_piece (E : ℕ → Experiment Ω)
    (Kp : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hKm : ∀ n t s, Measurable[(E n).H] (fun ω => Kp n ω t s)) (C C' : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop) (hA : ∀ n, AssHetInnov P (E n) (C n) sigLow)
    (hC : BigOP P C) (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (hL : BigOP P (fun n ω => ((E n).sampleK (Kp n) ω).Lhat))
    (hopA : LittleOP P (fun n ω => opNorm ((E n).sampleK (Kp n) ω).A))
    (hq : BigOP P (fun n ω => ((E n).sampleK (Kp n) ω).q)) :
    LittleOP P (fun n ω => ((E n).sampleK (Kp n) ω).Nhat - ((E n).sampleK (Kp n) ω).q
      - sigEps * ((E n).sampleK (Kp n) ω).Lhat) := by
  have hH : ∀ n, AssHet P (zeroK (E n)) (C n) sigLow := fun n => assHet_zeroK (hA n)
  have hK : ∀ n, CausalKernel (zeroK (E n)) (Kp n) :=
    fun n => ⟨hKm n, fun _ t s hs => absurd hs (by have := s.isLt; simp only [zeroK]; omega)⟩
  have h1 := (robust_pieces_causal (fun n => zeroK (E n)) Kp hK C sigLow hm hH hC hL hopA hq).2.1
  have hNvol : LittleOP P (fun n ω => RobustPieces.Nvol (zeroK (E n)) (Kp n) sigEps ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
      (fun n => Finset.measurable_sum _ fun s _ =>
        ((hH n).meas_H (RobustPieces.meas_w (hK n) s)).mul (((hH n).meas_sig2 _).sub_const _))
      (fun n => ((hmix n).C'_meas.max measurable_const).mul (Finset.measurable_sum _ fun s _ =>
        (RobustPieces.meas_w (hK n) s).pow_const 2))
      (fun n => (volMixing_zeroK (hmix n)).condLE_sum_fin (hH n) 0 Finset.univ
        (fun s ω => ((zeroK (E n)).sampleK (Kp n) ω).w s)
        (fun s _ => RobustPieces.meas_w (hK n) s))
      (LittleOP.of_abs_le ((hopA.mul_bigOP hL).mul_bigOP hC'.abs) fun n ω => ?_)
    have h1 := ((E n).sampleK (Kp n) ω).sum_w_sq_le
    have h2 : 0 ≤ ∑ s, ((E n).sampleK (Kp n) ω).w s ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : max (C' n ω) 0 ≤ |C' n ω| := max_le (le_abs_self _) (abs_nonneg _)
    show abs (max (C' n ω) 0 * ∑ s, ((E n).sampleK (Kp n) ω).w s ^ 2)
      ≤ abs (opNorm ((E n).sampleK (Kp n) ω).A * ((E n).sampleK (Kp n) ω).Lhat * abs (C' n ω))
    rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) h2)]
    refine le_trans ?_ (le_abs_self _)
    calc max (C' n ω) 0 * ∑ s, ((E n).sampleK (Kp n) ω).w s ^ 2
        ≤ |C' n ω| * (opNorm ((E n).sampleK (Kp n) ω).A * ((E n).sampleK (Kp n) ω).Lhat) :=
          mul_le_mul h3 h1 h2 (abs_nonneg _)
      _ = _ := by ring
  have h1' : LittleOP P (fun n ω => ((E n).sampleK (Kp n) ω).Nhat
      - RobustPieces.Nk (E n) (Kp n) ω - ((E n).sampleK (Kp n) ω).q) :=
    LittleOP.of_abs_le h1 fun _ _ => le_rfl
  have hNvol' : LittleOP P (fun n ω => RobustPieces.Nvol (E n) (Kp n) sigEps ω) :=
    LittleOP.of_abs_le hNvol fun _ _ => le_rfl
  refine LittleOP.of_abs_le (h1'.add hNvol') fun n ω => le_of_eq (congrArg abs ?_)
  simp only [Pi.add_apply]
  rw [RobustPieces.Nvol_eq (E := E n) (Kp n) sigEps ω]
  ring

end Pieces

/-! ### The `J`-approximation in the proof of (G.12) -/

/-- Real arithmetic for the trace bound of `K^J − K_⊥` (`a = √T`, `b = √m`, `c = √z`). -/
theorem alg_r1 {Jr u a b c σ z m T : ℝ} (hJ : 0 ≤ Jr) (hu : 0 ≤ u) (ha : 1 ≤ a) (hb : 0 < b)
    (hc : 0 < c) (hσ : 0 ≤ σ) (hz : z = c ^ 2) (hm : m = b ^ 2) (hT : T = a ^ 2) :
    Jr * (3 * u * a + σ) * (2 * (u * a) * (u * b + u * b / (2 * c * a) * (u * a))
          * (u * b / (2 * c * a)) / (z * m * T)
        + (u * a) ^ 2 * (u * b + u * b / (2 * c * a) * (u * a)) ^ 2 / (z ^ 2 * m * T ^ 2))
      ≤ Jr * ((3 * u + σ) * (u ^ 3 * (1 + u * (1 / c) / 2) * (1 / c) ^ 3
          + u ^ 4 * (1 + u * (1 / c) / 2) ^ 2 * (1 / c) ^ 4)) * (1 / a) := by
  subst hz hm hT
  have ha0 : 0 < a := by linarith
  have hW0 : 0 ≤ u ^ 3 * (1 + u * (1 / c) / 2) * (1 / c) ^ 3
      + u ^ 4 * (1 + u * (1 / c) / 2) ^ 2 * (1 / c) ^ 4 := by positivity
  have hE : 2 * (u * a) * (u * b + u * b / (2 * c * a) * (u * a)) * (u * b / (2 * c * a))
        / (c ^ 2 * b ^ 2 * a ^ 2)
      + (u * a) ^ 2 * (u * b + u * b / (2 * c * a) * (u * a)) ^ 2
        / ((c ^ 2) ^ 2 * b ^ 2 * (a ^ 2) ^ 2)
      = (u ^ 3 * (1 + u * (1 / c) / 2) * (1 / c) ^ 3
          + u ^ 4 * (1 + u * (1 / c) / 2) ^ 2 * (1 / c) ^ 4) / a ^ 2 := by
    field_simp
  rw [hE]
  have h1 : (3 * u * a + σ) / a ^ 2 ≤ (3 * u + σ) / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]
    have : σ * a ≤ σ * a ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hσ
    nlinarith
  calc Jr * (3 * u * a + σ) * ((u ^ 3 * (1 + u * (1 / c) / 2) * (1 / c) ^ 3
          + u ^ 4 * (1 + u * (1 / c) / 2) ^ 2 * (1 / c) ^ 4) / a ^ 2)
      = Jr * (u ^ 3 * (1 + u * (1 / c) / 2) * (1 / c) ^ 3
          + u ^ 4 * (1 + u * (1 / c) / 2) ^ 2 * (1 / c) ^ 4) * ((3 * u * a + σ) / a ^ 2) := by
        ring
    _ ≤ Jr * (u ^ 3 * (1 + u * (1 / c) / 2) * (1 / c) ^ 3
          + u ^ 4 * (1 + u * (1 / c) / 2) ^ 2 * (1 / c) ^ 4) * ((3 * u + σ) / a) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hJ hW0)
    _ = _ := by ring

theorem key_alg {u b c a m z T : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (hm : m = b ^ 2)
    (hz : z = c ^ 2) (hT : T = a ^ 2) :
    m * ((u * b) ^ 2 / (4 * z * m * T)) = (u * b / (2 * c * a)) ^ 2 := by
  subst hm hz hT
  field_simp
  ring

omit mΩ in
/-- `‖A_⊥‖_op ≤ u²z⁻¹/(4T)` and `L̂_⊥ ≤ u²z⁻¹P/(4T)` for the `K_⊥` of a frame with `U'U = I`,
from `‖Z_O‖_op ≤ u√m` (Step 1 of the proof of Theorem G.3, `ridgeKernel_A_bounds`). -/
theorem perp_bounds {Pd Jc : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)
    (U : Matrix (Fin Pd) (Fin Jc) ℝ) (hU : Uᵀ * U = 1) (zf : Ω → ℝ) (ω : Ω) (hz : 0 < zf ω)
    {u : ℝ} (hZO : OpBound (sigEval (fun t => D.Z t ω) E.T E.m) (u * √(E.m : ℝ))) :
    opNorm (E.sampleK (fun ω' => (D.frame E U).Kperp E (zf ω') ω') ω).A
        ≤ u * u * (1 / zf ω) * (1 / (E.T : ℝ))
      ∧ (E.sampleK (fun ω' => (D.frame E U).Kperp E (zf ω') ω') ω).Lhat
        ≤ u * u * (1 / zf ω) * ((Pd : ℝ) / E.T) := by
  have hZp : OpBound (sigEval (fun t => (D.frame E U).Zperp t ω) E.T E.m) (u * √(E.m : ℝ)) := by
    have e : sigEval (fun t => (D.frame E U).Zperp t ω) E.T E.m
        = sigEval (fun t => D.Z t ω) E.T E.m * (1 - U * Uᵀ)ᵀ :=
      sigEval_mulVec (1 - U * Uᵀ) (fun t => D.Z t ω) E.T E.m
    rw [e]
    simpa only [mul_one] using hZO.mul (opBound_proj hU).transpose
  obtain ⟨h1, h2⟩ := ridgeKernel_A_bounds (fun t => (D.frame E U).Zperp t ω) hz E.T E.m hZp
  have hz1 : 0 ≤ 1 / zf ω := one_div_nonneg.2 hz.le
  have k1 : u ^ 2 * (1 / zf ω) / 4 * (1 / (E.T : ℝ)) ≤ u * u * (1 / zf ω) * (1 / (E.T : ℝ)) := by
    have : 0 ≤ u * u * (1 / zf ω) * (1 / (E.T : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_self_nonneg u) hz1) (one_div_nonneg.2 (Nat.cast_nonneg _))
    nlinarith
  have k2 : u ^ 2 * (1 / zf ω) / 4 * ((Pd : ℝ) / E.T) ≤ u * u * (1 / zf ω) * ((Pd : ℝ) / E.T) := by
    have : 0 ≤ u * u * (1 / zf ω) * ((Pd : ℝ) / E.T) :=
      mul_nonneg (mul_nonneg (mul_self_nonneg u) hz1) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    nlinarith
  refine ⟨(opNorm_le_of_opBound h1).trans (le_trans ?_ k1), h2.trans (le_trans ?_ k2)⟩
  · have := so_bound (u := u) (c := 1) hz (Nat.cast_nonneg E.m) (Nat.cast_nonneg E.T) zero_le_one
    simpa only [mul_one] using this
  · exact so_bound hz (Nat.cast_nonneg E.m) (Nat.cast_nonneg E.T) (Nat.cast_nonneg _)

/-- `|X₁^J − X₁^⊥ + ∑(w^J − w^⊥)ε² − σ_ε²(L̂^J − L̂_⊥)| = |tr(D(K^J'K^J − K_⊥'K_⊥))|/m` is at
most `J·Y/√T` with `Y` a polynomial in `u ≥ ‖S‖_op/√T, ‖S_O‖_op/√m, ‖Z_O‖_op/√m,
max ε²/√T, max |fε|/√T` and `z^{−1/2}` (the trace bound of Step 3 of the proof of Theorem G.2,
which holds for any diagonal `D` with `‖D‖_op = O_p(T^{1/2})`). -/
theorem r1_bound {Pd Jc : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)
    (U : Matrix (Fin Pd) (Fin Jc) ℝ) (hU : Uᵀ * U = 1) (z : ℝ) (ω : Ω) (hz : 0 < z)
    (hperp : ∀ t, (1 - (D.frameJ E U).U * (D.frameJ E U).Uᵀ) *ᵥ (D.frameJ E U).S t ω
      = (1 - (D.frameJ E U).U * (D.frameJ E U).Uᵀ) *ᵥ (D.frameJ E U).Z t ω)
    {u σ : ℝ} (hu : 0 ≤ u) (hσ : 0 ≤ σ)
    (hS : OpBound (sigTrain (fun t => D.sig E t ω) E.T) (u * √(E.T : ℝ)))
    (hSO : OpBound (sigEval (fun t => D.sig E t ω) E.T E.m) (u * √(E.m : ℝ)))
    (hZO : OpBound (sigEval (fun t => D.Z t ω) E.T E.m) (u * √(E.m : ℝ)))
    (heps : ∀ s : Fin E.T, E.eps ((s : ℕ) + 1) ω ^ 2 ≤ u * √(E.T : ℝ))
    (hfe : ∀ s : Fin E.T, |E.f s ω * E.eps ((s : ℕ) + 1) ω| ≤ u * √(E.T : ℝ)) :
    |(D.frameJ E U).trDiff E z ω
        (fun s => 2 * (E.f s ω * E.eps ((s : ℕ) + 1) ω) + E.eps ((s : ℕ) + 1) ω ^ 2 - σ)|
      ≤ (Jc : ℝ) * ((3 * u + σ) * (u ^ 3 * (1 + u * (1 / √z) / 2) * (1 / √z) ^ 3
          + u ^ 4 * (1 + u * (1 / √z) / 2) ^ 2 * (1 / √z) ^ 4)) * (1 / √(E.T : ℝ)) := by
  have hRHS : 0 ≤ (Jc : ℝ) * ((3 * u + σ) * (u ^ 3 * (1 + u * (1 / √z) / 2) * (1 / √z) ^ 3
          + u ^ 4 * (1 + u * (1 / √z) / 2) ^ 2 * (1 / √z) ^ 4)) * (1 / √(E.T : ℝ)) := by
    positivity
  rcases Nat.eq_zero_or_pos E.T with hT0 | hT0
  · haveI : IsEmpty (Fin E.T) := by rw [hT0]; infer_instance
    have h0 : (D.frameJ E U).trDiff E z ω
        (fun s => 2 * (E.f s ω * E.eps ((s : ℕ) + 1) ω) + E.eps ((s : ℕ) + 1) ω ^ 2 - σ) = 0 := by
      simp [FeedbackFrame.trDiff, Matrix.trace]
    rw [h0, abs_zero]
    exact hRHS
  rcases Nat.eq_zero_or_pos E.m with hm0 | hm0
  · have h0 : (D.frameJ E U).trDiff E z ω
        (fun s => 2 * (E.f s ω * E.eps ((s : ℕ) + 1) ω) + E.eps ((s : ℕ) + 1) ω ^ 2 - σ) = 0 := by
      simp [FeedbackFrame.trDiff, hm0]
    rw [h0, abs_zero]
    exact hRHS
  have ha : 1 ≤ √(E.T : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hT0)
  have hb : 0 < √(E.m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm0)
  have hc : 0 < √z := Real.sqrt_pos.2 hz
  have hUb := opBound_orthonormal hU
  have hcoord : (fun t => (D.frameJ E U).coord t ω) = fun t => Uᵀ *ᵥ D.sig E t ω :=
    funext fun t => D.frameJ_coord E U hU t ω
  have hLam : OpBound ((D.frameJ E U).Lam E ω) (u * √(E.T : ℝ)) := by
    have e : (D.frameJ E U).Lam E ω = sigTrain (fun t => D.sig E t ω) E.T * U := by
      show sigTrain (fun t => (D.frameJ E U).coord t ω) E.T = _
      rw [hcoord, sigTrain_mulVec, Matrix.transpose_transpose]
    rw [e]
    simpa only [mul_one] using hS.mul hUb
  have hLamO : OpBound ((D.frameJ E U).LamO E ω) (u * √(E.m : ℝ)) := by
    have e : (D.frameJ E U).LamO E ω = sigEval (fun t => D.sig E t ω) E.T E.m * U := by
      show sigEval (fun t => (D.frameJ E U).coord t ω) E.T E.m = _
      rw [hcoord, sigEval_mulVec, Matrix.transpose_transpose]
    rw [e]
    simpa only [mul_one] using hSO.mul hUb
  have hZp : OpBound (sigEval (fun t => (D.frameJ E U).Zperp t ω) E.T E.m) (u * √(E.m : ℝ)) := by
    have e : sigEval (fun t => (D.frameJ E U).Zperp t ω) E.T E.m
        = sigEval (fun t => D.Z t ω) E.T E.m * (1 - U * Uᵀ)ᵀ :=
      sigEval_mulVec (1 - U * Uᵀ) (fun t => D.Z t ω) E.T E.m
    rw [e]
    simpa only [mul_one] using hZO.mul (opBound_proj hU).transpose
  have hAp := (ridgeKernel_A_bounds (fun t => (D.frameJ E U).Zperp t ω) hz E.T E.m hZp).1
  have hm' : (E.m : ℝ) = √(E.m : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hT' : (E.T : ℝ) = √(E.T : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hz' : z = √z ^ 2 := (Real.sq_sqrt hz.le).symm
  have hKp : OpBound ((D.frameJ E U).Kperp E z ω)
      (u * √(E.m : ℝ) / (2 * √z * √(E.T : ℝ))) := by
    refine ((D.frameJ E U).Kperp_opBound E z ω).mono ?_
    have hop : opNorm ((D.frameJ E U).Aperp E z ω)
        ≤ (u * √(E.m : ℝ)) ^ 2 / (4 * z * E.m * E.T) := opNorm_le_of_opBound hAp
    have key : (E.m : ℝ) * ((u * √(E.m : ℝ)) ^ 2 / (4 * z * E.m * E.T))
        = (u * √(E.m : ℝ) / (2 * √z * √(E.T : ℝ))) ^ 2 :=
      key_alg hb hc (by linarith) hm' hz' hT'
    calc √((E.m : ℝ) * opNorm ((D.frameJ E U).Aperp E z ω))
        ≤ √((E.m : ℝ) * ((u * √(E.m : ℝ)) ^ 2 / (4 * z * E.m * E.T))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg _))
      _ = u * √(E.m : ℝ) / (2 * √z * √(E.T : ℝ)) := by
          rw [key, Real.sqrt_sq (by positivity)]
  have hG : OpBound ((D.frameJ E U).Gmat E z ω)
      (u * √(E.m : ℝ) + u * √(E.m : ℝ) / (2 * √z * √(E.T : ℝ)) * (u * √(E.T : ℝ))) := by
    have e : (D.frameJ E U).Gmat E z ω
        = (D.frameJ E U).LamO E ω + (-1 : ℝ) • ((D.frameJ E U).Kperp E z ω * (D.frameJ E U).Lam E ω) := by
      simp only [FeedbackFrame.Gmat, neg_one_smul, sub_eq_add_neg]
    rw [e]
    refine (hLamO.add ((hKp.mul hLam).smul (-1))).mono (le_of_eq ?_)
    simp
  have hd : ∀ s : Fin E.T,
      |2 * (E.f s ω * E.eps ((s : ℕ) + 1) ω) + E.eps ((s : ℕ) + 1) ω ^ 2 - σ|
        ≤ 3 * u * √(E.T : ℝ) + σ := by
    intro s
    have h1 := abs_le.mp (hfe s)
    have h2 := heps s
    have h3 : 0 ≤ E.eps ((s : ℕ) + 1) ω ^ 2 := sq_nonneg _
    have h4 : 0 ≤ u * √(E.T : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  have htr := (D.frameJ E U).abs_trDiff_le E z ω hU hperp hz hLam hG hKp _ hd
  refine htr.trans ?_
  exact alg_r1 (Nat.cast_nonneg _) hu ha hb hc hσ hz' hm' hT'

theorem abs_le_of_split {a B R Q k : ℝ} (h : a = B + R + Q) (hB : |B| ≤ k) :
    |a| ≤ k + |R| + |Q| := by
  rw [h]
  exact (abs_add_three _ _ _).trans (by linarith)

/-- The pointwise split in the proof of (G.12): `2X₁ + ∑wε² − σ_ε²L̂` is the `K → K^J` part
(bounded by the perturbation bounds of Step 3 of the proof of Theorem G.3, `≤ C̄ϖ`), plus the
`K^J → K_⊥` trace term, plus the `K_⊥` part `N̂_⊥ − q_⊥ − σ_ε²L̂_⊥`. -/
theorem T3_pointwise {Pd Jc : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)
    (U : Matrix (Fin Pd) (Fin Jc) ℝ) (zf : Ω → ℝ) (ω : Ω) (σ Cbϖ : ℝ) (hσ : 0 ≤ σ)
    (b1 : |feedbackX1 E (fun _ => D.Kfb E (zf ω) ω) ω
      - feedbackX1 E (fun _ => D.KJ E U (zf ω) ω) ω| ≤ Cbϖ)
    (b4 : |∑ s : Fin E.T, ((E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).w s
        - (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).w s) * E.eps ((s : ℕ) + 1) ω ^ 2| ≤ Cbϖ)
    (b5 : Real.sqrt E.T * |(E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).Lhat
        - (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).Lhat| ≤ Cbϖ) :
    |2 * ∑ s, (E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω).w s
          * (E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω).fIS s
          * (E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω).eIS s
        + (∑ s, (E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω).w s
            * (E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω).eIS s ^ 2
          - σ * (E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω).Lhat)|
      ≤ (3 + σ) * Cbϖ
        + |(D.frameJ E U).trDiff E (zf ω) ω
            (fun s => 2 * (E.f s ω * E.eps ((s : ℕ) + 1) ω) + E.eps ((s : ℕ) + 1) ω ^ 2 - σ)|
        + |(E.sampleK (fun ω' => (D.frame E U).Kperp E (zf ω') ω') ω).Nhat
            - (E.sampleK (fun ω' => (D.frame E U).Kperp E (zf ω') ω') ω).q
            - σ * (E.sampleK (fun ω' => (D.frame E U).Kperp E (zf ω') ω') ω).Lhat| := by
  have hx : E.sampleK (fun ω' => D.Kfb E (zf ω') ω') ω
      = E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω := sampleK_congr E rfl
  have hp : E.sampleK (fun ω' => (D.frame E U).Kperp E (zf ω') ω') ω
      = E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω := sampleK_congr E rfl
  rw [hx, hp, Sample_Nhat_eq]
  have hX : ∀ {K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ}, feedbackX1 E K ω
      = ∑ s, (E.sampleK K ω).w s * (E.sampleK K ω).fIS s * (E.sampleK K ω).eIS s := rfl
  rw [hX, hX] at b1
  have hW : ∀ {K K' : Ω → Matrix (Fin E.m) (Fin E.T) ℝ},
      ∑ s : Fin E.T, ((E.sampleK K ω).w s - (E.sampleK K' ω).w s) * E.eps ((s : ℕ) + 1) ω ^ 2
        = ∑ s, (E.sampleK K ω).w s * (E.sampleK K ω).eIS s ^ 2
          - ∑ s, (E.sampleK K' ω).w s * (E.sampleK K' ω).eIS s ^ 2 := by
    intro K K'
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [sub_mul]; rfl
  rw [hW] at b4
  have hc0 : 0 ≤ Cbϖ := (abs_nonneg _).trans b1
  have hL : |(E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).Lhat
      - (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).Lhat| ≤ Cbϖ := by
    rcases Nat.eq_zero_or_pos E.T with h0 | h0
    · haveI : IsEmpty (Fin E.T) := by rw [h0]; infer_instance
      simp only [Sample.Lhat, Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        abs_zero]
      exact hc0
    · have h1 : 1 ≤ √(E.T : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h0)
      nlinarith [abs_nonneg ((E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).Lhat
        - (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).Lhat)]
  have e12 : (D.frameJ E U).trDiff E (zf ω) ω
        (fun s => 2 * (E.f s ω * E.eps ((s : ℕ) + 1) ω) + E.eps ((s : ℕ) + 1) ω ^ 2 - σ)
      = 2 * (∑ s, (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).w s
              * (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).fIS s
              * (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).eIS s
            - ∑ s, (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).w s
              * (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).fIS s
              * (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).eIS s)
        + (∑ s, (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).w s
              * (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).eIS s ^ 2
            - ∑ s, (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).w s
              * (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).eIS s ^ 2)
        - σ * ((E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).Lhat
            - (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).Lhat) := by
    rw [← (D.frameJ E U).sum_mul_w_sub E (zf ω) ω]
    exact (sum_comb (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).w
      (E.sampleK (fun _ => (D.frameJ E U).Kperp E (zf ω) ω) ω).w (fun s => E.f s ω)
      (fun s => E.eps ((s : ℕ) + 1) ω) σ).symm
  rw [e12]
  set X1 := ∑ s, (E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).w s
    * (E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).fIS s
    * (E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).eIS s
  set Y1 := ∑ s, (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).w s
    * (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).fIS s
    * (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).eIS s
  set W1 := ∑ s, (E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).w s
    * (E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).eIS s ^ 2
  set V1 := ∑ s, (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).w s
    * (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).eIS s ^ 2
  set L1 := (E.sampleK (fun _ => D.Kfb E (zf ω) ω) ω).Lhat
  set M1 := (E.sampleK (fun _ => D.KJ E U (zf ω) ω) ω).Lhat
  have hB : |2 * (X1 - Y1) + (W1 - V1) - σ * (L1 - M1)| ≤ (3 + σ) * Cbϖ := by
    have k1 := abs_le.mp b1
    have k4 := abs_le.mp b4
    have kL := abs_le.mp hL
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left kL.1 hσ, mul_le_mul_of_nonneg_left kL.2 hσ]
  refine abs_le_of_split ?_ hB
  ring

/-- The last step of the proof of (G.12): `2X₁ + ∑ w_sε_s² − σ_ε²L̂ = o_p(1)` for the actual
ridge weights, by the `O_p^u(τ_J)` argument: for each `J`, the `K → K^J` part is `≤ C̄ϖ` (Step 3 of
the proof of Theorem G.3), the `K^J → K_⊥` trace term is `O_p(J/√T)`, and the `K_⊥` part is
`o_p(1)` (`perp_piece`). -/
theorem llg1_T3 {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    (z C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hG : GeneralHypRatio P E D z C sigLow)
    (hframe : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J)) (hσ : 0 < sigEps)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C') :
    LittleOP P (fun n ω =>
      2 * ∑ s, ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).w s
          * ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).fIS s
          * ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).eIS s
        + (∑ s, ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).w s
            * ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).eIS s ^ 2
          - sigEps * ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).Lhat)) := by
  obtain ⟨hϖ, Cb, hCbT, hCb0, hbd⟩ :=
    general_step3_perturbation_of_bounded_ratio hG UJ (fun n J => (hframe n J).1)
  obtain ⟨Cv, rv, hCv0, hvb, hCvT, hrv⟩ := hϖ
  obtain ⟨sb, hsb, hnorm⟩ := general_step1_norms_of_bounded_ratio hG
  have hτ := thm_general_feedback_tau_of_bounded_ratio hG UJ hframe
  have hm := (general_feedback_hyps_of_bounded_ratio hG).m_tendsto
  have hσ0 := hσ.le
  have hu : BigOP P (fun n ω => |sb n ω|) := hsb.abs
  have hv : BigOP P (fun n ω => √(1 / z n ω)) := hG.z_inv.sqrt
  have hPT : BigOP P (fun n (_ : Ω) => (Pd n : ℝ) / (E n).T) := by
    obtain ⟨c, hc⟩ := hG.PT
    exact BigOP.of_bigO1 ⟨c, hc.mono fun n hn => by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]; exact hn⟩
  have hsbu : ∀ n ω (x : ℝ), 0 ≤ x → sb n ω * x ≤ |sb n ω| * x :=
    fun n ω x hx => mul_le_mul_of_nonneg_right (le_abs_self _) hx
  -- the `K_⊥` part, for each `J`
  have hr2 : ∀ J, LittleOP P (fun n ω =>
      ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω).Nhat
      - ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω).q
      - sigEps * ((E n).sampleK
          (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω).Lhat) := by
    intro J
    have hb := fun (n : ℕ) (ω : Ω) => perp_bounds (D n) (E n) (UJ n J) (hframe n J).1 (z n) ω
      (hG.z_pos n ω) (u := |sb n ω|)
      ((hnorm n ω).2.2.2.2.2.1.mono (hsbu n ω _ (Real.sqrt_nonneg _)))
    refine perp_piece E (fun n ω => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω) ω)
      (fun n t s => ?_) C C' sigLow sigEps hm hG.innov hG.C_bigOP hmix hC' ?_ ?_ ?_
    · exact measurable_ridgeKernel (fun t ω => ((D n).frame (E n) (UJ n J)).Zperp t ω)
        (fun t i => by
          simp only [FeedbackFrame.Zperp, GeneralDesign.frame, Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum _ fun k _ => (hG.Z_meas n t k).const_mul _)
        (hG.z_meas n) _ _ t s
    · refine BigOP.of_abs_le' (((hu.mul hu).mul hG.z_inv).mul hPT) fun n ω => ?_
      simp only [Pi.mul_apply]
      rw [abs_of_nonneg (Sample.Lhat_nonneg _)]
      exact (hb n ω).2.trans (le_abs_self _)
    · refine LittleOP.of_abs_le ((littleOP_inv hG.T_tendsto).mul_bigOP ((hu.mul hu).mul hG.z_inv))
        fun n ω => ?_
      simp only [Pi.mul_apply]
      rw [abs_of_nonneg (opNorm_nonneg _)]
      exact (hb n ω).1.trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
    · refine BigOP.of_abs_le' (((hu.mul hu).mul hu).mul hG.z_inv) fun n ω => ?_
      simp only [Pi.mul_apply]
      set x := (E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω
      have hf2 : ∑ s, x.fIS s ^ 2 ≤ |sb n ω| * (E n).T := by
        have h := (hnorm n ω).2.2.2.2.2.2.1
        rw [vnorm_sq] at h
        have e : ∑ s, x.fIS s ^ 2 = (E n).fV ω ⬝ᵥ (E n).fV ω := by
          simp only [dotProduct, sq]; rfl
        rw [e]
        exact h.trans (hsbu n ω _ (Nat.cast_nonneg _))
      have hz1 : 0 ≤ 1 / z n ω := one_div_nonneg.2 (hG.z_pos n ω).le
      have hA0 : 0 ≤ |sb n ω| * |sb n ω| * (1 / z n ω) * (1 / ((E n).T : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_self_nonneg _) hz1) (one_div_nonneg.2 (Nat.cast_nonneg _))
      have hq := (Sample_q_le x).trans (mul_le_mul (hb n ω).1 hf2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA0)
      rw [abs_of_nonneg (Sample_q_nonneg x)]
      refine hq.trans (le_trans ?_ (le_abs_self _))
      rcases eq_or_ne ((E n).T : ℝ) 0 with h0 | h0
      · rw [h0]; simp only [div_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) hz1
      · apply le_of_eq
        field_simp
  -- the `K^J → K_⊥` trace term, for each `J ≥ 1`
  have hY : BigOP P (fun n ω => (3 * |sb n ω| + sigEps)
      * (|sb n ω| ^ 3 * (1 + |sb n ω| * √(1 / z n ω) / 2) * √(1 / z n ω) ^ 3
        + |sb n ω| ^ 4 * (1 + |sb n ω| * √(1 / z n ω) / 2) ^ 2 * √(1 / z n ω) ^ 4)) := by
    have hw := (BigOP.const' (P := P) 1).add ((hu.mul hv).mul (BigOP.const' (1 / 2 : ℝ)))
    have h3 := ((BigOP.const' (P := P) 3).mul hu).add (BigOP.const' sigEps)
    refine BigOP.of_abs_le' (h3.mul (((((hu.mul hu).mul hu).mul hw).mul ((hv.mul hv).mul hv)).add
      (((((hu.mul hu).mul hu).mul hu).mul (hw.mul hw)).mul (((hv.mul hv).mul hv).mul hv))))
      fun n ω => le_of_eq (congrArg abs ?_)
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  have hr1 : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
      ((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
        (fun s => 2 * ((E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)
          + (E n).eps ((s : ℕ) + 1) ω ^ 2 - sigEps)) := by
    intro J _
    refine LittleOP.of_abs_le ((littleOP_inv_sqrt hG.T_tendsto).mul_bigOP
      ((BigOP.const' (J : ℝ)).mul hY))
      fun n ω => ?_
    obtain ⟨hS, hSO, -, -, -, hZO, -, -, -, heps, hfe⟩ := hnorm n ω
    have hb := r1_bound (D n) (E n) (UJ n J) (hframe n J).1 (z n ω) ω (hG.z_pos n ω)
      ((general_frameJ_hyp_of_bounded_ratio hG n (UJ n J) (hframe n J).1).perp · ω) (abs_nonneg (sb n ω)) hσ0
      (hS.mono (hsbu n ω _ (Real.sqrt_nonneg _))) (hSO.mono (hsbu n ω _ (Real.sqrt_nonneg _)))
      (hZO.mono (hsbu n ω _ (Real.sqrt_nonneg _)))
      (fun s => (heps s).trans (hsbu n ω _ (Real.sqrt_nonneg _)))
      (fun s => (hfe s).trans (hsbu n ω _ (Real.sqrt_nonneg _)))
    have h1z : 1 / √(z n ω) = √(1 / z n ω) := by rw [one_div, one_div, Real.sqrt_inv]
    rw [h1z] at hb
    have hY0 : 0 ≤ (3 * |sb n ω| + sigEps)
        * (|sb n ω| ^ 3 * (1 + |sb n ω| * √(1 / z n ω) / 2) * √(1 / z n ω) ^ 3
          + |sb n ω| ^ 4 * (1 + |sb n ω| * √(1 / z n ω) / 2) ^ 2 * √(1 / z n ω) ^ 4) := by
      positivity
    have hJc : ((min J (Pd n) : ℕ) : ℝ) ≤ J := Nat.cast_le.2 (min_le_left _ _)
    refine hb.trans (le_trans ?_ (le_abs_self _))
    simp only [Pi.mul_apply]
    calc ((min J (Pd n) : ℕ) : ℝ) * _ * (1 / √((E n).T : ℝ))
        ≤ (J : ℝ) * _ * (1 / √((E n).T : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJc hY0) (by positivity)
      _ = _ := by ring
  -- the `O_p^u(τ_J)` bound and the diagonal argument
  refine littleOP_of_bigOPu_small (d := fun J n _ => (D n).tau (UJ n J)) ?_ fun ε hε => ?_
  · refine ⟨fun J n ω => (3 + sigEps) * Cb J n ω * Cv J n ω,
      fun J n ω => (3 + sigEps) * Cb J n ω * rv J n ω
        + |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
            (fun s => 2 * ((E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)
              + (E n).eps ((s : ℕ) + 1) ω ^ 2 - sigEps)|
        + |((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω).Nhat
            - ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω).q
            - sigEps * ((E n).sampleK
                (fun ω' => ((D n).frame (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω).Lhat|,
      fun J n ω => mul_nonneg (mul_nonneg (by linarith) (hCb0 J n ω)) (hCv0 J n ω),
      fun J hJ n ω => ?_, unifTight_mul hCbT hCvT hCb0 hCv0 (3 + sigEps) (by linarith),
      fun J hJ => ?_⟩
    · obtain ⟨b1, -, -, b4, b5⟩ := hbd J hJ n ω
      have hp := T3_pointwise (D n) (E n) (UJ n J) (z n) ω sigEps
        (Cb J n ω * (D n).varpi (E n) (UJ n J) ω) hσ0 b1 b4 b5
      have k1 : Cb J n ω * (D n).varpi (E n) (UJ n J) ω
          ≤ Cb J n ω * (Cv J n ω * (D n).tau (UJ n J) + rv J n ω) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvb J hJ n ω)) (hCb0 J n ω)
      have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 3 + sigEps by linarith)
      have k3 : (3 + sigEps) * (Cb J n ω * (Cv J n ω * (D n).tau (UJ n J) + rv J n ω))
          = (3 + sigEps) * Cb J n ω * Cv J n ω * (D n).tau (UJ n J)
            + (3 + sigEps) * Cb J n ω * rv J n ω := by ring
      beta_reduce
      linarith
    · refine LittleOP.of_abs_le (((((hrv J hJ).mul_bigOP (unifTight_bigOP hCbT hCb0 hJ)).const_mul
        (3 + sigEps)).add (LittleOP.abs' (hr1 J hJ))).add (LittleOP.abs' (hr2 J)))
        fun n ω => le_of_eq ?_
      congr 1
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
  · obtain ⟨J₀, hJ₀⟩ := hτ ε hε
    exact ⟨max J₀ 1, le_max_right _ _, fun n ω => by
      rw [abs_of_nonneg (show 0 ≤ (D n).tau (UJ n (max J₀ 1)) from Real.sqrt_nonneg _)]
      exact hJ₀ _ (le_max_left _ _) n⟩

end CaseBAux

/-! ## Theorem 1(b) and (G.12) -/

/-- (G.12): under the hypotheses of Theorem G.3 together with `P/T = O(1)` (`GeneralHypRatio`),
with `f_t`, `ε_{t+1}`, `σ²_{t+1}` given `𝒢_t^Z`, (A.1) given `𝓗_Z` with `C'_Z = O_p(1)`
(`hmix`, `hC'`), a non-random `σ_ε² > 0` (`hσ`), and ridge weights on the actual signals (`hK`),
`MSE_OOS(f̂) = σ_ε²(1 + 𝓛̂) + 𝓑̂ − Ξ + o_p(1)`, with `Ξ` the feedback term ((G.1),
`feedbackXi`). No condition on the cross-leverages is needed.
`UJ n J` are top-`J` eigenframes of `Ω_n` (`hframe`), as in `AssFeedbackRobRatio`: the proof
approximates `K` by the ridge weights of the leading `J` directions; such frames always
exist (`Ω_n` is symmetric), so `hframe` restricts nothing.
No condition on `E[σ²_{t+1} | 𝓗_Z]` is assumed: the proof uses (A.1) only through the
conditional second moment `E[(∑ w_t(σ²_t − σ_ε²))² | 𝓗_Z] ≤ C'_Z ∑ w_t²`, which needs no
conditional mean.
Used by `llg1_case_b_of_xi` and `paper_llg1_case_b`. -/
theorem llg1_feedback_expansion {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    (z C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hG : GeneralHypRatio P E D z C sigLow)
    (hframe : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J))
    (hσ : 0 < sigEps)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω) (z n ω) (E n).T (E n).m) :
    LittleOP P (fun n ω => ((E n).sample ω).mse - sigEps * (1 + ((E n).sample ω).Lhat)
      - ((E n).sample ω).Bhat + feedbackXi (E n) (E n).K ω) := by
  have hH := general_feedback_hyps_of_bounded_ratio hG
  have hm := hH.m_tendsto
  have hT1 := CaseBAux.fEta_piece E C sigLow hm hG.innov hG.C_bigOP
    (BigOP.of_abs_le' hH.a fun _ _ => le_rfl)
  have hT2 := CaseBAux.noise_piece E C C' sigLow sigEps hm hG.innov hG.C_bigOP hmix hC'
  have hT3 := CaseBAux.llg1_T3 E D z C C' sigLow sigEps UJ hG hframe hσ hmix hC'
  have hI := paper_thm_feedback_identity E (fun n ω => (D n).Kfb (E n) (z n ω) ω)
    (fun n => (E n).G) C sigLow hm hH.assF hH.C_bigOP hH.a hH.Bhat hH.epsAeps
  have hT1' : LittleOP P (fun n ω => avgO (fun t =>
      ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).fO t
        * ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).eO t)) :=
    LittleOP.of_abs_le hT1 fun _ _ => le_rfl
  have hT2' : LittleOP P (fun n ω => avgO (fun t =>
      ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).eO t ^ 2) - sigEps) :=
    LittleOP.of_abs_le hT2 fun _ _ => le_rfl
  refine LittleOP.of_abs_le ((((hT1'.const_mul 2).add hT2').add hT3).sub hI)
    fun n ω => le_of_eq (congrArg abs ?_)
  rw [caseB_sample_eq (hK n) ω,
    feedbackXi_congr (E n) (K' := fun ω' => (D n).Kfb (E n) (z n ω') ω') (hK n ω)]
  simp only [Pi.add_apply, Pi.sub_apply]
  exact CaseBAux.Sample_identity _ _ _

/-- The `Ξ ≤ o_p(1)` form of Theorem 1(b), stated after (G.12): under the hypotheses of
`llg1_feedback_expansion`, if `Ξ ≤ o_p(1)` (`liminf (0 − Ξ) ≥ 0` in probability, `hXi`), then
(23) holds: `liminf MSE_OOS/(1 + 𝓛̂) ≥ σ_ε²` in probability. This is weaker than
Assumption 7: no cross-leverage condition. (Exactness for `f ≡ 0` needs `Ξ = o_p(1)`;
see `paper_llg1_case_b`.) -/
theorem llg1_case_b_of_xi {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    (z C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hG : GeneralHypRatio P E D z C sigLow)
    (hframe : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J))
    (hσ : 0 < sigEps)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω) (z n ω) (E n).T (E n).m)
    (hXi : LiminfGeInProb P (fun _ _ => 0) (fun n ω => feedbackXi (E n) (E n).K ω)) :
    LiminfGeInProb P (fun n ω => ((E n).sample ω).mse / (1 + ((E n).sample ω).Lhat))
      (fun _ _ => sigEps) := by
  have h := llg1_feedback_expansion E D z C C' sigLow sigEps UJ hG hframe hσ hmix hC' hK
  have hB : LiminfGeInProb P (fun n ω => ((E n).sample ω).Bhat - feedbackXi (E n) (E n).K ω)
      (fun _ _ => 0) := by
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hXi δ hδ)
      (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := (paper_dec ((E n).sample ω)).2.1
    linarith
  have hD : ∀ n ω, 1 ≤ 1 + ((E n).sample ω).Lhat := fun n ω => by
    linarith [((E n).sample ω).Lhat_nonneg]
  refine LiminfGeInProb.of_sub_eq ((hB.add_littleOP h).div_of_one_le hD) fun n ω => ?_
  have h0 : (1 + ((E n).sample ω).Lhat) ≠ 0 := (lt_of_lt_of_le one_pos (hD n ω)).ne'
  simp only [Pi.add_apply]
  field_simp
  ring

/-- Theorem 1, case (b): if `f̂` is ridge regression on signals that may respond to return
shocks (`hK`) and Assumption 7 holds (`AssFeedbackLlg`), then
`liminf MSE_OOS/(1 + 𝓛̂) ≥ σ_ε²` in probability (23), with equality up to `o_p(1)` if
`f_t = 0` for all `t`. "`f ≡ 0`" refers to the `𝒢^Z`-conditional mean; `σ_ε²` is the variance
given `𝓗_Z` alone, `E[ε²_{t+1} | 𝓗_Z] = σ_ε²` (`var_H`), while the
`𝒢^Z`-conditional variance `σ²_{t+1}` may respond to past shocks.
`T, T_OOS → ∞` and `T/T_OOS = O(1)` follow from `GeneralHypRatio`. The conclusion has the form of
`paper_llg1_case_a`. -/
theorem paper_llg1_case_b {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    (z C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hA : AssFeedbackLlg P E D z C C' sigLow sigEps UJ)
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω) (z n ω) (E n).T (E n).m) :
    LiminfGeInProb P (fun n ω => ((E n).sample ω).mse / (1 + ((E n).sample ω).Lhat))
      (fun _ _ => sigEps) ∧
    ((∀ n t ω, (E n).f t ω = 0) →
      LittleOP P (fun n ω => ((E n).sample ω).mse / (1 + ((E n).sample ω).Lhat) - sigEps)) := by
  obtain ⟨hXi0, -⟩ := thm_general_feedback_i_of_bounded_ratio hA.hyp UJ hA.frame hA.gammaH hA.gammaA
  have hXi : LittleOP P (fun n ω => feedbackXi (E n) (E n).K ω) :=
    LittleOP.of_abs_le hXi0 fun n ω => le_of_eq (by
      rw [GeneralDesign.xi_eq_feedbackXi (D n) (E n) (z n) ω,
        feedbackXi_congr (E n) (K' := fun ω' => (D n).Kfb (E n) (z n ω') ω') (hK n ω)])
  have h := llg1_feedback_expansion E D z C C' sigLow sigEps UJ hA.hyp hA.frame hA.sigEps_pos
    hA.volMix hA.C'_bigOP hK
  refine ⟨llg1_case_b_of_xi E D z C C' sigLow sigEps UJ hA.hyp hA.frame hA.sigEps_pos
    hA.volMix hA.C'_bigOP hK (LiminfGeInProb.of_littleOP_sub
      (LittleOP.of_abs_le hXi fun n ω => by simp only [Pi.sub_apply, zero_sub, abs_neg, le_refl])),
    fun hf => ?_⟩
  refine LittleOP.of_abs_le (h.sub hXi) fun n ω => ?_
  have hD : 1 ≤ 1 + ((E n).sample ω).Lhat := by linarith [((E n).sample ω).Lhat_nonneg]
  have hB0 : ((E n).sample ω).Bhat = 0 :=
    (RobustPieces.Bhat_eq_zero (K := (E n).K) (hf n) ω :)
  have e : ((E n).sample ω).mse / (1 + ((E n).sample ω).Lhat) - sigEps
      = (((E n).sample ω).mse - sigEps * (1 + ((E n).sample ω).Lhat) - ((E n).sample ω).Bhat
          + feedbackXi (E n) (E n).K ω - feedbackXi (E n) (E n).K ω)
        / (1 + ((E n).sample ω).Lhat) := by
    rw [hB0]
    field_simp
    ring
  simp only [Pi.sub_apply]
  rw [e, abs_div, abs_of_pos (lt_of_lt_of_le one_pos hD)]
  exact div_le_self (abs_nonneg _) hD

end LimitsToLearning
