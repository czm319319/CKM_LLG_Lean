import LimitsToLearning.GeneralFeedback

/-!
# Theorem G.3 and Theorem 2(b) under the hypotheses of Theorem G.3

Theorem G.3 assumes no bound on `P/T`, and neither does Assumption 6, which refers to the
hypotheses of Theorem G.3, so case (b) of Theorem 2 holds without `P/T = O(1)`. By contrast,
(G.12), Assumption 7 (Theorem 1(b)) and Assumption 9 (Proposition G.3) take the hypotheses of
Theorem G.3 together with `P/T = O(1)`; those results use `GeneralHypRatio` (FeedbackSetup.lean)
and the forms of Theorem G.3 in GeneralFeedback.lean.

This file proves Theorem G.3 (`paper_thm_general_feedback_tau`, `paper_thm_general_feedback_xi`,
`paper_thm_general_feedback_i`, `paper_thm_general_feedback_ii`) and Theorem 2(b)
(`paper_thm_robust_llg_case_b_i`, `paper_thm_robust_llg_case_b_ii`) under
* `GeneralHyp`, the hypotheses of Theorem G.3: `GeneralHypRatio` without the field `PT`
  (`P/T = O(1)`);
* `AssFeedbackRob`, Assumption 6: `AssFeedbackRobRatio` with `GeneralHyp` in place of
  `GeneralHypRatio`.
`GeneralHypRatio.dropRatio` and `AssFeedbackRobRatio.dropRatio` show that `GeneralHypRatio` and
`AssFeedbackRobRatio` imply them, so every theorem here also holds under `GeneralHypRatio`.

Step 1 of the proof of Theorem G.3 bounds `L̂` by the rank bound
`L̂ = ‖K‖_F²/m ≤ T‖K‖_op²/m ≤ ‖S̃_O‖²/(4zm)`, which needs no bound on `P/T`. The Lean proofs use
the same rank bound (`frob_sq_le_of_opBound`), and the proofs in GeneralFeedback.lean never use
`GeneralHypRatio.PT`. Each step of the proof stated here under `GeneralHyp` (e.g.
`general_step1_norms`) has the same statement and proof as the form under `GeneralHypRatio` in
GeneralFeedback.lean (`general_step1_norms_of_bounded_ratio`); `GeneralHyp.m_tendsto` corresponds
to `GeneralHypRatio.m_tendsto`, and helpers that do not take a `GeneralHypRatio` are those of
GeneralFeedback.lean. The lemmas with the suffix `_highDim` are the helpers of CaseB.lean without
the suffix, used here for Theorem 2(b).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The hypotheses of Theorem G.3: `GeneralHypRatio` without `P/T = O(1)` (field `PT`). Every
other field is that of `GeneralHypRatio`:
* (G.6) with `sup_T tr Ω = sup_n ∑_j ‖φ_j‖² < ∞` and
  `lim_k sup_T ∑_{j≥k} ‖φ_j‖² = 0`; `Z_t` (and `f_t`) `𝓗_Z`-measurable;
* `T → ∞`, `m/T` bounded away from zero;
* `z > 0` `𝓗_Z`-measurable with `z⁻¹ = O_p(1)`; the innovation conditions of
  Theorem G.2 with `C_Z = O_p(1)`;
* `‖Z'Z‖_op/T`, `‖Z_O'Z_O‖_op/m` and the training and evaluation averages of `f_t⁴` are
  `O_p(1)`. -/
structure GeneralHyp (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (z C : ℕ → Ω → ℝ) (sigLow : ℝ) : Prop where
  T_tendsto : Tendsto (fun n => (E n).T) atTop atTop
  ratio : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ((E n).m : ℝ) / (E n).T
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

/-- `GeneralHypRatio` implies `GeneralHyp` (drop the field `PT`). -/
theorem GeneralHypRatio.dropRatio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) : GeneralHyp P E D z C sigLow :=
  { T_tendsto := hG.T_tendsto, ratio := hG.ratio, φ_summable := hG.φ_summable,
    trace_bdd := hG.trace_bdd, tail := hG.tail, innov := hG.innov, C_bigOP := hG.C_bigOP,
    Z_meas := hG.Z_meas, z_meas := hG.z_meas, z_pos := hG.z_pos, z_inv := hG.z_inv,
    ZZ := hG.ZZ, ZZO := hG.ZZO, f4 := hG.f4, f4O := hG.f4O }

/-- Assumption 6: `AssFeedbackRobRatio` with the hypotheses of Theorem G.3 (`GeneralHyp`, no
`P/T = O(1)`); the other fields are those of `AssFeedbackRobRatio`. -/
structure AssFeedbackRob (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (z C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ) : Prop where
  hyp : GeneralHyp P E D z C sigLow
  frame : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J)
  gammaH : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
    vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω))
  gammaA : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
    vnorm (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω))

/-- `AssFeedbackRobRatio` implies `AssFeedbackRob`. -/
theorem AssFeedbackRobRatio.dropRatio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    {UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ}
    (hA : AssFeedbackRobRatio P E D z C sigLow UJ) : AssFeedbackRob P E D z C sigLow UJ :=
  ⟨hA.hyp.dropRatio, hA.frame, hA.gammaH, hA.gammaA⟩

/-! ## The steps of the proof of Theorem G.3 under `GeneralHyp`

The declarations of GeneralFeedback.lean that take a `GeneralHypRatio` (names ending in
`_of_bounded_ratio`), stated with `GeneralHyp` in place of `GeneralHypRatio` and the name without
that ending, with the same proofs; none uses `P/T = O(1)`. -/

/-- The frame of `S^J` satisfies the hypotheses of the lowrank core (Step 2 of the proof of
Theorem G.3): with `U'U = I`, `Λ^𝓗_t = U'Z_t` is `𝓗_Z`-measurable and
`(I − UU')S^J_t = (I − UU')Z_t`. -/
theorem general_frameJ_hyp {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) (n : ℕ) {J : ℕ} (U : Matrix (Fin (Pd n)) (Fin J) ℝ)
    (hU : Uᵀ * U = 1) :
    LowRankFrameHyp P (E n) ((D n).frameJ (E n) U) (z n) (C n) sigLow := by
  have hcH : ∀ t ω, ((D n).frameJ (E n) U).coordH (E n) t ω = Uᵀ *ᵥ (D n).Z t ω := by
    intro t ω
    simp only [FeedbackFrame.coordH, FeedbackFrame.coord, FeedbackFrame.thetaEps,
      GeneralDesign.frameJ, GeneralDesign.sigJ, GeneralDesign.feed, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mulVec_sum,
      Matrix.mulVec_smul]
    abel
  have hPU : (1 - U * Uᵀ) * (U * Uᵀ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU,
      Matrix.one_mul, sub_self]
  refine
    { innov := hG.innov n
      Z_meas := hG.Z_meas n
      coordH_meas := fun t i => ?_
      z_meas := hG.z_meas n
      z_pos := hG.z_pos n
      U_orth := hU
      perp := fun t ω => ?_ }
  · simp only [hcH, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun p _ => measurable_const.mul (hG.Z_meas n t p)
  · simp only [GeneralDesign.frameJ, GeneralDesign.sigJ, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      hPU, Matrix.zero_mulVec, add_zero]

/-- **Step 1 of the proof of Theorem G.3: uniform norms**, the `J`-free part: one `O_p(1)`
sequence `sb` with `‖S‖_op, ‖F‖_op, ‖Z‖_op ≤ sb√T`, `‖S_O‖_op, ‖F_O‖_op, ‖Z_O‖_op ≤ sb√m`,
`‖f‖², ‖ε‖² ≤ sb T`, `a ≤ sb`, `max_s ε²_{s+1} ≤ sb√T`, `max_s |f_sε_{s+1}| ≤ sb√T`.
Every `J`-dependent norm of Step 1 follows deterministically (`‖S^J‖_op ≤ ‖Z‖_op + ‖F‖_op`,
`ridgeKernel_A_bounds`, `Kperp_opBound`, and the rank bound `L̂ = ‖K‖_F²/m ≤ T‖K‖_op²/m`). -/
theorem general_step1_norms [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) :
    ∃ sb : ℕ → Ω → ℝ, BigOP P sb ∧ ∀ n ω,
      OpBound (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T) (sb n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
          (sb n ω * Real.sqrt (E n).m)
      ∧ OpBound (sigTrain (fun t => (D n).feed (E n) t ω) (E n).T) (sb n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).feed (E n) t ω) (E n).T (E n).m)
          (sb n ω * Real.sqrt (E n).m)
      ∧ OpBound (sigTrain (fun t => (D n).Z t ω) (E n).T) (sb n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m) (sb n ω * Real.sqrt (E n).m)
      ∧ vnorm ((E n).fV ω) ^ 2 ≤ sb n ω * (E n).T
      ∧ vnorm ((E n).epsV ω) ^ 2 ≤ sb n ω * (E n).T
      ∧ ((E n).sample ω).a ≤ sb n ω
      ∧ (∀ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω ^ 2 ≤ sb n ω * Real.sqrt (E n).T)
      ∧ (∀ s : Fin (E n).T,
          |(E n).f s ω * (E n).eps ((s : ℕ) + 1) ω| ≤ sb n ω * Real.sqrt (E n).T) := by
  obtain ⟨B, hB⟩ := hG.trace_bdd
  set x1 : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt (opNorm (psiHat (sigTrain (fun t => (D n).Z t ω) (E n).T))) with hx1
  set x2 : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt (opNorm (psiHat (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m))) with hx2
  set x3 : ℕ → Ω → ℝ := fun n ω =>
    frob (convRows (E n) (D n).φ 0 (E n).T ω) / Real.sqrt (E n).T with hx3
  set x4 : ℕ → Ω → ℝ := fun n ω =>
    frob (convRows (E n) (D n).φ (E n).T (E n).m ω) / Real.sqrt (E n).m with hx4
  set x5 : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt ((∑ t : Fin (E n).T, (E n).f t ω ^ 4) / (E n).T) with hx5
  set x6 : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt ((∑ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω ^ 4) / (E n).T) with hx6
  set x7 : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt ((∑ t : Fin (E n).m, (E n).f ((E n).T + t) ω ^ 4) / (E n).m) with hx7
  have h1 : BigOP P x1 := BigOP.sqrt hG.ZZ
  have h2 : BigOP P x2 := BigOP.sqrt hG.ZZO
  have h3 : BigOP P x3 := bigOP_frob_convRows hG.innov hG.C_bigOP (fun n => (D n).φ)
    hG.φ_summable hB (fun _ => 0) (fun n => (E n).T)
  have h4 : BigOP P x4 := bigOP_frob_convRows hG.innov hG.C_bigOP (fun n => (D n).φ)
    hG.φ_summable hB (fun n => (E n).T) (fun n => (E n).m)
  have h5 : BigOP P x5 := BigOP.sqrt hG.f4
  have h7 : BigOP P x7 := BigOP.sqrt hG.f4O
  have hCp : BigOP P (fun n ω => max (C n ω) 0) :=
    bigOP_of_ev_le (BigOP.abs hG.C_bigOP) (Eventually.of_forall fun n ω => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hCpm : ∀ n, Measurable[(E n).H] (fun ω => max (C n ω) 0) := fun n =>
    (hG.innov n).C_meas.max measurable_const
  have h6 : BigOP P x6 := by
    refine BigOP.sqrt (BigOP.of_condLE (m := fun n => (E n).H) (fun n => (hG.innov n).H_le)
      (U := fun n ω => max (C n ω) 0) (fun n => ?_) (fun n ω => by positivity) hCpm
      (fun n => ?_) hCp)
    · exact (Finset.measurable_sum _ fun s _ =>
        ((hG.innov n).eps_meas _).pow_const 4).div_const _
    · have hs := CondLE.finset_sum (mΩ := mΩ) (P := P) (m := (E n).H) Finset.univ
        (X := fun (s : Fin (E n).T) ω => (E n).eps ((s : ℕ) + 1) ω ^ 4)
        (Y := fun _ ω => max (C n ω) 0)
        (fun s _ => ((hG.innov n).fourth s).mono (fun _ => le_rfl) (fun _ => le_max_left _ _))
        (fun s _ => ((hG.innov n).eps_meas _).pow_const 4)
        (fun s _ => ((hCpm n).mono (hG.innov n).H_le le_rfl))
        (fun s _ ω => by positivity) (fun s _ ω => le_max_right _ _)
      have hs2 := CondLE.mul_left (mΩ := mΩ) (hG.innov n).H_le hs
        (Finset.measurable_sum _ fun s _ => ((hG.innov n).eps_meas _).pow_const 4)
        (Finset.measurable_sum _ fun s _ => ((hCpm n).mono (hG.innov n).H_le le_rfl))
        (w := fun _ => 1 / ((E n).T : ℝ)) measurable_const (fun _ => by positivity)
      refine hs2.mono (fun ω => le_of_eq (by ring)) (fun ω => ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (E n).T with hT | hT
      · simp only [hT, Nat.cast_zero, div_zero, zero_mul]; exact le_max_right _ _
      · have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
        exact le_of_eq (by field_simp)
  have n3 : ∀ n ω, 0 ≤ x3 n ω := fun n ω => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have n4 : ∀ n ω, 0 ≤ x4 n ω := fun n ω => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨fun n ω => 1 + x1 n ω + x2 n ω + x3 n ω + x4 n ω + x5 n ω + x6 n ω + x7 n ω, ?_,
    fun n ω => ?_⟩
  · exact (((((((BigOP.const' 1).add h1).add h2).add h3).add h4).add h5).add h6).add h7
  set sb := 1 + x1 n ω + x2 n ω + x3 n ω + x4 n ω + x5 n ω + x6 n ω + x7 n ω with hsb
  have p1 : 0 ≤ x1 n ω := Real.sqrt_nonneg _
  have p2 : 0 ≤ x2 n ω := Real.sqrt_nonneg _
  have p3 := n3 n ω
  have p4 := n4 n ω
  have p5 : 0 ≤ x5 n ω := Real.sqrt_nonneg _
  have p6 : 0 ≤ x6 n ω := Real.sqrt_nonneg _
  have p7 : 0 ≤ x7 n ω := Real.sqrt_nonneg _
  have sT := Real.sqrt_nonneg ((E n).T : ℝ)
  have sM := Real.sqrt_nonneg ((E n).m : ℝ)
  have oZ : OpBound (sigTrain (fun t => (D n).Z t ω) (E n).T) (x1 n ω * Real.sqrt (E n).T) := by
    have := opBound_of_psiHat (sigTrain (fun t => (D n).Z t ω) (E n).T)
    rwa [mul_comm] at this
  have oZO : OpBound (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m)
      (x2 n ω * Real.sqrt (E n).m) := by
    have := opBound_of_psiHat (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m)
    rwa [mul_comm] at this
  have oF : OpBound (convRows (E n) (D n).φ 0 (E n).T ω) (x3 n ω * Real.sqrt (E n).T) :=
    (opBound_frob _).mono (frob_le_div_mul _)
  have oFO : OpBound (convRows (E n) (D n).φ (E n).T (E n).m ω) (x4 n ω * Real.sqrt (E n).m) :=
    (opBound_frob _).mono (frob_le_div_mul _)
  have hfV : vnorm ((E n).fV ω) ^ 2 ≤ (E n).T * x5 n ω := by
    have := sum_sq_le_sqrt (fun s : Fin (E n).T => (E n).f s ω)
    calc vnorm ((E n).fV ω) ^ 2 = ∑ s : Fin (E n).T, (E n).f s ω ^ 2 := by
          rw [vnorm_sq]; simp [dotProduct, sq, Experiment.fV]
      _ ≤ _ := this
  have heV : vnorm ((E n).epsV ω) ^ 2 ≤ (E n).T * x6 n ω := by
    have := sum_sq_le_sqrt (fun s : Fin (E n).T => (E n).eps ((s : ℕ) + 1) ω)
    calc vnorm ((E n).epsV ω) ^ 2 = ∑ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω ^ 2 := by
          rw [vnorm_sq]; simp [dotProduct, sq, Experiment.epsV]
      _ ≤ _ := this
  have hsq : ∀ {T : ℕ} (x : Fin T → ℝ) (s : Fin T),
      x s ^ 2 ≤ Real.sqrt T * Real.sqrt ((∑ s, x s ^ 4) / T) := by
    intro T x s
    have hT : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt s.isLt)
    rw [← Real.sqrt_mul hT.le, mul_div_cancel₀ _ hT.ne', ← Real.sqrt_sq (sq_nonneg (x s))]
    refine Real.sqrt_le_sqrt ?_
    have : (x s ^ 2) ^ 2 = x s ^ 4 := by ring
    rw [this]
    exact Finset.single_le_sum (f := fun s => x s ^ 4) (fun _ _ => by positivity)
      (Finset.mem_univ s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GeneralDesign.sigTrain_sig]
    exact (oZ.add oF).mono (by nlinarith)
  · rw [GeneralDesign.sigEval_sig]
    exact (oZO.add oFO).mono (by nlinarith)
  · rw [GeneralDesign.sigTrain_feed]; exact oF.mono (by nlinarith)
  · rw [GeneralDesign.sigEval_feed]; exact oFO.mono (by nlinarith)
  · exact oZ.mono (by nlinarith)
  · exact oZO.mono (by nlinarith)
  · have : ((E n).T : ℝ) * x5 n ω ≤ sb * (E n).T := by
      have := Nat.cast_nonneg (α := ℝ) (E n).T; nlinarith
    linarith
  · have : ((E n).T : ℝ) * x6 n ω ≤ sb * (E n).T := by
      have := Nat.cast_nonneg (α := ℝ) (E n).T; nlinarith
    linarith
  · have ha : ((E n).sample ω).a ≤ x7 n ω := by
      simp only [Sample.a, avgO, Experiment.sample]
      have := sum_sq_le_sqrt (fun t : Fin (E n).m => (E n).f ((E n).T + t) ω)
      rcases Nat.eq_zero_or_pos (E n).m with hm | hm
      · simp [hm, p7]
      · have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
        rw [div_le_iff₀ hm']
        linarith
    linarith
  · intro s
    have := hsq (fun s : Fin (E n).T => (E n).eps ((s : ℕ) + 1) ω) s
    calc _ ≤ Real.sqrt (E n).T * x6 n ω := this
      _ ≤ sb * Real.sqrt (E n).T := by nlinarith
  · intro s
    have h1 := hsq (fun s : Fin (E n).T => (E n).eps ((s : ℕ) + 1) ω) s
    have h2 := hsq (fun s : Fin (E n).T => (E n).f s ω) s
    have h3 : |(E n).f s ω * (E n).eps ((s : ℕ) + 1) ω|
        ≤ ((E n).f s ω ^ 2 + (E n).eps ((s : ℕ) + 1) ω ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|(E n).f s ω| - |(E n).eps ((s : ℕ) + 1) ω|), sq_abs ((E n).f s ω),
        sq_abs ((E n).eps ((s : ℕ) + 1) ω)]
    calc _ ≤ _ := h3
      _ ≤ (Real.sqrt (E n).T * x5 n ω + Real.sqrt (E n).T * x6 n ω) / 2 := by linarith
      _ ≤ sb * Real.sqrt (E n).T := by nlinarith

/-- **Step 1 of the proof of Theorem G.3: the hypotheses of Theorem G.1** for the actual ridge
weights, with `𝒢^Z` in place of `𝓕^+` and `C₀ = C_Z` (the last sentence of Step 1). Used by
part (i), and through it by Theorem 2(b). -/
theorem general_feedback_hyps [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) :
    FeedbackThmHyps P E (fun n ω => (D n).Kfb (E n) (z n ω) ω) C sigLow := by
  obtain ⟨sb, hsb, hb⟩ := general_step1_norms hG
  set c : ℕ → Ω → ℝ := fun n ω => sb n ω ^ 2 / (4 * z n ω * (E n).T) with hc
  have hA : ∀ n ω, OpBound ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).A
      (c n ω) := by
    intro n ω
    have h := (ridgeKernel_A_bounds (fun t => (D n).sig (E n) t ω) (hG.z_pos n ω) (E n).T
      (E n).m (hb n ω).2.1).1
    have hz := hG.z_pos n ω
    refine h.mono ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rcases Nat.eq_zero_or_pos (E n).m with hm | hm
    · simp only [hm, Nat.cast_zero, mul_zero, zero_mul, div_zero, hc]; positivity
    · have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
      exact le_of_eq (by simp only [hc]; field_simp)
  -- `c · (sb T) ≤ |sb|³ / z`
  have hcb : ∀ n ω (x : ℝ), 0 ≤ x → x ≤ sb n ω * (E n).T → c n ω * x ≤ |sb n ω| ^ 3 * (1 / z n ω) := by
    intro n ω x hx0 hx
    have hz := hG.z_pos n ω
    have hc0 : 0 ≤ c n ω := by simp only [hc]; positivity
    rcases Nat.eq_zero_or_pos (E n).T with hT | hT
    · simp only [hc, hT, Nat.cast_zero, mul_zero, div_zero, zero_mul]; positivity
    · have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
      calc c n ω * x ≤ c n ω * (sb n ω * (E n).T) := mul_le_mul_of_nonneg_left hx hc0
        _ = sb n ω ^ 3 / (4 * z n ω) := by simp only [hc]; field_simp
        _ ≤ |sb n ω| ^ 3 / z n ω := by
          rw [div_le_div_iff₀ (by positivity) hz]
          have h1 : sb n ω ^ 3 ≤ |sb n ω| ^ 3 := by
            rw [← abs_pow]; exact le_abs_self _
          have h2 : 0 ≤ |sb n ω| ^ 3 := by positivity
          nlinarith
        _ = |sb n ω| ^ 3 * (1 / z n ω) := by ring
  have hY : BigOP P (fun n ω => |sb n ω| ^ 3 * (1 / z n ω)) := by
    have h := ((BigOP.abs hsb).mul ((BigOP.abs hsb).mul (BigOP.abs hsb))).mul hG.z_inv
    refine bigOP_of_ev_le h (Eventually.of_forall fun n ω => le_of_eq ?_)
    have hz := hG.z_pos n ω
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (by positivity)]; ring
  have hsbT : ∀ n ω, 0 ≤ sb n ω * (E n).T := fun n ω =>
    (sq_nonneg _).trans (hb n ω).2.2.2.2.2.2.1
  refine
    { m_tendsto := ?_
      assF := fun n => ?_
      C_bigOP := hG.C_bigOP
      q := ?_
      a := ?_
      Bhat := ?_
      epsAeps := ?_ }
  · obtain ⟨c0, hc0, hev⟩ := hG.ratio
    refine Filter.tendsto_atTop.2 fun b => ?_
    have hT := Filter.tendsto_atTop.1 hG.T_tendsto (⌈(b : ℝ) / c0⌉₊ + 1)
    filter_upwards [hT, hev] with n hn hn'
    have hTpos : (0 : ℝ) < (E n).T := by
      have : (1 : ℝ) ≤ (E n).T := by exact_mod_cast (le_of_add_le_right hn)
      linarith
    rw [le_div_iff₀ hTpos] at hn'
    have h1 : (b : ℝ) / c0 ≤ (E n).T := by
      have := Nat.le_ceil ((b : ℝ) / c0)
      have h2 : ((⌈(b : ℝ) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ (E n).T := by exact_mod_cast hn
      push_cast at h2
      linarith
    rw [div_le_iff₀ hc0] at h1
    exact_mod_cast (show (b : ℝ) ≤ (E n).m by linarith)
  · have h := hG.innov n
    have hGle : ∀ t, (E n).G t ≤ mΩ := fun t =>
      sup_le h.H_le (iSup₂_le fun i _ => (h.eps_meas i).comap_le)
    have hG0 : (E n).G 0 ≤ (E n).H :=
      sup_le le_rfl (iSup₂_le fun i hi => absurd (hi.1.trans hi.2) (by omega))
    refine
      { F_le := hGle
        F_mono := fun t => (E n).G_mono (Nat.le_succ t)
        f_meas := fun t => (h.f_meas t).mono ((E n).H_le_G t) le_rfl
        eps_meas := fun t => (E n).measurable_eps_G (by omega) le_rfl
        sig2_meas := h.sig2_meas
        sig2_nonneg := h.sig2_nonneg
        mds := h.mds
        sig2_def := h.sig2_def
        sigLow_pos := h.sigLow_pos
        sig2_low := h.sig2_low
        C0_meas := h.C_meas.mono ((E n).H_le_G 0) le_rfl
        fourth := fun t => (h.fourth t).of_le hG0
        fhat_meas := fun t => ?_ }
    -- signals `S_u`, `u ≤ T + t`, are `𝒢_{T+t}`-measurable
    have hSu : ∀ u ≤ (E n).T + (t : ℕ), ∀ i,
        Measurable[(E n).G ((E n).T + (t : ℕ))] fun ω => (D n).sig (E n) u ω i := by
      intro u hu i
      simp only [GeneralDesign.sig, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine ((hG.Z_meas n u i).mono ((E n).H_le_G _) le_rfl).add
        (Finset.measurable_sum _ fun j hj => ?_)
      have hj' := Finset.mem_range.1 hj
      exact ((E n).measurable_eps_G (by omega) (by omega)).mul measurable_const
    have hK : ∀ s : Fin (E n).T, Measurable[(E n).G ((E n).T + (t : ℕ))] fun ω =>
        (D n).Kfb (E n) (z n ω) ω t s := fun s =>
      measurable_ridgeKernel_row (Sg := fun ω u => (D n).sig (E n) u ω)
        (fun u hu i => hSu u (by omega) i) t (fun i => hSu _ le_rfl i)
        ((hG.z_meas n).mono ((E n).H_le_G _) le_rfl) s
    simp only [Experiment.sampleK, Sample.fhat, Sample.yIS, Matrix.mulVec, dotProduct,
      Pi.add_apply]
    refine Finset.measurable_sum _ fun s _ => (hK s).mul ?_
    exact ((h.f_meas s).mono ((E n).H_le_G _) le_rfl).add
      ((E n).measurable_eps_G (by omega) (by omega))
  · refine bigOP_of_ev_le hY (Eventually.of_forall fun n ω => ?_)
    have hq : |((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).q|
        ≤ c n ω * vnorm ((E n).fV ω) ^ 2 := by
      simp only [Sample.q]
      rw [vnorm_sq, dotProduct, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_mul, abs_sq, sq]
      exact mul_le_mul_of_nonneg_right (abs_diag_le_of_opBound (hA n ω) s)
        (mul_self_nonneg _)
    exact hq.trans (hcb n ω _ (sq_nonneg _) (hb n ω).2.2.2.2.2.2.1)
  · refine bigOP_of_ev_le hsb (Eventually.of_forall fun n ω => ?_)
    have ha0 : 0 ≤ ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).a := by
      simp only [Sample.a, avgO]; positivity
    rw [abs_of_nonneg ha0]
    exact (hb n ω).2.2.2.2.2.2.2.2.1
  · refine bigOP_of_ev_le (((BigOP.abs hsb).add hY).add ((BigOP.abs hsb).add hY))
      (Eventually.of_forall fun n ω => ?_)
    set x := (E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω with hx
    have hB0 : 0 ≤ x.Bhat := by simp only [Sample.Bhat, avgO]; positivity
    have hKf : (∑ t, x.fs t ^ 2) / (E n).m = x.fIS ⬝ᵥ (x.A *ᵥ x.fIS) := by
      rw [Sample.A, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x.fIS x.Kᵀ, Matrix.vecMul_transpose, smul_eq_mul]
      simp only [Sample.fs, dotProduct, sq]
      ring
    have hBle : x.Bhat ≤ 2 * x.a + 2 * ((∑ t, x.fs t ^ 2) / (E n).m) := by
      simp only [Sample.Bhat, Sample.a, avgO]
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      rcases Nat.eq_zero_or_pos (E n).m with hm | hm
      · simp [hm]
      · have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
        refine div_le_div_of_nonneg_right ?_ hm'.le
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (x.fO t + x.fs t)]
    have hq2 : x.fIS ⬝ᵥ (x.A *ᵥ x.fIS) ≤ |sb n ω| ^ 3 * (1 / z n ω) := by
      have h1 := (le_abs_self _).trans (abs_quad_le_of_opBound (hA n ω) x.fIS)
      rw [← vnorm_sq] at h1
      exact h1.trans (hcb n ω _ (sq_nonneg _) (hb n ω).2.2.2.2.2.2.1)
    have ha : x.a ≤ |sb n ω| := (hb n ω).2.2.2.2.2.2.2.2.1.trans (le_abs_self _)
    rw [abs_of_nonneg hB0]
    simp only [Pi.add_apply]
    rw [hKf] at hBle
    linarith
  · refine bigOP_of_ev_le hY (Eventually.of_forall fun n ω => ?_)
    have h1 := abs_quad_le_of_opBound (hA n ω)
      ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).eIS
    have e : ((E n).sampleK (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω).eIS = (E n).epsV ω := rfl
    rw [e, ← vnorm_sq] at h1
    exact h1.trans (hcb n ω _ (sq_nonneg _) (hb n ω).2.2.2.2.2.2.2.1)

/-- Step 1 with a bound `sb ≥ 1` (from `general_step1_norms`, `sb ↦ |sb| + 1`). -/
lemma general_step1_pos [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) :
    ∃ sb : ℕ → Ω → ℝ, BigOP P sb ∧ (∀ n ω, 1 ≤ sb n ω) ∧ ∀ n ω,
      OpBound (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T) (sb n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
          (sb n ω * Real.sqrt (E n).m)
      ∧ OpBound (sigTrain (fun t => (D n).feed (E n) t ω) (E n).T) (sb n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).feed (E n) t ω) (E n).T (E n).m)
          (sb n ω * Real.sqrt (E n).m)
      ∧ OpBound (sigTrain (fun t => (D n).Z t ω) (E n).T) (sb n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).Z t ω) (E n).T (E n).m) (sb n ω * Real.sqrt (E n).m)
      ∧ vnorm ((E n).fV ω) ^ 2 ≤ sb n ω * (E n).T
      ∧ vnorm ((E n).epsV ω) ^ 2 ≤ sb n ω * (E n).T
      ∧ ((E n).sample ω).a ≤ sb n ω
      ∧ (∀ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω ^ 2 ≤ sb n ω * Real.sqrt (E n).T)
      ∧ (∀ s : Fin (E n).T,
          |(E n).f s ω * (E n).eps ((s : ℕ) + 1) ω| ≤ sb n ω * Real.sqrt (E n).T) := by
  obtain ⟨sb, hsb, hb⟩ := general_step1_norms hG
  refine ⟨fun n ω => |sb n ω| + 1, (BigOP.abs hsb).add (BigOP.const' 1),
    fun n ω => by simp only; linarith [abs_nonneg (sb n ω)], fun n ω => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb n ω
  have hle : sb n ω ≤ |sb n ω| + 1 := by linarith [le_abs_self (sb n ω)]
  have hT := Real.sqrt_nonneg ((E n).T : ℝ)
  have hm := Real.sqrt_nonneg ((E n).m : ℝ)
  have hT' := Nat.cast_nonneg (α := ℝ) (E n).T
  have mT : sb n ω * Real.sqrt (E n).T ≤ (|sb n ω| + 1) * Real.sqrt (E n).T :=
    mul_le_mul_of_nonneg_right hle hT
  have mm : sb n ω * Real.sqrt (E n).m ≤ (|sb n ω| + 1) * Real.sqrt (E n).m :=
    mul_le_mul_of_nonneg_right hle hm
  refine ⟨b1.mono mT, b2.mono mm, b3.mono mT, b4.mono mm, b5.mono mT, b6.mono mm,
    b7.trans (mul_le_mul_of_nonneg_right hle hT'), b8.trans (mul_le_mul_of_nonneg_right hle hT'),
    b9.trans hle, fun s => (b10 s).trans mT, fun s => (b11 s).trans mT⟩

/-- **Step 3, internal form** with a `J`-free `O_p(1)` constant (used by
`general_xi_sub_xiJ` and by `general_step3_perturbation`). -/
lemma general_step3_aux [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) :
    BigOPu P (fun J n ω => (D n).varpi (E n) (UJ n J) ω) (fun J n _ => (D n).tau (UJ n J))
      ∧ ∃ Cb : ℕ → Ω → ℝ, BigOP P Cb ∧ (∀ n ω, 0 ≤ Cb n ω) ∧
        ∀ J n ω,
          |feedbackX1 (E n) (fun _ => (D n).Kfb (E n) (z n ω) ω) ω
              - feedbackX1 (E n) (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω|
            ≤ Cb n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ |feedbackX2 (E n) (fun _ => (D n).Kfb (E n) (z n ω) ω) ω
              - feedbackX2 (E n) (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω|
            ≤ Cb n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ |feedbackX3 (E n) (fun _ => (D n).Kfb (E n) (z n ω) ω) ω
              - feedbackX3 (E n) (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω|
            ≤ Cb n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ |∑ s : Fin (E n).T,
                (((E n).sampleK (fun _ => (D n).Kfb (E n) (z n ω) ω) ω).w s
                  - ((E n).sampleK (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω).w s)
                * (E n).eps ((s : ℕ) + 1) ω ^ 2|
            ≤ Cb n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ Real.sqrt (E n).T
              * |((E n).sampleK (fun _ => (D n).Kfb (E n) (z n ω) ω) ω).Lhat
                - ((E n).sampleK (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω).Lhat|
            ≤ Cb n ω * (D n).varpi (E n) (UJ n J) ω := by
  obtain ⟨sb, hsb, hsb1, hb⟩ := general_step1_pos hG
  constructor
  · -- `ϖ = O_p^u(τ_J)` by the uniform conditional Markov inequality
    set Z1 : ℕ → ℕ → Ω → ℝ := fun J n ω =>
      frob (convRows (E n) (fun j => (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) 0 (E n).T ω) ^ 2
        / ((E n).T * (D n).tau (UJ n J) ^ 2) with hZ1
    set Z2 : ℕ → ℕ → Ω → ℝ := fun J n ω =>
      frob (convRows (E n) (fun j => (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) (E n).T (E n).m ω) ^ 2
        / ((E n).m * (D n).tau (UJ n J) ^ 2) with hZ2
    have hsum : ∀ n J, Summable fun j => vnorm ((1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) ^ 2 :=
      fun n J => summable_proj_compl _ (hG.φ_summable n) _ (hUJ n J)
    have htau2 : ∀ n J, (D n).tau (UJ n J) ^ 2
        = ∑' j, vnorm ((1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) ^ 2 := fun n J =>
      Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    have hmeas1 : ∀ J n, Measurable (Z1 J n) := fun J n =>
      ((measurable_frob fun t p => measurable_convRows (hG.innov n) _ _ _ t p).pow_const 2).div_const _
    have hmeas2 : ∀ J n, Measurable (Z2 J n) := fun J n =>
      ((measurable_frob fun t p => measurable_convRows (hG.innov n) _ _ _ t p).pow_const 2).div_const _
    have hcondi : ∀ J n (a r : ℕ), CondLE P (E n).H
        (fun ω => frob (convRows (E n) (fun j => (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) a r ω) ^ 2
          / (r * (D n).tau (UJ n J) ^ 2)) (fun ω => Real.sqrt (C n ω)) := by
      intro J n a r
      have hc := condLE_frob_convRows (hG.innov n) _ (hsum n J) a r
      have hc2 := CondLE.mul_left (mΩ := mΩ) (hG.innov n).H_le hc
        ((measurable_frob fun t p => measurable_convRows (hG.innov n) _ _ _ t p).pow_const 2)
        ((((hG.innov n).C_meas.mono (hG.innov n).H_le le_rfl).sqrt).mul measurable_const)
        (w := fun _ => 1 / (r * (D n).tau (UJ n J) ^ 2)) measurable_const
        (fun _ => by positivity)
      refine hc2.mono (fun ω => le_of_eq (by ring)) (fun ω => ?_)
      rw [← htau2]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r * (D n).tau (UJ n J) ^ 2 by positivity) with h0 | h0
      · rw [← h0]; simp only [div_zero, zero_mul]; exact Real.sqrt_nonneg _
      · refine le_of_eq ?_
        rw [show 1 / ((r : ℝ) * (D n).tau (UJ n J) ^ 2) * (Real.sqrt (C n ω)
            * (r * (D n).tau (UJ n J) ^ 2)) = Real.sqrt (C n ω) * (((r : ℝ) * (D n).tau (UJ n J) ^ 2)
              / ((r : ℝ) * (D n).tau (UJ n J) ^ 2)) by ring, div_self h0.ne', mul_one]
    have hcond : ∀ J n, CondLE P (E n).H (fun ω => 2 * (Z1 J n ω + Z2 J n ω))
        (fun ω => 2 * (Real.sqrt (C n ω) + Real.sqrt (C n ω))) := by
      intro J n
      have h12 := CondLE.add (mΩ := mΩ) (hcondi J n 0 (E n).T) (hcondi J n (E n).T (E n).m)
        (hmeas1 J n) (((hG.innov n).C_meas.mono (hG.innov n).H_le le_rfl).sqrt)
        (fun ω => by positivity) (fun ω => by positivity) (fun ω => Real.sqrt_nonneg _)
        (fun ω => Real.sqrt_nonneg _)
      exact CondLE.mul_left (mΩ := mΩ) (hG.innov n).H_le h12 ((hmeas1 J n).add (hmeas2 J n))
        ((((hG.innov n).C_meas.mono (hG.innov n).H_le le_rfl).sqrt).add
          (((hG.innov n).C_meas.mono (hG.innov n).H_le le_rfl).sqrt))
        (w := fun _ => 2) measurable_const (fun _ => by norm_num)
    have hUT : UnifTight P (fun J n ω => 2 * (Z1 J n ω + Z2 J n ω)) :=
      unifTight_of_condLE (fun n => (hG.innov n).H_le)
        (fun J n => ((hmeas1 J n).add (hmeas2 J n)).const_mul 2)
        (fun n => (((hG.innov n).C_meas.sqrt).add ((hG.innov n).C_meas.sqrt)).const_mul 2)
        hcond ((((BigOP.sqrt hG.C_bigOP).add (BigOP.sqrt hG.C_bigOP))).mul (BigOP.const' 2) |>
          fun h => bigOP_of_ev_le h (Eventually.of_forall fun n ω => by
            simp only [Pi.add_apply, Pi.mul_apply]
            rw [abs_of_nonneg (by positivity)]; linarith))
    refine ⟨fun J n ω => Real.sqrt (2 * (Z1 J n ω + Z2 J n ω)), fun _ _ _ => 0,
      fun J n ω => Real.sqrt_nonneg _, fun J _ n ω => ?_, unifTight_sqrt hUT,
      fun J _ => fun ε hε => by simp [not_le.2 hε]⟩
    -- `ϖ ≤ (√Z1 + √Z2) τ ≤ √(2(Z1 + Z2)) τ`
    dsimp only
    rw [GeneralDesign.varpi_eq, add_zero]
    set τ := (D n).tau (UJ n J)
    have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
    have key : ∀ (r a : ℕ) (Mx : Matrix (Fin r) (Fin (Pd n)) ℝ),
        (τ = 0 → Mx = 0) → frob Mx / Real.sqrt r ≤ Real.sqrt (frob Mx ^ 2 / (r * τ ^ 2)) * τ := by
      intro r a Mx h0
      rcases eq_or_lt_of_le hτ0 with hτ | hτ
      · rw [h0 hτ.symm]; simp [frob]
      have e1 : Real.sqrt (frob Mx ^ 2 / (r * τ ^ 2)) * τ
          = Real.sqrt (frob Mx ^ 2 / (r * τ ^ 2) * τ ^ 2) := by
        rw [Real.sqrt_mul' _ (sq_nonneg τ), Real.sqrt_sq hτ.le]
      have e2 : frob Mx ^ 2 / (r * τ ^ 2) * τ ^ 2 = frob Mx ^ 2 / r := by
        rcases Nat.eq_zero_or_pos r with hr | hr
        · simp [hr]
        · have : (0 : ℝ) < r := by exact_mod_cast hr
          field_simp
      rw [e1, e2, Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_sq (frob_nonneg _)]
    have hzero : τ = 0 → ∀ j, (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j = 0 := by
      intro hτ j
      have h2 : ∑' j, vnorm ((1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) ^ 2 = 0 := by
        rw [← htau2, show (D n).tau (UJ n J) = 0 from hτ]; ring
      have h3 := (Summable.sum_le_tsum {j} (fun _ _ => sq_nonneg _) (hsum n J)).trans (le_of_eq h2)
      rw [Finset.sum_singleton] at h3
      have h4 : vnorm ((1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) ^ 2 = 0 :=
        le_antisymm h3 (sq_nonneg _)
      rw [vnorm_sq] at h4
      exact dotProduct_self_eq_zero.1 h4
    have hconv0 : ∀ a r, τ = 0 →
        convRows (E n) (fun j => (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) a r ω = 0 := by
      intro a r hτ; ext t p; simp [convRows, hzero hτ]
    have k1 := key _ 0 _ (hconv0 0 (E n).T)
    have k2 := key _ 0 _ (hconv0 (E n).T (E n).m)
    have hsq : Real.sqrt (Z1 J n ω) + Real.sqrt (Z2 J n ω)
        ≤ Real.sqrt (2 * (Z1 J n ω + Z2 J n ω)) := by
      have a1 : 0 ≤ Z1 J n ω := by simp only [hZ1]; positivity
      have a2 : 0 ≤ Z2 J n ω := by simp only [hZ2]; positivity
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      have e1 := Real.sq_sqrt a1
      have e2 := Real.sq_sqrt a2
      nlinarith [sq_nonneg (Real.sqrt (Z1 J n ω) - Real.sqrt (Z2 J n ω))]
    have hpos : 0 ≤ frob (convRows (E n) (fun j => (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) 0
        (E n).T ω) / Real.sqrt (E n).T
        + frob (convRows (E n) (fun j => (1 - UJ n J * (UJ n J)ᵀ) *ᵥ (D n).φ j) (E n).T
          (E n).m ω) / Real.sqrt (E n).m :=
      add_nonneg (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hpos]
    calc _ ≤ Real.sqrt (Z1 J n ω) * τ + Real.sqrt (Z2 J n ω) * τ := add_le_add k1 k2
      _ = (Real.sqrt (Z1 J n ω) + Real.sqrt (Z2 J n ω)) * τ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hτ0
  · -- the perturbation bounds (`pert_core`)
    set v2 : ℕ → Ω → ℝ := fun n ω => Real.sqrt (1 / z n ω) with hv2
    set v3 : ℕ → Ω → ℝ := fun n ω => 1 / z n ω with hv3
    have hv2O : BigOP P v2 := BigOP.sqrt hG.z_inv
    set Cb : ℕ → Ω → ℝ := fun n ω => 2 * (2 * sb n ω ^ 2 * (1 + v2 n ω)
      * (v2 n ω / 2 + 2 * sb n ω * v3 n ω + 3 * sb n ω ^ 2 * v3 n ω * v2 n ω)) with hCb
    have hCb0 : ∀ n ω, 0 ≤ Cb n ω := fun n ω => by
      have := hG.z_pos n ω
      have := hsb1 n ω
      simp only [hCb, hv2, hv3]; positivity
    refine ⟨Cb, ?_, hCb0, fun J n ω => ?_⟩
    · have h := (BigOP.const' 4).mul ((hsb.mul hsb).mul (((BigOP.const' 1).add hv2O).mul
        (((hv2O.mul (BigOP.const' (1 / 2))).add ((BigOP.const' 2).mul (hsb.mul hG.z_inv))).add
          ((BigOP.const' 3).mul (((hsb.mul hsb).mul hG.z_inv).mul hv2O)))))
      refine bigOP_of_ev_le h (Eventually.of_forall fun n ω => le_of_eq ?_)
      rw [abs_of_nonneg (hCb0 n ω)]
      simp only [hCb, hv2, hv3, Pi.mul_apply, Pi.add_apply]
      ring
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb n ω
    have hz := hG.z_pos n ω
    have hU := hUJ n J
    have hP1 : OpBound ((UJ n J) * (UJ n J)ᵀ)ᵀ 1 := (opBound_proj hU).transpose
    have hSn : OpBound (sigTrain (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T)
        (2 * sb n ω * Real.sqrt (E n).T) := by
      rw [GeneralDesign.sigTrain_sigJ]
      rw [GeneralDesign.sigTrain_feed] at b3
      exact (b5.add (b3.mul hP1)).mono (le_of_eq (by ring))
    have hSOn : OpBound (sigEval (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T (E n).m)
        (2 * sb n ω * Real.sqrt (E n).m) := by
      rw [GeneralDesign.sigEval_sigJ]
      rw [GeneralDesign.sigEval_feed] at b4
      exact (b6.add (b4.mul hP1)).mono (le_of_eq (by ring))
    have hfO : (E n).fOV ω ⬝ᵥ (E n).fOV ω ≤ sb n ω * (E n).m := by
      have e : ((E n).sample ω).a = ((E n).fOV ω ⬝ᵥ (E n).fOV ω) / (E n).m := by
        simp [Sample.a, avgO, Experiment.sample, Experiment.fOV, dotProduct, sq]
      rw [e] at b9
      rcases Nat.eq_zero_or_pos (E n).m with hm | hm
      · have : (E n).fOV ω ⬝ᵥ (E n).fOV ω = 0 := by
          simp only [dotProduct]; rw [Finset.sum_eq_zero]; intro t; exact absurd t.isLt (by omega)
        rw [this, hm]; simp
      · have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
        rwa [div_le_iff₀ hm'] at b9
    have core := pert_core (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T)
      (sigTrain (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T)
      (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
      (sigEval (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T (E n).m) hz (hsb1 n ω)
      b1 hSn b2 hSOn ((E n).fV ω) ((E n).epsV ω) ((E n).fOV ω)
      (by rw [← vnorm_sq]; exact b7) (by rw [← vnorm_sq]; exact b8) hfO
      (fun s => b11 s) (fun s => by rw [abs_of_nonneg (sq_nonneg _)]; exact b10 s)
    dsimp only at core
    obtain ⟨r1, r2, r3, r4, r5⟩ := core
    have hK : (D n).Kfb (E n) (z n ω) ω = (1 / ((E n).T : ℝ)) • (sigEval (fun t => (D n).sig (E n) t ω)
        (E n).T (E n).m * ridgeResolvent (z n ω) (psiHat (sigTrain (fun t => (D n).sig (E n) t ω)
          (E n).T)) * (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T)ᵀ) := rfl
    have hKJ : (D n).KJ (E n) (UJ n J) (z n ω) ω = (1 / ((E n).T : ℝ))
        • (sigEval (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T (E n).m
          * ridgeResolvent (z n ω) (psiHat (sigTrain (fun t => (D n).sigJ (E n) (UJ n J) t ω)
            (E n).T)) * (sigTrain (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T)ᵀ) := rfl
    have hvp : (D n).varpi (E n) (UJ n J) ω
        = frob (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T
            - sigTrain (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T) / Real.sqrt (E n).T
          + frob (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m
            - sigEval (fun t => (D n).sigJ (E n) (UJ n J) t ω) (E n).T (E n).m)
            / Real.sqrt (E n).m := rfl
    have hCst : 2 * sb n ω ^ 2 * (1 + 1 / Real.sqrt (z n ω))
        * (1 / (2 * Real.sqrt (z n ω)) + 2 * sb n ω / z n ω + 3 * sb n ω ^ 2 / (z n ω * Real.sqrt (z n ω)))
        = Cb n ω / 2 := by
      have hs : Real.sqrt (1 / z n ω) = 1 / Real.sqrt (z n ω) := by
        rw [Real.sqrt_div' _ hz.le, Real.sqrt_one]
      simp only [hCb, hv2, hv3, hs]
      field_simp
    rw [← hvp, hCst] at r1 r2 r3 r4 r5
    have hϖ0 : 0 ≤ (D n).varpi (E n) (UJ n J) ω := by
      rw [hvp]
      exact add_nonneg (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
    have hc0 : 0 ≤ Cb n ω / 2 * (D n).varpi (E n) (UJ n J) ω :=
      mul_nonneg (by linarith [hCb0 n ω]) hϖ0
    have habs : ∀ x : ℝ, |x / ((E n).m : ℝ)| = |x| / (E n).m := fun x => by
      rw [abs_div, Nat.abs_cast]
    rw [← hK, ← hKJ] at r1 r2 r3 r4 r5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [feedbackX1_sub, habs]; refine r1.trans ?_; linarith
    · rw [feedbackX2_sub]
      calc _ ≤ _ := abs_sub (_ / _) (_ / _)
        _ = _ := by rw [habs, habs]
        _ ≤ Cb n ω * (D n).varpi (E n) (UJ n J) ω := by
          have e : Cb n ω * (D n).varpi (E n) (UJ n J) ω
              = Cb n ω / 2 * (D n).varpi (E n) (UJ n J) ω
                + Cb n ω / 2 * (D n).varpi (E n) (UJ n J) ω := by ring
          rw [e]; exact add_le_add r3 r2
    · rw [feedbackX3_eq', feedbackX3_eq', ← sub_div, habs]; refine r4.trans ?_; linarith
    · have e : ∑ s : Fin (E n).T,
          (((E n).sampleK (fun _ => (D n).Kfb (E n) (z n ω) ω) ω).w s
            - ((E n).sampleK (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω).w s)
          * (E n).eps ((s : ℕ) + 1) ω ^ 2
          = ∑ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω ^ 2
            * (((E n).sampleK (fun _ => (D n).Kfb (E n) (z n ω) ω) ω).w s
              - ((E n).sampleK (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω).w s) :=
        Finset.sum_congr rfl fun s _ => by ring
      rw [e, sum_d_w_sub, habs]
      refine r2.trans ?_; linarith
    · rw [Lhat_sub, habs, ← mul_div_assoc]
      refine r5.trans ?_; linarith

/-- **Step 3 of the proof of Theorem G.3: the discarded directions**, for any orthonormal frames
`U_J` (no eigen-property is needed: `E[‖𝒩‖_F² | 𝓗_Z] ≤ C_Z^{1/2}Tτ_J²` holds with `τ_J` defined
by the frame):
* `ϖ = O_p^u(τ_J)`;
* with one uniformly tight `C̄ ≥ 0` (`UnifTight`), for every `J ≥ 1`, `n`, `ω`:
  `|X_i − X_i^J| ≤ C̄ϖ` (`i = 1, 2, 3`, (G.1) for `K` and `K^J`),
  `|∑_s (w_s − w_s^J)ε²_{s+1}| ≤ C̄ϖ`, and `√T|L̂ − L̂^J| ≤ C̄ϖ`.
Hence `|Ξ − Ξ^J| ≤ 5C̄ϖ = O_p^u(τ_J)`. -/
theorem general_step3_perturbation [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) :
    BigOPu P (fun J n ω => (D n).varpi (E n) (UJ n J) ω) (fun J n _ => (D n).tau (UJ n J))
      ∧ ∃ Cb : ℕ → ℕ → Ω → ℝ, UnifTight P Cb ∧ (∀ J n ω, 0 ≤ Cb J n ω) ∧
        ∀ J, 1 ≤ J → ∀ n ω,
          |feedbackX1 (E n) (fun _ => (D n).Kfb (E n) (z n ω) ω) ω
              - feedbackX1 (E n) (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω|
            ≤ Cb J n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ |feedbackX2 (E n) (fun _ => (D n).Kfb (E n) (z n ω) ω) ω
              - feedbackX2 (E n) (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω|
            ≤ Cb J n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ |feedbackX3 (E n) (fun _ => (D n).Kfb (E n) (z n ω) ω) ω
              - feedbackX3 (E n) (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω|
            ≤ Cb J n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ |∑ s : Fin (E n).T,
                (((E n).sampleK (fun _ => (D n).Kfb (E n) (z n ω) ω) ω).w s
                  - ((E n).sampleK (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω).w s)
                * (E n).eps ((s : ℕ) + 1) ω ^ 2|
            ≤ Cb J n ω * (D n).varpi (E n) (UJ n J) ω
          ∧ Real.sqrt (E n).T
              * |((E n).sampleK (fun _ => (D n).Kfb (E n) (z n ω) ω) ω).Lhat
                - ((E n).sampleK (fun _ => (D n).KJ (E n) (UJ n J) (z n ω) ω) ω).Lhat|
            ≤ Cb J n ω * (D n).varpi (E n) (UJ n J) ω := by
  obtain ⟨h1, Cb, hCb, hCb0, hb⟩ := general_step3_aux hG UJ hUJ
  exact ⟨h1, fun _ => Cb, unifTight_of_bigOP hCb, fun _ => hCb0, fun J _ n ω => hb J n ω⟩


/-! ## Step 2 of the proof of Theorem G.3, for a fixed `J` -/

lemma GeneralHyp.m_tendsto {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) : Tendsto (fun n => (E n).m) atTop atTop := by
  obtain ⟨c0, hc0, hev⟩ := hG.ratio
  refine Filter.tendsto_atTop.2 fun b => ?_
  have hT := Filter.tendsto_atTop.1 hG.T_tendsto (⌈(b : ℝ) / c0⌉₊ + 1)
  filter_upwards [hT, hev] with n hn hn'
  have hTpos : (0 : ℝ) < (E n).T := by
    have : (1 : ℝ) ≤ (E n).T := by exact_mod_cast (le_of_add_le_right hn)
    linarith
  rw [le_div_iff₀ hTpos] at hn'
  have h1 : (b : ℝ) / c0 ≤ (E n).T := by
    have := Nat.le_ceil ((b : ℝ) / c0)
    have h2 : ((⌈(b : ℝ) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ (E n).T := by exact_mod_cast hn
    push_cast at h2
    linarith
  rw [div_le_iff₀ hc0] at h1
  exact_mod_cast (show (b : ℝ) ≤ (E n).m by linarith)

lemma tendsto_inv_T {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) :
    Tendsto (fun n => 1 / ((E n).T : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact (tendsto_natCast_atTop_atTop.comp hG.T_tendsto).inv_tendsto_atTop

lemma tendsto_inv_sqrtT {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) :
    Tendsto (fun n => 1 / Real.sqrt (E n).T) atTop (𝓝 0) := by
  simp only [one_div]
  exact ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
    hG.T_tendsto).inv_tendsto_atTop

lemma ev_pos {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
  filter_upwards [hG.T_tendsto.eventually_ge_atTop 1, hG.m_tendsto.eventually_ge_atTop 1]
    with n h1 h2
  exact ⟨h1, h2⟩

/-- **Lag split** (Step 2 of the proof of Theorem G.3): for a fixed `J`,
`∑_i‖𝚯_O^{(i)}‖_F²/m → 0`. -/
lemma thO_tendsto [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) (J : ℕ) :
    Tendsto (fun n => (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) / (E n).m)
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hG.trace_bdd
  have hB0 : 0 ≤ B := (tsum_nonneg fun _ => sq_nonneg _).trans (hB 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := hG.tail (ε / 4) (by positivity)
  have hmt := hG.m_tendsto
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hmt.eventually_ge_atTop (⌈4 * k0 * B / ε⌉₊ + 1))
  refine ⟨N, fun n hn => ?_⟩
  have hmN := hN n hn
  have hm' : (0 : ℝ) < (E n).m := by
    have : (1 : ℝ) ≤ (E n).m := by exact_mod_cast (le_of_add_le_right hmN)
    linarith
  have hU := hUJ n J
  have hφ := hG.φ_summable n
  -- split each coordinate's lags at `k0`
  have hsplit : ∀ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2
      ≤ 2 * (k0 * ∑ k ∈ Finset.range k0, ((UJ n J)ᵀ *ᵥ (D n).φ k) i ^ 2)
        + 2 * ((E n).m * ∑ k ∈ Finset.range ((E n).T + (E n).m),
          (if k0 ≤ k then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2) := by
    intro i
    have hdec : ((D n).frameJ (E n) (UJ n J)).thO (E n) i
        = causalConv (fun k => if k < k0 then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) (E n).T (E n).m (E n).T
          + causalConv (fun k => if k0 ≤ k then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) (E n).T (E n).m (E n).T := by
      ext a b
      simp only [FeedbackFrame.thO, GeneralDesign.frameJ, causalConv, Matrix.of_apply,
        Matrix.add_apply]
      split_ifs <;> first | omega | ring
    rw [hdec]
    refine (frob_add_sq_le _ _).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    · refine (causalConv_frob_sq_le_lag _ _ _).trans ?_
      calc ∑ k ∈ Finset.range ((E n).T + (E n).m), ((k : ℝ) + 1) * (if k < k0 then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2
          ≤ ∑ k ∈ Finset.range ((E n).T + (E n).m), (k0 : ℝ) * (if k < k0 then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs with h
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
            · simp
        _ ≤ k0 * ∑ k ∈ Finset.range k0, ((UJ n J)ᵀ *ᵥ (D n).φ k) i ^ 2 := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ((E n).T + (E n).m))
              (fun k => k < k0)]
            have h0 : ∑ k ∈ (Finset.range ((E n).T + (E n).m)).filter (fun k => ¬ k < k0),
                (if k < k0 then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2 = 0 :=
              Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.1 hk).2]
            rw [h0, add_zero]
            calc ∑ k ∈ (Finset.range ((E n).T + (E n).m)).filter (fun k => k < k0),
                  (if k < k0 then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2
                = ∑ k ∈ (Finset.range ((E n).T + (E n).m)).filter (fun k => k < k0), ((UJ n J)ᵀ *ᵥ (D n).φ k) i ^ 2 :=
                  Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.1 hk).2]
              _ ≤ ∑ k ∈ Finset.range k0, ((UJ n J)ᵀ *ᵥ (D n).φ k) i ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
                    (fun _ _ _ => sq_nonneg _)
    · exact causalConv_frob_sq_le _ _ _ _
  -- tail and head bounds
  have hhead : ∑ i, ∑ k ∈ Finset.range k0, ((UJ n J)ᵀ *ᵥ (D n).φ k) i ^ 2 ≤ B := by
    rw [Finset.sum_comm]
    calc ∑ k ∈ Finset.range k0, ∑ i, ((UJ n J)ᵀ *ᵥ (D n).φ k) i ^ 2
        ≤ ∑ k ∈ Finset.range k0, vnorm ((D n).φ k) ^ 2 := Finset.sum_le_sum fun k _ => theta_sq_le hU _
      _ ≤ B := (Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) hφ).trans (hB n)
  have htail : ∑ i, ∑ k ∈ Finset.range ((E n).T + (E n).m),
      (if k0 ≤ k then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2 ≤ ε / 4 := by
    rw [Finset.sum_comm]
    have hg : Summable fun k => (if k0 ≤ k then vnorm ((D n).φ k) ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> simp [sq_nonneg]) hφ
    calc ∑ k ∈ Finset.range ((E n).T + (E n).m), ∑ i, (if k0 ≤ k then ((UJ n J)ᵀ *ᵥ (D n).φ k) i else 0) ^ 2
        ≤ ∑ k ∈ Finset.range ((E n).T + (E n).m), (if k0 ≤ k then vnorm ((D n).φ k) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact theta_sq_le hU _
          · simp
      _ ≤ ∑' k, (if k0 ≤ k then vnorm ((D n).φ k) ^ 2 else 0) :=
          Summable.sum_le_tsum _ (fun k _ => by split_ifs <;> positivity) hg
      _ = ∑' j, vnorm ((D n).φ (j + k0)) ^ 2 := by
          rw [← hg.sum_add_tsum_nat_add k0, Finset.sum_eq_zero fun k hk => by
            simp [Finset.mem_range.1 hk], zero_add]
          exact tsum_congr fun j => by rw [ite_eq_left (Nat.le_add_left k0 j)]
      _ ≤ ε / 4 := hk0 n
  have hsum : ∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2
      ≤ 2 * k0 * B + 2 * (E n).m * (ε / 4) := by
    refine (Finset.sum_le_sum fun i _ => hsplit i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg (α := ℝ) k0)
    have h2 := mul_le_mul_of_nonneg_left htail hm'.le
    nlinarith
  have hnn : 0 ≤ (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) / (E n).m := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hm']
  have hmb : 4 * k0 * B / ε < (E n).m := by
    have := Nat.le_ceil (4 * k0 * B / ε)
    have h2 : ((⌈4 * k0 * B / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (E n).m := by exact_mod_cast hmN
    push_cast at h2
    linarith
  rw [div_lt_iff₀ hε] at hmb
  nlinarith

/-- Measurability of the `𝓗_Z`-measurable objects of the frame of `S^J`. -/
lemma frameJ_meas {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow) (n : ℕ) {J : ℕ} (U : Matrix (Fin (Pd n)) (Fin J) ℝ)
    (hU : Uᵀ * U = 1) :
    MeasM (E n).H (fun ω => ((D n).frameJ (E n) U).Kperp (E n) (z n ω) ω)
      ∧ MeasM (E n).H (fun ω => ((D n).frameJ (E n) U).Hperp (E n) (z n ω) ω)
      ∧ MeasM (E n).H (fun ω => ((D n).frameJ (E n) U).Aperp (E n) (z n ω) ω)
      ∧ MeasM (E n).H (fun ω => ((D n).frameJ (E n) U).LamH (E n) ω)
      ∧ MeasM (E n).H (fun ω => ((D n).frameJ (E n) U).LamHO (E n) ω)
      ∧ MeasM mΩ (fun ω => ((D n).frameJ (E n) U).Lam (E n) ω)
      ∧ MeasM mΩ (fun ω => ((D n).frameJ (E n) U).LamO (E n) ω) := by
  have hZ : ∀ t p, Measurable[(E n).H] fun ω => (D n).Z t ω p := hG.Z_meas n
  have hZp : ∀ t p, Measurable[(E n).H] fun ω => ((1 - U * Uᵀ) *ᵥ (D n).Z t ω) p := by
    intro t p
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun q _ => measurable_const.mul (hZ t q)
  have hK : MeasM (E n).H (fun ω => ((D n).frameJ (E n) U).Kperp (E n) (z n ω) ω) :=
    fun i j => measurable_ridgeKernel (Sg := fun ω t => (1 - U * Uᵀ) *ᵥ (D n).Z t ω)
      hZp (hG.z_meas n) i j
  have hHle := (hG.innov n).H_le
  have hsig : ∀ t p, Measurable fun ω => (D n).sig (E n) t ω p := by
    intro t p
    simp only [GeneralDesign.sig, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hZ t p).mono hHle le_rfl).add
      (Finset.measurable_sum _ fun j _ => ((hG.innov n).eps_meas _).mul measurable_const)
  refine ⟨hK, fun i j => measurable_ridgeHat (Sg := fun ω t => (1 - U * Uᵀ) *ᵥ (D n).Z t ω)
      hZp (hG.z_meas n) i j, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hK.transpose.mul hK).smul measurable_const
  · have e : (fun ω => ((D n).frameJ (E n) U).LamH (E n) ω)
        = fun ω => sigTrain (fun t => (D n).Z t ω) (E n).T * U :=
      funext fun ω => frameJ_LamH (D n) (E n) ω hU
    rw [e]; exact MeasM.mul (fun i j => hZ _ _) (MeasM.const U)
  · have e : (fun ω => ((D n).frameJ (E n) U).LamHO (E n) ω)
        = fun ω => sigEval (fun t => (D n).Z t ω) (E n).T (E n).m * U :=
      funext fun ω => frameJ_LamHO (D n) (E n) ω hU
    rw [e]; exact MeasM.mul (fun i j => hZ _ _) (MeasM.const U)
  · have e : (fun ω => ((D n).frameJ (E n) U).Lam (E n) ω)
        = fun ω => sigTrain (fun t => (D n).sig (E n) t ω) (E n).T * U :=
      funext fun ω => frameJ_Lam (D n) (E n) ω hU
    rw [e]; exact MeasM.mul (fun i j => hsig _ _) (MeasM.const U)
  · have e : (fun ω => ((D n).frameJ (E n) U).LamO (E n) ω)
        = fun ω => sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m * U :=
      funext fun ω => frameJ_LamO (D n) (E n) ω hU
    rw [e]; exact MeasM.mul (fun i j => hsig _ _) (MeasM.const U)

/-- **Step 2, fixed `J`** (the `r_J` terms): `Ξ^⊥`, `‖ϱ + γ_A‖`, `‖χ + γ_H‖` and the two trace
terms are `o_p(1)` for the frame of `S^J`. -/
lemma general_step2_fixedJ [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) (J : ℕ) :
    LittleOP P (fun n ω => ((D n).frameJ (E n) (UJ n J)).xiPerp (E n) (z n ω) ω)
      ∧ LittleOP P (fun n ω => vnorm (((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω
          + ((D n).frameJ (E n) (UJ n J)).gammaA (E n) (z n ω) ω))
      ∧ LittleOP P (fun n ω => vnorm (((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω
          + ((D n).frameJ (E n) (UJ n J)).gammaH (E n) (z n ω) ω))
      ∧ LittleOP P (fun n ω => ((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω))
      ∧ LittleOP P (fun n ω => ((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)) := by
  obtain ⟨sb, hsb, hsb1, hb⟩ := general_step1_pos hG
  obtain ⟨B, hB⟩ := hG.trace_bdd
  have hB0 : 0 ≤ B := (tsum_nonneg fun _ => sq_nonneg _).trans (hB 0)
  have hF : ∀ n, LowRankFrameHyp P (E n) ((D n).frameJ (E n) (UJ n J)) (z n) (C n) sigLow :=
    fun n => general_frameJ_hyp hG n _ (hUJ n J)
  set c : ℕ → Ω → ℝ := fun n ω => 1 / Real.sqrt (z n ω) with hc
  have hcO : BigOP P c := by
    refine bigOP_of_ev_le (BigOP.sqrt hG.z_inv) (Eventually.of_forall fun n ω => le_of_eq ?_)
    have hz := hG.z_pos n ω
    simp only [hc]
    rw [abs_of_nonneg (by positivity), Real.sqrt_div' _ hz.le, Real.sqrt_one]
  have hc0 : ∀ n ω, 0 ≤ c n ω := fun n ω => by simp only [hc]; positivity
  have hev := ev_pos hG
  -- the frame bounds, available when `T, m > 0`
  have hCm : ∀ n, Measurable[(E n).H] (C n) := fun n => (hG.innov n).C_meas
  have hHle : ∀ n, (E n).H ≤ mΩ := fun n => (hG.innov n).H_le
  have hsC : BigOP P (fun n ω => Real.sqrt (C n ω)) := BigOP.sqrt hG.C_bigOP
  have haC : BigOP P (fun n ω => |C n ω|) := BigOP.abs hG.C_bigOP
  have hJ0 : ∀ n, ((min J (Pd n) : ℕ) : ℝ) ≤ J := fun n => by exact_mod_cast min_le_left _ _
  have hfU : ∀ n, frob (UJ n J) ^ 2 ≤ J := fun n => by
    rw [frob_orthonormal_sq (hUJ n J)]; exact hJ0 n
  -- generic `BigOP` of a polynomial in `sb`, `c`, `√C`, `|C|`
  have hP : ∀ (k1 k2 : ℕ), BigOP P (fun n ω => sb n ω ^ k1 * c n ω ^ k2) := by
    intro k1 k2
    have hp : ∀ {X : ℕ → Ω → ℝ} (k : ℕ), BigOP P X → (∀ n ω, 0 ≤ X n ω) →
        BigOP P (fun n ω => X n ω ^ k) := by
      intro X k hX hX0
      induction k with
      | zero => simpa using BigOP.const' (P := P) 1
      | succ k ih =>
        refine bigOP_of_ev_le (ih.mul hX) (Eventually.of_forall fun n ω => le_of_eq ?_)
        simp only [Pi.mul_apply]
        rw [abs_of_nonneg (pow_nonneg (hX0 n ω) _), pow_succ]
    exact (hp k1 hsb (fun n ω => by linarith [hsb1 n ω])).mul (hp k2 hcO hc0)
  -- trace terms
  have htrD : ∀ d : (n : ℕ) → Ω → Fin (E n).T → ℝ,
      (∀ n ω s, |d n ω s| ≤ sb n ω * Real.sqrt (E n).T) →
      LittleOP P (fun n ω => ((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω (d n ω)) := by
    intro d hd
    have hw : BigOP P (fun n ω => 1 + sb n ω * c n ω / 2) :=
      bigOP_of_ev_le ((BigOP.const' 1).add ((hP 1 1).mul (BigOP.const' (1 / 2))))
        (Eventually.of_forall fun n ω => le_of_eq (by
          have := hc0 n ω; have := hsb1 n ω
          simp only [Pi.mul_apply, Pi.add_apply]
          rw [abs_of_nonneg (by positivity)]; ring))
    have hQ : BigOP P (fun n ω => J * (sb n ω * (sb n ω ^ 3 * (1 + sb n ω * c n ω / 2)
        * c n ω ^ 3 + sb n ω ^ 4 * (1 + sb n ω * c n ω / 2) ^ 2 * c n ω ^ 4))) := by
      refine bigOP_of_ev_le ((BigOP.const' J).mul ((hP 1 0).mul (((hP 3 3).mul hw).add
        ((hP 4 4).mul (hw.mul hw))))) (Eventually.of_forall fun n ω => le_of_eq ?_)
      have := hc0 n ω; have := hsb1 n ω
      simp only [Pi.mul_apply, Pi.add_apply]
      rw [abs_of_nonneg (by positivity)]; ring
    refine littleOP_of_ev_le (littleOP_of_tendsto_mul (tendsto_inv_sqrtT hG) hQ) ?_
    filter_upwards [hev] with n hn ω
    obtain ⟨hT, hm⟩ := hn
    have hz := hG.z_pos n ω
    have ha := hsb1 n ω
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb n ω
    obtain ⟨fL, fK, fG, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) hz ha hT hm
      b1 b2 b6 b7 b8 b9
    have hFh := hF n
    have h := FeedbackFrame.abs_trDiff_le _ (E n) (z n ω) ω hFh.U_orth (fun t => hFh.perp t ω)
      hz fL fG fK (d n ω) (hd n ω)
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
    set t := Real.sqrt (E n).T with ht
    set r := Real.sqrt (E n).m with hr
    have ht0 : 0 < t := Real.sqrt_pos.2 hT'
    have hr0 : 0 < r := Real.sqrt_pos.2 hm'
    have hTt : ((E n).T : ℝ) = t ^ 2 := (Real.sq_sqrt hT'.le).symm
    have hmr : ((E n).m : ℝ) = r ^ 2 := (Real.sq_sqrt hm'.le).symm
    set cc := c n ω with hcc
    have hcc0 : 0 < cc := by simp only [hcc, hc]; positivity
    have hz2 : z n ω = 1 / cc ^ 2 := by
      simp only [hcc, hc]; rw [div_pow, one_pow, Real.sq_sqrt hz.le]; field_simp
    set a := sb n ω
    have hk := hJ0 n
    refine h.trans ?_
    calc _ ≤ (J : ℝ) * (a * t) * (2 * (a * t) * (a * r * (1 + a * (1 / Real.sqrt (z n ω)) / 2))
          * (a * r * (1 / Real.sqrt (z n ω)) / (2 * t)) / (z n ω * (E n).m * (E n).T)
          + (a * t) ^ 2 * (a * r * (1 + a * (1 / Real.sqrt (z n ω)) / 2)) ^ 2
            / (z n ω ^ 2 * (E n).m * (E n).T ^ 2)) := by gcongr
      _ = _ := by
        have hcz : 1 / Real.sqrt (z n ω) = cc := rfl
        rw [hcz, hz2, hTt, hmr]
        field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ---------------------------------------------------------------- `Ξ^⊥ = o_p(1)`
    refine lowrank_xiPerp_littleOP hF hG.C_bigOP ?_ ?_ ?_ ?_
    · refine littleOP_of_ev_le (littleOP_of_tendsto_mul (tendsto_inv_T hG)
        ((hP 2 2).mul (BigOP.const' (1 / 4)))) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨-, -, -, -, fA, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) (hG.z_pos n ω)
        (hsb1 n ω) hn.1 hn.2 (hb n ω).1 (hb n ω).2.1 (hb n ω).2.2.2.2.2.1
        (hb n ω).2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.2.1
      rw [abs_of_nonneg (opNorm_nonneg _)]
      refine (opNorm_le_of_opBound fA).trans (le_of_eq ?_)
      simp only [Pi.mul_apply, hc]
      have : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
      field_simp
    · refine bigOP_of_ev_le ((hP 3 2).mul (BigOP.const' (1 / 4))) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨-, -, -, -, fA, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) (hG.z_pos n ω)
        (hsb1 n ω) hn.1 hn.2 (hb n ω).1 (hb n ω).2.1 (hb n ω).2.2.2.2.2.1
        (hb n ω).2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.2.1
      have hq := (Sample.q_Bhat_le ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n J)).Kperp
        (E n) (z n ω') ω') ω) fA).1
      have hf : ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω') ω')
          ω).fIS ⬝ᵥ ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n J)).Kperp (E n)
            (z n ω') ω') ω).fIS = vnorm ((E n).fV ω) ^ 2 := by rw [vnorm_sq]; rfl
      rw [hf] at hq
      refine hq.trans ?_
      have hT : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
      calc sb n ω ^ 2 * c n ω ^ 2 / (4 * (E n).T) * vnorm ((E n).fV ω) ^ 2
          ≤ sb n ω ^ 2 * c n ω ^ 2 / (4 * (E n).T) * (sb n ω * (E n).T) :=
            mul_le_mul_of_nonneg_left (hb n ω).2.2.2.2.2.2.1 (by have := hc0 n ω; positivity)
        _ = (fun n ω => sb n ω ^ 3 * c n ω ^ 2) n ω * (fun _ _ => (1 / 4 : ℝ)) n ω := by
            field_simp
    · refine bigOP_of_ev_le ((hP 2 2).mul (BigOP.const' (1 / 4))) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨-, -, -, -, fA, fAtr, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J)
        (hG.z_pos n ω) (hsb1 n ω) hn.1 hn.2 (hb n ω).1 (hb n ω).2.1 (hb n ω).2.2.2.2.2.1
        (hb n ω).2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.2.1
      have h0 : 0 ≤ (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace := by
        simp only [FeedbackFrame.Aperp]
        rw [Matrix.trace_smul, trace_transpose_mul_self, smul_eq_mul]; positivity
      show |(((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace| ≤ _
      rw [abs_of_nonneg h0]
      refine fAtr.trans (le_of_eq ?_)
      simp only [Pi.mul_apply]; ring
    · refine bigOP_of_ev_le (((BigOP.const' 2).mul hsb).add ((BigOP.const' 2).mul
        ((hP 3 2).mul (BigOP.const' (1 / 4))))) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨-, -, -, -, fA, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) (hG.z_pos n ω)
        (hsb1 n ω) hn.1 hn.2 (hb n ω).1 (hb n ω).2.1 (hb n ω).2.2.2.2.2.1
        (hb n ω).2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.2.1
      set x := (E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω') ω') ω
      have hB := (Sample.q_Bhat_le x fA).2
      have hf : x.fIS ⬝ᵥ x.fIS = vnorm ((E n).fV ω) ^ 2 := by rw [vnorm_sq]; rfl
      have ha : x.a = ((E n).sample ω).a := rfl
      rw [hf, ha] at hB
      have hB0 : 0 ≤ x.Bhat := by simp only [Sample.Bhat, avgO]; positivity
      rw [abs_of_nonneg hB0]
      have hT : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
      have k1 : sb n ω ^ 2 * c n ω ^ 2 / (4 * (E n).T) * vnorm ((E n).fV ω) ^ 2
          ≤ sb n ω ^ 3 * c n ω ^ 2 * (1 / 4) := by
        calc _ ≤ sb n ω ^ 2 * c n ω ^ 2 / (4 * (E n).T) * (sb n ω * (E n).T) :=
              mul_le_mul_of_nonneg_left (hb n ω).2.2.2.2.2.2.1 (by have := hc0 n ω; positivity)
          _ = _ := by field_simp
      have k2 := (hb n ω).2.2.2.2.2.2.2.2.1
      simp only [Pi.mul_apply, Pi.add_apply]
      linarith
  · ---------------------------------------------------------------- `ϱ + γ_A = o_p(1)`
    set δ : ℕ → ℝ := fun n => (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) / (E n).m with hδ
    have hδt : Tendsto δ atTop (𝓝 0) := thO_tendsto hG UJ hUJ J
    set V : ℕ → Ω → ℝ := fun n ω => 6 * (Real.sqrt (C n ω)
        * frob ((((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω)ᵀ * ((D n).frameJ (E n) (UJ n J)).LamHO (E n) ω) ^ 2 / ((E n).m : ℝ) ^ 2
      + Real.sqrt (C n ω) * frob (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2
      + 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω) ^ 2
      + 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thO (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2
          / ((E n).m : ℝ) ^ 2
      + |C n ω| * (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) * (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace
          / (E n).m
      + 4 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thOO (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2
          / ((E n).m : ℝ) ^ 2) with hV
    have hAtr0 : ∀ n ω, 0 ≤ (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace := fun n ω => by
      simp only [FeedbackFrame.Aperp]
      rw [Matrix.trace_smul, trace_transpose_mul_self, smul_eq_mul]; positivity
    refine LittleOP.of_condLE_sq (m := fun n => (E n).H) hHle (V := V) (fun n => ?_)
      (fun n => ?_) (fun n => ?_) ?_
    · -- measurability of `‖ϱ + γ_A‖`
      obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas hG n (UJ n J) (hUJ n J)
      have mG : MeasM mΩ (fun ω => ((D n).frameJ (E n) (UJ n J)).Gmat (E n) (z n ω) ω) :=
        mLO.sub ((mK.mono (hHle n)).mul mL)
      have mε : MeasV mΩ (fun ω => fun s : Fin (E n).T => (E n).eps ((s : ℕ) + 1) ω) :=
        fun s => (hG.innov n).eps_meas _
      have mρ : MeasV mΩ (fun ω => ((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω) :=
        (MeasM.mulVec (mG.transpose.mul (mK.mono (hHle n))) mε).smul measurable_const
      have mγ : MeasV mΩ (fun ω => ((D n).frameJ (E n) (UJ n J)).gammaA (E n) (z n ω) ω) := by
        intro i
        simp only [FeedbackFrame.gammaA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.measurable_sum _ fun (s : Fin (E n).T) _ => Measurable.fun_mul (((hG.innov n).sig2_meas s).mono
          (sup_le (hHle n) (iSup₂_le fun i _ => ((hG.innov n).eps_meas i).comap_le)) le_rfl)
          (Finset.measurable_sum _ fun r _ => ((mA.mono (hHle n)) r s).mul measurable_const)
      exact (mρ.add mγ).vnorm
    · -- measurability of the bound
      obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas hG n (UJ n J) (hUJ n J)
      have mC := hCm n
      have maC : Measurable[(E n).H] fun ω => |C n ω| := continuous_abs.measurable.comp mC
      have m1 : Measurable[(E n).H] fun ω => Real.sqrt (C n ω)
          * frob ((((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω)ᵀ
            * ((D n).frameJ (E n) (UJ n J)).LamHO (E n) ω) ^ 2 / ((E n).m : ℝ) ^ 2 :=
        (Measurable.fun_mul mC.sqrt ((mK.transpose.mul mLHO).frob.pow_const 2)).div_const _
      have m2 : Measurable[(E n).H] fun ω => Real.sqrt (C n ω)
          * frob (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω
            * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2 :=
        Measurable.fun_mul mC.sqrt ((mA.mul mLH).frob.pow_const 2)
      have m3 : Measurable[(E n).H] fun ω => 16 * |C n ω| * ∑ i, frob
          ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ
            * ((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω) ^ 2 :=
        Measurable.fun_mul (maC.const_mul _) (Finset.measurable_sum _ fun i _ =>
          (((MeasM.const _).transpose.mul mA).frob.pow_const 2))
      have m4 : Measurable[(E n).H] fun ω => 16 * |C n ω| * ∑ i, frob
          ((((D n).frameJ (E n) (UJ n J)).thO (E n) i)ᵀ
            * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2 / ((E n).m : ℝ) ^ 2 :=
        Measurable.fun_mul (maC.const_mul _) (Finset.measurable_sum _ fun i _ =>
          ((((MeasM.const _).transpose.mul mK).frob.pow_const 2).div_const _))
      have m5 : Measurable[(E n).H] fun ω => |C n ω|
          * (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2)
          * (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace / (E n).m :=
        (Measurable.fun_mul (maC.mul_const _) mA.trace).div_const _
      have m6 : Measurable[(E n).H] fun ω => 4 * |C n ω| * ∑ i, frob
          ((((D n).frameJ (E n) (UJ n J)).thOO (E n) i)ᵀ
            * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2 / ((E n).m : ℝ) ^ 2 :=
        Measurable.fun_mul (maC.const_mul _) (Finset.measurable_sum _ fun i _ =>
          ((((MeasM.const _).transpose.mul mK).frob.pow_const 2).div_const _))
      exact (((((m1.add m2).add m3).add m4).add m5).add m6).const_mul 6
    · -- `CondLE` with `C ≤ |C|`
      refine (condLE_rho_add_gammaA (hF n)).mono (fun ω => le_rfl) (fun ω => ?_)
      have hC := le_abs_self (C n ω)
      have htr := hAtr0 n ω
      simp only [hV]
      gcongr
    · -- `V = o_p(1)`: `V ≤ (1/T) Q₁ + δ Q₂`
      have hQ1 : BigOP P (fun n ω => 6 * (Real.sqrt (C n ω) * (sb n ω ^ 4 * c n ω ^ 2 * J / 4
          + sb n ω ^ 6 * c n ω ^ 4 * J / 16) + |C n ω| * (sb n ω ^ 4 * c n ω ^ 4 * B
          + 5 * (sb n ω ^ 2 * c n ω ^ 2) * B))) := by
        refine bigOP_of_ev_le ((BigOP.const' 6).mul ((hsC.mul
          (((hP 4 2).mul (BigOP.const' (J / 4))).add ((hP 6 4).mul (BigOP.const' (J / 16))))).add
          (haC.mul (((hP 4 4).mul (BigOP.const' B)).add ((hP 2 2).mul (BigOP.const' (5 * B)))))))
          (Eventually.of_forall fun n ω => le_of_eq ?_)
        have := hc0 n ω; have := hsb1 n ω
        simp only [Pi.mul_apply, Pi.add_apply]
        rw [abs_of_nonneg (by positivity)]; ring
      have hQ2 : BigOP P (fun n ω => 6 * (|C n ω| * (sb n ω ^ 2 * c n ω ^ 2) / 4)) := by
        refine bigOP_of_ev_le ((BigOP.const' 6).mul ((haC.mul (hP 2 2)).mul (BigOP.const' (1 / 4))))
          (Eventually.of_forall fun n ω => le_of_eq ?_)
        have := hc0 n ω
        simp only [Pi.mul_apply]
        rw [abs_of_nonneg (by positivity)]; ring
      refine littleOP_of_ev_le (LittleOP.add' (littleOP_of_tendsto_mul (tendsto_inv_T hG) hQ1)
        (littleOP_of_tendsto_mul hδt hQ2)) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨hT, hm⟩ := hn
      have hz := hG.z_pos n ω
      have ha := hsb1 n ω
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb n ω
      obtain ⟨fL, fK, fG, fU, fA, fAtr, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) hz
        ha hT hm b1 b2 b6 b7 b8 b9
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
      have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
      set t := Real.sqrt (E n).T with ht
      set r := Real.sqrt (E n).m with hr
      have ht0 : 0 < t := Real.sqrt_pos.2 hT'
      have hr0 : 0 < r := Real.sqrt_pos.2 hm'
      have hTt : ((E n).T : ℝ) = t ^ 2 := (Real.sq_sqrt hT'.le).symm
      have hmr : ((E n).m : ℝ) = r ^ 2 := (Real.sq_sqrt hm'.le).symm
      set a := sb n ω
      set cc := c n ω
      have hcc : cc = 1 / Real.sqrt (z n ω) := rfl
      have hcc0 : 0 ≤ cc := hc0 n ω
      set kp := a * r * cc / (2 * t) with hkp
      set cA := a ^ 2 * cc ^ 2 / (4 * (E n).T) with hcA
      have hkp0 : 0 ≤ kp := by positivity
      have hcA0 : 0 ≤ cA := by positivity
      have hfU := hfU n
      have hfU0 : 0 ≤ frob (UJ n J) := Real.sqrt_nonneg _
      have hJ0' : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      have hsC0 := Real.sqrt_nonneg (C n ω)
      have haC0 := abs_nonneg (C n ω)
      -- the six terms
      have hLHO : frob (((D n).frameJ (E n) (UJ n J)).LamHO (E n) ω) ≤ a * r * frob (UJ n J) := by
        rw [frameJ_LamHO (D n) (E n) ω (hUJ n J)]; exact frob_mul_le_left b6 _
      have hLH : frob (((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ≤ a * t * frob (UJ n J) := by
        rw [frameJ_LamH (D n) (E n) ω (hUJ n J)]; exact frob_mul_le_left b5 _
      have t1 : frob ((((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω)ᵀ * ((D n).frameJ (E n) (UJ n J)).LamHO (E n) ω) ^ 2
          ≤ kp ^ 2 * (a * r) ^ 2 * J := by
        have h1 := (frob_mul_le_left fK.transpose (((D n).frameJ (E n) (UJ n J)).LamHO (E n) ω)).trans
          (mul_le_mul_of_nonneg_left hLHO hkp0)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        calc _ ≤ (kp * (a * r * frob (UJ n J))) ^ 2 := h2
          _ = kp ^ 2 * (a * r) ^ 2 * frob (UJ n J) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have t2 : frob (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2
          ≤ cA ^ 2 * (a * t) ^ 2 * J := by
        have h1 := (frob_mul_le_left fA (((D n).frameJ (E n) (UJ n J)).LamH (E n) ω)).trans
          (mul_le_mul_of_nonneg_left hLH hcA0)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        calc _ ≤ (cA * (a * t * frob (UJ n J))) ^ 2 := h2
          _ = cA ^ 2 * (a * t) ^ 2 * frob (UJ n J) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have hφ := hG.φ_summable n
      have sTr := sum_frob_causalConv_le (hUJ n J) (D n).φ hφ (hB n) 0 (E n).T (E n).T
      have sO := sum_frob_causalConv_le (hUJ n J) (D n).φ hφ (hB n) (E n).T (E n).m (E n).T
      have sOO := sum_frob_causalConv_le (hUJ n J) (D n).φ hφ (hB n) 0 (E n).m (E n).m
      have t3 : ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω) ^ 2
          ≤ cA ^ 2 * ((E n).T * B) := by
        calc _ ≤ ∑ i, cA ^ 2 * frob (((D n).frameJ (E n) (UJ n J)).thTr (E n) i) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := frob_mul_le_right ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ) fA
              rw [frob_transpose] at h1
              calc _ ≤ (frob (((D n).frameJ (E n) (UJ n J)).thTr (E n) i) * cA) ^ 2 :=
                    pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
                _ = _ := by ring
          _ = cA ^ 2 * ∑ i, frob (((D n).frameJ (E n) (UJ n J)).thTr (E n) i) ^ 2 := by rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left sTr (sq_nonneg _)
      have tK : ∀ {q : ℕ} (X : Fin (min J (Pd n)) → Matrix (Fin (E n).m) (Fin q) ℝ),
          ∑ i, frob ((X i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2 ≤ kp ^ 2 * ∑ i, frob (X i) ^ 2 := by
        intro q X
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := frob_mul_le_right ((X i)ᵀ) fK
        rw [frob_transpose] at h1
        calc _ ≤ (frob (X i) * kp) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          _ = _ := by ring
      have t4 := (tK fun i => ((D n).frameJ (E n) (UJ n J)).thO (E n) i).trans (mul_le_mul_of_nonneg_left sO (sq_nonneg kp))
      have t6 := (tK fun i => ((D n).frameJ (E n) (UJ n J)).thOO (E n) i).trans
        (mul_le_mul_of_nonneg_left sOO (sq_nonneg kp))
      have t5 : (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) * (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace
          / (E n).m ≤ δ n * (a ^ 2 * cc ^ 2 / 4) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left fAtr (by positivity)
      have hV0 : 0 ≤ V n ω := by
        simp only [hV]; have := hAtr0 n ω; positivity
      rw [abs_of_nonneg hV0]
      simp only [hV]
      -- combine
      have e1 : Real.sqrt (C n ω) * frob ((((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω)ᵀ * ((D n).frameJ (E n) (UJ n J)).LamHO (E n) ω) ^ 2
          / ((E n).m : ℝ) ^ 2 ≤ 1 / (E n).T * (Real.sqrt (C n ω) * (a ^ 4 * cc ^ 2 * J / 4)) := by
        calc _ ≤ Real.sqrt (C n ω) * (kp ^ 2 * (a * r) ^ 2 * J) / ((E n).m : ℝ) ^ 2 := by gcongr
          _ = _ := by rw [hkp, hTt, hmr]; field_simp; ring
      have e2 : Real.sqrt (C n ω) * frob (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2
          ≤ 1 / (E n).T * (Real.sqrt (C n ω) * (a ^ 6 * cc ^ 4 * J / 16)) := by
        calc _ ≤ Real.sqrt (C n ω) * (cA ^ 2 * (a * t) ^ 2 * J) := by gcongr
          _ = _ := by rw [hcA, hTt]; field_simp; ring
      have e3 : 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω) ^ 2
          ≤ 1 / (E n).T * (|C n ω| * (a ^ 4 * cc ^ 4 * B)) := by
        calc _ ≤ 16 * |C n ω| * (cA ^ 2 * ((E n).T * B)) := by gcongr
          _ = _ := by rw [hcA, hTt]; field_simp; ring
      have e4 : 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thO (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2
          / ((E n).m : ℝ) ^ 2 ≤ 1 / (E n).T * (|C n ω| * (4 * (a ^ 2 * cc ^ 2) * B)) := by
        rw [← Finset.sum_div]
        calc _ ≤ 16 * |C n ω| * (kp ^ 2 * ((E n).m * B) / ((E n).m : ℝ) ^ 2) := by gcongr
          _ = _ := by rw [hkp, hTt, hmr]; field_simp; ring
      have e6 : 4 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thOO (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2
          / ((E n).m : ℝ) ^ 2 ≤ 1 / (E n).T * (|C n ω| * ((a ^ 2 * cc ^ 2) * B)) := by
        rw [← Finset.sum_div]
        calc _ ≤ 4 * |C n ω| * (kp ^ 2 * ((E n).m * B) / ((E n).m : ℝ) ^ 2) := by gcongr
          _ = _ := by rw [hkp, hTt, hmr]; field_simp; ring
      have e5 : |C n ω| * (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) * (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω).trace
          / (E n).m ≤ δ n * (|C n ω| * (a ^ 2 * cc ^ 2) / 4) := by
        rw [mul_assoc, mul_div_assoc]
        calc _ ≤ |C n ω| * (δ n * (a ^ 2 * cc ^ 2 / 4)) := mul_le_mul_of_nonneg_left t5 haC0
          _ = _ := by ring
      have hsum : 1 / ((E n).T : ℝ) * (6 * (Real.sqrt (C n ω) * (a ^ 4 * cc ^ 2 * J / 4
          + a ^ 6 * cc ^ 4 * J / 16) + |C n ω| * (a ^ 4 * cc ^ 4 * B
          + 5 * (a ^ 2 * cc ^ 2) * B))) + δ n * (6 * (|C n ω| * (a ^ 2 * cc ^ 2) / 4))
          = 6 * (1 / (E n).T * (Real.sqrt (C n ω) * (a ^ 4 * cc ^ 2 * J / 4))
            + 1 / (E n).T * (Real.sqrt (C n ω) * (a ^ 6 * cc ^ 4 * J / 16))
            + 1 / (E n).T * (|C n ω| * (a ^ 4 * cc ^ 4 * B))
            + 1 / (E n).T * (|C n ω| * (4 * (a ^ 2 * cc ^ 2) * B))
            + δ n * (|C n ω| * (a ^ 2 * cc ^ 2) / 4)
            + 1 / (E n).T * (|C n ω| * ((a ^ 2 * cc ^ 2) * B))) := by ring
      show _ ≤ 1 / ((E n).T : ℝ) * (6 * (Real.sqrt (C n ω) * (a ^ 4 * cc ^ 2 * J / 4
          + a ^ 6 * cc ^ 4 * J / 16) + |C n ω| * (a ^ 4 * cc ^ 4 * B
          + 5 * (a ^ 2 * cc ^ 2) * B))) + δ n * (6 * (|C n ω| * (a ^ 2 * cc ^ 2) / 4))
      rw [hsum]
      linarith
  · ---------------------------------------------------------------- `χ + γ_H = o_p(1)`
    set V : ℕ → Ω → ℝ := fun n ω => 2 * (Real.sqrt (C n ω)
        * frob ((1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω)ᵀ
          * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2
      + 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ
          * (1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω)) ^ 2)
        / ((E n).T : ℝ) ^ 2 with hV
    refine LittleOP.of_condLE_sq (m := fun n => (E n).H) hHle (V := V) (fun n => ?_)
      (fun n => ?_) (fun n => ?_) ?_
    · obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas hG n (UJ n J) (hUJ n J)
      have mε : MeasV mΩ (fun ω => fun s : Fin (E n).T => (E n).eps ((s : ℕ) + 1) ω) :=
        fun s => (hG.innov n).eps_meas _
      have mχ : MeasV mΩ (fun ω => ((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω) :=
        (MeasM.mulVec (mL.transpose.mul ((MeasM.const 1).sub (mH.mono (hHle n)))) mε).smul
          measurable_const
      have mγ : MeasV mΩ (fun ω => ((D n).frameJ (E n) (UJ n J)).gammaH (E n) (z n ω) ω) := by
        intro i
        simp only [FeedbackFrame.gammaH, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        refine Measurable.const_mul (Finset.measurable_sum _ fun (s : Fin (E n).T) _ => Measurable.fun_mul
          (((hG.innov n).sig2_meas s).mono
          (sup_le (hHle n) (iSup₂_le fun i _ => ((hG.innov n).eps_meas i).comap_le)) le_rfl)
          (Finset.measurable_sum _ fun r _ => ((mH.mono (hHle n)) r s).mul measurable_const)) _
      exact (mχ.add mγ).vnorm
    · obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas hG n (UJ n J) (hUJ n J)
      have mC := hCm n
      have maC : Measurable[(E n).H] fun ω => |C n ω| := continuous_abs.measurable.comp mC
      have m1 : Measurable[(E n).H] fun ω => Real.sqrt (C n ω)
          * frob ((1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω)ᵀ
            * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2 :=
        Measurable.fun_mul mC.sqrt ((((MeasM.const 1).sub mH).transpose.mul mLH).frob.pow_const 2)
      have m2 : Measurable[(E n).H] fun ω => 16 * |C n ω| * ∑ i, frob
          ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ
            * (1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω)) ^ 2 :=
        Measurable.fun_mul (maC.const_mul _) (Finset.measurable_sum _ fun i _ =>
          (((MeasM.const _).transpose.mul ((MeasM.const 1).sub mH)).frob.pow_const 2))
      exact ((m1.add m2).const_mul 2).div_const _
    · refine (condLE_chi_add_gammaH (hF n)).mono (fun ω => le_rfl) (fun ω => ?_)
      have hC := le_abs_self (C n ω)
      simp only [hV]
      gcongr
    · have hQ : BigOP P (fun n ω => 2 * (Real.sqrt (C n ω) * (sb n ω ^ 2 * c n ω ^ 0 * J)
          + 16 * |C n ω| * B)) := by
        refine bigOP_of_ev_le ((BigOP.const' 2).mul ((hsC.mul ((hP 2 0).mul (BigOP.const' J))).add
          (((BigOP.const' 16).mul haC).mul (BigOP.const' B))))
          (Eventually.of_forall fun n ω => le_of_eq ?_)
        simp only [Pi.mul_apply, Pi.add_apply]
        rw [abs_of_nonneg (by positivity)]
      refine littleOP_of_ev_le (littleOP_of_tendsto_mul (tendsto_inv_T hG) hQ) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨hT, hm⟩ := hn
      have hz := hG.z_pos n ω
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb n ω
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
      have hH : OpBound (1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω) 1 :=
        opBound_one_sub_ridgeHatM _ hz
      have hLH : frob (((D n).frameJ (E n) (UJ n J)).LamH (E n) ω)
          ≤ sb n ω * Real.sqrt (E n).T * frob (UJ n J) := by
        rw [frameJ_LamH (D n) (E n) ω (hUJ n J)]; exact frob_mul_le_left b5 _
      have u1 : frob ((1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω)ᵀ
          * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2 ≤ sb n ω ^ 2 * (E n).T * J := by
        have h1 := ((frob_mul_le_left hH.transpose _).trans (le_of_eq (one_mul _))).trans hLH
        calc _ ≤ (sb n ω * Real.sqrt (E n).T * frob (UJ n J)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          _ = sb n ω ^ 2 * (E n).T * frob (UJ n J) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hT'.le]
          _ ≤ _ := by gcongr; exact hfU n
      have sTr := sum_frob_causalConv_le (hUJ n J) (D n).φ (hG.φ_summable n) (hB n) 0 (E n).T (E n).T
      have u2 : ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ
          * (1 - ((D n).frameJ (E n) (UJ n J)).Hperp (E n) (z n ω) ω)) ^ 2 ≤ (E n).T * B := by
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) sTr
        have h1 := frob_mul_le_right ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ) hH
        rw [frob_transpose, mul_one] at h1
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hV0 : 0 ≤ V n ω := by simp only [hV]; positivity
      rw [abs_of_nonneg hV0]
      simp only [hV, pow_zero, mul_one]
      calc _ ≤ 2 * (Real.sqrt (C n ω) * (sb n ω ^ 2 * (E n).T * J)
            + 16 * |C n ω| * ((E n).T * B)) / ((E n).T : ℝ) ^ 2 := by gcongr
        _ = _ := by field_simp
  · exact htrD _ fun n ω s => (hb n ω).2.2.2.2.2.2.2.2.2.2 s
  · refine htrD _ fun n ω s => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (hb n ω).2.2.2.2.2.2.2.2.2.1 s


/-! ## Assembly helpers (Step 4 of the proof of Theorem G.3) -/

/-- `J`-free bounds for every `J` (Step 2 of the proof of Theorem G.3), when `T, m > 0`. -/
lemma general_jfree [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) :
    ∃ Bc : ℕ → Ω → ℝ, BigOP P Bc ∧ (∀ n ω, 0 ≤ Bc n ω) ∧ ∀ J n ω, 0 < (E n).T → 0 < (E n).m →
      1 / z n ω ≤ Bc n ω
      ∧ vnorm (((D n).frameJ (E n) (UJ n J)).psiF (E n) (z n ω) ω) ≤ Bc n ω
      ∧ vnorm (((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω) ≤ Bc n ω
      ∧ vnorm (((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω) ≤ Bc n ω
      ∧ OpBound (((D n).frameJ (E n) (UJ n J)).Ups (E n) (z n ω) ω) (Bc n ω)
      ∧ |((D n).frameJ (E n) (UJ n J)).xiRem (E n) (z n ω) ω|
          ≤ Bc n ω * vnorm (((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω) := by
  obtain ⟨sb, hsb, hsb1, hb⟩ := general_step1_pos hG
  set c : ℕ → Ω → ℝ := fun n ω => 1 / Real.sqrt (z n ω) with hc
  have hcO : BigOP P c := by
    refine bigOP_of_ev_le (BigOP.sqrt hG.z_inv) (Eventually.of_forall fun n ω => le_of_eq ?_)
    have hz := hG.z_pos n ω
    simp only [hc]
    rw [abs_of_nonneg (by positivity), Real.sqrt_div' _ hz.le, Real.sqrt_one]
  set sq : ℕ → Ω → ℝ := fun n ω => Real.sqrt (sb n ω) with hsq
  have hsqO : BigOP P sq := BigOP.sqrt hsb
  set v3 : ℕ → Ω → ℝ := fun n ω => 1 / z n ω with hv3
  set w : ℕ → Ω → ℝ := fun n ω => 1 + sb n ω * c n ω / 2 with hw
  have hwO : BigOP P w := (BigOP.const' 1).add ((hsb.mul hcO).mul (BigOP.const' (1 / 2))) |>
    fun h => bigOP_of_ev_le h (Eventually.of_forall fun n ω => le_of_eq (by
      have hz := hG.z_pos n ω
      have := hsb1 n ω
      simp only [hw, hc, Pi.add_apply, Pi.mul_apply]
      rw [abs_of_nonneg (by positivity)]; ring))
  set Bρ : ℕ → Ω → ℝ := fun n ω => sb n ω ^ 2 * w n ω * c n ω * sq n ω / 2 with hBρ
  set Bu : ℕ → Ω → ℝ := fun n ω => (sb n ω * w n ω) ^ 2 with hBu
  set BR : ℕ → Ω → ℝ := fun n ω => 2 * c n ω ^ 2 * (Bρ n ω + Bu n ω * c n ω ^ 2
    * (2 * (sb n ω * sq n ω)) + sb n ω * sq n ω * w n ω ^ 2) with hBR
  refine ⟨fun n ω => v3 n ω + sb n ω * sq n ω + Bρ n ω + Bu n ω + BR n ω, ?_, ?_, ?_⟩
  · have h1 : BigOP P Bρ := by
      refine bigOP_of_ev_le ((((((hsb.mul hsb).mul hwO).mul hcO).mul hsqO).mul
        (BigOP.const' (1 / 2)))) (Eventually.of_forall fun n ω => le_of_eq ?_)
      have hz := hG.z_pos n ω
      have := hsb1 n ω
      simp only [hBρ, hw, hc, hsq, Pi.mul_apply]
      rw [abs_of_nonneg (by positivity)]; ring
    have h2 : BigOP P Bu := by
      refine bigOP_of_ev_le ((hsb.mul hwO).mul (hsb.mul hwO))
        (Eventually.of_forall fun n ω => le_of_eq ?_)
      simp only [hBu, Pi.mul_apply]
      rw [abs_of_nonneg (by positivity)]; ring
    have h3 : BigOP P BR := by
      refine bigOP_of_ev_le ((BigOP.const' 2).mul ((hcO.mul hcO).mul ((h1.add ((h2.mul
        (hcO.mul hcO)).mul ((BigOP.const' 2).mul (hsb.mul hsqO)))).add
        ((hsb.mul hsqO).mul (hwO.mul hwO))))) (Eventually.of_forall fun n ω => le_of_eq ?_)
      have hz := hG.z_pos n ω
      have := hsb1 n ω
      have : 0 ≤ BR n ω := by simp only [hBR, hBρ, hBu, hw, hc, hsq]; positivity
      simp only [Pi.mul_apply, Pi.add_apply]
      rw [abs_of_nonneg this]; simp only [hBR]; ring
    exact (((hG.z_inv.add (hsb.mul hsqO)).add h1).add h2).add h3 |>
      fun h => bigOP_of_ev_le h (Eventually.of_forall fun n ω => le_of_eq (by
        have hz := hG.z_pos n ω
        have := hsb1 n ω
        have : 0 ≤ v3 n ω + sb n ω * sq n ω + Bρ n ω + Bu n ω + BR n ω := by
          simp only [hv3, hBR, hBρ, hBu, hw, hc, hsq]; positivity
        rw [abs_of_nonneg this]; rfl))
  · intro n ω
    have hz := hG.z_pos n ω
    have := hsb1 n ω
    simp only [hv3, hBR, hBρ, hBu, hw, hc, hsq]; positivity
  · intro J n ω hT hm
    have hz := hG.z_pos n ω
    have ha := hsb1 n ω
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb n ω
    have fb := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) hz ha hT hm b1 b2 b6 b7 b8 b9
    dsimp only at fb
    obtain ⟨-, -, -, fU, -, -, fchi, fpsi, frho, fR⟩ := fb
    have p1 : 0 ≤ v3 n ω := by simp only [hv3]; positivity
    have p2 : 0 ≤ sb n ω * sq n ω := by simp only [hsq]; positivity
    have p3 : 0 ≤ Bρ n ω := by simp only [hBρ, hw, hc, hsq]; positivity
    have p4 : 0 ≤ Bu n ω := by simp only [hBu]; positivity
    have p5 : 0 ≤ BR n ω := by simp only [hBR, hBρ, hBu, hw, hc, hsq]; positivity
    refine ⟨by simp only [hv3] at p1 ⊢; linarith, by simp only [hsq] at p2 ⊢; linarith,
      by simp only [hsq] at p2 ⊢; linarith, ?_, ?_, ?_⟩
    · have : vnorm (((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω) ≤ Bρ n ω := frho
      linarith
    · exact fU.mono (by
        have : (sb n ω * (1 + sb n ω * (1 / Real.sqrt (z n ω)) / 2)) ^ 2 = Bu n ω := rfl
        linarith)
    · refine fR.trans (mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _))
      have : 2 * (1 / Real.sqrt (z n ω)) ^ 2 * (sb n ω ^ 2 * (1 + sb n ω * (1 / Real.sqrt (z n ω))
          / 2) * (1 / Real.sqrt (z n ω)) * Real.sqrt (sb n ω) / 2 + (sb n ω * (1 + sb n ω
          * (1 / Real.sqrt (z n ω)) / 2)) ^ 2 * (1 / Real.sqrt (z n ω)) ^ 2 * (2 * (sb n ω
          * Real.sqrt (sb n ω))) + sb n ω * Real.sqrt (sb n ω) * (1 + sb n ω
          * (1 / Real.sqrt (z n ω)) / 2) ^ 2) = BR n ω := rfl
      linarith

/-- `|Ξ − Ξ^J| ≤ 5C̄ϖ = O_p^u(τ_J)` (Step 3 of the proof of Theorem G.3). -/
lemma general_xi_sub_xiJ [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) :
    BigOPu P (fun J n ω => (D n).xi (E n) (z n ω) ω
        - ((D n).frameJ (E n) (UJ n J)).xiFb (E n) (z n ω) ω)
      (fun J n _ => (D n).tau (UJ n J)) := by
  obtain ⟨h3, Cb, hCb, hCb0, hb⟩ := general_step3_aux hG UJ hUJ
  have hm := h3.mul_bigOP (Y := fun _ n ω => 5 * Cb n ω) (Yb := fun n ω => 5 * Cb n ω)
    ((BigOP.const' 5).mul hCb) (fun J n ω => by rw [abs_of_nonneg (by linarith [hCb0 n ω])])
  refine hm.mono (fun J n ω => ?_) (fun _ _ _ => le_rfl)
  obtain ⟨e1, e2, e3, -, -⟩ := hb J n ω
  have hϖ : 0 ≤ (D n).varpi (E n) (UJ n J) ω := by
    rw [GeneralDesign.varpi_eq]
    exact add_nonneg (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
  simp only [GeneralDesign.KJ] at e1 e2 e3
  rw [GeneralDesign.xi, FeedbackFrame.xiFb, feedbackXi_eq, feedbackXi_eq,
    abs_of_nonneg (mul_nonneg hϖ (by linarith [hCb0 n ω]))]
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 e3
  rw [abs_le]
  constructor <;> linarith

/-! ## Theorem G.3 -/

/-- **Theorem G.3, `τ̄_J → 0`**: under the hypotheses of Theorem G.3 (`GeneralHyp`), with
`UJ n J` top-`J` eigenframes of `Ω_n` (`hUJ`), for every `ε > 0` there is `J₀` with `τ_J ≤ ε` for
all `J ≥ J₀` and all `n` (`sup_T τ_J → 0`). Proof: Ky Fan (`kyFan_tail_le`) with the frame of
`span(φ_0, …, φ_{J−1})` gives `τ_J² ≤ ∑_{j≥J}‖φ_j‖²`, uniformly small by `GeneralHyp.tail`.
The intermediate form `thm_general_feedback_tau_of_bounded_ratio` (GeneralFeedback.lean) assumes
`GeneralHypRatio`, which adds `P/T = O(1)`. -/
theorem paper_thm_general_feedback_tau {P : Measure Ω} {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J)) :
    ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ n, (D n).tau (UJ n J) ≤ ε := by
  intro ε hε
  obtain ⟨k, hk⟩ := hG.tail (ε ^ 2) (by positivity)
  refine ⟨k, fun J hJ n => ?_⟩
  set φ := (D n).φ with hφdef
  have hφ : Summable fun j => vnorm (φ j) ^ 2 := hG.φ_summable n
  obtain ⟨K, V, hV, hKJ, hVφ⟩ := exists_frame_span φ J
  have hU := hUJ n J
  have hky := kyFan_tail_le (D n).Omega (omega_posSemidef φ hφ) (UJ n J) hU V hV hKJ
  rw [GeneralDesign.Omega, trace_proj_compl_omega φ hφ _ hU.1,
    trace_proj_compl_omega φ hφ _ hV] at hky
  have hsV := summable_proj_compl φ hφ V hV
  -- the first `J` terms of the `V`-sum vanish
  have hVsum : ∑' j, vnorm ((1 - V * Vᵀ) *ᵥ φ j) ^ 2
      = ∑' j, vnorm ((1 - V * Vᵀ) *ᵥ φ (j + J)) ^ 2 := by
    rw [← hsV.sum_add_tsum_nat_add J, Finset.sum_eq_zero fun j hj => by
      rw [hVφ j (Finset.mem_range.1 hj)]; simp [vnorm], zero_add]
  have hφJ : Summable fun j => vnorm (φ (j + J)) ^ 2 := (summable_nat_add_iff J).2 hφ
  have hle1 : ∑' j, vnorm ((1 - V * Vᵀ) *ᵥ φ (j + J)) ^ 2 ≤ ∑' j, vnorm (φ (j + J)) ^ 2 :=
    Summable.tsum_le_tsum (fun j => pow_le_pow_left₀ (vnorm_nonneg _)
      (proj_compl_vnorm_le V hV _) 2) ((summable_nat_add_iff J).2 hsV) hφJ
  -- tails are antitone: `∑_{j ≥ J} ≤ ∑_{j ≥ k}` for `J ≥ k`
  have hle2 : ∑' j, vnorm (φ (j + J)) ^ 2 ≤ ∑' j, vnorm (φ (j + k)) ^ 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hJ
    have hφk : Summable fun j => vnorm (φ (j + k)) ^ 2 := (summable_nat_add_iff k).2 hφ
    have e := hφk.sum_add_tsum_nat_add d
    have e' : ∀ j, j + d + k = j + (k + d) := fun j => by ring
    simp only [e'] at e
    have h0 : 0 ≤ ∑ i ∈ Finset.range d, vnorm (φ (i + k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have htot : ∑' j, vnorm ((1 - UJ n J * (UJ n J)ᵀ) *ᵥ φ j) ^ 2 ≤ ε ^ 2 := by
    have := hk n
    linarith
  rw [GeneralDesign.tau, ← Real.sqrt_sq hε.le]
  exact Real.sqrt_le_sqrt htot

/-- **Theorem G.3, (G.7)**: under the hypotheses of Theorem G.3 (`GeneralHyp`), with
`UJ n J` top-`J` eigenframes of `Ω_n` (`hUJ`),
`Ξ − 2ψ_f^{(J)}'(M^{(J)})⁻¹γ_A^{(J)} = O_p^u(‖γ_H^{(J)}‖ + τ_J)`. -/
theorem paper_thm_general_feedback_xi [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J)) :
    BigOPu P
      (fun J n ω => (D n).xi (E n) (z n ω) ω
        - 2 * (((D n).frame (E n) (UJ n J)).psiF (E n) (z n ω) ω
          ⬝ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
            *ᵥ ((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω)))
      (fun J n ω => vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω)
        + (D n).tau (UJ n J)) := by
  have hU : ∀ n J, (UJ n J)ᵀ * UJ n J = 1 := fun n J => (hUJ n J).1
  have h1 := general_xi_sub_xiJ hG UJ hU
  obtain ⟨Bc, hBc, hBc0, hbd⟩ := general_jfree hG UJ hU
  have h2 : BigOPu P (fun J n ω => ((D n).frameJ (E n) (UJ n J)).xiFb (E n) (z n ω) ω
      - 2 * (((D n).frame (E n) (UJ n J)).psiF (E n) (z n ω) ω
        ⬝ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ ((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω)))
      (fun J n ω => vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω)) := by
    refine bigOPu_of_ev Bc hBc hBc0 (fun _ _ _ => vnorm_nonneg _)
      (fun J n ω => |((D n).frameJ (E n) (UJ n J)).xiPerp (E n) (z n ω) ω|
        + 2 * (Bc n ω * (Bc n ω * vnorm (((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω
          + ((D n).frameJ (E n) (UJ n J)).gammaA (E n) (z n ω) ω)))
        + Bc n ω * vnorm (((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω
          + ((D n).frameJ (E n) (UJ n J)).gammaH (E n) (z n ω) ω)
        + 2 * |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)|
        + |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)|) (fun J _ => ?_) (fun J _ => ?_)
    · obtain ⟨l1, l2, l3, l4, l5⟩ := general_step2_fixedJ hG UJ hU J
      exact LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.abs' l1)
        (LittleOP.const_mul 2 (lo_mul (lo_mul l2 hBc) hBc))) (lo_mul l3 hBc))
        (LittleOP.const_mul 2 (LittleOP.abs' l4))) (LittleOP.abs' l5)
    · filter_upwards [ev_pos hG] with n hn
      intro ω
      obtain ⟨hT, hm⟩ := hn
      set F := (D n).frameJ (E n) (UJ n J) with hFdef
      have hz := hG.z_pos n ω
      have hFh := general_frameJ_hyp hG n (UJ n J) (hU n J)
      obtain ⟨bz, bψ, bχ, bρ, bΥ, bR⟩ := hbd J n ω hT hm
      have hB := hBc0 n ω
      rw [frame_psiF_eq (D n) (E n) ω (z n ω) (hU n J), frame_Mlam_eq (D n) (E n) ω (z n ω) (hU n J),
        frame_gammaA_eq, frame_gammaH_eq,
        F.xiFb_eq (E n) (z n ω) ω hFh.U_orth (fun t => hFh.perp t ω) hz]
      have hM := F.Mlam_inv_opBound (E n) (z n ω) ω hz
      have k1 : |F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ (F.rho (E n) (z n ω) ω + F.gammaA (E n) (z n ω) ω))|
          ≤ Bc n ω * (Bc n ω * vnorm (F.rho (E n) (z n ω) ω + F.gammaA (E n) (z n ω) ω)) :=
        (abs_dot_mulVec_le hM _ _).trans (mul_le_mul bψ (mul_le_mul_of_nonneg_right bz
          (vnorm_nonneg _)) (mul_nonneg (by positivity) (vnorm_nonneg _)) (hBc0 n ω))
      have e : F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ F.rho (E n) (z n ω) ω)
          + F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ F.gammaA (E n) (z n ω) ω)
          = F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹
            *ᵥ (F.rho (E n) (z n ω) ω + F.gammaA (E n) (z n ω) ω)) := by
        rw [Matrix.mulVec_add, dotProduct_add]
      have hχ := vnorm_le_add_sub (F.chi (E n) (z n ω) ω) (F.gammaH (E n) (z n ω) ω)
      have k2 : |F.xiRem (E n) (z n ω) ω| ≤ Bc n ω * vnorm (F.gammaH (E n) (z n ω) ω)
          + Bc n ω * vnorm (F.chi (E n) (z n ω) ω + F.gammaH (E n) (z n ω) ω) := by
        refine bR.trans ?_
        have := mul_le_mul_of_nonneg_left hχ (hBc0 n ω)
        linarith
      have a1 := abs_le.1 k1
      have a2 := abs_le.1 k2
      have a3 := abs_le.1 (le_refl |F.xiPerp (E n) (z n ω) ω|)
      have a4 := abs_le.1 (le_refl |F.trDiff (E n) (z n ω) ω
        (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)|)
      have a5 := abs_le.1 (le_refl |F.trDiff (E n) (z n ω) ω
        (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)|)
      rw [abs_le]
      constructor <;> linarith
  refine (h1.add h2 (fun _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ => vnorm_nonneg _)).mono
    (fun J n ω => le_of_eq ?_) (fun J n ω => le_of_eq (by simp only [Pi.add_apply]; ring))
  simp only [Pi.add_apply]
  congr 1
  ring

/-- **Theorem G.3(i)**: under the hypotheses of Theorem G.3 (`GeneralHyp`), with `UJ n J`
top-`J` eigenframes of `Ω_n` (`hUJ`), if `γ_H^{(J)}, γ_A^{(J)} = o_p(1)` for every fixed `J ≥ 1`,
then `Ξ = o_p(1)` and the hypotheses of Theorem G.1 hold with `𝒢^Z` in place of `𝓕^+`
(`FeedbackThmHyps`), so that its conclusions hold under its remaining hypotheses. The
intermediate form `thm_general_feedback_i_of_bounded_ratio` (GeneralFeedback.lean) assumes
`GeneralHypRatio`, which adds `P/T = O(1)`. -/
theorem paper_thm_general_feedback_i [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J))
    (hγH : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
      vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω)))
    (hγA : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
      vnorm (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω))) :
    LittleOP P (fun n ω => (D n).xi (E n) (z n ω) ω)
      ∧ FeedbackThmHyps P E (fun n ω => (D n).Kfb (E n) (z n ω) ω) C sigLow := by
  have hU : ∀ n J, (UJ n J)ᵀ * UJ n J = 1 := fun n J => (hUJ n J).1
  refine ⟨?_, general_feedback_hyps hG⟩
  have h1 := general_xi_sub_xiJ hG UJ hU
  obtain ⟨Bc, hBc, hBc0, hbd⟩ := general_jfree hG UJ hU
  obtain ⟨B, hB⟩ := hG.trace_bdd
  -- `|Ξ^J| = O_p^u(0)` under the hypotheses of part (i)
  have h2 : BigOPu P (fun J n ω => ((D n).frameJ (E n) (UJ n J)).xiFb (E n) (z n ω) ω)
      (fun _ _ _ => 0) := by
    refine bigOPu_of_ev (fun _ _ => 0) (BigOP.const' 0) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun J n ω => |((D n).frameJ (E n) (UJ n J)).xiPerp (E n) (z n ω) ω|
        + 2 * (Bc n ω * (Bc n ω * vnorm (((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω
          + ((D n).frameJ (E n) (UJ n J)).gammaA (E n) (z n ω) ω)))
        + Bc n ω * vnorm (((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω
          + ((D n).frameJ (E n) (UJ n J)).gammaH (E n) (z n ω) ω)
        + 2 * |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)|
        + |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)|
        + Bc n ω * vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω)
        + 2 * (Bc n ω * (Bc n ω * vnorm (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω))))
      (fun J hJ => ?_) (fun J _ => ?_)
    · obtain ⟨l1, l2, l3, l4, l5⟩ := general_step2_fixedJ hG UJ hU J
      exact LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add'
        (LittleOP.add' (LittleOP.abs' l1)
        (LittleOP.const_mul 2 (lo_mul (lo_mul l2 hBc) hBc))) (lo_mul l3 hBc))
        (LittleOP.const_mul 2 (LittleOP.abs' l4))) (LittleOP.abs' l5)) (lo_mul (hγH J hJ) hBc))
        (LittleOP.const_mul 2 (lo_mul (lo_mul (hγA J hJ) hBc) hBc))
    · filter_upwards [ev_pos hG] with n hn
      intro ω
      obtain ⟨hT, hm⟩ := hn
      set F := (D n).frameJ (E n) (UJ n J) with hFdef
      have hz := hG.z_pos n ω
      have hFh := general_frameJ_hyp hG n (UJ n J) (hU n J)
      obtain ⟨bz, bψ, bχ, bρ, bΥ, bR⟩ := hbd J n ω hT hm
      have hB := hBc0 n ω
      rw [frame_gammaA_eq, frame_gammaH_eq,
        F.xiFb_eq (E n) (z n ω) ω hFh.U_orth (fun t => hFh.perp t ω) hz]
      have hM := F.Mlam_inv_opBound (E n) (z n ω) ω hz
      have k1 : |F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ (F.rho (E n) (z n ω) ω + F.gammaA (E n) (z n ω) ω))|
          ≤ Bc n ω * (Bc n ω * vnorm (F.rho (E n) (z n ω) ω + F.gammaA (E n) (z n ω) ω)) :=
        (abs_dot_mulVec_le hM _ _).trans (mul_le_mul bψ (mul_le_mul_of_nonneg_right bz
          (vnorm_nonneg _)) (mul_nonneg (by positivity) (vnorm_nonneg _)) (hBc0 n ω))
      have k1' : |F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ F.gammaA (E n) (z n ω) ω)|
          ≤ Bc n ω * (Bc n ω * vnorm (F.gammaA (E n) (z n ω) ω)) :=
        (abs_dot_mulVec_le hM _ _).trans (mul_le_mul bψ (mul_le_mul_of_nonneg_right bz
          (vnorm_nonneg _)) (mul_nonneg (by positivity) (vnorm_nonneg _)) (hBc0 n ω))
      have e : F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ F.rho (E n) (z n ω) ω)
          = F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹
            *ᵥ (F.rho (E n) (z n ω) ω + F.gammaA (E n) (z n ω) ω))
            - F.psiF (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ F.gammaA (E n) (z n ω) ω) := by
        rw [Matrix.mulVec_add, dotProduct_add]; ring
      have hχ := vnorm_le_add_sub (F.chi (E n) (z n ω) ω) (F.gammaH (E n) (z n ω) ω)
      have k2 : |F.xiRem (E n) (z n ω) ω| ≤ Bc n ω * vnorm (F.gammaH (E n) (z n ω) ω)
          + Bc n ω * vnorm (F.chi (E n) (z n ω) ω + F.gammaH (E n) (z n ω) ω) := by
        refine bR.trans ?_
        have := mul_le_mul_of_nonneg_left hχ (hBc0 n ω)
        linarith
      rw [e]
      have a1 := abs_le.1 k1
      have a1' := abs_le.1 k1'
      have a2 := abs_le.1 k2
      have a3 := abs_le.1 (le_refl |F.xiPerp (E n) (z n ω) ω|)
      have a4 := abs_le.1 (le_refl |F.trDiff (E n) (z n ω) ω
        (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)|)
      have a5 := abs_le.1 (le_refl |F.trDiff (E n) (z n ω) ω
        (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)|)
      rw [zero_mul, zero_add, abs_le]
      constructor <;> linarith
  have h12 := (h1.add h2 (fun _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ => le_rfl)).mono
    (θ' := fun _ n ω => (D n).xi (E n) (z n ω) ω) (d' := fun J n _ => (D n).tau (UJ n J))
    (fun J n ω => le_of_eq (by simp only [Pi.add_apply]; congr 1; ring))
    (fun J n ω => le_of_eq (by simp only [Pi.add_apply]; ring))
  -- `τ̄_J = sup_n τ_J → 0`
  have hbdd : ∀ J, BddAbove (Set.range fun n => (D n).tau (UJ n J)) := by
    intro J
    refine ⟨Real.sqrt B, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine Real.sqrt_le_sqrt ((Summable.tsum_le_tsum (fun j => pow_le_pow_left₀ (vnorm_nonneg _)
      (proj_compl_vnorm_le _ (hU n J) _) 2) (summable_proj_compl _ (hG.φ_summable n) _ (hU n J))
      (hG.φ_summable n)).trans (hB n))
  refine LittleOP.of_bigOPu h12 (fun J => ⨆ n, (D n).tau (UJ n J)) (fun J n ω => ?_) ?_
  · rw [abs_of_nonneg (show 0 ≤ (D n).tau (UJ n J) from Real.sqrt_nonneg _)]
    exact le_ciSup (hbdd J) n
  · have htau := paper_thm_general_feedback_tau hG UJ hUJ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := htau (ε / 2) (half_pos hε)
    refine ⟨J₀, fun J hJ => ?_⟩
    have h0 : 0 ≤ ⨆ n, (D n).tau (UJ n J) := (Real.sqrt_nonneg _).trans (le_ciSup (hbdd J) 0)
    have hle : ⨆ n, (D n).tau (UJ n J) ≤ ε / 2 := ciSup_le fun n => hJ₀ J hJ n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith

/-- **Theorem G.3(ii)**: under the hypotheses of Theorem G.3 (`GeneralHyp`), with `UJ n J`
top-`J` eigenframes of `Ω_n` (`hUJ`), if `f_t = 0` for all `t`, then
`Ξ + 2γ_A'M⁻¹γ_H + γ_H'M⁻¹ΥM⁻¹γ_H = O_p^u(τ_J)` (superscripts `(J)` omitted). -/
theorem paper_thm_general_feedback_ii [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHyp P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J)) (hf : ∀ n t ω, (E n).f t ω = 0) :
    BigOPu P
      (fun J n ω => (D n).xi (E n) (z n ω) ω
        + 2 * (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω
          ⬝ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
            *ᵥ ((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω))
        + ((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω
          ⬝ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
            *ᵥ (((D n).frame (E n) (UJ n J)).Ups (E n) (z n ω) ω
              *ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
                *ᵥ ((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω))))
      (fun J n _ => (D n).tau (UJ n J)) := by
  have hU : ∀ n J, (UJ n J)ᵀ * UJ n J = 1 := fun n J => (hUJ n J).1
  have h1 := general_xi_sub_xiJ hG UJ hU
  obtain ⟨Bc, hBc, hBc0, hbd⟩ := general_jfree hG UJ hU
  have h2 : BigOPu P (fun J n ω => ((D n).frameJ (E n) (UJ n J)).xiFb (E n) (z n ω) ω
      + 2 * (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω
        ⬝ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ ((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω))
      + ((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω
        ⬝ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ (((D n).frame (E n) (UJ n J)).Ups (E n) (z n ω) ω
            *ᵥ ((((D n).frame (E n) (UJ n J)).Mlam (E n) (z n ω) ω)⁻¹
              *ᵥ ((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω))))
      (fun _ _ _ => 0) := by
    set a : ℕ → ℕ → Ω → ℝ := fun J n ω => vnorm (((D n).frameJ (E n) (UJ n J)).rho (E n) (z n ω) ω
      + ((D n).frameJ (E n) (UJ n J)).gammaA (E n) (z n ω) ω) with ha
    set b : ℕ → ℕ → Ω → ℝ := fun J n ω => vnorm (((D n).frameJ (E n) (UJ n J)).chi (E n) (z n ω) ω
      + ((D n).frameJ (E n) (UJ n J)).gammaH (E n) (z n ω) ω) with hb
    refine bigOPu_of_ev (fun _ _ => 0) (BigOP.const' 0) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun J n ω => |((D n).frameJ (E n) (UJ n J)).xiPerp (E n) (z n ω) ω|
        + 2 * |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)|
        + |((D n).frameJ (E n) (UJ n J)).trDiff (E n) (z n ω) ω
          (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)|
        + 2 * (Bc n ω * (a J n ω * b J n ω)) + 2 * (Bc n ω * (Bc n ω * a J n ω))
        + 2 * (Bc n ω * (Bc n ω * b J n ω))
        + Bc n ω ^ 3 * (b J n ω * b J n ω) + 2 * (Bc n ω ^ 4 * b J n ω))
      (fun J _ => ?_) (fun J _ => ?_)
    · obtain ⟨l1, l2, l3, l4, l5⟩ := general_step2_fixedJ hG UJ hU J
      have hB3 : BigOP P (fun n ω => Bc n ω ^ 3) :=
        bigOP_of_ev_le ((hBc.mul hBc).mul hBc) (Eventually.of_forall fun n ω => le_of_eq (by
          simp only [Pi.mul_apply]; rw [abs_of_nonneg (by have := hBc0 n ω; positivity)]; ring))
      have hB4 : BigOP P (fun n ω => Bc n ω ^ 4) :=
        bigOP_of_ev_le (((hBc.mul hBc).mul hBc).mul hBc) (Eventually.of_forall fun n ω =>
          le_of_eq (by simp only [Pi.mul_apply]
                       rw [abs_of_nonneg (by have := hBc0 n ω; positivity)]; ring))
      have lab : LittleOP P (fun n ω => a J n ω * b J n ω) :=
        LittleOP.of_abs_le (l2.mul_bigOP l3.bigOP) fun n ω => le_of_eq rfl
      have lbb : LittleOP P (fun n ω => b J n ω * b J n ω) :=
        LittleOP.of_abs_le (l3.mul_bigOP l3.bigOP) fun n ω => le_of_eq rfl
      exact LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add'
        (LittleOP.add' (LittleOP.add' (LittleOP.abs' l1)
        (LittleOP.const_mul 2 (LittleOP.abs' l4))) (LittleOP.abs' l5))
        (LittleOP.const_mul 2 (lo_mul lab hBc)))
        (LittleOP.const_mul 2 (lo_mul (lo_mul l2 hBc) hBc)))
        (LittleOP.const_mul 2 (lo_mul (lo_mul l3 hBc) hBc)))
        (lo_mul lbb hB3)) (LittleOP.const_mul 2 (lo_mul l3 hB4))
    · filter_upwards [ev_pos hG] with n hn
      intro ω
      obtain ⟨hT, hm⟩ := hn
      set F := (D n).frameJ (E n) (UJ n J) with hFdef
      have hz := hG.z_pos n ω
      have hFh := general_frameJ_hyp hG n (UJ n J) (hU n J)
      obtain ⟨bz, bψ, bχ, bρ, bΥ, bR⟩ := hbd J n ω hT hm
      have hB := hBc0 n ω
      rw [frame_Mlam_eq (D n) (E n) ω (z n ω) (hU n J), frame_Ups_eq (D n) (E n) ω (z n ω) (hU n J),
        frame_gammaA_eq, frame_gammaH_eq,
        F.xiFb_eq (E n) (z n ω) ω hFh.U_orth (fun t => hFh.perp t ω) hz]
      have hf0 : (fun s : Fin (E n).T => (E n).f s ω) = 0 := funext fun s => hf n s ω
      have hfO0 : (fun t : Fin (E n).m => (E n).f ((E n).T + (t : ℕ)) ω) = 0 :=
        funext fun t => hf n _ ω
      have hψ0 : F.psiF (E n) (z n ω) ω = 0 := by
        simp only [FeedbackFrame.psiF, hf0, Matrix.mulVec_zero, smul_zero]
      have hg0 : F.gPerp (E n) (z n ω) ω = 0 := by
        simp only [FeedbackFrame.gPerp, hf0, hfO0, Matrix.mulVec_zero, sub_zero]
      have hR : F.xiRem (E n) (z n ω) ω
          = -2 * (F.rho (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ F.chi (E n) (z n ω) ω))
            - F.chi (E n) (z n ω) ω ⬝ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ (F.Ups (E n) (z n ω) ω
              *ᵥ ((F.Mlam (E n) (z n ω) ω)⁻¹ *ᵥ F.chi (E n) (z n ω) ω))) := by
        simp only [FeedbackFrame.xiRem, hψ0, hg0, zero_dotProduct]; ring
      rw [hR, hψ0, zero_dotProduct]
      set Mi := (F.Mlam (E n) (z n ω) ω)⁻¹
      set Υ := F.Ups (E n) (z n ω) ω
      set ρ := F.rho (E n) (z n ω) ω
      set χ := F.chi (E n) (z n ω) ω
      set gA := F.gammaA (E n) (z n ω) ω
      set gH := F.gammaH (E n) (z n ω) ω
      have hid := bracket_identity Mi Υ ρ χ gA gH
      have hM : OpBound Mi (Bc n ω) := (F.Mlam_inv_opBound (E n) (z n ω) ω hz).mono bz
      have ka := vnorm_nonneg (ρ + gA)
      have kb := vnorm_nonneg (χ + gH)
      have c1 := (abs_dot_mulVec_le hM (ρ + gA) (χ + gH))
      have c2 := (abs_dot_mulVec_le hM (ρ + gA) χ).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bχ hB) ka)
      have c3 := (abs_dot_mulVec_le hM ρ (χ + gH)).trans
        (mul_le_mul_of_nonneg_right bρ (by positivity))
      have c4 := abs_dot_N_le hM bΥ (χ + gH) (χ + gH)
      have c5 := (abs_dot_N_le hM bΥ (χ + gH) χ).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bχ hB)
          hB) hB) kb)
      have c6 := (abs_dot_N_le hM bΥ χ (χ + gH)).trans
        (mul_le_mul_of_nonneg_right bχ (by positivity))
      have hab : a J n ω = vnorm (ρ + gA) := rfl
      have hbb : b J n ω = vnorm (χ + gH) := rfl
      rw [hab, hbb]
      have a1 := abs_le.1 c1
      have a2 := abs_le.1 c2
      have a3 := abs_le.1 c3
      have a4 := abs_le.1 c4
      have a5 := abs_le.1 c5
      have a6 := abs_le.1 c6
      have a7 := abs_le.1 (le_refl |F.xiPerp (E n) (z n ω) ω|)
      have a8 := abs_le.1 (le_refl |F.trDiff (E n) (z n ω) ω
        (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)|)
      have a9 := abs_le.1 (le_refl |F.trDiff (E n) (z n ω) ω
        (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)|)
      have e3 : Bc n ω ^ 3 = Bc n ω * (Bc n ω * Bc n ω) := by ring
      have e4 : Bc n ω ^ 4 = Bc n ω * (Bc n ω * (Bc n ω * Bc n ω)) := by ring
      rw [abs_le, e3, e4]
      constructor <;> linarith
  refine (h1.add h2 (fun _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ => le_rfl)).mono
    (fun J n ω => le_of_eq ?_) (fun J n ω => le_of_eq (by simp only [Pi.add_apply]; ring))
  simp only [Pi.add_apply]
  congr 1
  ring

/-! ## Helpers for Theorem 2(b)

Each lemma is the lemma of CaseB.lean with the same name without the suffix `_highDim`. -/

omit mΩ in
/-- As `caseB_sample_eq` (CaseB.lean): with ridge weights on the actual signals (`hK`), the
realized sample is that of `sampleK` with the kernel `ω ↦ (D n).Kfb (E n) (z n ω) ω`. -/
lemma caseB_sample_eq_highDim {E : Experiment Ω} {Pd : ℕ} {D : GeneralDesign Ω Pd} {z : Ω → ℝ}
    (hK : ∀ ω, E.K ω = ridgeKernel (fun t => D.sig E t ω) (z ω) E.T E.m) (ω : Ω) :
    E.sample ω = E.sampleK (fun ω' => D.Kfb E (z ω') ω') ω := by
  have : E.K = fun ω' => D.Kfb E (z ω') ω' := funext hK
  rw [Experiment.sample_eq_sampleK, this]

omit mΩ in
/-- As `sampleK_congr` (CaseB.lean): `sampleK` depends on the kernel only through its value at
`ω`. -/
lemma sampleK_congr_highDim (E : Experiment Ω) {T' : ℕ} {K K' : Ω → Matrix (Fin E.m) (Fin T') ℝ}
    {ω : Ω} (h : K ω = K' ω) : E.sampleK K ω = E.sampleK K' ω := by
  unfold Experiment.sampleK
  rw [h]

omit mΩ in
/-- As `feedbackXi_congr` (CaseB.lean): `Ξ` depends on the kernel only through its value at
`ω`. -/
lemma feedbackXi_congr_highDim (E : Experiment Ω) {T' : ℕ}
    {K K' : Ω → Matrix (Fin E.m) (Fin T') ℝ}
    {ω : Ω} (h : K ω = K' ω) : feedbackXi E K ω = feedbackXi E K' ω := by
  have hg : RobustPieces.g E K ω = RobustPieces.g E K' ω := by
    funext t
    simp only [RobustPieces.g, sampleK_congr_highDim E h]
  simp only [feedbackXi, RobustPieces.Ncross, RobustPieces.Ooff, RobustPieces.Ytr,
    RobustPieces.Z2, hg, sampleK_congr_highDim E h, h]

omit mΩ in
/-- As `GeneralDesign.xi_eq_feedbackXi` (CaseB.lean): `(D n).xi` is `feedbackXi` of the kernel
function `ω ↦ Kfb (z ω) ω`. -/
lemma GeneralDesign.xi_eq_feedbackXi_highDim {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) :
    D.xi E (z ω) ω = feedbackXi E (fun ω' => D.Kfb E (z ω') ω') ω :=
  feedbackXi_congr_highDim E rfl

omit mΩ in
/-- As `feedbackX1_eq_zero` (CaseB.lean): `X₁ = 0` if `f ≡ 0`. -/
lemma feedbackX1_eq_zero_highDim {E : Experiment Ω} {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : feedbackX1 E K ω = 0 := by
  simp [feedbackX1, hf]

omit mΩ in
/-- As `feedbackX3_eq_zero` (CaseB.lean): `X₃ = 0` if `f ≡ 0`. -/
lemma feedbackX3_eq_zero_highDim {E : Experiment Ω} {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : feedbackX3 E K ω = 0 := by
  have h : RobustPieces.g E K ω = 0 := funext (RobustPieces.g_eq_zero hf ω)
  simp [feedbackX3, h]

/-! ## Theorem 2(b) -/

/-- **Theorem 2(b)(i)**: under Assumption 6 (`AssFeedbackRob`, with the hypotheses of
Theorem G.3 and no condition on `P/T`), with ridge weights on the actual signals (`hK`) and
`f_t = 0` for all `t`, `R²_OOS(f̂) + 𝓛̂_rob = o_p(1)`. Condition (33) of case (a) is not
needed. -/
theorem paper_thm_robust_llg_case_b_i {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    (z C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hA : AssFeedbackRob P E D z C sigLow UJ)
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω) (z n ω) (E n).T (E n).m)
    (hf : ∀ n t ω, (E n).f t ω = 0) :
    LittleOP P (fun n ω => ((E n).sample ω).R2 + ((E n).sample ω).Lrob) := by
  obtain ⟨hXi, hH⟩ := paper_thm_general_feedback_i hA.hyp UJ hA.frame hA.gammaH hA.gammaA
  have hX2 : LittleOP P (fun n ω =>
      feedbackX2 (E n) (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω) := by
    refine LittleOP.of_abs_le hXi fun n ω => le_of_eq ?_
    have h := feedbackXi_eq (E n) (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω
    rw [feedbackX1_eq_zero_highDim _ (hf n), feedbackX3_eq_zero_highDim _ (hf n)] at h
    rw [GeneralDesign.xi_eq_feedbackXi_highDim (D n) (E n) (z n) ω, h]
    simp
  have := paper_thm_feedback_i E (fun n ω => (D n).Kfb (E n) (z n ω) ω) (fun n => (E n).G) C
    sigLow hH.m_tendsto hH.assF hH.C_bigOP hH.a hH.Bhat hH.epsAeps hf hX2
  simpa only [caseB_sample_eq_highDim (hK _)] using this

/-- **Theorem 2(b)(ii)**: under Assumption 6 (`AssFeedbackRob`, with the hypotheses of
Theorem G.3 and no condition on `P/T`), with ridge weights on the actual signals (`hK`), if
`κ_n ≥ 0` and `∑ w_s f_{s-1}² ≤ κ_n 𝓛̂ E_OOS[f²] + o_p(1)` (35), then
`R̃²_* ≥ (R²_OOS + 𝓛̂_rob)/(1 + κ_n 𝓛̂) − o_p(1)` (36), with `R̃²_*` as in (32). Stated for a
sequence `κ_n ≥ 0`, which includes the paper's fixed `κ`. As in the paper, `κ_n 𝓛̂ = O_p(1)` is
not assumed, and neither is Assumption 5. -/
theorem paper_thm_robust_llg_case_b_ii {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    (z C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hA : AssFeedbackRob P E D z C sigLow UJ)
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω) (z n ω) (E n).T (E n).m)
    (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (hkappa : LiminfGeInProb P
      (fun n ω => κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a)
      (fun n ω => ((E n).sample ω).q)) :
    LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
      (fun n ω => (((E n).sample ω).R2 + ((E n).sample ω).Lrob)
        / (1 + κ n * ((E n).sample ω).Lhat)) := by
  obtain ⟨hXi, hH⟩ := paper_thm_general_feedback_i hA.hyp UJ hA.frame hA.gammaH hA.gammaA
  have hXi' : LiminfGeInProb P (fun _ _ => 0)
      (fun n ω => feedbackXi (E n) (fun ω' => (D n).Kfb (E n) (z n ω') ω') ω) :=
    LiminfGeInProb.of_littleOP_sub (LittleOP.of_abs_le hXi fun n ω => by
      rw [GeneralDesign.xi_eq_feedbackXi_highDim (D n) (E n) (z n) ω]
      simp only [Pi.sub_apply, zero_sub, abs_neg, le_refl])
  simp only [caseB_sample_eq_highDim (hK _)] at hkappa ⊢
  exact paper_thm_feedback_ii E (fun n ω => (D n).Kfb (E n) (z n ω) ω) (fun n => (E n).G) C
    sigLow hH.m_tendsto hH.assF hH.C_bigOP hH.a hH.Bhat hH.epsAeps hXi' κ hκ hkappa

end LimitsToLearning
