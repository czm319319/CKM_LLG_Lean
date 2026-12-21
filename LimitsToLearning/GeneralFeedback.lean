import LimitsToLearning.LowRankFeedback
import LimitsToLearning.FeedbackPerturbation

/-!
# Theorem G.3 under `GeneralHypRatio`, and the steps of its proof

The forecast is ridge regression (12) on the signals `S_t = Z_t + ∑_{j<t}φ_jε_{t−j}` of a
general design (`GeneralDesign.sig`, (G.6)), with weights `GeneralDesign.Kfb` and
feedback term `Ξ = GeneralDesign.xi`. The hypotheses are `GeneralHypRatio` (FeedbackSetup.lean): the
hypotheses of Theorem G.3 together with `P/T = O(1)`, as in (G.12) and Assumptions 7 and 9. For
each `J ≥ 1`, `U_J` (`UJ n J`, `min(J, P)` columns: for `J ≥ P` all `P` directions) is a
parameter with the eigen-property as hypothesis (`IsTopEigenframe`), and
`γ_H^{(J)}, γ_A^{(J)}, ψ_f^{(J)}, M^{(J)}, Υ^{(J)}` are the objects of the frame
`(D n).frame (E n) (UJ n J)` (`U = U_J`, `Θ_j = U_J'φ_j`, `K_⊥` from `(I − U_JU_J')Z_t`).
`τ_J = (D n).tau (UJ n J)` (= `(∑_{i>J}λ_i)^{1/2}` for an eigenframe). `O_p^u` is `BigOPu`
(Asymptotics.lean).

Main results: `thm_general_feedback_tau_of_bounded_ratio` (`τ̄_J → 0`; no Ky Fan hypothesis:
the Ky Fan step is `kyFan_tail_le`, SpectralBounds.lean) and
`thm_general_feedback_i_of_bounded_ratio` (part (i): `Ξ = o_p(1)`). They are intermediate forms
of Theorem G.3 under `GeneralHypRatio`, used by (G.12) and Theorem 1(b) (`llg1_T3`,
`paper_llg1_case_b`, CaseB.lean). The proofs here never use the field `GeneralHypRatio.PT`
(`P/T = O(1)`). The public Theorem G.3 theorems, under the hypotheses of Theorem G.3 alone
(`GeneralHyp`), are in GeneralFeedbackHighDim.lean.

Steps of the proof used elsewhere ((G.12) in CaseB.lean; Proposition G.3 in FeedbackCltLead.lean,
FeedbackCltIdent.lean and FeedbackCltTc.lean): the truncated design `S^J = Z + FΠ_J`
(`sigJ`, `frameJ`, weights `KJ`) and its lowrank-core hypotheses
(`general_frameJ_hyp_of_bounded_ratio`, `frameJ_coord`); Step 1 uniform norms
(`general_step1_norms_of_bounded_ratio`, `ridgeKernel_A_bounds`,
`general_feedback_hyps_of_bounded_ratio`); Step 3 perturbation (`varpi`, `UnifTight`,
`general_step3_perturbation_of_bounded_ratio`: `|X_i − X_i^J| ≤ C̄ϖ`, `ϖ = O_p^u(τ_J)`).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Uniform tightness in `J` (the `C̄_J` clause of `O_p^u`, and the `C̄` of the proof of
Theorem G.3): `lim_{κ→∞} sup_{J≥1} limsup_n P(C̄_{J,n} > κ) = 0`, as in `BigOPu`. -/
def UnifTight (P : Measure Ω) (Cb : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, ∀ J, 1 ≤ J →
    limsup (fun n => P {ω | κ < Cb J n ω}) atTop ≤ ENNReal.ofReal ε

/-! ## Helpers for `τ̄_J → 0` -/

section TauHelpers

/-- `I − XX'` is symmetric and idempotent when `X'X = I`. -/
lemma proj_compl_props {P K : ℕ} (X : Matrix (Fin P) (Fin K) ℝ) (hX : Xᵀ * X = 1) :
    (1 - X * Xᵀ)ᵀ = 1 - X * Xᵀ ∧ (1 - X * Xᵀ) * (1 - X * Xᵀ) = 1 - X * Xᵀ := by
  constructor
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have h : X * Xᵀ * (X * Xᵀ) = X * Xᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hX, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, h]
    abel

/-- `(I − XX')v · v = ‖(I − XX')v‖²` when `X'X = I`. -/
lemma proj_compl_dot {P K : ℕ} (X : Matrix (Fin P) (Fin K) ℝ) (hX : Xᵀ * X = 1)
    (v : Fin P → ℝ) : ((1 - X * Xᵀ) *ᵥ v) ⬝ᵥ v = vnorm ((1 - X * Xᵀ) *ᵥ v) ^ 2 := by
  obtain ⟨hs, hi⟩ := proj_compl_props X hX
  set Pm := 1 - X * Xᵀ with hPm
  rw [vnorm_sq]
  symm
  calc (Pm *ᵥ v) ⬝ᵥ (Pm *ᵥ v) = ((Pm *ᵥ v) ᵥ* Pm) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (Pmᵀ *ᵥ (Pm *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (Pm *ᵥ v) ⬝ᵥ v := by rw [hs, Matrix.mulVec_mulVec, hi]

/-- `‖(I − XX')v‖ ≤ ‖v‖` when `X'X = I`. -/
lemma proj_compl_vnorm_le {P K : ℕ} (X : Matrix (Fin P) (Fin K) ℝ) (hX : Xᵀ * X = 1)
    (v : Fin P → ℝ) : vnorm ((1 - X * Xᵀ) *ᵥ v) ≤ vnorm v := by
  have h := proj_compl_dot X hX v
  have h2 := abs_dot_le ((1 - X * Xᵀ) *ᵥ v) v
  rw [h] at h2
  have h0 := vnorm_nonneg ((1 - X * Xᵀ) *ᵥ v)
  rcases h0.lt_or_eq with hp | hz
  · have : vnorm ((1 - X * Xᵀ) *ᵥ v) ^ 2 ≤ vnorm ((1 - X * Xᵀ) *ᵥ v) * vnorm v :=
      (le_abs_self _).trans h2
    nlinarith
  · rw [← hz]; exact vnorm_nonneg v

/-- The rank-one terms `φ_jφ_j'` of `Ω` are summable (`∑‖φ_j‖² < ∞`). -/
lemma summable_vecMulVec {P : ℕ} (φ : ℕ → Fin P → ℝ) (hφ : Summable fun j => vnorm (φ j) ^ 2) :
    Summable fun j => Matrix.vecMulVec (φ j) (φ j) := by
  rw [Matrix.summable_iff]
  intro a b
  refine Summable.of_norm_bounded hφ fun j => ?_
  rw [Matrix.vecMulVec_apply, Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (abs_apply_le_vnorm _ _) (abs_apply_le_vnorm _ _) (abs_nonneg _)
    (vnorm_nonneg _)

/-- `tr(BΩ) = ∑_j (Bφ_j)·φ_j` for `Ω = ∑_j φ_jφ_j'`. -/
lemma trace_mul_tsum_vecMulVec {P : ℕ} (φ : ℕ → Fin P → ℝ)
    (hφ : Summable fun j => vnorm (φ j) ^ 2) (B : Matrix (Fin P) (Fin P) ℝ) :
    (B * ∑' j, Matrix.vecMulVec (φ j) (φ j)).trace = ∑' j, (B *ᵥ φ j) ⬝ᵥ φ j := by
  have hs := summable_vecMulVec φ hφ
  rw [← hs.tsum_mul_left B, Matrix.trace_tsum (hs.mul_left B)]
  refine tsum_congr fun j => ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]

/-- `Ω = ∑_j φ_jφ_j'` is positive semidefinite. -/
lemma omega_posSemidef {P : ℕ} (φ : ℕ → Fin P → ℝ) (hφ : Summable fun j => vnorm (φ j) ^ 2) :
    (∑' j, Matrix.vecMulVec (φ j) (φ j)).PosSemidef := by
  have hs := summable_vecMulVec φ hφ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [Matrix.tsum_apply hs, Matrix.tsum_apply hs, star_trivial]
    exact tsum_congr fun k => by rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm]
  · have e : star x ⬝ᵥ ((∑' j, Matrix.vecMulVec (φ j) (φ j)) *ᵥ x)
        = (Matrix.vecMulVec x x * ∑' j, Matrix.vecMulVec (φ j) (φ j)).trace := by
      rw [star_trivial, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec,
        Matrix.vecMulVec_apply, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, trace_mul_tsum_vecMulVec φ hφ]
    refine tsum_nonneg fun j => ?_
    have : (Matrix.vecMulVec x x *ᵥ φ j) ⬝ᵥ φ j = (x ⬝ᵥ φ j) ^ 2 := by
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this]; exact sq_nonneg _

/-- `tr((I − XX')Ω) = ∑_j ‖(I − XX')φ_j‖²` for an orthonormal frame `X`. -/
lemma trace_proj_compl_omega {P K : ℕ} (φ : ℕ → Fin P → ℝ)
    (hφ : Summable fun j => vnorm (φ j) ^ 2) (X : Matrix (Fin P) (Fin K) ℝ) (hX : Xᵀ * X = 1) :
    ((1 - X * Xᵀ) * ∑' j, Matrix.vecMulVec (φ j) (φ j)).trace
      = ∑' j, vnorm ((1 - X * Xᵀ) *ᵥ φ j) ^ 2 := by
  rw [trace_mul_tsum_vecMulVec φ hφ]
  exact tsum_congr fun j => proj_compl_dot X hX (φ j)

/-- `j ↦ ‖(I − XX')φ_j‖²` is summable. -/
lemma summable_proj_compl {P K : ℕ} (φ : ℕ → Fin P → ℝ)
    (hφ : Summable fun j => vnorm (φ j) ^ 2) (X : Matrix (Fin P) (Fin K) ℝ) (hX : Xᵀ * X = 1) :
    Summable fun j => vnorm ((1 - X * Xᵀ) *ᵥ φ j) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun j => pow_le_pow_left₀ (vnorm_nonneg _) (proj_compl_vnorm_le X hX (φ j)) 2) hφ

/-- An orthonormal frame `V` (`K ≤ min(J, P)` columns) of `span(φ_0, …, φ_{J−1})`:
`(I − VV')φ_j = 0` for `j < J`. -/
lemma exists_frame_span {P : ℕ} (φ : ℕ → Fin P → ℝ) (J : ℕ) :
    ∃ (K : ℕ) (V : Matrix (Fin P) (Fin K) ℝ), Vᵀ * V = 1 ∧ K ≤ min J P ∧
      ∀ j < J, (1 - V * Vᵀ) *ᵥ φ j = 0 := by
  classical
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin P)) :=
    Submodule.span ℝ (Set.range fun j : Fin J => WithLp.toLp 2 (φ j)) with hW
  set b := stdOrthonormalBasis ℝ W with hb
  set V : Matrix (Fin P) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.of fun p k => WithLp.ofLp ((b k : W) : EuclideanSpace ℝ (Fin P)) p with hV
  have hinner : ∀ (x y : EuclideanSpace ℝ (Fin P)),
      inner ℝ x y = ∑ p, WithLp.ofLp x p * WithLp.ofLp y p := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]
  refine ⟨Module.finrank ℝ W, V, ?_, ?_, ?_⟩
  · ext k l
    have h := orthonormal_iff_ite.1 b.orthonormal k l
    rw [Submodule.coe_inner, hinner] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hV, Matrix.of_apply, Matrix.one_apply]
    rw [h]
  · refine le_min ?_ ?_
    · exact (finrank_range_le_card _).trans (by simp)
    · exact (Submodule.finrank_le W).trans (by simp)
  · intro j hj
    have hmem : WithLp.toLp 2 (φ j) ∈ W := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have hrec := b.sum_repr' ⟨_, hmem⟩
    have hrec' := congrArg (fun x : W => WithLp.ofLp (x : EuclideanSpace ℝ (Fin P))) hrec
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Submodule.coe_inner, hinner] at hrec'
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero]
    funext p
    have hp := congrFun hrec' p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
    rw [← hp]
    simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => by ring

end TauHelpers

/-! ## Helpers: measurability of ridge objects, matrix norms -/

section Helpers

/-- Entries of a product of matrices with measurable entries are measurable. -/
lemma measurable_mul_entry {m : MeasurableSpace Ω} {a b c : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} {B : Ω → Matrix (Fin b) (Fin c) ℝ}
    (hA : ∀ i j, Measurable[m] fun ω => A ω i j) (hB : ∀ i j, Measurable[m] fun ω => B ω i j)
    (i : Fin a) (j : Fin c) : Measurable[m] fun ω => (A ω * B ω) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hB k j)

/-- The determinant of a matrix with measurable entries is measurable. -/
lemma measurable_det_of {m : MeasurableSpace Ω} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Measurable[m] fun ω => A ω i j) : Measurable[m] fun ω => (A ω).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The inverse of a matrix with measurable entries has measurable entries
(`A⁻¹ = det(A)⁻¹ adj(A)`). -/
lemma measurable_inv_of {m : MeasurableSpace Ω} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Measurable[m] fun ω => A ω i j) (i j : Fin n) :
    Measurable[m] fun ω => (A ω)⁻¹ i j := by
  classical
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine (measurable_det_of hA).inv.mul (measurable_det_of fun i' j' => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hA _ _

/-- Row `t` of the ridge kernel is measurable when the training signals and `S_{T+t}` and the
penalty are. -/
lemma measurable_ridgeKernel_row {m : MeasurableSpace Ω} {P : ℕ} {Sg : Ω → ℕ → Fin P → ℝ}
    {z : Ω → ℝ} {T M : ℕ} (hS : ∀ s < T, ∀ i, Measurable[m] fun ω => Sg ω s i)
    (t : Fin M) (hSt : ∀ i, Measurable[m] fun ω => Sg ω (T + (t : ℕ)) i)
    (hz : Measurable[m] z) (j : Fin T) :
    Measurable[m] fun ω => ridgeKernel (Sg ω) (z ω) T M t j := by
  have hTr : ∀ (s : Fin T) i, Measurable[m] fun ω => sigTrain (Sg ω) T s i := fun s i =>
    hS s s.isLt i
  have hPsi : ∀ i k, Measurable[m] fun ω => psiHat (sigTrain (Sg ω) T) i k := fun i k => by
    simp only [psiHat, Matrix.smul_apply, smul_eq_mul]
    exact (measurable_mul_entry (fun a b => hTr b a) (fun a b => hTr a b) i k).const_mul _
  have hReg : ∀ i k, Measurable[m] fun ω =>
      (z ω • (1 : Matrix (Fin P) (Fin P) ℝ) + psiHat (sigTrain (Sg ω) T)) i k := fun i k => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hz.mul measurable_const).add (hPsi i k)
  have hQ : ∀ i k, Measurable[m] fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T)) i k :=
    measurable_inv_of hReg
  simp only [ridgeKernel, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
  refine Measurable.fun_mul (Finset.measurable_sum _ fun l _ => ?_) (hTr j k)
  exact (hSt l).mul (hQ l k)

/-- The ridge kernel is measurable when the signals and the penalty are. -/
lemma measurable_ridgeKernel {m : MeasurableSpace Ω} {P : ℕ} {Sg : Ω → ℕ → Fin P → ℝ}
    {z : Ω → ℝ} {T M : ℕ} (hS : ∀ s i, Measurable[m] fun ω => Sg ω s i)
    (hz : Measurable[m] z) (t : Fin M) (j : Fin T) :
    Measurable[m] fun ω => ridgeKernel (Sg ω) (z ω) T M t j :=
  measurable_ridgeKernel_row (fun s _ i => hS s i) t (fun i => hS _ i) hz j

/-- The ridge hat matrix is measurable when the training signals and the penalty are. -/
lemma measurable_ridgeHat {m : MeasurableSpace Ω} {P : ℕ} {Sg : Ω → ℕ → Fin P → ℝ}
    {z : Ω → ℝ} {T : ℕ} (hS : ∀ s i, Measurable[m] fun ω => Sg ω s i)
    (hz : Measurable[m] z) (r s : Fin T) :
    Measurable[m] fun ω => ridgeHat (Sg ω) (z ω) T r s := by
  have hTr : ∀ (s : Fin T) i, Measurable[m] fun ω => sigTrain (Sg ω) T s i := fun s i => hS s i
  have hPsi : ∀ i k, Measurable[m] fun ω => psiHat (sigTrain (Sg ω) T) i k := fun i k => by
    simp only [psiHat, Matrix.smul_apply, smul_eq_mul]
    exact (measurable_mul_entry (fun a b => hTr b a) (fun a b => hTr a b) i k).const_mul _
  have hReg : ∀ i k, Measurable[m] fun ω =>
      (z ω • (1 : Matrix (Fin P) (Fin P) ℝ) + psiHat (sigTrain (Sg ω) T)) i k := fun i k => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hz.mul measurable_const).add (hPsi i k)
  have hQ : ∀ i k, Measurable[m] fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T)) i k :=
    measurable_inv_of hReg
  simp only [ridgeHat, ridgeHatM, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
  refine Measurable.fun_mul (Finset.measurable_sum _ fun l _ => ?_) (hTr s k)
  exact (hTr r l).mul (hQ l k)

/-- `‖M‖_F² ≤ n c²` for an `m × n` matrix with `‖M‖_op ≤ c` (sum over the `n` columns). -/
lemma frob_sq_le_of_opBound {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ} {c : ℝ} (h : OpBound M c) :
    frob M ^ 2 ≤ b * c ^ 2 := by
  rw [frob_sq, Finset.sum_comm]
  have hcol : ∀ j : Fin b, ∑ i, M i j ^ 2 ≤ c ^ 2 := fun j => by
    have h1 := h.sq_le (Pi.single j 1)
    have e1 : (M *ᵥ Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single j 1) = ∑ i, M i j ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, sq]
    have e2 : (Pi.single j (1 : ℝ) : Fin b → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
    rw [e1, e2, mul_one] at h1
    exact h1
  calc ∑ j, ∑ i, M i j ^ 2 ≤ ∑ _j : Fin b, c ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = b * c ^ 2 := by simp

/-- `tr(K'K) = ‖K‖_F²`. -/
lemma trace_transpose_mul_self {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) :
    (Kᵀ * K).trace = frob K ^ 2 := by
  rw [frob_sq, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply, sq]

/-- `‖I − XX'‖_op ≤ 1` for an orthonormal frame `X`. -/
lemma opBound_proj_compl {P K : ℕ} {X : Matrix (Fin P) (Fin K) ℝ} (hX : Xᵀ * X = 1) :
    OpBound (1 - X * Xᵀ) 1 :=
  ⟨zero_le_one, fun v => by rw [one_mul]; exact proj_compl_vnorm_le X hX v⟩

/-- `‖XX'‖_op ≤ 1` for an orthonormal frame `X`. -/
lemma opBound_proj {P K : ℕ} {X : Matrix (Fin P) (Fin K) ℝ} (hX : Xᵀ * X = 1) :
    OpBound (X * Xᵀ) 1 := by
  have h := (opBound_orthonormal hX).mul (opBound_orthonormal hX).transpose
  rwa [one_mul] at h

/-- `opNorm A ≤ c` from `‖A‖_op ≤ c` in `OpBound` form. -/
lemma opNorm_le_of_opBound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (h : OpBound A c) :
    opNorm A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.1 fun x => ?_
  have hn : ∀ w : Fin n → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ = vnorm w :=
    fun w => by rw [vnorm, EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]
  rw [← x.toLp_ofLp, Matrix.toEuclideanCLM_toLp, hn, hn]
  exact h.2 _

/-- The ridge weights satisfy `‖K‖_op ≤ (1/T)·so·√(T/(4z))` when `‖S_O‖_op ≤ so`. -/
lemma ridgeKernel_opBound {P : ℕ} (Sg : ℕ → Fin P → ℝ) {z so : ℝ} (hz : 0 < z) (T m : ℕ)
    (hSO : OpBound (sigEval Sg T m) so) :
    OpBound (ridgeKernel Sg z T m) (1 / (T : ℝ) * (so * Real.sqrt (T / (4 * z)))) := by
  have h := (hSO.mul (resolvent_mul_transpose_opBound (sigTrain Sg T) hz)).smul (1 / (T : ℝ))
  rw [abs_of_nonneg (by positivity), ← Matrix.mul_assoc] at h
  exact h

end Helpers

/-! ## Probabilistic helpers -/

section ProbHelpers

/-- Rows `a, …, a + r − 1` of the convolution `t ↦ ∑_{j<t} ε_{t−j} ψ_j` (`F` for `ψ = φ`,
`𝒩` for `ψ = (I − Π_J)φ`; Steps 1 and 3 of the proof of Theorem G.3). -/
def convRows (E : Experiment Ω) {Pd : ℕ} (ψ : ℕ → Fin Pd → ℝ) (a r : ℕ) (ω : Ω) :
    Matrix (Fin r) (Fin Pd) ℝ :=
  Matrix.of fun t p => ∑ j ∈ Finset.range (a + (t : ℕ)), E.eps (a + (t : ℕ) - j) ω * ψ j p

lemma measurable_convRows {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) {Pd : ℕ} (ψ : ℕ → Fin Pd → ℝ) (a r : ℕ) (t : Fin r)
    (p : Fin Pd) : Measurable fun ω => convRows E ψ a r ω t p := by
  simp only [convRows, Matrix.of_apply]
  exact Finset.measurable_sum _ fun j _ => (h.eps_meas _).mul measurable_const

lemma measurable_frob {a b : ℕ} {M : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hM : ∀ i j, Measurable fun ω => M ω i j) : Measurable fun ω => frob (M ω) := by
  simp only [frob]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hM i j).pow_const 2).sqrt

/-- **Linear forms in the innovations** (Steps 1 and 3 of the proof of Theorem G.3:
`E[‖F‖_F² | 𝓗_Z] ≤ C_Z^{1/2} T tr Ω`,
`E[‖𝒩‖_F² | 𝓗_Z] ≤ C_Z^{1/2} T τ_J²`): `E[‖·‖_F² | 𝓗_Z] ≤ C^{1/2} r ∑_j‖ψ_j‖²`. -/
lemma condLE_frob_convRows [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) {Pd : ℕ} (ψ : ℕ → Fin Pd → ℝ)
    (hψ : Summable fun j => vnorm (ψ j) ^ 2) (a r : ℕ) :
    CondLE P E.H (fun ω => frob (convRows E ψ a r ω) ^ 2)
      (fun ω => Real.sqrt (C ω) * (r * ∑' j, vnorm (ψ j) ^ 2)) := by
  set B : (t : Fin r) → Matrix (Fin Pd) (Fin (a + (t : ℕ))) ℝ :=
    fun t => Matrix.of fun p s => ψ (a + (t : ℕ) - 1 - (s : ℕ)) p with hB
  have hrow : ∀ (t : Fin r) ω, (fun p => convRows E ψ a r ω t p)
      = B t *ᵥ (fun s : Fin (a + (t : ℕ)) => E.eps (0 + (s : ℕ) + 1) ω) := by
    intro t ω; funext p
    simp only [convRows, Matrix.of_apply, Matrix.mulVec, dotProduct, hB, zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun s => ψ (a + (t : ℕ) - 1 - s) p * E.eps (s + 1) ω),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [mul_comm]
    congr 2
    omega
  have hS : ∑' j, vnorm (ψ j) ^ 2 ≥ 0 := tsum_nonneg fun _ => sq_nonneg _
  have hfrobB : ∀ t, frob (B t) ^ 2 ≤ ∑' j, vnorm (ψ j) ^ 2 := by
    intro t
    rw [frob_sq, Finset.sum_comm]
    have e : ∑ s : Fin (a + (t : ℕ)), ∑ p, B t p s ^ 2
        = ∑ j ∈ Finset.range (a + (t : ℕ)), vnorm (ψ j) ^ 2 := by
      simp only [hB, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun s => ∑ p, ψ (a + (t : ℕ) - 1 - s) p ^ 2),
        ← Finset.sum_range_reflect (fun j => vnorm (ψ j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [vnorm_sq, dotProduct]
      simp [sq]
    rw [e]
    exact Summable.sum_le_tsum _ (fun j _ => sq_nonneg _) hψ
  have hC : Measurable C := h.C_meas.mono h.H_le le_rfl
  have hcond : ∀ t : Fin r, CondLE P E.H
      (fun ω => vnorm (B t *ᵥ fun s : Fin (a + (t : ℕ)) => E.eps (0 + (s : ℕ) + 1) ω) ^ 2)
      (fun ω => Real.sqrt (C ω) * frob (B t) ^ 2) := fun t =>
    condLE_mulVec_eps_sq h 0 (fun _ => B t) (fun i s => measurable_const)
  have hsum := CondLE.finset_sum (mΩ := mΩ) (P := P) (m := E.H) Finset.univ
    (fun t _ => hcond t)
    (fun t _ => by
      simp only [vnorm]
      refine (Measurable.sqrt ?_).pow_const 2
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun i _ =>
        Measurable.fun_mul (Finset.measurable_sum _ fun s _ => (h.eps_meas _).const_mul _)
          (Finset.measurable_sum _ fun s _ => (h.eps_meas _).const_mul _))
    (fun t _ => hC.sqrt.mul measurable_const)
    (fun t _ ω => sq_nonneg _)
    (fun t _ ω => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  refine hsum.mono (fun ω => le_of_eq ?_) (fun ω => ?_)
  · rw [frob_sq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hrow t ω, vnorm_sq, dotProduct]
    simp [sq]
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ∑ t : Fin r, frob (B t) ^ 2 ≤ ∑ _t : Fin r, ∑' j, vnorm (ψ j) ^ 2 :=
          Finset.sum_le_sum fun t _ => hfrobB t
      _ = r * ∑' j, vnorm (ψ j) ^ 2 := by simp

/-- Conditional Markov on an `m`-event `{U ≤ K}`: `P(X > κ, U ≤ K) ≤ K/κ`. -/
lemma prob_inter_le_of_condLE [IsProbabilityMeasure P] (m : ℕ → MeasurableSpace Ω) (n : ℕ)
    (hm : m n ≤ mΩ) {X U : Ω → ℝ} (hX : Measurable X) (hU : Measurable[m n] U)
    (hc : CondLE P (m n) X U) {K κ : ℝ} (hκ : 0 < κ) :
    P ({ω | κ < X ω} ∩ {ω | U ω ≤ K}) ≤ ENNReal.ofReal (K / κ) := by
  set A := {ω | U ω ≤ K} with hA
  have hAm : MeasurableSet[m n] A := hU measurableSet_Iic
  have hAm' : MeasurableSet A := hm _ hAm
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P.restrict A) (hX.ennreal_ofReal.aemeasurable)
    (ENNReal.ofReal κ)
  have hmeasS : MeasurableSet {ω | ENNReal.ofReal κ ≤ ENNReal.ofReal (X ω)} :=
    measurableSet_le measurable_const hX.ennreal_ofReal
  rw [Measure.restrict_apply hmeasS] at hmk
  have hint : ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤ ENNReal.ofReal K := by
    calc ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (U ω) ∂P := hc A hAm
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal K ∂P :=
          setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal hω
      _ = ENNReal.ofReal K * P A := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal K * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal K := mul_one _
  have hsub : {ω | κ < X ω} ∩ A ⊆ {ω | ENNReal.ofReal κ ≤ ENNReal.ofReal (X ω)} ∩ A :=
    fun ω hω => ⟨ENNReal.ofReal_le_ofReal (le_of_lt hω.1), hω.2⟩
  have hpos : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  calc P ({ω | κ < X ω} ∩ A) ≤ P ({ω | ENNReal.ofReal κ ≤ ENNReal.ofReal (X ω)} ∩ A) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal K / ENNReal.ofReal κ := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmk.trans hint
    _ = ENNReal.ofReal (K / κ) := by
        rcases le_or_gt K 0 with hK | hK
        · rw [ENNReal.ofReal_of_nonpos hK, ENNReal.zero_div,
            ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hK hκ.le)]
        · rw [← ENNReal.ofReal_div_of_pos hκ]

/-- **Uniform conditional Markov**: a `J`-indexed family dominated in conditional mean by one
`O_p(1)` sequence is uniformly tight in `J` (Step 3 of the proof of Theorem G.3: `ϖ ≤ C̄τ_J` by
Markov's inequality, uniformly in `J`). -/
lemma unifTight_of_condLE [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ n, m n ≤ mΩ) {Y : ℕ → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hYm : ∀ J n, Measurable (Y J n)) (hUm : ∀ n, Measurable[m n] (U n))
    (hcond : ∀ J n, CondLE P (m n) (Y J n) (U n)) (hU : BigOP P U) : UnifTight P Y := by
  intro ε hε
  obtain ⟨K, hK⟩ := hU (ε / 2) (half_pos hε)
  set K' : ℝ := max K 0 + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  have hM0 : 0 < 2 * K' / ε := by positivity
  refine ⟨2 * K' / ε, fun J _ => ?_⟩
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hK] with n hn
  have h1 := prob_inter_le_of_condLE m n (hm n) (hYm J n) (hUm n) (hcond J n) (K := K') hM0
  have e : K' / (2 * K' / ε) = ε / 2 := by field_simp; try ring
  rw [e] at h1
  calc P {ω | 2 * K' / ε < Y J n ω}
      ≤ P ({ω | 2 * K' / ε < Y J n ω} ∩ {ω | U n ω ≤ K'}) + P {ω | K < |U n ω|} := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hωA : U n ω ≤ K'
        · exact Or.inl ⟨hω, hωA⟩
        · right
          simp only [not_le] at hωA
          show K < |U n ω|
          have : K < K' := by rw [hK']; linarith [le_max_left K 0]
          linarith [le_abs_self (U n ω)]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 hn
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

/-- A `J`-free `O_p(1)` sequence is uniformly tight. -/
lemma unifTight_of_bigOP {X : ℕ → Ω → ℝ} (hX : BigOP P X) : UnifTight P (fun _ => X) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hX ε hε
  refine ⟨M, fun J _ => limsup_le_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [hM] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  exact lt_of_lt_of_le (show M < X n ω from hω) (le_abs_self _)

/-- `|X| ≤ Y` eventually, `Y = O_p(1)` ⇒ `X = O_p(1)`. -/
lemma bigOP_of_ev_le {X Y : ℕ → Ω → ℝ} (hY : BigOP P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ Y n ω) : BigOP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, h] with n hn hn'
  refine le_trans (measure_mono fun ω hω => ?_) hn
  exact lt_of_lt_of_le (show M < |X n ω| from hω) ((hn' ω).trans (le_abs_self _))

/-- `|X| ≤ Y` eventually, `Y = o_p(1)` ⇒ `X = o_p(1)`. -/
lemma littleOP_of_ev_le {X Y : ℕ → Ω → ℝ} (hY : LittleOP P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ Y n ω) : LittleOP P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono fun ω hω => ?_
  exact (show ε ≤ |X n ω| from hω).trans ((hn ω).trans (le_abs_self _))

/-- A deterministic `o(1)` factor times an `O_p(1)` sequence is `o_p(1)`. -/
lemma littleOP_of_tendsto_mul [IsFiniteMeasure P] {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} (hX : BigOP P X) : LittleOP P (fun n ω => d n * X n ω) := by
  have h1 : LittleOP P (fun n (_ : Ω) => d n) := LittleOP.of_tendsto_const hd
  exact h1.mul_bigOP hX

end ProbHelpers

section ProbHelpers2

/-- `‖frob(convRows)‖/√r = O_p(1)` from `condLE_frob_convRows` (Step 1 of the proof of
Theorem G.3). -/
lemma bigOP_frob_convRows [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (h : ∀ n, AssHetInnov P (E n) (C n) sigLow) (hC : BigOP P C) {Pd : ℕ → ℕ}
    (ψ : (n : ℕ) → ℕ → Fin (Pd n) → ℝ) (hψ : ∀ n, Summable fun j => vnorm (ψ n j) ^ 2)
    {B : ℝ} (hB : ∀ n, ∑' j, vnorm (ψ n j) ^ 2 ≤ B) (a r : ℕ → ℕ) :
    BigOP P (fun n ω => frob (convRows (E n) (ψ n) (a n) (r n) ω) / Real.sqrt (r n)) := by
  have hB0 : 0 ≤ B := (tsum_nonneg fun _ => sq_nonneg _).trans (hB 0)
  have h1 : BigOP P (fun n ω => frob (convRows (E n) (ψ n) (a n) (r n) ω) ^ 2 / (r n)) := by
    refine BigOP.of_condLE (m := fun n => (E n).H) (fun n => (h n).H_le)
      (U := fun n ω => Real.sqrt (C n ω) * B) (fun n => ?_) (fun n ω => by positivity)
      (fun n => ((h n).C_meas.sqrt).mul measurable_const) (fun n => ?_) ?_
    · exact ((measurable_frob fun t p => measurable_convRows (h n) _ _ _ t p).pow_const 2).div_const _
    · have hc := condLE_frob_convRows (h n) (ψ n) (hψ n) (a n) (r n)
      have hc2 := CondLE.mul_left (mΩ := mΩ) (h n).H_le hc
        ((measurable_frob fun t p => measurable_convRows (h n) _ _ _ t p).pow_const 2)
        ((((h n).C_meas.mono (h n).H_le le_rfl).sqrt).mul measurable_const)
        (w := fun _ => 1 / (r n : ℝ)) measurable_const (fun _ => by positivity)
      refine hc2.mono (fun ω => le_of_eq (by ring)) (fun ω => ?_)
      rcases Nat.eq_zero_or_pos (r n) with hr | hr
      · simp only [hr, Nat.cast_zero, div_zero, zero_mul]; positivity
      · have hr' : (0 : ℝ) < r n := by exact_mod_cast hr
        have : 1 / (r n : ℝ) * (Real.sqrt (C n ω) * (r n * ∑' j, vnorm (ψ n j) ^ 2))
            = Real.sqrt (C n ω) * ∑' j, vnorm (ψ n j) ^ 2 := by field_simp; try ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (hB n) (Real.sqrt_nonneg _)
    · exact (BigOP.sqrt hC).mul (BigOP.const' B)
  refine bigOP_of_ev_le (BigOP.sqrt h1) (Eventually.of_forall fun n ω => le_of_eq ?_)
  rw [abs_of_nonneg (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _)),
    Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_sq (frob_nonneg _)]

/-- `(∑_{s<T} x_s²)² ≤ T ∑ x_s⁴`, so `∑ x_s² ≤ T (∑ x_s⁴/T)^{1/2}`. -/
lemma sum_sq_le_sqrt {T : ℕ} (x : Fin T → ℝ) :
    ∑ s, x s ^ 2 ≤ T * Real.sqrt ((∑ s, x s ^ 4) / T) := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun s => x s ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have h0 : 0 ≤ ∑ s, x s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ (∑ s, x s ^ 4) / T := by positivity
  rw [← pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt hS]
  have e4 : ∀ i, (x i ^ 2) ^ 2 = x i ^ 4 := fun i => by ring
  simp only [e4] at hcs
  calc (∑ s, x s ^ 2) ^ 2 ≤ T * ∑ s, x s ^ 4 := hcs
    _ = (T : ℝ) ^ 2 * ((∑ s, x s ^ 4) / T) := by field_simp

/-- `frob M ≤ (frob M / √r) √r` (equality for `r > 0`; both sides `0` for `r = 0`). -/
lemma frob_le_div_mul {r q : ℕ} (M : Matrix (Fin r) (Fin q) ℝ) :
    frob M ≤ frob M / Real.sqrt r * Real.sqrt r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp [frob]
  · rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (by exact_mod_cast hr)).ne']

/-- `|v·Av| ≤ c v·v` for `‖A‖_op ≤ c`. -/
lemma abs_quad_le_of_opBound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (h : OpBound A c)
    (v : Fin n → ℝ) : |v ⬝ᵥ (A *ᵥ v)| ≤ c * (v ⬝ᵥ v) := by
  calc |v ⬝ᵥ (A *ᵥ v)| ≤ vnorm v * vnorm (A *ᵥ v) := abs_dot_le _ _
    _ ≤ vnorm v * (c * vnorm v) := mul_le_mul_of_nonneg_left (h.2 v) (vnorm_nonneg _)
    _ = c * (v ⬝ᵥ v) := by rw [← vnorm_sq]; ring

/-- `|A_ss| ≤ c` for `‖A‖_op ≤ c`. -/
lemma abs_diag_le_of_opBound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (h : OpBound A c)
    (s : Fin n) : |A s s| ≤ c := by
  have h1 := abs_quad_le_of_opBound h (Pi.single s 1)
  have e1 : (Pi.single s (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (A *ᵥ Pi.single s 1) = A s s := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e2 : (Pi.single s (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single s 1 = 1 := by simp
  rwa [e1, e2, mul_one] at h1

lemma lo_mul [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X) (hY : BigOP P Y) :
    LittleOP P (fun n ω => Y n ω * X n ω) :=
  LittleOP.of_abs_le (hX.mul_bigOP hY) fun n ω => le_of_eq (by rw [Pi.mul_apply, Pi.mul_apply,
    mul_comm])

end ProbHelpers2

section PertCore

/-- `‖diag(d)‖_op ≤ c` when `|d_s| ≤ c`. -/
lemma opBound_diagonal {n : ℕ} {d : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ s, |d s| ≤ c) :
    OpBound (Matrix.diagonal d) c := by
  refine OpBound.of_sq hc fun v => ?_
  simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : d s * d s ≤ c ^ 2 := by
    rw [← abs_mul_abs_self, sq]; exact mul_le_mul (hd s) (hd s) (abs_nonneg _) hc
  nlinarith [mul_self_nonneg (v s)]

/-- **Deterministic core of Step 3** of the proof of Theorem G.3: Lemma G.2 with
`(S♮, S♮_O) = (S^J, S^J_O)` and the `J`-free norms of Step 1 (`‖S‖ ≤ a√T`,
`‖S^J‖ ≤ 2a√T`, `‖S_O‖ ≤ a√m`, `‖S^J_O‖ ≤ 2a√m`, `‖f‖², ‖ε‖² ≤ aT`, `‖f_O‖² ≤ am`,
`|f_sε_s|, ε_s² ≤ a√T`) gives the five differences `≤ C ϖ` with
`C = 2a²(1 + z^{-1/2})(1/(2√z) + 2a/z + 3a²/(z√z))`, free of `J`. -/
lemma pert_core {T m P : ℕ} (S Sn : Matrix (Fin T) (Fin P) ℝ) (SO SOn : Matrix (Fin m) (Fin P) ℝ)
    {z a : ℝ} (hz : 0 < z) (ha : 1 ≤ a)
    (hS : OpBound S (a * Real.sqrt T)) (hSn : OpBound Sn (2 * a * Real.sqrt T))
    (hSO : OpBound SO (a * Real.sqrt m)) (hSOn : OpBound SOn (2 * a * Real.sqrt m))
    (f ε : Fin T → ℝ) (fO : Fin m → ℝ) (hf : f ⬝ᵥ f ≤ a * T) (he : ε ⬝ᵥ ε ≤ a * T)
    (hfO : fO ⬝ᵥ fO ≤ a * m) (hfe : ∀ s, |f s * ε s| ≤ a * Real.sqrt T)
    (hee : ∀ s, |ε s ^ 2| ≤ a * Real.sqrt T) :
    let K := (1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
    let KJ := (1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)
    let ϖ := frob (S - Sn) / Real.sqrt T + frob (SO - SOn) / Real.sqrt m
    let Cst := 2 * a ^ 2 * (1 + 1 / Real.sqrt z)
      * (1 / (2 * Real.sqrt z) + 2 * a / z + 3 * a ^ 2 / (z * Real.sqrt z))
    |(Matrix.diagonal (fun s => f s * ε s) * (Kᵀ * K - KJᵀ * KJ)).trace| / m ≤ Cst * ϖ
      ∧ |(Matrix.diagonal (fun s => ε s ^ 2) * (Kᵀ * K - KJᵀ * KJ)).trace| / m ≤ Cst * ϖ
      ∧ |ε ⬝ᵥ ((Kᵀ * K - KJᵀ * KJ) *ᵥ ε)| / m ≤ Cst * ϖ
      ∧ |(fO - K *ᵥ f) ⬝ᵥ (K *ᵥ ε) - (fO - KJ *ᵥ f) ⬝ᵥ (KJ *ᵥ ε)| / m ≤ Cst * ϖ
      ∧ Real.sqrt T * |(Kᵀ * K - KJᵀ * KJ).trace| / m ≤ Cst * ϖ := by
  intro K KJ ϖ Cst
  have ha0 : 0 ≤ a := by linarith
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  set cz := 1 / Real.sqrt z with hcz
  have hcz0 : 0 < cz := by positivity
  set cc := 1 / (2 * Real.sqrt z) + 2 * a / z + 3 * a ^ 2 / (z * Real.sqrt z) with hcc
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  have hϖ0 : 0 ≤ ϖ := add_nonneg (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
    (div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
  have hCst : Cst = 2 * a ^ 2 * (1 + cz) * cc := rfl
  have hC0 : 0 ≤ Cst * ϖ := by rw [hCst]; positivity
  -- degenerate dimensions: every difference vanishes
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.trace, dotProduct, hC0, Matrix.mulVec]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.trace, dotProduct, hC0, Matrix.mulVec, Matrix.mul_apply]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set t := Real.sqrt T with ht
  set r := Real.sqrt m with hr
  have ht0 : 0 < t := Real.sqrt_pos.2 hT'
  have hr0 : 0 < r := Real.sqrt_pos.2 hm'
  have hTt : (T : ℝ) = t ^ 2 := (Real.sq_sqrt hT'.le).symm
  have hmr : (m : ℝ) = r ^ 2 := (Real.sq_sqrt hm'.le).symm
  -- the perturbation lemma
  obtain ⟨hδF, hD, hQ, hG⟩ := paper_lem_feedback_perturbation S Sn SO SOn hz (α := a) (αn := 2 * a)
    (β := 2 * a) hS hSn hSOn
  have hD' : ∀ (d : Fin T → ℝ) (cD : ℝ), OpBound (Matrix.diagonal d) cD →
      |(Matrix.diagonal d * (Kᵀ * K - KJᵀ * KJ)).trace| ≤ cD * frob (K - KJ) * (frob K + frob KJ) :=
    hD
  have hQ' : ∀ c : ℝ, OpBound (K - KJ) c → ∀ ε : Fin T → ℝ,
      |ε ⬝ᵥ ((Kᵀ * K - KJᵀ * KJ) *ᵥ ε)| ≤ c * vnorm ε * (vnorm (K *ᵥ ε) + vnorm (KJ *ᵥ ε)) := hQ
  have hG' : ∀ c : ℝ, OpBound (K - KJ) c → ∀ (ε f : Fin T → ℝ) (fO : Fin m → ℝ),
      |(fO - K *ᵥ f) ⬝ᵥ (K *ᵥ ε) - (fO - KJ *ᵥ f) ⬝ᵥ (KJ *ᵥ ε)|
        ≤ c * (vnorm (fO - KJ *ᵥ f) * vnorm ε + vnorm f * vnorm (K *ᵥ ε)) := hG
  clear hD hQ hG
  have hcc' : (1 / (2 * Real.sqrt z) + 2 * a / z + (a + 2 * a) * (2 * a) / (2 * (z * Real.sqrt z)))
      = cc := by rw [hcc]; ring
  rw [hcc'] at hδF
  have hsq : Real.sqrt ((m : ℝ) / T) = r / t := Real.sqrt_div' _ hT'.le
  rw [hsq] at hδF
  change frob (K - KJ) ≤ r / t * cc * ϖ at hδF
  set δF := frob (K - KJ) with hδFdef
  have hδF0 : 0 ≤ δF := Real.sqrt_nonneg _
  have hδop : OpBound (K - KJ) δF := opBound_frob _
  -- operator and Frobenius norms of the kernels
  have hres := resolvent_mul_transpose_opBound S hz
  have hresn := resolvent_mul_transpose_opBound Sn hz
  have hsq4 : Real.sqrt (T / (4 * z)) = t * cz / 2 := by
    rw [Real.sqrt_div' (T : ℝ) (show (0 : ℝ) ≤ 4 * z by positivity),
      Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num) z, hcz,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp; try ring
  have hK : OpBound K (a * r * cz / (2 * t)) := by
    have h := (hSO.mul hres).smul (1 / (T : ℝ))
    rw [abs_of_nonneg (by positivity), ← Matrix.mul_assoc, hsq4] at h
    refine h.mono (le_of_eq ?_)
    rw [hTt]; field_simp; try ring
  have hKJ : OpBound KJ (a * r * cz / t) := by
    have h := (hSOn.mul hresn).smul (1 / (T : ℝ))
    rw [abs_of_nonneg (by positivity), ← Matrix.mul_assoc, hsq4] at h
    refine h.mono (le_of_eq ?_)
    rw [hTt]; field_simp; try ring
  have hfK : frob K ≤ a * r * cz / 2 := by
    have h := frob_sq_le_of_opBound hK
    rw [hTt] at h
    have h2 : frob K ^ 2 ≤ (a * r * cz / 2) ^ 2 := by
      calc frob K ^ 2 ≤ t ^ 2 * (a * r * cz / (2 * t)) ^ 2 := h
        _ = (a * r * cz / 2) ^ 2 := by field_simp; try ring
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 h2
  have hfKJ : frob KJ ≤ a * r * cz := by
    have h := frob_sq_le_of_opBound hKJ
    rw [hTt] at h
    have h2 : frob KJ ^ 2 ≤ (a * r * cz) ^ 2 := by
      calc frob KJ ^ 2 ≤ t ^ 2 * (a * r * cz / t) ^ 2 := h
        _ = (a * r * cz) ^ 2 := by field_simp; try ring
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 h2
  clear_value K KJ ϖ Cst cc cz δF
  -- vector norms
  set sa := Real.sqrt a with hsa
  have hsa0 : 0 ≤ sa := Real.sqrt_nonneg _
  have hsaa : sa * sa = a := Real.mul_self_sqrt ha0
  have hvle : ∀ {n : ℕ} (v : Fin n → ℝ) (X : ℝ), 0 ≤ X → v ⬝ᵥ v ≤ a * X ^ 2 →
      vnorm v ≤ sa * X := fun v X hX h => by
    rw [vnorm, hsa, ← Real.sqrt_sq hX, ← Real.sqrt_mul ha0]
    exact Real.sqrt_le_sqrt h
  have vε : vnorm ε ≤ sa * t := hvle ε t ht0.le (by rw [← hTt]; exact he)
  have vf : vnorm f ≤ sa * t := hvle f t ht0.le (by rw [← hTt]; exact hf)
  have vfO : vnorm fO ≤ sa * r := hvle fO r hr0.le (by rw [← hmr]; exact hfO)
  have fin : ∀ X κ : ℝ, κ ≤ 2 * a ^ 2 * (1 + cz) → X ≤ κ * cc * ϖ * r ^ 2 → X / m ≤ Cst * ϖ := by
    intro X κ hκ hX
    rw [div_le_iff₀ hm', hmr, hCst]
    calc X ≤ κ * cc * ϖ * r ^ 2 := hX
      _ ≤ 2 * a ^ 2 * (1 + cz) * cc * ϖ * r ^ 2 := by gcongr
      _ = _ := by ring
  have ha2 : a ≤ a ^ 2 := by nlinarith
  have hcz' : 0 ≤ a ^ 2 * cz := by positivity
  have hsumK : frob K + frob KJ ≤ 3 / 2 * (a * r * cz) := by linarith
  have hfK0 := frob_nonneg K
  have hfKJ0 := frob_nonneg KJ
  have hvε0 := vnorm_nonneg ε
  have hvf0 := vnorm_nonneg f
  have hdiag : ∀ (d : Fin T → ℝ), (∀ s, |d s| ≤ a * t) →
      |(Matrix.diagonal d * (Kᵀ * K - KJᵀ * KJ)).trace| / m ≤ Cst * ϖ := by
    intro d hd
    have h := hD' d (a * t) (opBound_diagonal (by positivity) hd)
    refine fin _ (3 / 2 * a ^ 2 * cz) (by linarith [hcz', sq_nonneg a]) ?_
    calc _ ≤ a * t * δF * (frob K + frob KJ) := h
      _ ≤ a * t * (r / t * cc * ϖ) * (3 / 2 * (a * r * cz)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδF (by positivity)) hsumK (by positivity)
            (by positivity)
      _ = 3 / 2 * a ^ 2 * cz * cc * ϖ * r ^ 2 := by field_simp; try ring
  refine ⟨hdiag _ hfe, hdiag _ hee, ?_, ?_, ?_⟩
  · have h := hQ' δF hδop ε
    refine fin _ (3 / 2 * a ^ 2 * cz) (by linarith [hcz', sq_nonneg a]) ?_
    have hv2 : vnorm ε ^ 2 ≤ a * t ^ 2 := by rw [vnorm_sq, ← hTt]; exact he
    calc _ ≤ δF * vnorm ε * (vnorm (K *ᵥ ε) + vnorm (KJ *ᵥ ε)) := h
      _ ≤ δF * vnorm ε * (a * r * cz / (2 * t) * vnorm ε + a * r * cz / t * vnorm ε) :=
          mul_le_mul_of_nonneg_left (add_le_add (hK.2 ε) (hKJ.2 ε))
            (mul_nonneg hδF0 (vnorm_nonneg _))
      _ = δF * (3 / 2 * (a * r * cz / t)) * vnorm ε ^ 2 := by ring
      _ ≤ (r / t * cc * ϖ) * (3 / 2 * (a * r * cz / t)) * (a * t ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hδF (by positivity)) hv2 (sq_nonneg _)
            (by positivity)
      _ = 3 / 2 * a ^ 2 * cz * cc * ϖ * r ^ 2 := by field_simp; try ring
  · have h := hG' δF hδop ε f fO
    refine fin _ (a + 3 / 2 * a ^ 2 * cz) (by linarith [hcz', ha2, sq_nonneg a]) ?_
    have hg : vnorm (fO - KJ *ᵥ f) ≤ sa * r + a * r * cz / t * (sa * t) := by
      calc vnorm (fO - KJ *ᵥ f) ≤ vnorm fO + vnorm (KJ *ᵥ f) := vnorm_sub_le' _ _
        _ ≤ sa * r + a * r * cz / t * (sa * t) :=
            add_le_add vfO ((hKJ.2 f).trans (mul_le_mul_of_nonneg_left vf (by positivity)))
    have P1 := mul_le_mul hg vε (vnorm_nonneg _) (by positivity)
    have P2 := mul_le_mul vf ((hK.2 ε).trans (mul_le_mul_of_nonneg_left vε (by positivity)))
      (vnorm_nonneg _) (by positivity)
    have e1 : (sa * r + a * r * cz / t * (sa * t)) * (sa * t)
        = a * (r * t + a * r * cz / t * t ^ 2) := by
      linear_combination (r * t + a * r * cz / t * t ^ 2) * hsaa
    have e2 : sa * t * (a * r * cz / (2 * t) * (sa * t)) = a * (a * r * cz / (2 * t) * t ^ 2) := by
      linear_combination (a * r * cz / (2 * t) * t ^ 2) * hsaa
    rw [e1] at P1
    rw [e2] at P2
    calc _ ≤ δF * (vnorm (fO - KJ *ᵥ f) * vnorm ε + vnorm f * vnorm (K *ᵥ ε)) := h
      _ ≤ (r / t * cc * ϖ) * (a * (r * t + a * r * cz / t * t ^ 2)
            + a * (a * r * cz / (2 * t) * t ^ 2)) :=
          mul_le_mul hδF (add_le_add P1 P2) (add_nonneg (mul_nonneg (vnorm_nonneg _)
            (vnorm_nonneg _)) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))) (by positivity)
      _ = (a + 3 / 2 * a ^ 2 * cz) * cc * ϖ * r ^ 2 := by field_simp; try ring
  · have h := hD' (fun _ => 1) 1 (opBound_diagonal zero_le_one fun _ => by simp)
    rw [Matrix.diagonal_one, Matrix.one_mul, one_mul] at h
    rw [mul_div_assoc]
    have h2 : |(Kᵀ * K - KJᵀ * KJ).trace| / m ≤ 3 / 2 * a * cz * cc * ϖ / t := by
      rw [div_le_iff₀ hm', hmr]
      calc _ ≤ δF * (frob K + frob KJ) := h
        _ ≤ (r / t * cc * ϖ) * (3 / 2 * (a * r * cz)) :=
            mul_le_mul hδF hsumK (by positivity) (by positivity)
        _ = 3 / 2 * a * cz * cc * ϖ / t * r ^ 2 := by field_simp; try ring
    calc t * (|(Kᵀ * K - KJᵀ * KJ).trace| / m) ≤ t * (3 / 2 * a * cz * cc * ϖ / t) :=
          mul_le_mul_of_nonneg_left h2 ht0.le
      _ = 3 / 2 * a * cz * cc * ϖ := by field_simp; try ring
      _ ≤ Cst * ϖ := by
          rw [hCst]
          have : 3 / 2 * a * cz ≤ 2 * a ^ 2 * (1 + cz) := by nlinarith
          have := mul_le_mul_of_nonneg_right this (mul_nonneg hcc0 hϖ0)
          linarith

end PertCore

section Step2Helpers

/-- Matrices with `m`-measurable entries. -/
def MeasM (m : MeasurableSpace Ω) {a b : ℕ} (A : Ω → Matrix (Fin a) (Fin b) ℝ) : Prop :=
  ∀ i j, Measurable[m] fun ω => A ω i j

/-- Vectors with `m`-measurable coordinates. -/
def MeasV (m : MeasurableSpace Ω) {a : ℕ} (v : Ω → Fin a → ℝ) : Prop :=
  ∀ i, Measurable[m] fun ω => v ω i

namespace MeasM

variable {m : MeasurableSpace Ω} {a b c : ℕ}

lemma mul {A : Ω → Matrix (Fin a) (Fin b) ℝ} {B : Ω → Matrix (Fin b) (Fin c) ℝ}
    (hA : MeasM m A) (hB : MeasM m B) : MeasM m fun ω => A ω * B ω :=
  measurable_mul_entry hA hB

lemma add {A B : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) (hB : MeasM m B) :
    MeasM m fun ω => A ω + B ω := fun i j => (hA i j).add (hB i j)

lemma sub {A B : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) (hB : MeasM m B) :
    MeasM m fun ω => A ω - B ω := fun i j => (hA i j).sub (hB i j)

lemma transpose {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) :
    MeasM m fun ω => (A ω)ᵀ := fun i j => hA j i

lemma const (A : Matrix (Fin a) (Fin b) ℝ) : MeasM m fun _ => A := fun _ _ => measurable_const

lemma smul {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) {r : Ω → ℝ}
    (hr : Measurable[m] r) : MeasM m fun ω => r ω • A ω := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]; exact hr.mul (hA i j)

lemma mulVec {A : Ω → Matrix (Fin a) (Fin b) ℝ} {v : Ω → Fin b → ℝ} (hA : MeasM m A)
    (hv : MeasV m v) : MeasV m fun ω => A ω *ᵥ v ω := fun i => by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (hA i j).mul (hv j)

lemma frob {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) :
    Measurable[m] fun ω => LimitsToLearning.frob (A ω) := by
  simp only [LimitsToLearning.frob]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hA i j).pow_const 2).sqrt

lemma trace {A : Ω → Matrix (Fin a) (Fin a) ℝ} (hA : MeasM m A) :
    Measurable[m] fun ω => (A ω).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_sum _ fun i _ => hA i i

lemma mono {m' : MeasurableSpace Ω} {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A)
    (h : m ≤ m') : MeasM m' A := fun i j => (hA i j).mono h le_rfl

end MeasM

lemma MeasV.vnorm {m : MeasurableSpace Ω} {a : ℕ} {v : Ω → Fin a → ℝ} (hv : MeasV m v) :
    Measurable[m] fun ω => LimitsToLearning.vnorm (v ω) := by
  simp only [LimitsToLearning.vnorm, dotProduct]
  exact (Finset.measurable_sum _ fun i _ => (hv i).mul (hv i)).sqrt

lemma MeasV.add {m : MeasurableSpace Ω} {a : ℕ} {v w : Ω → Fin a → ℝ} (hv : MeasV m v)
    (hw : MeasV m w) : MeasV m fun ω => v ω + w ω := fun i => (hv i).add (hw i)

lemma MeasV.smul {m : MeasurableSpace Ω} {a : ℕ} {v : Ω → Fin a → ℝ} (hv : MeasV m v)
    {r : Ω → ℝ} (hr : Measurable[m] r) : MeasV m fun ω => r ω • v ω := fun i => by
  simp only [Pi.smul_apply, smul_eq_mul]; exact hr.mul (hv i)

end Step2Helpers

namespace GeneralDesign

variable {P : ℕ} (D : GeneralDesign Ω P) (E : Experiment Ω)

/-- The actual forecast weights: ridge regression (12) on `S_t` at penalty `z`. -/
noncomputable def Kfb (z : ℝ) (ω : Ω) : Matrix (Fin E.m) (Fin E.T) ℝ :=
  ridgeKernel (fun t => D.sig E t ω) z E.T E.m

/-- The feedback term `Ξ` (G.1) of the actual weights. -/
noncomputable def xi (z : ℝ) (ω : Ω) : ℝ := feedbackXi E (fun _ => D.Kfb E z ω) ω

/-- The feedback component `F_t = ∑_{j<t} φ_j ε_{t−j}` of the signals (Step 1 of the proof of
Theorem G.3). -/
def feed (t : ℕ) (ω : Ω) : Fin P → ℝ := ∑ j ∈ Finset.range t, E.eps (t - j) ω • D.φ j

/-- The signals with the feedback outside `U` removed: `S^J_t = Z_t + UU'F_t` (Step 1 of the
proof of Theorem G.3, `S^J = Z + FΠ_J`). -/
def sigJ {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) (t : ℕ) (ω : Ω) : Fin P → ℝ :=
  D.Z t ω + (U * Uᵀ) *ᵥ D.feed E t ω

/-- The frame of `S^J` (Step 2 of the proof of Theorem G.3): `(Z, S^J, U, Θ_j = U'φ_j)`. It
satisfies the lowrank structure `(I − UU')S^J_t = (I − UU')Z_t`
(`general_frameJ_hyp_of_bounded_ratio`), and its objects other than `Kfb` coincide with those of
`D.frame E U` when `U'U = I` (`frameJ_coord`). -/
def frameJ {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) : FeedbackFrame Ω P J :=
  ⟨D.Z, D.sigJ E U, U, fun j => Uᵀ *ᵥ D.φ j⟩

/-- `K^J`: ridge weights on `S^J` (Steps 2 and 3 of the proof of Theorem G.3). -/
noncomputable def KJ {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) (z : ℝ) (ω : Ω) :
    Matrix (Fin E.m) (Fin E.T) ℝ :=
  (D.frameJ E U).Kfb E z ω

/-- `ϖ = ‖𝒩‖_F/√T + ‖𝒩_O‖_F/√m` with `𝒩 = S − S^J`, `𝒩_O = S_O − S^J_O` (Step 3 of the proof
of Theorem G.3, Lemma G.2 with `(S^♮, S^♮_O) = (S^J, S^J_O)`). -/
noncomputable def varpi {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) (ω : Ω) : ℝ :=
  frob (sigTrain (fun t => D.sig E t ω) E.T - sigTrain (fun t => D.sigJ E U t ω) E.T)
      / Real.sqrt E.T
    + frob (sigEval (fun t => D.sig E t ω) E.T E.m - sigEval (fun t => D.sigJ E U t ω) E.T E.m)
      / Real.sqrt E.m

/-- With `U'U = I`, the feedback coordinates of `S^J` are those of `S`: `U'S^J_t = U'S_t`
(Step 2 of the proof of Theorem G.3: `Λ = S^JU_J = SU_J`). Hence
`Λ, Λ_O, Λ^𝓗, M_Λ, ψ_f, G, Υ, γ_H, γ_A, χ, ϱ, ι` of `D.frameJ E U` and `D.frame E U` coincide
(both frames share `Z`, `U`, `Θ`). -/
theorem frameJ_coord {J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) (hU : Uᵀ * U = 1) (t : ℕ)
    (ω : Ω) : (D.frameJ E U).coord t ω = (D.frame E U).coord t ω := by
  simp only [FeedbackFrame.coord, frameJ, frame, sigJ, sig, feed, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end GeneralDesign

/-- Ridge bounds for ridge weights `K` on any signal path at `z > 0` with `‖S_O‖_op ≤ so`:
`‖A‖_op = ‖K‖_op²/m ≤ so²/(4zmT)` (from `‖QS'‖_op² ≤ T/(4z)`, as in Step 1 of the proof of
Theorem G.3) and the trace bound `L̂ = tr A ≤ so² P/(4zmT)` (from `tr(QΨ̂Q) ≤ P/(4z)`).
Deterministic. The proof of Theorem G.3 uses only the first bound; the trace bound is used in
the proofs of (G.12) (CaseB.lean) and Proposition G.3, which assume `P/T = O(1)`. -/
theorem ridgeKernel_A_bounds {P : ℕ} (Sg : ℕ → Fin P → ℝ) {z so : ℝ} (hz : 0 < z) (T m : ℕ)
    (hSO : OpBound (sigEval Sg T m) so) :
    OpBound ((1 / (m : ℝ)) • ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m))
        (so ^ 2 / (4 * z * m * T))
      ∧ ((1 / (m : ℝ)) • ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m)).trace
        ≤ so ^ 2 * P / (4 * z * m * T) := by
  have hK := ridgeKernel_opBound Sg hz T m hSO
  set K := ridgeKernel Sg z T m with hKdef
  have hso := hSO.1
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    have hK0 : K = 0 := by
      rw [hKdef, ridgeKernel]; simp
    simp only [hK0, Matrix.transpose_zero, Matrix.zero_mul, smul_zero, Nat.cast_zero, mul_zero,
      div_zero, Matrix.trace_zero, le_refl, and_true]
    exact OpBound.zero le_rfl
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 1 / (T : ℝ) * (so * Real.sqrt (T / (4 * z))) * (1 / (T : ℝ) * (so * Real.sqrt (T / (4 * z))))
      = so ^ 2 / (4 * z * T) := by
    have hs : Real.sqrt (T / (4 * z)) * Real.sqrt (T / (4 * z)) = T / (4 * z) :=
      Real.mul_self_sqrt (by positivity)
    calc 1 / (T : ℝ) * (so * Real.sqrt (T / (4 * z))) * (1 / (T : ℝ) * (so * Real.sqrt (T / (4 * z))))
        = (1 / (T : ℝ)) ^ 2 * so ^ 2 * (Real.sqrt (T / (4 * z)) * Real.sqrt (T / (4 * z))) := by
          ring
      _ = so ^ 2 / (4 * z * T) := by rw [hs]; field_simp; try ring
  constructor
  · have h := (hK.transpose.mul hK).smul (1 / (m : ℝ))
    rw [hc] at h
    refine h.mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      field_simp; try ring
  · rw [Matrix.trace_smul, trace_transpose_mul_self, smul_eq_mul]
    -- `‖K‖_F² ≤ (1/T)² so² ‖QS'‖_F² ≤ (1/T)² so² P T/(4z)`
    have hQS := resolvent_mul_transpose_opBound (sigTrain Sg T) hz
    have hfQ : frob (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ) ^ 2
        ≤ P * (T / (4 * z)) := by
      have h1 := frob_sq_le_of_opBound hQS.transpose
      rw [frob_transpose, Real.sq_sqrt (show (0 : ℝ) ≤ T / (4 * z) by positivity)] at h1
      exact h1
    have hfK : frob K ≤ 1 / (T : ℝ) * (so * frob (ridgeResolvent z (psiHat (sigTrain Sg T))
        * (sigTrain Sg T)ᵀ)) := by
      have h1 := frob_mul_le_left hSO
        (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)
      have e : K = (1 / (T : ℝ)) • (sigEval Sg T m
          * (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)) := by
        rw [hKdef, ridgeKernel, Matrix.mul_assoc]
      rw [e]
      have h2 : frob ((1 / (T : ℝ)) • (sigEval Sg T m
          * (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)))
          = 1 / (T : ℝ) * frob (sigEval Sg T m
          * (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)) := by
        rw [frob_smul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / T by positivity)]
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hf0 : 0 ≤ frob K := Real.sqrt_nonneg _
    set q := frob (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hK2 : frob K ^ 2 ≤ (1 / (T : ℝ)) ^ 2 * so ^ 2 * (P * (T / (4 * z))) := by
      have := pow_le_pow_left₀ hf0 hfK 2
      calc frob K ^ 2 ≤ (1 / (T : ℝ) * (so * q)) ^ 2 := this
        _ = (1 / (T : ℝ)) ^ 2 * so ^ 2 * q ^ 2 := by ring
        _ ≤ _ := by gcongr
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    calc 1 / (m : ℝ) * frob K ^ 2 ≤ 1 / (m : ℝ) * ((1 / (T : ℝ)) ^ 2 * so ^ 2 * (P * (T / (4 * z)))) :=
          mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ = so ^ 2 * P / (4 * z * m * T) := by field_simp; try ring

/-- The frame of `S^J` satisfies the hypotheses of the lowrank core (Step 2 of the proof of
Theorem G.3): with `U'U = I`, `Λ^𝓗_t = U'Z_t` is `𝓗_Z`-measurable and
`(I − UU')S^J_t = (I − UU')Z_t`. Used for (G.12) (CaseB.lean) and in the proof of
Proposition G.3; the proof of Theorem G.3 uses `general_frameJ_hyp`
(GeneralFeedbackHighDim.lean). -/
theorem general_frameJ_hyp_of_bounded_ratio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) (n : ℕ) {J : ℕ} (U : Matrix (Fin (Pd n)) (Fin J) ℝ)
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

section FrameJHelpers

variable {P0 J : ℕ} (D : GeneralDesign Ω P0) (E : Experiment Ω) (U : Matrix (Fin P0) (Fin J) ℝ)
  (ω : Ω)

lemma sigTrain_mulVec (v : ℕ → Fin P0 → ℝ) (T : ℕ) :
    sigTrain (fun t => Uᵀ *ᵥ v t) T = sigTrain v T * U := by
  ext t i; simp [sigTrain, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma sigEval_mulVec (v : ℕ → Fin P0 → ℝ) (T m : ℕ) :
    sigEval (fun t => Uᵀ *ᵥ v t) T m = sigEval v T m * U := by
  ext t i; simp [sigEval, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma sigTrain_mulVec' {K : ℕ} (M : Matrix (Fin K) (Fin P0) ℝ) (v : ℕ → Fin P0 → ℝ) (T : ℕ) :
    sigTrain (fun t => M *ᵥ v t) T = sigTrain v T * Mᵀ := by
  ext t i; simp [sigTrain, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma sigEval_mulVec' {K : ℕ} (M : Matrix (Fin K) (Fin P0) ℝ) (v : ℕ → Fin P0 → ℝ) (T m : ℕ) :
    sigEval (fun t => M *ᵥ v t) T m = sigEval v T m * Mᵀ := by
  ext t i; simp [sigEval, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

variable {U}

lemma frameJ_coord' (hU : Uᵀ * U = 1) (t : ℕ) :
    (D.frameJ E U).coord t ω = Uᵀ *ᵥ D.sig E t ω :=
  D.frameJ_coord E U hU t ω

lemma frameJ_coordH (hU : Uᵀ * U = 1) (t : ℕ) :
    (D.frameJ E U).coordH E t ω = Uᵀ *ᵥ D.Z t ω := by
  simp only [FeedbackFrame.coordH, FeedbackFrame.coord, FeedbackFrame.thetaEps,
    GeneralDesign.frameJ, GeneralDesign.sigJ, GeneralDesign.feed, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mulVec_sum,
    Matrix.mulVec_smul]
  abel

lemma frameJ_Lam (hU : Uᵀ * U = 1) :
    (D.frameJ E U).Lam E ω = sigTrain (fun t => D.sig E t ω) E.T * U := by
  rw [← sigTrain_mulVec]
  simp only [FeedbackFrame.Lam, frameJ_coord' D E ω hU]

lemma frameJ_LamO (hU : Uᵀ * U = 1) :
    (D.frameJ E U).LamO E ω = sigEval (fun t => D.sig E t ω) E.T E.m * U := by
  rw [← sigEval_mulVec]
  simp only [FeedbackFrame.LamO, frameJ_coord' D E ω hU]

lemma frameJ_LamH (hU : Uᵀ * U = 1) :
    (D.frameJ E U).LamH E ω = sigTrain (fun t => D.Z t ω) E.T * U := by
  rw [← sigTrain_mulVec]
  simp only [FeedbackFrame.LamH, frameJ_coordH D E ω hU]

lemma frameJ_LamHO (hU : Uᵀ * U = 1) :
    (D.frameJ E U).LamHO E ω = sigEval (fun t => D.Z t ω) E.T E.m * U := by
  rw [← sigEval_mulVec]
  simp only [FeedbackFrame.LamHO, frameJ_coordH D E ω hU]

lemma frame_Lam_eq (hU : Uᵀ * U = 1) :
    (D.frame E U).Lam E ω = (D.frameJ E U).Lam E ω := by
  simp only [FeedbackFrame.Lam]
  congr 1; funext t; exact (D.frameJ_coord E U hU t ω).symm

lemma frame_LamO_eq (hU : Uᵀ * U = 1) :
    (D.frame E U).LamO E ω = (D.frameJ E U).LamO E ω := by
  simp only [FeedbackFrame.LamO]
  congr 1; funext t; exact (D.frameJ_coord E U hU t ω).symm

variable (z : ℝ)

lemma frame_Mlam_eq (hU : Uᵀ * U = 1) :
    (D.frame E U).Mlam E z ω = (D.frameJ E U).Mlam E z ω := by
  simp only [FeedbackFrame.Mlam, frame_Lam_eq D E ω hU]; rfl

lemma frame_psiF_eq (hU : Uᵀ * U = 1) :
    (D.frame E U).psiF E z ω = (D.frameJ E U).psiF E z ω := by
  simp only [FeedbackFrame.psiF, frame_Lam_eq D E ω hU]; rfl

lemma frame_Gmat_eq (hU : Uᵀ * U = 1) :
    (D.frame E U).Gmat E z ω = (D.frameJ E U).Gmat E z ω := by
  simp only [FeedbackFrame.Gmat, frame_Lam_eq D E ω hU, frame_LamO_eq D E ω hU]; rfl

lemma frame_Ups_eq (hU : Uᵀ * U = 1) :
    (D.frame E U).Ups E z ω = (D.frameJ E U).Ups E z ω := by
  simp only [FeedbackFrame.Ups, frame_Gmat_eq D E ω z hU]

lemma frame_gammaA_eq : (D.frame E U).gammaA E z ω = (D.frameJ E U).gammaA E z ω := rfl

lemma frame_gammaH_eq : (D.frame E U).gammaH E z ω = (D.frameJ E U).gammaH E z ω := rfl

lemma opBound_sub' {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} {x y : ℝ} (hA : OpBound A x)
    (hB : OpBound B y) : OpBound (A - B) (x + y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  have := hA.add (hB.smul (-1))
  simpa using this

/-- **`J`-free bounds of Step 2 of the proof of Theorem G.3** for the frame of `S^J`, one
experiment with `T, m > 0`: `‖Λ‖ ≤ a√T`, `‖K_⊥‖ ≤ a√m c/(2√T)`, `‖G‖ ≤ a√m(1 + ac/2)`,
`‖Υ‖ ≤ (a(1 + ac/2))²`, `‖A_⊥‖ ≤ a²c²/(4T)`, `L̂_⊥ ≤ a²c²/4`, `‖χ‖, ‖ψ_f‖ ≤ a√a`,
`‖ϱ‖ ≤ a²(1 + ac/2)c√a/2`, `|R| ≤ B_R‖χ‖` (`c = z^{-1/2}`; `a` from Step 1). -/
lemma frameJ_bounds (hU : Uᵀ * U = 1) {a : ℝ} (hz : 0 < z) (ha : 1 ≤ a) (hT : 0 < E.T)
    (hm : 0 < E.m) (b1 : OpBound (sigTrain (fun t => D.sig E t ω) E.T) (a * Real.sqrt E.T))
    (b2 : OpBound (sigEval (fun t => D.sig E t ω) E.T E.m) (a * Real.sqrt E.m))
    (b6 : OpBound (sigEval (fun t => D.Z t ω) E.T E.m) (a * Real.sqrt E.m))
    (b7 : vnorm (E.fV ω) ^ 2 ≤ a * E.T) (b8 : vnorm (E.epsV ω) ^ 2 ≤ a * E.T)
    (b9 : (E.sample ω).a ≤ a) :
    let F := D.frameJ E U
    let c := 1 / Real.sqrt z
    OpBound (F.Lam E ω) (a * Real.sqrt E.T)
      ∧ OpBound (F.Kperp E z ω) (a * Real.sqrt E.m * c / (2 * Real.sqrt E.T))
      ∧ OpBound (F.Gmat E z ω) (a * Real.sqrt E.m * (1 + a * c / 2))
      ∧ OpBound (F.Ups E z ω) ((a * (1 + a * c / 2)) ^ 2)
      ∧ OpBound (F.Aperp E z ω) (a ^ 2 * c ^ 2 / (4 * E.T))
      ∧ (F.Aperp E z ω).trace ≤ a ^ 2 * c ^ 2 / 4
      ∧ vnorm (F.chi E z ω) ≤ a * Real.sqrt a
      ∧ vnorm (F.psiF E z ω) ≤ a * Real.sqrt a
      ∧ vnorm (F.rho E z ω) ≤ a ^ 2 * (1 + a * c / 2) * c * Real.sqrt a / 2
      ∧ |F.xiRem E z ω| ≤ 2 * c ^ 2 * (a ^ 2 * (1 + a * c / 2) * c * Real.sqrt a / 2
          + (a * (1 + a * c / 2)) ^ 2 * c ^ 2 * (2 * (a * Real.sqrt a))
          + a * Real.sqrt a * (1 + a * c / 2) ^ 2) * vnorm (F.chi E z ω) := by
  intro F c
  have hc : c = 1 / Real.sqrt z := rfl
  have ha0 : 0 ≤ a := by linarith
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcz : c ^ 2 = 1 / z := by
    rw [hc, div_pow, one_pow, Real.sq_sqrt hz.le]
  have hT' : (0 : ℝ) < E.T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < E.m := by exact_mod_cast hm
  set t := Real.sqrt E.T with ht
  set r := Real.sqrt E.m with hr
  have ht0 : 0 < t := Real.sqrt_pos.2 hT'
  have hr0 : 0 < r := Real.sqrt_pos.2 hm'
  have hTt : (E.T : ℝ) = t ^ 2 := (Real.sq_sqrt hT'.le).symm
  have hmr : (E.m : ℝ) = r ^ 2 := (Real.sq_sqrt hm'.le).symm
  set s := Real.sqrt a with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = a := Real.sq_sqrt ha0
  have hvle : ∀ {n : ℕ} (v : Fin n → ℝ) (X : ℝ), 0 ≤ X → vnorm v ^ 2 ≤ a * X ^ 2 →
      vnorm v ≤ s * X := fun v X hX h => by
    have h2 : vnorm v ^ 2 ≤ (s * X) ^ 2 := by rw [mul_pow, hss]; exact h
    exact (pow_le_pow_iff_left₀ (vnorm_nonneg _) (by positivity) two_ne_zero).1 h2
  have vε : vnorm (E.epsV ω) ≤ s * t := hvle _ t ht0.le (by rw [← hTt]; exact b8)
  have vf : vnorm (E.fV ω) ≤ s * t := hvle _ t ht0.le (by rw [← hTt]; exact b7)
  have vfO : vnorm (E.fOV ω) ≤ s * r := by
    refine hvle _ r hr0.le ?_
    have e : (E.sample ω).a = vnorm (E.fOV ω) ^ 2 / E.m := by
      rw [vnorm_sq]; simp [Sample.a, avgO, Experiment.sample, Experiment.fOV, dotProduct, sq]
    rw [e, div_le_iff₀ hm'] at b9
    rw [← hmr]; linarith
  have hP := opBound_orthonormal hU
  have hPc := (opBound_proj_compl hU).transpose
  -- `Λ`, `Λ_O`
  have hL : OpBound (F.Lam E ω) (a * t) := by
    rw [frameJ_Lam D E ω hU]; exact (b1.mul hP).mono (by rw [mul_one])
  have hLO : OpBound (F.LamO E ω) (a * r) := by
    rw [frameJ_LamO D E ω hU]; exact (b2.mul hP).mono (by rw [mul_one])
  -- `K_⊥`, `A_⊥`
  have hZp : OpBound (sigEval (fun t => (1 - U * Uᵀ) *ᵥ D.Z t ω) E.T E.m) (a * r) := by
    rw [sigEval_mulVec']; exact (b6.mul hPc).mono (by rw [mul_one])
  have hsq4 : Real.sqrt (E.T / (4 * z)) = t * c / 2 := by
    rw [Real.sqrt_div' (E.T : ℝ) (show (0 : ℝ) ≤ 4 * z by positivity),
      Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num) z,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      hc, ht]
    field_simp; try ring
  have hK : OpBound (F.Kperp E z ω) (a * r * c / (2 * t)) := by
    have h := ridgeKernel_opBound (fun t => (1 - U * Uᵀ) *ᵥ D.Z t ω) hz E.T E.m hZp
    rw [hsq4] at h
    refine h.mono (le_of_eq ?_)
    rw [hTt]; field_simp; try ring
  have hA : OpBound (F.Aperp E z ω) (a ^ 2 * c ^ 2 / (4 * E.T)) := by
    have h := (hK.transpose.mul hK).smul (1 / (E.m : ℝ))
    refine h.mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), hTt, hmr]; field_simp; try ring
  have hAtr : (F.Aperp E z ω).trace ≤ a ^ 2 * c ^ 2 / 4 := by
    have h := frob_sq_le_of_opBound hK
    simp only [FeedbackFrame.Aperp]
    rw [Matrix.trace_smul, trace_transpose_mul_self, smul_eq_mul]
    calc 1 / (E.m : ℝ) * frob (F.Kperp E z ω) ^ 2
        ≤ 1 / (E.m : ℝ) * (E.T * (a * r * c / (2 * t)) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = a ^ 2 * c ^ 2 / 4 := by rw [hTt, hmr]; field_simp; try ring
  -- `G`, `Υ`
  have hG : OpBound (F.Gmat E z ω) (a * r * (1 + a * c / 2)) := by
    have h := opBound_sub' hLO (hK.mul hL)
    refine h.mono (le_of_eq ?_)
    field_simp; try ring
  have hU' : OpBound (F.Ups E z ω) ((a * (1 + a * c / 2)) ^ 2) := by
    have h := (hG.transpose.mul hG).smul (1 / (E.m : ℝ))
    refine h.mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), hmr]; field_simp; try ring
  -- vectors
  have hchi : vnorm (F.chi E z ω) ≤ a * s := by
    refine (F.chi_vnorm_le E z ω hz hL).trans ?_
    calc a * t * vnorm (E.epsV ω) / E.T ≤ a * t * (s * t) / E.T := by gcongr
      _ = a * s := by rw [hTt]; field_simp; try ring
  have hpsi : vnorm (F.psiF E z ω) ≤ a * s := by
    refine (F.psiF_vnorm_le E z ω hz hL).trans ?_
    calc a * t * vnorm (E.fV ω) / E.T ≤ a * t * (s * t) / E.T := by gcongr
      _ = a * s := by rw [hTt]; field_simp; try ring
  have hKe : vnorm (F.Kperp E z ω *ᵥ E.epsV ω) ≤ a * r * c / (2 * t) * (s * t) :=
    (hK.2 _).trans (mul_le_mul_of_nonneg_left vε (by positivity))
  have hrho : vnorm (F.rho E z ω) ≤ a ^ 2 * (1 + a * c / 2) * c * s / 2 := by
    refine (F.rho_vnorm_le E z ω hG).trans ?_
    calc a * r * (1 + a * c / 2) * vnorm (F.Kperp E z ω *ᵥ E.epsV ω) / E.m
        ≤ a * r * (1 + a * c / 2) * (a * r * c / (2 * t) * (s * t)) / E.m := by gcongr
      _ = a ^ 2 * (1 + a * c / 2) * c * s / 2 := by rw [hmr]; field_simp; try ring
  have hg : vnorm (F.gPerp E z ω) ≤ s * r + a * r * c / (2 * t) * (s * t) := by
    have e : F.gPerp E z ω = E.fOV ω + (-1 : ℝ) • (F.Kperp E z ω *ᵥ E.fV ω) := by
      simp only [FeedbackFrame.gPerp, neg_one_smul, ← sub_eq_add_neg]; rfl
    rw [e]
    refine (vnorm_add_le _ _).trans (add_le_add vfO ?_)
    rw [vnorm_smul, abs_neg, abs_one, one_mul]
    exact (hK.2 _).trans (mul_le_mul_of_nonneg_left vf (by positivity))
  refine ⟨hL, hK, hG, hU', hA, hAtr, hchi, hpsi, hrho, ?_⟩
  have hR := F.abs_xiRem_le E z ω hz hU' hG
  refine hR.trans (mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _))
  have hz1 : 2 / z = 2 * c ^ 2 := by rw [hcz]; ring
  have hu1 : (a * (1 + a * c / 2)) ^ 2 / z = (a * (1 + a * c / 2)) ^ 2 * c ^ 2 := by
    rw [hcz]; ring
  rw [hz1, hu1]
  have hgG : vnorm (F.gPerp E z ω) * (a * r * (1 + a * c / 2)) / E.m
      ≤ a * s * (1 + a * c / 2) ^ 2 := by
    calc vnorm (F.gPerp E z ω) * (a * r * (1 + a * c / 2)) / E.m
        ≤ (s * r + a * r * c / (2 * t) * (s * t)) * (a * r * (1 + a * c / 2)) / E.m := by gcongr
      _ = a * s * (1 + a * c / 2) * (1 + a * c / 2) := by rw [hmr]; field_simp; try ring
      _ = _ := by ring
  have h1 : (a * (1 + a * c / 2)) ^ 2 * c ^ 2 * (vnorm (F.chi E z ω) + vnorm (F.psiF E z ω))
      ≤ (a * (1 + a * c / 2)) ^ 2 * c ^ 2 * (2 * (a * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end FrameJHelpers

section DesignHelpers

variable {P0 : ℕ} (D : GeneralDesign Ω P0) (E : Experiment Ω) (ω : Ω)

lemma GeneralDesign.feed_apply (t : ℕ) (p : Fin P0) :
    D.feed E t ω p = ∑ j ∈ Finset.range t, E.eps (t - j) ω * D.φ j p := by
  simp [GeneralDesign.feed, Finset.sum_apply]

lemma GeneralDesign.sigTrain_feed :
    sigTrain (fun t => D.feed E t ω) E.T = convRows E D.φ 0 E.T ω := by
  ext t p; simp [sigTrain, convRows, GeneralDesign.feed_apply]

lemma GeneralDesign.sigEval_feed :
    sigEval (fun t => D.feed E t ω) E.T E.m = convRows E D.φ E.T E.m ω := by
  ext t p; simp [sigEval, convRows, GeneralDesign.feed_apply]

lemma GeneralDesign.sig_eq_Z_add_feed (t : ℕ) : D.sig E t ω = D.Z t ω + D.feed E t ω := rfl

lemma GeneralDesign.sigTrain_sig :
    sigTrain (fun t => D.sig E t ω) E.T
      = sigTrain (fun t => D.Z t ω) E.T + convRows E D.φ 0 E.T ω := by
  rw [← GeneralDesign.sigTrain_feed]; ext t p; rfl

lemma GeneralDesign.sigEval_sig :
    sigEval (fun t => D.sig E t ω) E.T E.m
      = sigEval (fun t => D.Z t ω) E.T E.m + convRows E D.φ E.T E.m ω := by
  rw [← GeneralDesign.sigEval_feed]; ext t p; rfl

end DesignHelpers

/-- **Step 1 of the proof of Theorem G.3: uniform norms**, the `J`-free part: one `O_p(1)`
sequence `sb` with `‖S‖_op, ‖F‖_op, ‖Z‖_op ≤ sb√T`, `‖S_O‖_op, ‖F_O‖_op, ‖Z_O‖_op ≤ sb√m`,
`‖f‖², ‖ε‖² ≤ sb T`, `a ≤ sb`, `max_s ε²_{s+1} ≤ sb√T`, `max_s |f_sε_{s+1}| ≤ sb√T`.
Every `J`-dependent norm of Step 1 follows deterministically (`‖S^J‖_op ≤ ‖Z‖_op + ‖F‖_op`,
`ridgeKernel_A_bounds`, `Kperp_opBound`, and the rank bound `L̂ = ‖K‖_F²/m ≤ T‖K‖_op²/m`).
Used by the proofs of (G.12) (CaseB.lean) and Proposition G.3; the proof of Theorem G.3 uses
`general_step1_norms` (GeneralFeedbackHighDim.lean). -/
theorem general_step1_norms_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) :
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
        exact le_of_eq (by field_simp; try ring)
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
weights, with `𝒢^Z` in place of `𝓕^+` and `C₀ = C_Z` (the last sentence of Step 1; used in the
proofs of Theorem 2(b) and of (G.12)). Used by `thm_general_feedback_i_of_bounded_ratio` and by
(G.12) (CaseB.lean). -/
theorem general_feedback_hyps_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) :
    FeedbackThmHyps P E (fun n ω => (D n).Kfb (E n) (z n ω) ω) C sigLow := by
  obtain ⟨sb, hsb, hb⟩ := general_step1_norms_of_bounded_ratio hG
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
      exact le_of_eq (by simp only [hc]; field_simp; try ring)
  -- `c · (sb T) ≤ |sb|³ / z`
  have hcb : ∀ n ω (x : ℝ), 0 ≤ x → x ≤ sb n ω * (E n).T → c n ω * x ≤ |sb n ω| ^ 3 * (1 / z n ω) := by
    intro n ω x hx0 hx
    have hz := hG.z_pos n ω
    have hc0 : 0 ≤ c n ω := by simp only [hc]; positivity
    rcases Nat.eq_zero_or_pos (E n).T with hT | hT
    · simp only [hc, hT, Nat.cast_zero, mul_zero, div_zero, zero_mul]; positivity
    · have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
      calc c n ω * x ≤ c n ω * (sb n ω * (E n).T) := mul_le_mul_of_nonneg_left hx hc0
        _ = sb n ω ^ 3 / (4 * z n ω) := by simp only [hc]; field_simp; try ring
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

/-- Step 1 with a bound `sb ≥ 1` (from `general_step1_norms_of_bounded_ratio`, `sb ↦ |sb| + 1`). -/
lemma general_step1_pos_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) :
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
  obtain ⟨sb, hsb, hb⟩ := general_step1_norms_of_bounded_ratio hG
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

section Step3Identities

variable (E : Experiment Ω) (K K' : Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω)

lemma sum_d_w_sub (d : Fin E.T → ℝ) :
    ∑ s, d s * ((E.sampleK (fun _ => K) ω).w s - (E.sampleK (fun _ => K') ω).w s)
      = (Matrix.diagonal d * (Kᵀ * K - K'ᵀ * K')).trace / E.m := by
  simp only [Sample.w, Sample.A, Experiment.sampleK, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.sub_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma feedbackX1_sub :
    feedbackX1 E (fun _ => K) ω - feedbackX1 E (fun _ => K') ω
      = (Matrix.diagonal (fun s : Fin E.T => E.f s ω * E.eps ((s : ℕ) + 1) ω)
          * (Kᵀ * K - K'ᵀ * K')).trace / E.m := by
  rw [← sum_d_w_sub, feedbackX1, feedbackX1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma feedbackX2_eq' (K : Matrix (Fin E.m) (Fin E.T) ℝ) :
    feedbackX2 E (fun _ => K) ω
      = E.epsV ω ⬝ᵥ (((1 / (E.m : ℝ)) • (Kᵀ * K)) *ᵥ E.epsV ω)
        - ∑ s, (E.sampleK (fun _ => K) ω).w s * E.eps ((s : ℕ) + 1) ω ^ 2 := by
  simp only [feedbackX2, Sample.w, Sample.A, Experiment.sampleK, dotProduct, Matrix.mulVec,
    Experiment.epsV, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∀ r : Fin E.T, (if s ≠ r then ((1 / (E.m : ℝ)) • (Kᵀ * K)) s r
      * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω else 0)
      = E.eps ((s : ℕ) + 1) ω * (((1 / (E.m : ℝ)) • (Kᵀ * K)) s r * E.eps ((r : ℕ) + 1) ω)
        - (if s = r then E.eps ((s : ℕ) + 1) ω
          * (((1 / (E.m : ℝ)) • (Kᵀ * K)) s r * E.eps ((r : ℕ) + 1) ω) else 0) := fun r => by
    by_cases h : s = r
    · subst h; simp
    · simp [h]; ring
  rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, sq]
  ring

lemma feedbackX2_sub :
    feedbackX2 E (fun _ => K) ω - feedbackX2 E (fun _ => K') ω
      = E.epsV ω ⬝ᵥ ((Kᵀ * K - K'ᵀ * K') *ᵥ E.epsV ω) / E.m
        - (Matrix.diagonal (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω ^ 2)
          * (Kᵀ * K - K'ᵀ * K')).trace / E.m := by
  have e : E.epsV ω ⬝ᵥ ((Kᵀ * K - K'ᵀ * K') *ᵥ E.epsV ω) / E.m
      = E.epsV ω ⬝ᵥ (((1 / (E.m : ℝ)) • (Kᵀ * K)) *ᵥ E.epsV ω)
        - E.epsV ω ⬝ᵥ (((1 / (E.m : ℝ)) • (K'ᵀ * K')) *ᵥ E.epsV ω) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      Matrix.sub_mulVec, dotProduct_sub, smul_eq_mul, smul_eq_mul]
    ring
  rw [feedbackX2_eq', feedbackX2_eq', e, ← sum_d_w_sub E K K' ω]
  have e2 : ∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω ^ 2 * ((E.sampleK (fun _ => K) ω).w s
        - (E.sampleK (fun _ => K') ω).w s)
      = ∑ s : Fin E.T, (E.sampleK (fun _ => K) ω).w s * E.eps ((s : ℕ) + 1) ω ^ 2
        - ∑ s : Fin E.T, (E.sampleK (fun _ => K') ω).w s * E.eps ((s : ℕ) + 1) ω ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e2]
  ring

lemma feedbackX3_eq' :
    feedbackX3 E (fun _ => K) ω
      = (E.fOV ω - K *ᵥ E.fV ω) ⬝ᵥ (K *ᵥ E.epsV ω) / E.m := rfl

lemma Lhat_sub :
    (E.sampleK (fun _ => K) ω).Lhat - (E.sampleK (fun _ => K') ω).Lhat
      = (Kᵀ * K - K'ᵀ * K').trace / E.m := by
  simp only [Sample.Lhat, Sample.A, Experiment.sampleK, Matrix.trace_smul, Matrix.trace_sub,
    smul_eq_mul]
  ring

end Step3Identities

section DesignHelpers2

variable {P0 : ℕ} (D : GeneralDesign Ω P0) (E : Experiment Ω) (ω : Ω)

lemma GeneralDesign.sigTrain_sigJ {J : ℕ} (U : Matrix (Fin P0) (Fin J) ℝ) :
    sigTrain (fun t => D.sigJ E U t ω) E.T
      = sigTrain (fun t => D.Z t ω) E.T + convRows E D.φ 0 E.T ω * (U * Uᵀ)ᵀ := by
  rw [← GeneralDesign.sigTrain_feed]
  ext t p
  simp [sigTrain, GeneralDesign.sigJ, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma GeneralDesign.sigEval_sigJ {J : ℕ} (U : Matrix (Fin P0) (Fin J) ℝ) :
    sigEval (fun t => D.sigJ E U t ω) E.T E.m
      = sigEval (fun t => D.Z t ω) E.T E.m + convRows E D.φ E.T E.m ω * (U * Uᵀ)ᵀ := by
  rw [← GeneralDesign.sigEval_feed]
  ext t p
  simp [sigEval, GeneralDesign.sigJ, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma GeneralDesign.sig_sub_sigJ {J : ℕ} (U : Matrix (Fin P0) (Fin J) ℝ) (t : ℕ) (p : Fin P0) :
    D.sig E t ω p - D.sigJ E U t ω p
      = ∑ j ∈ Finset.range t, E.eps (t - j) ω * ((1 - U * Uᵀ) *ᵥ D.φ j) p := by
  have h : D.sig E t ω - D.sigJ E U t ω = (1 - U * Uᵀ) *ᵥ D.feed E t ω := by
    simp only [GeneralDesign.sig, GeneralDesign.sigJ, GeneralDesign.feed, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    abel
  have h2 := congrFun h p
  simp only [Pi.sub_apply] at h2
  rw [h2, GeneralDesign.feed, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

lemma GeneralDesign.varpi_eq {J : ℕ} (U : Matrix (Fin P0) (Fin J) ℝ) :
    D.varpi E U ω = frob (convRows E (fun j => (1 - U * Uᵀ) *ᵥ D.φ j) 0 E.T ω) / Real.sqrt E.T
      + frob (convRows E (fun j => (1 - U * Uᵀ) *ᵥ D.φ j) E.T E.m ω) / Real.sqrt E.m := by
  have e1 : sigTrain (fun t => D.sig E t ω) E.T - sigTrain (fun t => D.sigJ E U t ω) E.T
      = convRows E (fun j => (1 - U * Uᵀ) *ᵥ D.φ j) 0 E.T ω := by
    ext t p; simp [sigTrain, convRows, GeneralDesign.sig_sub_sigJ]
  have e2 : sigEval (fun t => D.sig E t ω) E.T E.m - sigEval (fun t => D.sigJ E U t ω) E.T E.m
      = convRows E (fun j => (1 - U * Uᵀ) *ᵥ D.φ j) E.T E.m ω := by
    ext t p; simp [sigEval, convRows, GeneralDesign.sig_sub_sigJ]
  rw [GeneralDesign.varpi, e1, e2]

end DesignHelpers2

/-- `UnifTight` passes to square roots. -/
lemma unifTight_sqrt {Y : ℕ → ℕ → Ω → ℝ} (h : UnifTight P Y) :
    UnifTight P (fun J n ω => Real.sqrt (Y J n ω)) := by
  intro ε hε
  obtain ⟨κ, hκ⟩ := h ε hε
  refine ⟨Real.sqrt |κ|, fun J hJ => le_trans (limsup_le_limsup (Eventually.of_forall fun n =>
    measure_mono fun ω (hω : Real.sqrt |κ| < Real.sqrt (Y J n ω)) => ?_)) (hκ J hJ)⟩
  have := (Real.sqrt_lt_sqrt_iff (abs_nonneg κ)).1 hω
  show κ < Y J n ω
  linarith [le_abs_self κ]

/-- **Step 3, internal form** with a `J`-free `O_p(1)` constant (used by
`general_xi_sub_xiJ_of_bounded_ratio` and by `general_step3_perturbation_of_bounded_ratio`). -/
lemma general_step3_aux_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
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
  obtain ⟨sb, hsb, hsb1, hb⟩ := general_step1_pos_of_bounded_ratio hG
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
      try ring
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
      field_simp; try ring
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
Hence `|Ξ − Ξ^J| ≤ 5C̄ϖ = O_p^u(τ_J)`.
Used by the proof of (G.12) (CaseB.lean). -/
theorem general_step3_perturbation_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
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
  obtain ⟨h1, Cb, hCb, hCb0, hb⟩ := general_step3_aux_of_bounded_ratio hG UJ hUJ
  exact ⟨h1, fun _ => Cb, unifTight_of_bigOP hCb, fun _ => hCb0, fun J _ n ω => hb J n ω⟩


/-! ## Step 2 of the proof of Theorem G.3, for a fixed `J` -/

section Step2

/-- Sample-level bounds from `‖A‖_op ≤ c`: `|q| ≤ c‖f‖²`, `B̂ ≤ 2a + 2c‖f‖²`. -/
lemma Sample.q_Bhat_le {T m : ℕ} (x : Sample T m) {c : ℝ} (h : OpBound x.A c) :
    |x.q| ≤ c * (x.fIS ⬝ᵥ x.fIS) ∧ x.Bhat ≤ 2 * x.a + 2 * (c * (x.fIS ⬝ᵥ x.fIS)) := by
  constructor
  · simp only [Sample.q, dotProduct, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_sq, sq]
    exact mul_le_mul_of_nonneg_right (abs_diag_le_of_opBound h s) (mul_self_nonneg _)
  · have hKf : (∑ t, x.fs t ^ 2) / m = x.fIS ⬝ᵥ (x.A *ᵥ x.fIS) := by
      rw [Sample.A, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x.fIS x.Kᵀ, Matrix.vecMul_transpose, smul_eq_mul]
      simp only [Sample.fs, dotProduct, sq]
      ring
    have hq := (le_abs_self _).trans (abs_quad_le_of_opBound h x.fIS)
    have hBle : x.Bhat ≤ 2 * x.a + 2 * ((∑ t, x.fs t ^ 2) / m) := by
      simp only [Sample.Bhat, Sample.a, avgO]
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        refine div_le_div_of_nonneg_right ?_ hm'.le
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (x.fO t + x.fs t)]
    rw [hKf] at hBle
    linarith

lemma GeneralHypRatio.m_tendsto {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) : Tendsto (fun n => (E n).m) atTop atTop := by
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

lemma tendsto_inv_T_of_bounded_ratio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) :
    Tendsto (fun n => 1 / ((E n).T : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact (tendsto_natCast_atTop_atTop.comp hG.T_tendsto).inv_tendsto_atTop

lemma tendsto_inv_sqrtT_of_bounded_ratio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) :
    Tendsto (fun n => 1 / Real.sqrt (E n).T) atTop (𝓝 0) := by
  simp only [one_div]
  exact ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
    hG.T_tendsto).inv_tendsto_atTop

lemma ev_pos_of_bounded_ratio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
  filter_upwards [hG.T_tendsto.eventually_ge_atTop 1, hG.m_tendsto.eventually_ge_atTop 1]
    with n h1 h2
  exact ⟨h1, h2⟩

/-- `∑_i Θ_{k,i}² = ‖U'φ_k‖² ≤ ‖φ_k‖²`. -/
lemma theta_sq_le {P0 K : ℕ} {U : Matrix (Fin P0) (Fin K) ℝ} (hU : Uᵀ * U = 1)
    (φ : Fin P0 → ℝ) : ∑ i, (Uᵀ *ᵥ φ) i ^ 2 ≤ vnorm φ ^ 2 := by
  have h := ((opBound_orthonormal hU).transpose).sq_le φ
  rw [one_pow, one_mul] at h
  rw [vnorm_sq]
  simpa [dotProduct, sq] using h

/-- `∑_i ‖causalConv(Θ_{·,i}) a r c‖_F² ≤ r ∑_{k<a+r} ‖φ_k‖² ≤ r B`. -/
lemma sum_frob_causalConv_le {P0 K : ℕ} {U : Matrix (Fin P0) (Fin K) ℝ} (hU : Uᵀ * U = 1)
    (φ : ℕ → Fin P0 → ℝ) (hφ : Summable fun j => vnorm (φ j) ^ 2) {B : ℝ}
    (hB : ∑' j, vnorm (φ j) ^ 2 ≤ B) (a r c : ℕ) :
    ∑ i, frob (causalConv (fun k => (Uᵀ *ᵥ φ k) i) a r c) ^ 2 ≤ r * B := by
  calc ∑ i, frob (causalConv (fun k => (Uᵀ *ᵥ φ k) i) a r c) ^ 2
      ≤ ∑ i, (r * ∑ k ∈ Finset.range (a + r), (Uᵀ *ᵥ φ k) i ^ 2) :=
        Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ a r c
    _ = r * ∑ k ∈ Finset.range (a + r), ∑ i, (Uᵀ *ᵥ φ k) i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ r * ∑ k ∈ Finset.range (a + r), vnorm (φ k) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => theta_sq_le hU _)
          (Nat.cast_nonneg _)
    _ ≤ r * B := mul_le_mul_of_nonneg_left
        ((Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) hφ).trans hB) (Nat.cast_nonneg _)

/-- `‖X + Y‖_F² ≤ 2‖X‖_F² + 2‖Y‖_F²`. -/
lemma frob_add_sq_le {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) :
    frob (X + Y) ^ 2 ≤ 2 * frob X ^ 2 + 2 * frob Y ^ 2 := by
  rw [frob_sq, frob_sq, frob_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (X i j - Y i j)]

/-- **Lag split** (Step 2 of the proof of Theorem G.3): for a fixed `J`,
`∑_i‖𝚯_O^{(i)}‖_F²/m → 0`. -/
lemma thO_tendsto_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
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
          exact tsum_congr fun j => by rw [if_pos (Nat.le_add_left k0 j)]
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

end Step2

lemma frob_orthonormal_sq {P0 K : ℕ} {U : Matrix (Fin P0) (Fin K) ℝ} (hU : Uᵀ * U = 1) :
    frob U ^ 2 = K := by
  rw [← trace_transpose_mul_self, hU, Matrix.trace_one, Fintype.card_fin]

/-- Measurability of the `𝓗_Z`-measurable objects of the frame of `S^J`. -/
lemma frameJ_meas_of_bounded_ratio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) (n : ℕ) {J : ℕ} (U : Matrix (Fin (Pd n)) (Fin J) ℝ)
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
lemma general_step2_fixedJ_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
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
  obtain ⟨sb, hsb, hsb1, hb⟩ := general_step1_pos_of_bounded_ratio hG
  obtain ⟨B, hB⟩ := hG.trace_bdd
  have hB0 : 0 ≤ B := (tsum_nonneg fun _ => sq_nonneg _).trans (hB 0)
  have hF : ∀ n, LowRankFrameHyp P (E n) ((D n).frameJ (E n) (UJ n J)) (z n) (C n) sigLow :=
    fun n => general_frameJ_hyp_of_bounded_ratio hG n _ (hUJ n J)
  set c : ℕ → Ω → ℝ := fun n ω => 1 / Real.sqrt (z n ω) with hc
  have hcO : BigOP P c := by
    refine bigOP_of_ev_le (BigOP.sqrt hG.z_inv) (Eventually.of_forall fun n ω => le_of_eq ?_)
    have hz := hG.z_pos n ω
    simp only [hc]
    rw [abs_of_nonneg (by positivity), Real.sqrt_div' _ hz.le, Real.sqrt_one]
  have hc0 : ∀ n ω, 0 ≤ c n ω := fun n ω => by simp only [hc]; positivity
  have hev := ev_pos_of_bounded_ratio hG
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
    refine littleOP_of_ev_le (littleOP_of_tendsto_mul (tendsto_inv_sqrtT_of_bounded_ratio hG) hQ) ?_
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
      simp only [hcc, hc]; rw [div_pow, one_pow, Real.sq_sqrt hz.le]; field_simp; try ring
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
        field_simp; try ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ---------------------------------------------------------------- `Ξ^⊥ = o_p(1)`
    refine lowrank_xiPerp_littleOP hF hG.C_bigOP ?_ ?_ ?_ ?_
    · refine littleOP_of_ev_le (littleOP_of_tendsto_mul (tendsto_inv_T_of_bounded_ratio hG)
        ((hP 2 2).mul (BigOP.const' (1 / 4)))) ?_
      filter_upwards [hev] with n hn ω
      obtain ⟨-, -, -, -, fA, -⟩ := frameJ_bounds (D n) (E n) ω (z n ω) (hUJ n J) (hG.z_pos n ω)
        (hsb1 n ω) hn.1 hn.2 (hb n ω).1 (hb n ω).2.1 (hb n ω).2.2.2.2.2.1
        (hb n ω).2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.1 (hb n ω).2.2.2.2.2.2.2.2.1
      rw [abs_of_nonneg (opNorm_nonneg _)]
      refine (opNorm_le_of_opBound fA).trans (le_of_eq ?_)
      simp only [Pi.mul_apply, hc]
      have : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
      field_simp; try ring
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
            field_simp; try ring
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
          _ = _ := by field_simp; try ring
      have k2 := (hb n ω).2.2.2.2.2.2.2.2.1
      simp only [Pi.mul_apply, Pi.add_apply]
      linarith
  · ---------------------------------------------------------------- `ϱ + γ_A = o_p(1)`
    set δ : ℕ → ℝ := fun n => (∑ i, frob (((D n).frameJ (E n) (UJ n J)).thO (E n) i) ^ 2) / (E n).m with hδ
    have hδt : Tendsto δ atTop (𝓝 0) := thO_tendsto_of_bounded_ratio hG UJ hUJ J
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
      obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas_of_bounded_ratio hG n (UJ n J) (hUJ n J)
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
      obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas_of_bounded_ratio hG n (UJ n J) (hUJ n J)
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
      refine littleOP_of_ev_le (LittleOP.add' (littleOP_of_tendsto_mul (tendsto_inv_T_of_bounded_ratio hG) hQ1)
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
          _ = _ := by rw [hkp, hTt, hmr]; field_simp; try ring
      have e2 : Real.sqrt (C n ω) * frob (((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω * ((D n).frameJ (E n) (UJ n J)).LamH (E n) ω) ^ 2
          ≤ 1 / (E n).T * (Real.sqrt (C n ω) * (a ^ 6 * cc ^ 4 * J / 16)) := by
        calc _ ≤ Real.sqrt (C n ω) * (cA ^ 2 * (a * t) ^ 2 * J) := by gcongr
          _ = _ := by rw [hcA, hTt]; field_simp; try ring
      have e3 : 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thTr (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Aperp (E n) (z n ω) ω) ^ 2
          ≤ 1 / (E n).T * (|C n ω| * (a ^ 4 * cc ^ 4 * B)) := by
        calc _ ≤ 16 * |C n ω| * (cA ^ 2 * ((E n).T * B)) := by gcongr
          _ = _ := by rw [hcA, hTt]; field_simp; try ring
      have e4 : 16 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thO (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2
          / ((E n).m : ℝ) ^ 2 ≤ 1 / (E n).T * (|C n ω| * (4 * (a ^ 2 * cc ^ 2) * B)) := by
        rw [← Finset.sum_div]
        calc _ ≤ 16 * |C n ω| * (kp ^ 2 * ((E n).m * B) / ((E n).m : ℝ) ^ 2) := by gcongr
          _ = _ := by rw [hkp, hTt, hmr]; field_simp; try ring
      have e6 : 4 * |C n ω| * ∑ i, frob ((((D n).frameJ (E n) (UJ n J)).thOO (E n) i)ᵀ * ((D n).frameJ (E n) (UJ n J)).Kperp (E n) (z n ω) ω) ^ 2
          / ((E n).m : ℝ) ^ 2 ≤ 1 / (E n).T * (|C n ω| * ((a ^ 2 * cc ^ 2) * B)) := by
        rw [← Finset.sum_div]
        calc _ ≤ 4 * |C n ω| * (kp ^ 2 * ((E n).m * B) / ((E n).m : ℝ) ^ 2) := by gcongr
          _ = _ := by rw [hkp, hTt, hmr]; field_simp; try ring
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
    · obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas_of_bounded_ratio hG n (UJ n J) (hUJ n J)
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
    · obtain ⟨mK, mH, mA, mLH, mLHO, mL, mLO⟩ := frameJ_meas_of_bounded_ratio hG n (UJ n J) (hUJ n J)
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
      refine littleOP_of_ev_le (littleOP_of_tendsto_mul (tendsto_inv_T_of_bounded_ratio hG) hQ) ?_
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
          _ ≤ _ := by gcongr; try exact hfU n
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
        _ = _ := by field_simp; try ring
  · exact htrD _ fun n ω s => (hb n ω).2.2.2.2.2.2.2.2.2.2 s
  · refine htrD _ fun n ω s => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (hb n ω).2.2.2.2.2.2.2.2.2.1 s


/-! ## Assembly helpers (Step 4 of the proof of Theorem G.3) -/

section Assembly

/-- `O_p^u` from a bound that holds eventually in `n` for each `J`, with a `J`-free `O_p(1)`
constant. -/
lemma bigOPu_of_ev [IsFiniteMeasure P] {θ d : ℕ → ℕ → Ω → ℝ} (Cb : ℕ → Ω → ℝ)
    (hCb : BigOP P Cb) (hCb0 : ∀ n ω, 0 ≤ Cb n ω) (hd : ∀ J n ω, 0 ≤ d J n ω)
    (r : ℕ → ℕ → Ω → ℝ) (hr : ∀ J, 1 ≤ J → LittleOP P (r J))
    (hb : ∀ J, 1 ≤ J → ∀ᶠ n in atTop, ∀ ω, |θ J n ω| ≤ Cb n ω * d J n ω + r J n ω) :
    BigOPu P θ d := by
  classical
  refine ⟨fun _ => Cb, fun J n ω => |r J n ω| + (if ∀ ω', |θ J n ω'| ≤ Cb n ω' * d J n ω'
      + r J n ω' then 0 else |θ J n ω|), fun _ => hCb0, fun J _ n ω => ?_,
    unifTight_of_bigOP hCb, fun J hJ => ?_⟩
  · have h0 := mul_nonneg (hCb0 n ω) (hd J n ω)
    dsimp only
    split_ifs with hc
    · have := hc ω; linarith [le_abs_self (r J n ω)]
    · linarith [abs_nonneg (r J n ω)]
  · have hr' : LittleOP P (fun n ω => |r J n ω|) :=
      LittleOP.of_abs_le (hr J hJ) fun n ω => by rw [abs_abs]
    refine littleOP_of_ev_le hr' ?_
    filter_upwards [hb J hJ] with n hn
    intro ω
    rw [if_pos hn, add_zero, abs_abs]

/-- `|x·(My)| ≤ ‖x‖ c ‖y‖` for `‖M‖_op ≤ c`. -/
lemma abs_dot_mulVec_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hM : OpBound M c)
    (x y : Fin k → ℝ) : |x ⬝ᵥ (M *ᵥ y)| ≤ vnorm x * (c * vnorm y) :=
  (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hM.2 y) (vnorm_nonneg _))

lemma vnorm_le_add_sub {k : ℕ} (x y : Fin k → ℝ) : vnorm x ≤ vnorm (x + y) + vnorm y := by
  have h := vnorm_add_le (x + y) ((-1 : ℝ) • y)
  rw [vnorm_smul, abs_neg, abs_one, one_mul] at h
  have e : x + y + (-1 : ℝ) • y = x := by rw [neg_one_smul]; abel
  rwa [e] at h

/-- `J`-free bounds for every `J` (Step 2 of the proof of Theorem G.3), when `T, m > 0`. -/
lemma general_jfree_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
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
  obtain ⟨sb, hsb, hsb1, hb⟩ := general_step1_pos_of_bounded_ratio hG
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

end Assembly

/-- `|Ξ − Ξ^J| ≤ 5C̄ϖ = O_p^u(τ_J)` (Step 3 of the proof of Theorem G.3). -/
lemma general_xi_sub_xiJ_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, (UJ n J)ᵀ * UJ n J = 1) :
    BigOPu P (fun J n ω => (D n).xi (E n) (z n ω) ω
        - ((D n).frameJ (E n) (UJ n J)).xiFb (E n) (z n ω) ω)
      (fun J n _ => (D n).tau (UJ n J)) := by
  obtain ⟨h3, Cb, hCb, hCb0, hb⟩ := general_step3_aux_of_bounded_ratio hG UJ hUJ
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

/-- The algebra of Theorem G.3(ii): with `a = ϱ + γ_A`,
`b = χ + γ_H`, `−2ϱ'M⁻¹χ − χ'NΧ + 2γ_A'M⁻¹γ_H + γ_H'Nγ_H` is a sum of terms each containing `a`
or `b` (`N = M⁻¹ΥM⁻¹`). -/
lemma bracket_identity {k : ℕ} (Mi Y : Matrix (Fin k) (Fin k) ℝ) (ρ χ gA gH : Fin k → ℝ) :
    -2 * (ρ ⬝ᵥ (Mi *ᵥ χ)) - χ ⬝ᵥ (Mi *ᵥ (Y *ᵥ (Mi *ᵥ χ))) + 2 * (gA ⬝ᵥ (Mi *ᵥ gH))
        + gH ⬝ᵥ (Mi *ᵥ (Y *ᵥ (Mi *ᵥ gH)))
      = 2 * ((ρ + gA) ⬝ᵥ (Mi *ᵥ (χ + gH))) - 2 * ((ρ + gA) ⬝ᵥ (Mi *ᵥ χ))
        - 2 * (ρ ⬝ᵥ (Mi *ᵥ (χ + gH))) + (χ + gH) ⬝ᵥ (Mi *ᵥ (Y *ᵥ (Mi *ᵥ (χ + gH))))
        - (χ + gH) ⬝ᵥ (Mi *ᵥ (Y *ᵥ (Mi *ᵥ χ))) - χ ⬝ᵥ (Mi *ᵥ (Y *ᵥ (Mi *ᵥ (χ + gH)))) := by
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- `|x'M(Υ(My))| ≤ ‖x‖ c u c ‖y‖`. -/
lemma abs_dot_N_le {k : ℕ} {Mi Y : Matrix (Fin k) (Fin k) ℝ} {c u : ℝ} (hM : OpBound Mi c)
    (hY : OpBound Y u) (x y : Fin k → ℝ) :
    |x ⬝ᵥ (Mi *ᵥ (Y *ᵥ (Mi *ᵥ y)))| ≤ vnorm x * (c * (u * (c * vnorm y))) := by
  refine (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (vnorm_nonneg _))
  refine (hM.2 _).trans (mul_le_mul_of_nonneg_left ?_ hM.1)
  exact (hY.2 _).trans (mul_le_mul_of_nonneg_left (hM.2 _) hY.1)

/-! ## `τ̄_J → 0` and Theorem G.3(i) under `GeneralHypRatio` -/

/-- **Theorem G.3, `τ̄_J → 0`**, under `GeneralHypRatio`: for every `ε > 0` there is `J₀` with
`τ_J ≤ ε` for all `J ≥ J₀` and all `n` (`sup_T τ_J → 0`). Proof: Ky Fan (`kyFan_tail_le`) with
the frame of `span(φ_0, …, φ_{J−1})` gives `τ_J² ≤ ∑_{j≥J}‖φ_j‖²`, uniformly small by
`GeneralHypRatio.tail`. No Ky Fan hypothesis. Intermediate form with the extra hypothesis
`P/T = O(1)` (unused); used by `llg1_T3` (CaseB.lean) and
`thm_general_feedback_i_of_bounded_ratio`. The public form, under `GeneralHyp`, is
`paper_thm_general_feedback_tau` (GeneralFeedbackHighDim.lean). -/
theorem thm_general_feedback_tau_of_bounded_ratio {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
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

/-- **Theorem G.3(i)**, under `GeneralHypRatio`: if `γ_H^{(J)}` and `γ_A^{(J)}` are `o_p(1)` for
every fixed `J ≥ 1`, then `Ξ = o_p(1)`, and the hypotheses of Theorem G.1 hold with `𝒢^Z` in
place of `𝓕^+` (`FeedbackThmHyps`), so that its conclusions hold under its remaining hypotheses;
as in `paper_thm_lowrank_feedback_i`, the conclusions of Theorem G.1 are given through its
hypotheses. Intermediate form with the extra hypothesis `P/T = O(1)` (unused); used by
`paper_llg1_case_b` (CaseB.lean). The public form, under `GeneralHyp`, is
`paper_thm_general_feedback_i` (GeneralFeedbackHighDim.lean). -/
theorem thm_general_feedback_i_of_bounded_ratio [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hUJ : ∀ n J, IsTopEigenframe (D n).Omega (UJ n J))
    (hγH : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
      vnorm (((D n).frame (E n) (UJ n J)).gammaH (E n) (z n ω) ω)))
    (hγA : ∀ J, 1 ≤ J → LittleOP P (fun n ω =>
      vnorm (((D n).frame (E n) (UJ n J)).gammaA (E n) (z n ω) ω))) :
    LittleOP P (fun n ω => (D n).xi (E n) (z n ω) ω)
      ∧ FeedbackThmHyps P E (fun n ω => (D n).Kfb (E n) (z n ω) ω) C sigLow := by
  have hU : ∀ n J, (UJ n J)ᵀ * UJ n J = 1 := fun n J => (hUJ n J).1
  refine ⟨?_, general_feedback_hyps_of_bounded_ratio hG⟩
  have h1 := general_xi_sub_xiJ_of_bounded_ratio hG UJ hU
  obtain ⟨Bc, hBc, hBc0, hbd⟩ := general_jfree_of_bounded_ratio hG UJ hU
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
    · obtain ⟨l1, l2, l3, l4, l5⟩ := general_step2_fixedJ_of_bounded_ratio hG UJ hU J
      exact LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add' (LittleOP.add'
        (LittleOP.add' (LittleOP.abs' l1)
        (LittleOP.const_mul 2 (lo_mul (lo_mul l2 hBc) hBc))) (lo_mul l3 hBc))
        (LittleOP.const_mul 2 (LittleOP.abs' l4))) (LittleOP.abs' l5)) (lo_mul (hγH J hJ) hBc))
        (LittleOP.const_mul 2 (lo_mul (lo_mul (hγA J hJ) hBc) hBc))
    · filter_upwards [ev_pos_of_bounded_ratio hG] with n hn
      intro ω
      obtain ⟨hT, hm⟩ := hn
      set F := (D n).frameJ (E n) (UJ n J) with hFdef
      have hz := hG.z_pos n ω
      have hFh := general_frameJ_hyp_of_bounded_ratio hG n (UJ n J) (hU n J)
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
  · have htau := thm_general_feedback_tau_of_bounded_ratio hG UJ hUJ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := htau (ε / 2) (half_pos hε)
    refine ⟨J₀, fun J hJ => ?_⟩
    have h0 : 0 ≤ ⨆ n, (D n).tau (UJ n J) := (Real.sqrt_nonneg _).trans (le_ciSup (hbdd J) 0)
    have hle : ⨆ n, (D n).tau (UJ n J) ≤ ε / 2 := ciSup_le fun n => hJ₀ J hJ n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith

end LimitsToLearning
