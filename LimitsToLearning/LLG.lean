import LimitsToLearning.Setup
import LimitsToLearning.Moments
import LimitsToLearning.QuadraticForms
import LimitsToLearning.Decomposition

/-!
# Lemma B.1 and case (a) of Theorems 1 and 2

This file proves Lemma B.1 (`paper_lem_robust_pieces`), Theorem 1 in case (a)
(`paper_llg1_case_a`) and Theorem 2 in case (a) (`paper_thm_robust_llg_case_a_i`,
`paper_thm_robust_llg_case_a_ii`). Each is first proved for an `𝓗`-measurable causal kernel
(`robust_pieces_causal`, `llg1_case_a_causal`, `robust_llg_case_a_i_causal`,
`robust_llg_case_a_ii_causal`), which covers both the single split and the expanding-window
kernels of Appendix N; the public theorems are the instances `K = E.K`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ## Helpers for Lemma B.1

Matrix facts about `A = K'K/m` (`w_s ≤ ‖A‖_op`, `∑ w_s² ≤ ‖A‖_op 𝓛̂`, `‖A‖_F² ≤ ‖A‖_op 𝓛̂`,
`‖K'g‖² ≤ m ‖A‖_op ‖g‖²`), small additions to the `o_p` algebra, `Fin`-indexed versions of the
conditional moment bounds of `Moments.lean`, and the `𝓑̂^{1/2} ξ` step of the proof of
Lemma B.1. -/

section MatrixFacts

open Matrix

lemma opNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ opNorm A := norm_nonneg _

/-- `v'Av ≤ ‖A‖_op v'v`. -/
lemma dotProduct_mulVec_le_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ opNorm A * (v ⬝ᵥ v) := by
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have h1 : v ⬝ᵥ (A *ᵥ v) = inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
    rw [Matrix.inner_toEuclideanCLM]
  have h2 : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [x, dotProduct, sq]
  rw [h1, h2, opNorm]
  calc inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- `‖A‖_op² ≤ ‖A‖_F²`. -/
lemma opNorm_sq_le_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    opNorm A ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have hF : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : opNorm A ≤ √(∑ i, ∑ j, A i j ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [← x.toLp_ofLp, Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq, ← Real.sqrt_mul hF]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x.ofLp j)
    simpa [Matrix.mulVec, dotProduct, Finset.sum_mul] using this
  calc opNorm A ^ 2 ≤ √(∑ i, ∑ j, A i j ^ 2) ^ 2 :=
        pow_le_pow_left₀ (opNorm_nonneg A) h 2
    _ = _ := Real.sq_sqrt hF

namespace Sample
variable {T m : ℕ} (x : Sample T m)

lemma A_apply (i j : Fin T) : x.A i j = (1 / (m : ℝ)) * ∑ t, x.K t i * x.K t j := by
  simp only [A, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]

lemma KtK_eq : x.Kᵀ * x.K = (m : ℝ) • x.A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i j
    simp [Matrix.mul_apply]
  · rw [A, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.2 hm.ne'), one_smul]

lemma w_eq (s : Fin T) : x.w s = (1 / (m : ℝ)) * ∑ t, x.K t s ^ 2 := by
  rw [w, A_apply]
  simp only [sq]

lemma w_nonneg (s : Fin T) : 0 ≤ x.w s := by
  rw [w_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma Lhat_eq : x.Lhat = ∑ s, x.w s := rfl

lemma Lhat_nonneg : 0 ≤ x.Lhat := by
  rw [Lhat_eq]
  exact Finset.sum_nonneg fun s _ => x.w_nonneg s

lemma w_le_opNorm (s : Fin T) : x.w s ≤ opNorm x.A := by
  have h := dotProduct_mulVec_le_opNorm x.A (Pi.single s 1)
  simpa [w, Matrix.mulVec_single_one] using h

lemma sum_w_sq_mul_le (v : Fin T → ℝ) :
    ∑ s, x.w s ^ 2 * v s ^ 2 ≤ opNorm x.A * ∑ s, x.w s * v s ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 := x.w_le_opNorm s
  have h2 := x.w_nonneg s
  have h3 := sq_nonneg (v s)
  calc x.w s ^ 2 * v s ^ 2 = x.w s * (x.w s * v s ^ 2) := by ring
    _ ≤ opNorm x.A * (x.w s * v s ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)

lemma sum_w_sq_le : ∑ s, x.w s ^ 2 ≤ opNorm x.A * x.Lhat := by
  rw [Lhat_eq]
  simpa using x.sum_w_sq_mul_le (fun _ => 1)

/-- `‖A‖_F² ≤ ‖A‖_op tr A` (proof of Lemma B.1). -/
lemma frob_le : ∑ i, ∑ j, x.A i j ^ 2 ≤ opNorm x.A * x.Lhat := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have hA : x.A = 0 := by
      ext i j
      simp [A, hm0]
    simp [hA, Lhat]
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hK : ∀ i j, ∑ t, x.K t i * x.K t j = (m : ℝ) * x.A i j := fun i j => by
      have := congrFun (congrFun x.KtK_eq i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have hq : ∀ t, (fun i => x.K t i) ⬝ᵥ (x.A *ᵥ fun i => x.K t i)
        = ∑ i, ∑ j, x.A i j * (x.K t i * x.K t j) := fun t => by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 : ∑ t, (fun i => x.K t i) ⬝ᵥ (x.A *ᵥ fun i => x.K t i)
        = (m : ℝ) * ∑ i, ∑ j, x.A i j ^ 2 := by
      simp_rw [hq]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hK]
      ring
    have h2 : ∑ t, (fun i => x.K t i) ⬝ᵥ (fun i => x.K t i) = (m : ℝ) * x.Lhat := by
      rw [Lhat_eq]
      simp only [w_eq, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      field_simp
    have h3 : ∑ t, (fun i => x.K t i) ⬝ᵥ (x.A *ᵥ fun i => x.K t i)
        ≤ opNorm x.A * ∑ t, (fun i => x.K t i) ⬝ᵥ (fun i => x.K t i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => dotProduct_mulVec_le_opNorm _ _
    rw [h1, h2] at h3
    have h4 : (m : ℝ) * ∑ i, ∑ j, x.A i j ^ 2 ≤ (m : ℝ) * (opNorm x.A * x.Lhat) :=
      h3.trans_eq (by ring)
    exact le_of_mul_le_mul_left h4 hm'

/-- `‖K'g‖² ≤ m ‖A‖_op ‖g‖²` (proof of Lemma B.1, `‖KK'‖_op = m ‖A‖_op`). -/
lemma Kt_mulVec_le (g : Fin m → ℝ) :
    (x.Kᵀ *ᵥ g) ⬝ᵥ (x.Kᵀ *ᵥ g) ≤ (m : ℝ) * opNorm x.A * (g ⬝ᵥ g) := by
  have e2 : ∀ u : Fin T → ℝ, (x.K *ᵥ u) ⬝ᵥ (x.K *ᵥ u) = (m : ℝ) * (u ⬝ᵥ (x.A *ᵥ u)) := by
    intro u
    calc (x.K *ᵥ u) ⬝ᵥ (x.K *ᵥ u) = u ⬝ᵥ (x.Kᵀ *ᵥ (x.K *ᵥ u)) := by
          rw [Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]
      _ = (m : ℝ) * (u ⬝ᵥ (x.A *ᵥ u)) := by
          rw [Matrix.mulVec_mulVec, x.KtK_eq, Matrix.smul_mulVec, dotProduct_smul,
            smul_eq_mul]
  have e1 : (x.Kᵀ *ᵥ g) ⬝ᵥ (x.Kᵀ *ᵥ g) = (x.K *ᵥ (x.Kᵀ *ᵥ g)) ⬝ᵥ g := by
    rw [Matrix.dotProduct_mulVec (x.Kᵀ *ᵥ g) x.Kᵀ g, Matrix.vecMul_transpose]
  generalize x.Kᵀ *ᵥ g = u at e1 ⊢
  have hcs : ((x.K *ᵥ u) ⬝ᵥ g) ^ 2 ≤ ((x.K *ᵥ u) ⬝ᵥ (x.K *ᵥ u)) * (g ⬝ᵥ g) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x.K *ᵥ u) g
    simpa only [dotProduct, sq] using this
  have hg0 : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hAu := dotProduct_mulVec_le_opNorm x.A u
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have key : (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (u ⬝ᵥ u) * ((m : ℝ) * opNorm x.A * (g ⬝ᵥ g)) := by
    calc (u ⬝ᵥ u) * (u ⬝ᵥ u) = ((x.K *ᵥ u) ⬝ᵥ g) ^ 2 := by rw [← e1]; ring
      _ ≤ ((x.K *ᵥ u) ⬝ᵥ (x.K *ᵥ u)) * (g ⬝ᵥ g) := hcs
      _ = (m : ℝ) * (u ⬝ᵥ (x.A *ᵥ u)) * (g ⬝ᵥ g) := by rw [e2]
      _ ≤ (m : ℝ) * (opNorm x.A * (u ⬝ᵥ u)) * (g ⬝ᵥ g) := by gcongr
      _ = (u ⬝ᵥ u) * ((m : ℝ) * opNorm x.A * (g ⬝ᵥ g)) := by ring
  rcases hu0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left key hpos
  · rw [← hzero]
    have := opNorm_nonneg x.A
    positivity

end Sample

end MatrixFacts

section Asymp

lemma LittleOP.of_tendsto_const {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    LittleOP P (fun n (_ : Ω) => d n) := by
  intro ε hε
  have hev : ∀ᶠ n in atTop, |d n| < ε := by
    have := hd.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  have : {ω : Ω | ε ≤ |d n|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => absurd hω (not_le.2 hn)
  rw [this, measure_empty]

lemma BigOP.sqrt {X : ℕ → Ω → ℝ} (hX : BigOP P X) : BigOP P (fun n ω => √(X n ω)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hX ε hε
  refine ⟨√|M|, hM.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
  simp only [Set.mem_ofPred_eq, abs_of_nonneg (Real.sqrt_nonneg _)] at hω ⊢
  have := (Real.sqrt_lt_sqrt_iff (abs_nonneg M)).1 hω
  linarith [le_abs_self M, le_abs_self (X n ω)]

lemma BigOP.abs {X : ℕ → Ω → ℝ} (hX : BigOP P X) : BigOP P (fun n ω => |X n ω|) :=
  fun ε hε => by simpa only [abs_abs] using hX ε hε

/-- Rewrite a `liminf ≥` statement through an exact identity `X − Y = X'`. -/
lemma LiminfGeInProb.of_sub_eq {X Y X' : ℕ → Ω → ℝ}
    (h : LiminfGeInProb P X' (fun _ _ => 0)) (he : ∀ n ω, X n ω - Y n ω = X' n ω) :
    LiminfGeInProb P X Y := by
  intro δ hδ
  refine (h δ hδ).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have := he n ω
  constructor <;> intro <;> linarith

/-- The `𝓑̂^{1/2} ξ` step of the proof of Lemma B.1: if `E[Z² | m] ≤ U ≤ B V` with
`B ≥ 0` `m`-measurable and `V = o_p(1)`, then `B + Z ≥ −o_p(1)`. The paper's
`ξ = Z/𝓑̂^{1/2}` is replaced by `Z/(B + 1)^{1/2}`, which needs no case split at `B = 0`. -/
theorem LiminfGeInProb.of_condLE_sq_scaled [IsProbabilityMeasure P]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mΩ) {Z B U V : ℕ → Ω → ℝ}
    (hZ : ∀ n, Measurable[mΩ] (Z n)) (hB : ∀ n, Measurable[m n] (B n))
    (hB0 : ∀ n ω, 0 ≤ B n ω) (hU : ∀ n, Measurable[m n] (U n)) (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hcond : ∀ n, CondLE (mΩ := mΩ) P (m n) (fun ω => Z n ω ^ 2) (U n))
    (hUV : ∀ n ω, U n ω ≤ B n ω * V n ω) (hV : LittleOP P V) :
    LiminfGeInProb P (fun n ω => B n ω + Z n ω) (fun _ _ => 0) := by
  let _ : MeasurableSpace Ω := mΩ
  have hw : ∀ n, Measurable[m n] fun ω => 1 / (B n ω + 1) :=
    fun n => measurable_const.div ((hB n).add_const 1)
  have hX : LittleOP P (fun n ω => Z n ω / √(B n ω + 1)) := by
    refine LittleOP.of_condLE_sq (V := fun n ω => 1 / (B n ω + 1) * U n ω) hm
      (fun n => (hZ n).div (((hB n).mono (hm n) le_rfl).add_const 1).sqrt)
      (fun n => (hw n).mul (hU n)) (fun n => ?_) (LittleOP.of_abs_le hV fun n ω => ?_)
    · have := CondLE.mul_left (mΩ := mΩ) (hm n) (hcond n) ((hZ n).pow_const 2)
        ((hU n).mono (hm n) le_rfl) (hw n) (fun ω => by have := hB0 n ω; positivity)
      refine this.mono (fun ω => le_of_eq ?_) (fun ω => le_rfl)
      have h1 : 0 ≤ B n ω + 1 := by linarith [hB0 n ω]
      rw [div_pow, Real.sq_sqrt h1]
      ring
    · have h1 : 0 < B n ω + 1 := by linarith [hB0 n ω]
      have h2 : B n ω * V n ω ≤ (B n ω + 1) * |V n ω| := by
        nlinarith [hB0 n ω, le_abs_self (V n ω), abs_nonneg (V n ω)]
      rw [abs_of_nonneg (by have := hU0 n ω; positivity), one_div_mul_eq_div,
        div_le_iff₀ h1]
      linarith [hUV n ω]
  intro δ hδ
  have hc : 0 < min δ 1 := lt_min hδ one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX _ hc)
    (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hB := hB0 n ω
  have hs1 : 1 ≤ √(B n ω + 1) := Real.one_le_sqrt.2 (by linarith)
  have hss : √(B n ω + 1) ^ 2 = B n ω + 1 := Real.sq_sqrt (by linarith)
  have hspos : 0 < √(B n ω + 1) := by linarith
  rw [abs_div, abs_of_pos hspos, le_div_iff₀ hspos]
  have hc1 : min δ 1 ≤ δ := min_le_left _ _
  have hc2 : min δ 1 ≤ 1 := min_le_right _ _
  have hsle : √(B n ω + 1) ≤ B n ω + 1 := by nlinarith
  have h3 : min δ 1 * √(B n ω + 1) ≤ min δ 1 * (B n ω + 1) :=
    mul_le_mul_of_nonneg_left hsle hc.le
  have h4 : min δ 1 * (B n ω + 1) ≤ B n ω + δ := by nlinarith
  linarith [neg_abs_le (Z n ω)]

/-- `X = o_p(1)` if `X² ≤ |Y|` with `Y = o_p(1)`. -/
lemma LittleOP.of_sq_le {X Y : ℕ → Ω → ℝ} (hY : LittleOP P Y)
    (h : ∀ n ω, X n ω ^ 2 ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hY (ε ^ 2) (by positivity)) (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have : ε ^ 2 ≤ X n ω ^ 2 := by
    rw [← sq_abs (X n ω)]
    exact pow_le_pow_left₀ hε.le hω 2
  exact this.trans (h n ω)

/-- A deterministic `O(1)` sequence is `O_p(1)`. -/
lemma BigOP.of_bigO1 {a : ℕ → ℝ} (h : BigO1 a) : BigOP P (fun n (_ : Ω) => a n) := by
  obtain ⟨C, hC⟩ := h
  intro ε hε
  refine ⟨C, hC.mono fun n hn => ?_⟩
  have : {ω : Ω | C < |a n|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => absurd hω (not_lt.2 hn)
  rw [this, measure_empty]
  exact zero_le

/-- `o_p(1)` is preserved by eventual equality. -/
lemma LittleOP.congr_eventually {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X)
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) : LittleOP P Y := by
  intro ε hε
  refine (hX ε hε).congr' ?_
  filter_upwards [h] with n hn
  simp only [hn]

/-- `X ≥ −o_p(1)` and `D ≥ 1` give `X/D ≥ −o_p(1)`. -/
lemma LiminfGeInProb.div_of_one_le {X D : ℕ → Ω → ℝ}
    (h : LiminfGeInProb P X (fun _ _ => 0)) (hD : ∀ n ω, 1 ≤ D n ω) :
    LiminfGeInProb P (fun n ω => X n ω / D n ω) (fun _ _ => 0) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
    (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hD0 : 0 < D n ω := lt_of_lt_of_le one_pos (hD n ω)
  rw [div_lt_iff₀ hD0] at hω
  nlinarith [hD n ω]

end Asymp

section CondLEAlg

/-- `E[(X₁ + X₂)² | m] ≤ 2U₁ + 2U₂` from `E[X_i² | m] ≤ U_i`. -/
lemma CondLE.sq_add {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X₁ X₂ U₁ U₂ : Ω → ℝ}
    (h₁ : CondLE (mΩ := mΩ) P m (fun ω => X₁ ω ^ 2) U₁)
    (h₂ : CondLE (mΩ := mΩ) P m (fun ω => X₂ ω ^ 2) U₂)
    (hX₁ : Measurable[mΩ] X₁) (hX₂ : Measurable[mΩ] X₂) (hU₁ : Measurable[mΩ] U₁)
    (hU₂ : Measurable[mΩ] U₂) (hU₁0 : ∀ ω, 0 ≤ U₁ ω) (hU₂0 : ∀ ω, 0 ≤ U₂ ω) :
    CondLE (mΩ := mΩ) P m (fun ω => (X₁ ω + X₂ ω) ^ 2) (fun ω => 2 * U₁ ω + 2 * U₂ ω) := by
  let _ : MeasurableSpace Ω := mΩ
  have hc : Measurable[m] fun _ : Ω => (2 : ℝ) := measurable_const
  have g₁ := CondLE.mul_left (mΩ := mΩ) hm h₁ (hX₁.pow_const 2) hU₁ hc (fun _ => by norm_num)
  have g₂ := CondLE.mul_left (mΩ := mΩ) hm h₂ (hX₂.pow_const 2) hU₂ hc (fun _ => by norm_num)
  refine (CondLE.add (mΩ := mΩ) g₁ g₂ ((hX₁.pow_const 2).const_mul 2) (hU₁.const_mul 2)
    (fun ω => by positivity) (fun ω => by positivity) (fun ω => by linarith [hU₁0 ω])
    (fun ω => by linarith [hU₂0 ω])).mono (fun ω => ?_) (fun ω => le_rfl)
  nlinarith [sq_nonneg (X₁ ω - X₂ ω)]

end CondLEAlg

/-! ### `Fin`-indexed versions of the `AssHet` moment bounds -/

namespace AssHet

variable {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}

/-- (B.6) over a `Finset (Fin n)` of training indices. -/
theorem garch_burkholder_fin [IsFiniteMeasure P] (h : AssHet P E C sigLow) {n : ℕ}
    (s : Finset (Fin n)) (c : Fin n → Ω → ℝ) (hc : ∀ i ∈ s, Measurable[E.H] (c i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, c i ω * E.eps ((i : ℕ) + 1) ω) ^ 4)
      (fun ω => 16 * C ω * (∑ i ∈ s, c i ω ^ 2) ^ 2) := by
  let c' : ℕ → Ω → ℝ := fun j ω => if hj : j < n then c ⟨j, hj⟩ ω else 0
  have key := h.garch_burkholder c' (s.map Fin.valEmbedding) (by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    simpa [c'] using hc i hi)
  refine key.mono (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_) <;> simp [c', Finset.sum_map]

/-- (B.7) over a `Finset (Fin n)`, with the time index shifted by `a`. -/
theorem garch_cs_fin [IsFiniteMeasure P] (h : AssHet P E C sigLow) (a : ℕ) {n : ℕ}
    (s : Finset (Fin n)) (Y b : Fin n → Ω → ℝ)
    (hY : ∀ i ∈ s, Measurable[E.G (a + i)] (Y i)) (hb : ∀ i ∈ s, Measurable[E.H] (b i))
    (hYb : ∀ i ∈ s, CondLE P E.H (fun ω => Y i ω ^ 4) (b i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, E.eps (a + i + 1) ω * Y i ω) ^ 2)
      (fun ω => √(C ω) * ∑ i ∈ s, √(b i ω)) := by
  let e : Fin n ↪ ℕ := Fin.valEmbedding.trans (addLeftEmbedding a)
  let Y' : ℕ → Ω → ℝ := fun k ω => if hk : k - a < n then Y ⟨k - a, hk⟩ ω else 0
  let b' : ℕ → Ω → ℝ := fun k ω => if hk : k - a < n then b ⟨k - a, hk⟩ ω else 0
  have hmem : ∀ k ∈ s.map e, ∃ i ∈ s, a + (i : ℕ) = k := fun k hk => by
    rw [Finset.mem_map] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact ⟨i, hi, rfl⟩
  have key := h.garch_cs (s.map e) Y' b'
    (fun k hk => by
      obtain ⟨i, hi, rfl⟩ := hmem k hk
      simpa [Y'] using hY i hi)
    (fun k hk => by
      obtain ⟨i, hi, rfl⟩ := hmem k hk
      simpa [b'] using hb i hi)
    (fun k hk => by
      obtain ⟨i, hi, rfl⟩ := hmem k hk
      simpa [Y', b'] using hYb i hi)
  refine key.mono (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_) <;>
    simp [Y', b', e, Finset.sum_map]

/-- (B.7) for training indices (`a = 0`). -/
theorem garch_cs_fin0 [IsFiniteMeasure P] (h : AssHet P E C sigLow) {n : ℕ}
    (s : Finset (Fin n)) (Y b : Fin n → Ω → ℝ)
    (hY : ∀ i ∈ s, Measurable[E.G i] (Y i)) (hb : ∀ i ∈ s, Measurable[E.H] (b i))
    (hYb : ∀ i ∈ s, CondLE P E.H (fun ω => Y i ω ^ 4) (b i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, E.eps ((i : ℕ) + 1) ω * Y i ω) ^ 2)
      (fun ω => √(C ω) * ∑ i ∈ s, √(b i ω)) :=
  (h.garch_cs_fin 0 s Y b (fun i hi => by rw [zero_add]; exact hY i hi) hb hYb).mono
    (fun ω => le_of_eq (by simp)) (fun ω => le_rfl)

/-- Martingale-difference sums of `ε² − σ²` over a `Finset (Fin n)`, shifted by `a`. -/
theorem garch_mds_sum_fin [IsFiniteMeasure P] (h : AssHet P E C sigLow) (a : ℕ) {n : ℕ}
    (s : Finset (Fin n)) (w : Fin n → Ω → ℝ) (hw : ∀ i ∈ s, Measurable[E.H] (w i)) :
    CondLE P E.H
      (fun ω => (∑ i ∈ s, w i ω * (E.eps (a + i + 1) ω ^ 2 - E.sig2 (a + i + 1) ω)) ^ 2)
      (fun ω => C ω * ∑ i ∈ s, w i ω ^ 2) := by
  let e : Fin n ↪ ℕ := Fin.valEmbedding.trans (addLeftEmbedding a)
  let w' : ℕ → Ω → ℝ := fun k ω => if hk : k - a < n then w ⟨k - a, hk⟩ ω else 0
  have key := h.garch_mds_sum (s.map e) w' (fun k hk => by
    rw [Finset.mem_map] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    simpa [w', e] using hw i hi)
  refine key.mono (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_) <;>
    simp [w', e, Finset.sum_map]

end AssHet

/-! ### Algebra of the decomposition and the deterministic bounds -/

section PiecesAlgebra

open Matrix

lemma sqrt_pow_four (y : ℝ) : √(y ^ 4) = y ^ 2 := by
  rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

/-- `√c √(16 c S²) ≤ 4 |c| S` (the constant `C_B` of (B.6) is `16` here, so
`C_B^{1/2} = 4`). -/
lemma sqrt_mul_sqrt_burk (c S : ℝ) (hS : 0 ≤ S) : √c * √(16 * c * S ^ 2) ≤ 4 * |c| * S := by
  rcases le_or_gt c 0 with hc | hc
  · rw [Real.sqrt_eq_zero'.2 hc, zero_mul]
    positivity
  · rw [show 16 * c * S ^ 2 = (4 * S) ^ 2 * c by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), abs_of_pos hc]
    have := Real.mul_self_sqrt hc.le
    nlinarith

namespace Sample
variable {T m : ℕ} (x : Sample T m)

lemma A_symm (i j : Fin T) : x.A i j = x.A j i := by
  rw [A_apply, A_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `tr(A²) = ‖A‖_F²` (`A` symmetric). -/
lemma trace_A_sq : (x.A * x.A).trace = ∑ i, ∑ j, x.A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [x.A_symm j i]

lemma trace_A_sq_nonneg : 0 ≤ (x.A * x.A).trace := by
  rw [trace_A_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `∑ w_s² ≤ tr(A²)` (proof of Theorem 1, case (a)). -/
lemma sum_w_sq_le_trace : ∑ s, x.w s ^ 2 ≤ (x.A * x.A).trace := by
  rw [trace_A_sq]
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => x.A i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `‖A‖_op² ≤ tr(A²)` (proof of Theorem 1, case (a)). -/
lemma opNorm_sq_le_trace : opNorm x.A ^ 2 ≤ (x.A * x.A).trace := by
  rw [trace_A_sq]
  exact opNorm_sq_le_frob _

/-- `𝓛̂² ≤ T tr(A²)` (proof of Theorem 1, case (a)). -/
lemma Lhat_sq_le : x.Lhat ^ 2 ≤ (T : ℝ) * (x.A * x.A).trace := by
  calc x.Lhat ^ 2 ≤ (T : ℝ) * ∑ s, x.w s ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T))) (f := x.w)
        simpa [Lhat_eq] using this
    _ ≤ _ := mul_le_mul_of_nonneg_left x.sum_w_sq_le_trace (Nat.cast_nonneg _)

/-- `𝓥̂ − ∑ w_s d_s = ∑ w_s (ε_s² − d_s) + ∑_s ε_s ∑_{j<s} 2 A_sj ε_j` (proof of Lemma B.1). -/
lemma Vhat_sub (d : Fin T → ℝ) :
    x.Vhat - ∑ s, x.w s * d s = ∑ s, x.w s * (x.eIS s ^ 2 - d s)
      + ∑ s, x.eIS s * ∑ j ∈ Finset.univ.filter (· < s), 2 * x.A s j * x.eIS j := by
  have lhs : x.Vhat = ∑ t, ∑ i, ∑ j,
      (1 / (m : ℝ)) * ((x.K t i * x.eIS i) * (x.K t j * x.eIS j)) := by
    simp only [Sample.Vhat, avgO, Sample.fe, mulVec, dotProduct, sq, Finset.sum_mul_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have rhs : ∑ i, ∑ j, x.eIS i * x.A i j * x.eIS j = ∑ i, ∑ j, ∑ t,
      (1 / (m : ℝ)) * ((x.K t i * x.eIS i) * (x.K t j * x.eIS j)) := by
    simp only [A_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun t _ => by ring
  have hq : x.Vhat = ∑ i, ∑ j, x.eIS i * x.A i j * x.eIS j := by
    rw [lhs, rhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hq, sum_sum_symm _ fun i j => by rw [x.A_symm i j]; ring]
  have e1 : ∑ i, x.eIS i * x.A i i * x.eIS i - ∑ s, x.w s * d s
      = ∑ s, x.w s * (x.eIS s ^ 2 - d s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp only [Sample.w]; ring
  have e2 : 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), x.eIS i * x.A i j * x.eIS j
      = ∑ s, x.eIS s * ∑ j ∈ Finset.univ.filter (· < s), 2 * x.A s j * x.eIS j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- `N̂ − ∑ w_s d_s − q = ∑ ε_s (2 w_s f_{s-1}) + ∑ w_s (ε_s² − d_s)` (proof of Lemma B.1). -/
lemma Nhat_sub (d : Fin T → ℝ) :
    x.Nhat - ∑ s, x.w s * d s - x.q = ∑ s, x.eIS s * (2 * x.w s * x.fIS s)
      + ∑ s, x.w s * (x.eIS s ^ 2 - d s) := by
  simp only [Sample.Nhat, Sample.q, Sample.yIS, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The bound on `E[(∑_s ε_s Y_s)² | 𝓗]` in Frobenius form (proofs of Lemma B.1 and of
Theorem 1, case (a)). -/
lemma bound_O_frob (c : ℝ) :
    √c * ∑ s, √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2)
      ≤ 16 * |c| * ∑ i, ∑ j, x.A i j ^ 2 := by
  have hS : ∀ s, ∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2
      ≤ 4 * ∑ j, x.A s j ^ 2 := by
    intro s
    calc ∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2 ≤ ∑ j, (2 * x.A s j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      _ = 4 * ∑ j, x.A s j ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  calc √c * ∑ s, √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2)
      = ∑ s, √c * √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ s, 4 * |c| * ∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2 :=
        Finset.sum_le_sum fun s _ =>
          sqrt_mul_sqrt_burk c _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ s, 4 * |c| * (4 * ∑ j, x.A s j ^ 2) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hS s) (by positivity)
    _ = 16 * |c| * ∑ s, ∑ j, x.A s j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring

/-- The bound on `E[(∑_s ε_s Y_s)² | 𝓗]` for `Y_s = ∑_{j<s} 2 A_sj ε_j` (proof of Lemma B.1). -/
lemma bound_O (c : ℝ) :
    √c * ∑ s, √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2)
      ≤ 16 * |c| * (opNorm x.A * x.Lhat) :=
  (x.bound_O_frob c).trans (mul_le_mul_of_nonneg_left x.frob_le (by positivity))

/-- The bound on `E[((2/m) η'Kε)² | 𝓗]` (proof of Lemma B.1). -/
lemma bound_R (c : ℝ) :
    √c * ∑ t, √(16 * c * (∑ s, (2 / (m : ℝ) * x.K t s) ^ 2) ^ 2)
      ≤ 16 * |c| * ((m : ℝ)⁻¹ * x.Lhat) := by
  have hid : ∑ t, ∑ s, (2 / (m : ℝ) * x.K t s) ^ 2 = 4 * ((m : ℝ)⁻¹ * x.Lhat) := by
    simp only [Lhat_eq, w_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  calc √c * ∑ t, √(16 * c * (∑ s, (2 / (m : ℝ) * x.K t s) ^ 2) ^ 2)
      = ∑ t, √c * √(16 * c * (∑ s, (2 / (m : ℝ) * x.K t s) ^ 2) ^ 2) := Finset.mul_sum _ _ _
    _ ≤ ∑ t, 4 * |c| * ∑ s, (2 / (m : ℝ) * x.K t s) ^ 2 :=
        Finset.sum_le_sum fun t _ =>
          sqrt_mul_sqrt_burk c _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = 4 * |c| * ∑ t, ∑ s, (2 / (m : ℝ) * x.K t s) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = 16 * |c| * ((m : ℝ)⁻¹ * x.Lhat) := by rw [hid]; ring

/-- The bound on `E[((2/m) g'(η − Kε))² | 𝓗]` (proof of Lemma B.1), in the form
`≤ 𝓑̂ · 8 C^{1/2} (1/m + ‖A‖_op)`. -/
lemma bound_Z (gv : Fin m → ℝ) (c : ℝ) :
    2 * (√c * ∑ t, √((2 / (m : ℝ) * gv t) ^ 4))
      + 2 * (√c * ∑ s, √((-(2 / (m : ℝ)) * (x.Kᵀ *ᵥ gv) s) ^ 4))
      ≤ avgO (fun t => gv t ^ 2) * (8 * (((m : ℝ)⁻¹ + opNorm x.A) * √c)) := by
  simp only [sqrt_pow_four]
  have h1 : ∑ t, (2 / (m : ℝ) * gv t) ^ 2 = 4 * ((m : ℝ)⁻¹) ^ 2 * (gv ⬝ᵥ gv) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : ∑ s, (-(2 / (m : ℝ)) * (x.Kᵀ *ᵥ gv) s) ^ 2
      = 4 * ((m : ℝ)⁻¹) ^ 2 * ((x.Kᵀ *ᵥ gv) ⬝ᵥ (x.Kᵀ *ᵥ gv)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h3 := x.Kt_mulVec_le gv
  have hgg : avgO (fun t => gv t ^ 2) = (m : ℝ)⁻¹ * (gv ⬝ᵥ gv) := by
    rw [avgO, dotProduct, div_eq_inv_mul]
    simp only [sq]
  have hmm : (m : ℝ)⁻¹ * m ≤ 1 := by
    rcases eq_or_ne (m : ℝ) 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hg0 : 0 ≤ gv ⬝ᵥ gv := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hA0 := opNorm_nonneg x.A
  have hc0 := Real.sqrt_nonneg c
  have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  rw [h1, h2, hgg]
  calc 2 * (√c * (4 * ((m : ℝ)⁻¹) ^ 2 * (gv ⬝ᵥ gv)))
        + 2 * (√c * (4 * ((m : ℝ)⁻¹) ^ 2 * ((x.Kᵀ *ᵥ gv) ⬝ᵥ (x.Kᵀ *ᵥ gv))))
      ≤ 2 * (√c * (4 * ((m : ℝ)⁻¹) ^ 2 * (gv ⬝ᵥ gv)))
        + 2 * (√c * (4 * ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * opNorm x.A * (gv ⬝ᵥ gv)))) := by
        gcongr
    _ = 8 * √c * (m : ℝ)⁻¹ * (gv ⬝ᵥ gv) * (m : ℝ)⁻¹
        + 8 * √c * (m : ℝ)⁻¹ * (gv ⬝ᵥ gv) * opNorm x.A * ((m : ℝ)⁻¹ * m) := by ring
    _ ≤ 8 * √c * (m : ℝ)⁻¹ * (gv ⬝ᵥ gv) * (m : ℝ)⁻¹
        + 8 * √c * (m : ℝ)⁻¹ * (gv ⬝ᵥ gv) * opNorm x.A * 1 := by
        gcongr
    _ = (m : ℝ)⁻¹ * (gv ⬝ᵥ gv) * (8 * (((m : ℝ)⁻¹ + opNorm x.A) * √c)) := by ring

/-- The bound on `E[(N̂ − N − q)² | 𝓗]` (proof of Lemma B.1). -/
lemma bound_N (c : ℝ) :
    2 * (√c * ∑ s, √((2 * x.w s * x.fIS s) ^ 4)) + 2 * (max c 0 * ∑ s, x.w s ^ 2)
      ≤ 8 * √c * (opNorm x.A * x.q) + 2 * |c| * (opNorm x.A * x.Lhat) := by
  simp only [sqrt_pow_four]
  have h1 : ∑ s, (2 * x.w s * x.fIS s) ^ 2 = 4 * ∑ s, x.w s ^ 2 * x.fIS s ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 := x.sum_w_sq_mul_le x.fIS
  have h3 := x.sum_w_sq_le
  have h4 : max c 0 ≤ |c| := max_le (le_abs_self c) (abs_nonneg c)
  have h5 : 0 ≤ ∑ s, x.w s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0 := Real.sqrt_nonneg c
  rw [h1]
  have q_eq : x.q = ∑ s, x.w s * x.fIS s ^ 2 := rfl
  rw [q_eq]
  calc 2 * (√c * (4 * ∑ s, x.w s ^ 2 * x.fIS s ^ 2)) + 2 * (max c 0 * ∑ s, x.w s ^ 2)
      ≤ 2 * (√c * (4 * (opNorm x.A * ∑ s, x.w s * x.fIS s ^ 2)))
        + 2 * (|c| * (opNorm x.A * x.Lhat)) := by
        gcongr
    _ = _ := by ring

end Sample

/-- `𝓘̂ = (2/m) g'(η − Kε) − (2/m) η'Kε` (proof of Lemma B.1), with the first term split into its
evaluation and training parts. -/
lemma ihat_alg {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) (gv : Fin m → ℝ) (eI : Fin T → ℝ)
    (eO : Fin m → ℝ) :
    -2 * ((∑ t, (gv t * ((K *ᵥ eI) t - eO t) + eO t * (K *ᵥ eI) t)) / m)
      = (∑ t, eO t * (2 / (m : ℝ) * gv t) + ∑ s, eI s * (-(2 / (m : ℝ)) * (Kᵀ *ᵥ gv) s))
        - ∑ t, eO t * ∑ s, 2 / (m : ℝ) * K t s * eI s := by
  have e1 : ∑ s, eI s * (-(2 / (m : ℝ)) * (Kᵀ *ᵥ gv) s)
      = -(2 / (m : ℝ)) * ∑ t, gv t * (K *ᵥ eI) t := by
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ t, eO t * ∑ s, 2 / (m : ℝ) * K t s * eI s
      = 2 / (m : ℝ) * ∑ t, eO t * (K *ᵥ eI) t := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

end PiecesAlgebra

/-! ### The pieces of Lemma B.1 for one experiment and a causal kernel

The pieces are stated for a general kernel
`K : Ω → ℝ^{m×T'}` in place of the single-split field `E.K` (`T' = T`), through
`Experiment.sampleK`, whose training block is `f_0,…,f_{T'−1}`, `ε_1,…,ε_{T'}` and whose
evaluation block is that of `E.sample`. The bounds hold for every `𝓗`-measurable kernel that is
causal in the sense of (N.2) (`CausalKernel`): evaluation row `T + t` puts no weight on
`y_{s+1}` for `s ≥ T + t`, so `(Kε)_t` is `𝒢_{T+t}`-measurable (proof of Proposition N.1). The
single split (`T' = T`, `K = E.K`, `AssHet.causalKernel`) and the expanding-window kernel of
`CausalExperiment` (`T' = T + m`, Appendix N) are the two instances. -/

/-- The realized sample of `E` with the kernel `K` (`T'` columns) in place of `E.K`; by definition
`E.sample = E.sampleK E.K`. -/
def Experiment.sampleK (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : Sample T' E.m where
  K := K ω
  fIS s := E.f (s : ℕ) ω
  eIS s := E.eps ((s : ℕ) + 1) ω
  fO t := E.f (E.T + (t : ℕ)) ω
  eO t := E.eps (E.T + (t : ℕ) + 1) ω

omit mΩ in
lemma Experiment.sample_eq_sampleK (E : Experiment Ω) (ω : Ω) :
    E.sample ω = E.sampleK E.K ω := rfl

/-- An `𝓗`-measurable kernel with `T'` columns that is causal ((N.2), 0-based): evaluation
row `T + t` puts no weight on `y_{s+1}` for `s ≥ T + t`. -/
structure CausalKernel (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) :
    Prop where
  meas : ∀ t s, Measurable[E.H] (fun ω => K ω t s)
  causal : ∀ ω (t : Fin E.m) (s : Fin T'), E.T + (t : ℕ) ≤ (s : ℕ) → K ω t s = 0

/-- The single split is causal: its columns are training rows `s < T`. -/
lemma AssHet.causalKernel {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHet P E C sigLow) : CausalKernel E E.K :=
  ⟨h.K_meas, fun _ t s hs => absurd hs (by have := s.isLt; omega)⟩

namespace RobustPieces

open Matrix

variable {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ} {T' : ℕ}
  {K : Ω → Matrix (Fin E.m) (Fin T') ℝ}

/-- `g = f_OOS − K f_IS` (proof of Lemma B.1). -/
noncomputable def g (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (ω : Ω)
    (t : Fin E.m) : ℝ :=
  (E.sampleK K ω).fO t - (E.sampleK K ω).fs t

/-- `Y_s = ∑_{j<s} 2 A_sj ε_j` (training row `s` carries `ε_{s+1}`). -/
noncomputable def Ytr (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (s : Fin T') (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < s), 2 * (E.sampleK K ω).A s j * E.eps ((j : ℕ) + 1) ω

/-- `2 ∑_t ε_t Y_t` (proof of Lemma B.1). -/
noncomputable def Ooff (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', E.eps ((s : ℕ) + 1) ω * Ytr E K s ω

/-- `∑_s w_s (ε_s² − σ_s²)` (proof of Lemma B.1). -/
noncomputable def D1 (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', (E.sampleK K ω).w s * (E.eps ((s : ℕ) + 1) ω ^ 2 - E.sig2 ((s : ℕ) + 1) ω)

/-- `((2/m) K ε)_t`. -/
noncomputable def Rcoef (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (t : Fin E.m) (ω : Ω) : ℝ :=
  ∑ s : Fin T', 2 / (E.m : ℝ) * K ω t s * E.eps ((s : ℕ) + 1) ω

/-- `(2/m) η'Kε`. -/
noncomputable def Rterm (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ t : Fin E.m, E.eps (E.T + t + 1) ω * Rcoef E K t ω

/-- Evaluation part of `(2/m) g'(η − Kε)`. -/
noncomputable def Z1 (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ t : Fin E.m, E.eps (E.T + t + 1) ω * (2 / (E.m : ℝ) * g E K ω t)

/-- Training part of `(2/m) g'(η − Kε)`. -/
noncomputable def Z2 (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', E.eps ((s : ℕ) + 1) ω * (-(2 / (E.m : ℝ)) * ((K ω)ᵀ *ᵥ g E K ω) s)

/-- `∑_s ε_s (2 w_s f_{s-1})`. -/
noncomputable def Ncross (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', E.eps ((s : ℕ) + 1) ω * (2 * (E.sampleK K ω).w s * E.f s ω)

/-- `N = ∑_{s<T'} w_s σ²_{s+1}`; `Nk E E.K = E.N` by definition. -/
noncomputable def Nk (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : ℝ :=
  ∑ s : Fin T', (E.sampleK K ω).w s * E.sig2 ((s : ℕ) + 1) ω

/-! #### Identities -/

omit mΩ in
lemma Ihat_eq (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (ω : Ω) :
    (E.sampleK K ω).Ihat = (Z1 E K ω + Z2 E K ω) - Rterm E K ω :=
  ihat_alg (K ω) (g E K ω) (E.sampleK K ω).eIS (E.sampleK K ω).eO

omit mΩ in
lemma Vhat_sub (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (ω : Ω) :
    (E.sampleK K ω).Vhat - Nk E K ω = D1 E K ω + Ooff E K ω :=
  (E.sampleK K ω).Vhat_sub (fun s => E.sig2 ((s : ℕ) + 1) ω)

omit mΩ in
lemma Nhat_sub (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (ω : Ω) :
    (E.sampleK K ω).Nhat - Nk E K ω - (E.sampleK K ω).q = Ncross E K ω + D1 E K ω :=
  (E.sampleK K ω).Nhat_sub (fun s => E.sig2 ((s : ℕ) + 1) ω)

omit mΩ in
lemma mse_sub (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (ω : Ω) :
    (E.sampleK K ω).mse - (E.b ω + Nk E K ω)
      = ((E.sampleK K ω).Bhat + (Z1 E K ω + Z2 E K ω))
        + ((avgO (fun t => (E.sampleK K ω).eO t ^ 2) - E.b ω) - Rterm E K ω
          + (D1 E K ω + Ooff E K ω)) := by
  have h1 := (paper_dec (E.sampleK K ω)).1
  have h2 := Ihat_eq E K ω
  have h3 := Vhat_sub E K ω
  linarith

omit mΩ in
lemma g_eq_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) (t : Fin E.m) : g E K ω t = 0 := by
  simp [g, Sample.fs, Experiment.sampleK, hf, Matrix.mulVec, dotProduct]

omit mΩ in
lemma Bhat_eq_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : (E.sampleK K ω).Bhat = 0 := by
  have : ∀ t, (E.sampleK K ω).fO t - (E.sampleK K ω).fs t = 0 := g_eq_zero hf ω
  simp [Sample.Bhat, avgO, this]

omit mΩ in
lemma Z_eq_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : Z1 E K ω + Z2 E K ω = 0 := by
  have h : g E K ω = 0 := funext (g_eq_zero hf ω)
  simp [Z1, Z2, h]

/-! #### Measurability -/

section Meas

omit mΩ in
lemma meas_A (hK : CausalKernel E K) (i j : Fin T') :
    Measurable[E.H] fun ω => (E.sampleK K ω).A i j := by
  simp only [Sample.A_apply]
  exact (Finset.measurable_sum _ fun t _ => (hK.meas t i).mul (hK.meas t j)).const_mul _

omit mΩ in
lemma meas_w (hK : CausalKernel E K) (s : Fin T') :
    Measurable[E.H] fun ω => (E.sampleK K ω).w s := meas_A hK s s

lemma meas_g (h : AssHet P E C sigLow) (hK : CausalKernel E K) (t : Fin E.m) :
    Measurable[E.H] fun ω => g E K ω t := by
  show Measurable[E.H] fun ω => E.f (E.T + t) ω - ∑ s : Fin T', K ω t s * E.f s ω
  exact (h.f_meas _).sub (Finset.measurable_sum _ fun s _ => (hK.meas t s).mul (h.f_meas _))

lemma meas_Ktg (h : AssHet P E C sigLow) (hK : CausalKernel E K) (s : Fin T') :
    Measurable[E.H] fun ω => ((K ω)ᵀ *ᵥ g E K ω) s := by
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.measurable_sum _ fun t _ => (hK.meas t s).mul (meas_g h hK t)

lemma meas_Bhat (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable[E.H] fun ω => (E.sampleK K ω).Bhat := by
  show Measurable[E.H] fun ω => (∑ t, g E K ω t ^ 2) / (E.m : ℝ)
  exact (Finset.measurable_sum _ fun t _ => (meas_g h hK t).pow_const 2).div_const _

omit mΩ in
lemma meas_Ytr (hK : CausalKernel E K) (s : Fin T') : Measurable[E.G s] fun ω => Ytr E K s ω :=
  Finset.measurable_sum _ fun j hj =>
    (((meas_A hK s j).const_mul 2).mono (E.H_le_G _) le_rfl).mul
      (E.measurable_eps_G (by omega)
        (by have := Fin.lt_def.1 (Finset.mem_filter.1 hj).2; omega))

omit mΩ in
/-- `(Kε)_t` is `𝒢_{T+t}`-measurable by causality (proof of Proposition N.1). -/
lemma meas_Rcoef (hK : CausalKernel E K) (t : Fin E.m) :
    Measurable[E.G (E.T + t)] fun ω => Rcoef E K t ω :=
  Finset.measurable_sum _ fun s _ => by
    by_cases hs : (s : ℕ) < E.T + t
    · exact (((hK.meas t s).const_mul _).mono (E.H_le_G _) le_rfl).mul
        (E.measurable_eps_G (by omega) (by omega))
    · have h0 : (fun ω => 2 / (E.m : ℝ) * K ω t s * E.eps ((s : ℕ) + 1) ω) = fun _ => 0 :=
        funext fun ω => by rw [hK.causal ω t s (by omega)]; ring
      rw [h0]
      exact measurable_const

lemma meas_noise (h : AssHet P E C sigLow) :
    Measurable fun ω => avgO (fun t => (E.sample ω).eO t ^ 2) - E.b ω := by
  show Measurable fun ω => (∑ t : Fin E.m, E.eps (E.T + t + 1) ω ^ 2) / (E.m : ℝ)
    - (∑ t : Fin E.m, E.sig2 (E.T + t + 1) ω) / (E.m : ℝ)
  exact ((Finset.measurable_sum _ fun t _ => (h.eps_meas _).pow_const 2).div_const _).sub
    ((Finset.measurable_sum _ fun t _ => h.meas_sig2 _).div_const _)

lemma meas_D1 (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable fun ω => D1 E K ω :=
  Finset.measurable_sum _ fun s _ => (h.meas_H (meas_w hK s)).mul
    (((h.eps_meas _).pow_const 2).sub (h.meas_sig2 _))

lemma meas_Ooff (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable fun ω => Ooff E K ω :=
  Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul (h.meas_G (meas_Ytr hK s))

lemma meas_Rterm (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable fun ω => Rterm E K ω :=
  Finset.measurable_sum _ fun t _ => (h.eps_meas _).mul (h.meas_G (meas_Rcoef hK t))

lemma meas_Z1 (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable fun ω => Z1 E K ω :=
  Finset.measurable_sum _ fun t _ => (h.eps_meas _).mul
    (h.meas_H ((meas_g h hK t).const_mul _))

lemma meas_Z2 (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable fun ω => Z2 E K ω :=
  Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul
    (h.meas_H ((meas_Ktg h hK s).const_mul _))

lemma meas_Ncross (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable fun ω => Ncross E K ω :=
  Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul
    (h.meas_H (((meas_w hK s).const_mul 2).mul (h.f_meas _)))

lemma meas_UO (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable[E.H] fun ω => √(C ω) * ∑ s : Fin T',
      √(16 * C ω * (∑ j ∈ Finset.univ.filter (· < s), (2 * (E.sampleK K ω).A s j) ^ 2) ^ 2) :=
  h.C_meas.sqrt.mul (Finset.measurable_sum _ fun s _ => ((h.C_meas.const_mul 16).mul
    ((Finset.measurable_sum _ fun j _ =>
      ((meas_A hK s j).const_mul 2).pow_const 2).pow_const 2)).sqrt)

lemma meas_UR (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable[E.H] fun ω => √(C ω) * ∑ t : Fin E.m,
      √(16 * C ω * (∑ s : Fin T', (2 / (E.m : ℝ) * K ω t s) ^ 2) ^ 2) :=
  h.C_meas.sqrt.mul (Finset.measurable_sum _ fun t _ => ((h.C_meas.const_mul 16).mul
    ((Finset.measurable_sum _ fun s _ =>
      ((hK.meas t s).const_mul _).pow_const 2).pow_const 2)).sqrt)

lemma meas_UZ (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable[E.H] fun ω =>
      2 * (√(C ω) * ∑ t : Fin E.m, √((2 / (E.m : ℝ) * g E K ω t) ^ 4))
        + 2 * (√(C ω) * ∑ s : Fin T', √((-(2 / (E.m : ℝ)) * ((K ω)ᵀ *ᵥ g E K ω) s) ^ 4)) :=
  ((h.C_meas.sqrt.mul (Finset.measurable_sum _ fun t _ =>
      (((meas_g h hK t).const_mul _).pow_const 4).sqrt)).const_mul 2).add
    ((h.C_meas.sqrt.mul (Finset.measurable_sum _ fun s _ =>
      (((meas_Ktg h hK s).const_mul _).pow_const 4).sqrt)).const_mul 2)

lemma meas_UN (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    Measurable[E.H] fun ω =>
      2 * (√(C ω) * ∑ s : Fin T', √((2 * (E.sampleK K ω).w s * E.f s ω) ^ 4))
        + 2 * (max (C ω) 0 * ∑ s : Fin T', (E.sampleK K ω).w s ^ 2) :=
  ((h.C_meas.sqrt.mul (Finset.measurable_sum _ fun s _ =>
      ((((meas_w hK s).const_mul 2).mul (h.f_meas _)).pow_const 4).sqrt)).const_mul 2).add
    (((h.C_meas.max measurable_const).mul (Finset.measurable_sum _ fun s _ =>
      (meas_w hK s).pow_const 2)).const_mul 2)

end Meas

/-! #### Conditional second moments given `𝓗` -/

section Cond

variable [IsFiniteMeasure P]

theorem condLE_noise (h : AssHet P E C sigLow) : CondLE P E.H
    (fun ω => (avgO (fun t => (E.sample ω).eO t ^ 2) - E.b ω) ^ 2)
    (fun ω => C ω * ∑ _t : Fin E.m, ((E.m : ℝ)⁻¹) ^ 2) := by
  refine (h.garch_mds_sum_fin E.T Finset.univ (fun _ _ => (E.m : ℝ)⁻¹)
    (fun _ _ => measurable_const)).mono (fun ω => le_of_eq ?_) (fun ω => le_rfl)
  congr 1
  simp only [avgO, Experiment.b, Experiment.sample, div_eq_inv_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, mul_sub]

theorem condLE_D1 (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    CondLE P E.H (fun ω => D1 E K ω ^ 2)
      (fun ω => C ω * ∑ s : Fin T', (E.sampleK K ω).w s ^ 2) :=
  (h.garch_mds_sum_fin 0 Finset.univ (fun s ω => (E.sampleK K ω).w s)
    (fun s _ => meas_w hK s)).mono (fun ω => le_of_eq (by simp [D1])) (fun ω => le_rfl)

theorem condLE_Ooff (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    CondLE P E.H (fun ω => Ooff E K ω ^ 2)
    (fun ω => √(C ω) * ∑ s : Fin T',
      √(16 * C ω * (∑ j ∈ Finset.univ.filter (· < s), (2 * (E.sampleK K ω).A s j) ^ 2) ^ 2)) :=
  h.garch_cs_fin0 Finset.univ (fun s ω => Ytr E K s ω)
    (fun s ω => 16 * C ω * (∑ j ∈ Finset.univ.filter (· < s),
      (2 * (E.sampleK K ω).A s j) ^ 2) ^ 2)
    (fun s _ => meas_Ytr hK s)
    (fun s _ => (h.C_meas.const_mul 16).mul ((Finset.measurable_sum _ fun j _ =>
      ((meas_A hK s j).const_mul 2).pow_const 2).pow_const 2))
    (fun s _ => h.garch_burkholder_fin _ (fun j ω => 2 * (E.sampleK K ω).A s j)
      (fun j _ => (meas_A hK s j).const_mul 2))

/-- `E[((2/m) η'Kε)² | 𝓗]`: `η'Kε = ∑_t ε_{T+t+1} (Kε)_t` is a martingale-difference sum because
`(Kε)_t` is `𝒢_{T+t}`-measurable (causality, as in the proof of Proposition N.1). -/
theorem condLE_Rterm (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    CondLE P E.H (fun ω => Rterm E K ω ^ 2)
    (fun ω => √(C ω) * ∑ t : Fin E.m,
      √(16 * C ω * (∑ s : Fin T', (2 / (E.m : ℝ) * K ω t s) ^ 2) ^ 2)) :=
  h.garch_cs_fin E.T Finset.univ (fun t ω => Rcoef E K t ω)
    (fun t ω => 16 * C ω * (∑ s : Fin T', (2 / (E.m : ℝ) * K ω t s) ^ 2) ^ 2)
    (fun t _ => meas_Rcoef hK t)
    (fun t _ => (h.C_meas.const_mul 16).mul ((Finset.measurable_sum _ fun s _ =>
      ((hK.meas t s).const_mul _).pow_const 2).pow_const 2))
    (fun t _ => h.garch_burkholder_fin Finset.univ (fun s ω => 2 / (E.m : ℝ) * K ω t s)
      (fun s _ => (hK.meas t s).const_mul _))

theorem condLE_Z (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    CondLE P E.H (fun ω => (Z1 E K ω + Z2 E K ω) ^ 2)
    (fun ω => 2 * (√(C ω) * ∑ t : Fin E.m, √((2 / (E.m : ℝ) * g E K ω t) ^ 4))
      + 2 * (√(C ω) * ∑ s : Fin T', √((-(2 / (E.m : ℝ)) * ((K ω)ᵀ *ᵥ g E K ω) s) ^ 4))) :=
  CondLE.sq_add h.H_le
    (h.garch_cs_fin E.T Finset.univ (fun t ω => 2 / (E.m : ℝ) * g E K ω t)
      (fun t ω => (2 / (E.m : ℝ) * g E K ω t) ^ 4)
      (fun t _ => ((meas_g h hK t).const_mul _).mono (E.H_le_G _) le_rfl)
      (fun t _ => ((meas_g h hK t).const_mul _).pow_const 4) (fun _ _ _ _ => le_rfl))
    (h.garch_cs_fin0 Finset.univ (fun s ω => -(2 / (E.m : ℝ)) * ((K ω)ᵀ *ᵥ g E K ω) s)
      (fun s ω => (-(2 / (E.m : ℝ)) * ((K ω)ᵀ *ᵥ g E K ω) s) ^ 4)
      (fun s _ => ((meas_Ktg h hK s).const_mul _).mono (E.H_le_G _) le_rfl)
      (fun s _ => ((meas_Ktg h hK s).const_mul _).pow_const 4) (fun _ _ _ _ => le_rfl))
    (meas_Z1 h hK) (meas_Z2 h hK)
    (h.meas_C.sqrt.mul (Finset.measurable_sum _ fun t _ =>
      (h.meas_H (((meas_g h hK t).const_mul _).pow_const 4)).sqrt))
    (h.meas_C.sqrt.mul (Finset.measurable_sum _ fun s _ =>
      (h.meas_H (((meas_Ktg h hK s).const_mul _).pow_const 4)).sqrt))
    (fun ω => by positivity) (fun ω => by positivity)

theorem condLE_N (h : AssHet P E C sigLow) (hK : CausalKernel E K) :
    CondLE P E.H (fun ω => (Ncross E K ω + D1 E K ω) ^ 2)
    (fun ω => 2 * (√(C ω) * ∑ s : Fin T', √((2 * (E.sampleK K ω).w s * E.f s ω) ^ 4))
      + 2 * (max (C ω) 0 * ∑ s : Fin T', (E.sampleK K ω).w s ^ 2)) :=
  CondLE.sq_add h.H_le
    (h.garch_cs_fin0 Finset.univ (fun s ω => 2 * (E.sampleK K ω).w s * E.f s ω)
      (fun s ω => (2 * (E.sampleK K ω).w s * E.f s ω) ^ 4)
      (fun s _ => (((meas_w hK s).const_mul 2).mul (h.f_meas _)).mono (E.H_le_G _) le_rfl)
      (fun s _ => (((meas_w hK s).const_mul 2).mul (h.f_meas _)).pow_const 4)
      (fun _ _ _ _ => le_rfl))
    ((condLE_D1 h hK).mono (fun _ => le_rfl) (fun ω => mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (meas_Ncross h hK) (meas_D1 h hK)
    (h.meas_C.sqrt.mul (Finset.measurable_sum _ fun s _ =>
      (h.meas_H ((((meas_w hK s).const_mul 2).mul (h.f_meas _)).pow_const 4)).sqrt))
    ((h.meas_C.max measurable_const).mul (Finset.measurable_sum _ fun s _ =>
      (h.meas_H (meas_w hK s)).pow_const 2))
    (fun ω => by positivity)
    (fun ω => mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Cond

end RobustPieces

/-! ### Helpers for Theorem 1, case (a)

As in the proof of Theorem 1, case (a): without Assumption 5, the bounds of Lemma B.1 are
re-derived from `tr(A²) = o_p(1)`; the volatility-mixing condition (A.1) controls
`N − σ_ε² 𝓛̂` and `b − σ_ε²`. -/

section LLGa

/-- `∑_{i,j} w_i w_j c_ij ≤ B ∑ w_i²` if `c` is symmetric with row sums `∑_j |c_ij| ≤ B`. -/
lemma sum_mul_mul_le_of_symm {ι : Type*} (S : Finset ι) (w : ι → ℝ) (c : ι → ι → ℝ) (B : ℝ)
    (hc : ∀ i j, c i j = c j i) (hB : ∀ i ∈ S, ∑ j ∈ S, |c i j| ≤ B) :
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * c i j ≤ B * ∑ i ∈ S, w i ^ 2 := by
  have h1 : ∀ i j, w i * w j * c i j ≤ w i ^ 2 / 2 * |c i j| + w j ^ 2 / 2 * |c j i| := by
    intro i j
    rw [hc j i]
    have h0 := abs_nonneg (c i j)
    have h2 : w i * w j * c i j ≤ |w i * w j| * |c i j| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |w i * w j| ≤ w i ^ 2 / 2 + w j ^ 2 / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
    nlinarith
  calc ∑ i ∈ S, ∑ j ∈ S, w i * w j * c i j
      ≤ ∑ i ∈ S, ∑ j ∈ S, (w i ^ 2 / 2 * |c i j| + w j ^ 2 / 2 * |c j i|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = ∑ i ∈ S, w i ^ 2 / 2 * ∑ j ∈ S, |c i j| + ∑ j ∈ S, w j ^ 2 / 2 * ∑ i ∈ S, |c j i| := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ i ∈ S, w i ^ 2 / 2 * B + ∑ j ∈ S, w j ^ 2 / 2 * B := by
        gcongr with i hi j hj
        · exact hB i hi
        · exact hB j hj
    _ = B * ∑ i ∈ S, w i ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- `∫_A g Y = ∫_A g E[Y | 𝓗]` for an `𝓗`-event `A` and an `𝓗`-measurable `g` bounded on `A`. -/
lemma setIntegral_mul_condExp_H [IsFiniteMeasure P] {E : Experiment Ω} (hH : E.H ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[E.H] A) {g Y : Ω → ℝ} (hg : Measurable[E.H] g) {B : ℝ}
    (hgB : ∀ ω ∈ A, |g ω| ≤ B) (hY : Integrable Y P) :
    ∫ ω in A, g ω * Y ω ∂P = ∫ ω in A, g ω * (P[Y | E.H]) ω ∂P := by
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hg' : StronglyMeasurable[E.H] (A.indicator g) := (hg.indicator hA).stronglyMeasurable
  have hbd : ∀ᵐ ω ∂P, ‖A.indicator g ω‖ ≤ |B| := ae_of_all _ fun ω => by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs]
      exact (hgB ω h).trans (le_abs_self B)
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact abs_nonneg B
  have hgY : Integrable (A.indicator g * Y) P :=
    hY.bdd_mul (hg'.mono hH).aestronglyMeasurable hbd
  have e1 : ∀ Z : Ω → ℝ, ∫ ω in A, g ω * Z ω ∂P = ∫ ω, (A.indicator g * Z) ω ∂P := fun Z => by
    rw [← integral_indicator (hH _ hA)]
    congr 1
    ext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [e1, e1, ← integral_condExp hH]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg' hgY hY)

end LLGa

namespace VolMixing

variable {E : Experiment Ω} {C C' : Ω → ℝ} {sigEps sigLow : ℝ}

/-- (A.1) bound (proof of Theorem 1, case (a)): with `𝓗`-measurable weights `w_t`,
`E[(∑_t w_t (σ²_{t+1} − σ_ε²))² | 𝓗] ≤ C'_𝓗 ∑_t w_t²`. -/
theorem condLE_sum [IsFiniteMeasure P] (hv : VolMixing P E C C' sigEps)
    (h : AssHet P E C sigLow) (s : Finset ℕ) (w : ℕ → Ω → ℝ)
    (hw : ∀ t ∈ s, Measurable[E.H] (w t)) :
    CondLE P E.H (fun ω => (∑ t ∈ s, w t ω * (E.sig2 (t + 1) ω - sigEps)) ^ 2)
      (fun ω => max (C' ω) 0 * ∑ t ∈ s, w t ω ^ 2) := by
  have hF : Measurable[E.H] fun ω => max (C ω) 0 + ∑ t ∈ s, |w t ω| :=
    (h.C_meas.max measurable_const).add
      (Finset.measurable_sum _ fun t ht => continuous_abs.measurable.comp (hw t ht))
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hCK : ∀ ω ∈ A, C ω ≤ K := fun ω hω =>
    ((le_max_left _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hAK ω hω)
  have hwK : ∀ t ∈ s, ∀ ω ∈ A, |w t ω| ≤ K := fun t ht ω hω =>
    ((Finset.single_le_sum (f := fun t => |w t ω|)
      (fun _ _ => abs_nonneg _) ht).trans (le_add_of_nonneg_left (le_max_right _ _))).trans
      (hAK ω hω)
  have hA' : MeasurableSet A := h.H_le _ hA
  let Y : ℕ → ℕ → Ω → ℝ := fun i j => {ω | C ω ≤ (K : ℝ)}.indicator
    (fun ω => (E.sig2 (i + 1) ω - sigEps) * (E.sig2 (j + 1) ω - sigEps))
  let c : ℕ → ℕ → Ω → ℝ := fun i j => P[Y i j | E.H]
  have hYi : ∀ i j, Integrable (Y i j) P := fun i j => hv.integrable K i j
  have hYc : ∀ i j, c i j = c j i := fun i j => by
    have : Y i j = Y j i := by
      simp only [Y]
      congr 1
      ext ω
      ring
    simp only [c, this]
  have hwm : ∀ i ∈ s, Measurable (w i) := fun i hi => h.meas_H (hw i hi)
  have hww : ∀ i ∈ s, ∀ j ∈ s, ∀ ω ∈ A, |w i ω * w j ω| ≤ (K : ℝ) ^ 2 := by
    intro i hi j hj ω hω
    rw [abs_mul, sq]
    exact mul_le_mul (hwK i hi ω hω) (hwK j hj ω hω) (abs_nonneg _) hK0
  have hwwae : ∀ i ∈ s, ∀ j ∈ s, ∀ᵐ ω ∂(P.restrict A), ‖w i ω * w j ω‖ ≤ (K : ℝ) ^ 2 := by
    intro i hi j hj
    filter_upwards [ae_restrict_mem hA'] with ω hω
    rw [Real.norm_eq_abs]
    exact hww i hi j hj ω hω
  have hint : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun ω => w i ω * w j ω * Y i j ω) (P.restrict A) := fun i hi j hj =>
    (hYi i j).restrict.bdd_mul ((hwm i hi).mul (hwm j hj)).aestronglyMeasurable
      (hwwae i hi j hj)
  have hintc : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun ω => w i ω * w j ω * c i j ω) (P.restrict A) := fun i hi j hj =>
    integrable_condExp.restrict.bdd_mul ((hwm i hi).mul (hwm j hj)).aestronglyMeasurable
      (hwwae i hi j hj)
  have hsub : ∀ i ∈ s, ∀ j ∈ s, ∫ ω in A, w i ω * w j ω * Y i j ω ∂P
      = ∫ ω in A, w i ω * w j ω * c i j ω ∂P := fun i hi j hj =>
    setIntegral_mul_condExp_H h.H_le hA ((hw i hi).mul (hw j hj)) (hww i hi j hj) (hYi i j)
  have hpt : ∀ ω ∈ A, (∑ t ∈ s, w t ω * (E.sig2 (t + 1) ω - sigEps)) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, w i ω * w j ω * Y i j ω := by
    intro ω hω
    have hωI : ω ∈ {ω | C ω ≤ (K : ℝ)} := hCK ω hω
    simp only [Y, Set.indicator_of_mem hωI, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let G : Ω → ℝ := fun ω => ∑ i ∈ s, ∑ j ∈ s, w i ω * w j ω * c i j ω
  have hG : Integrable G (P.restrict A) :=
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hintc i hi j hj
  have hYs : Integrable (fun ω => ∑ i ∈ s, ∑ j ∈ s, w i ω * w j ω * Y i j ω) (P.restrict A) :=
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj
  have hae : ∀ᵐ ω ∂(P.restrict A), G ω ≤ max (C' ω) 0 * ∑ t ∈ s, w t ω ^ 2 := by
    have h1 : ∀ᵐ ω ∂P, ∀ i : ℕ, C ω ≤ (K : ℝ) →
        ∑' j : ℕ, ENNReal.ofReal |c i j ω| ≤ ENNReal.ofReal (C' ω) :=
      ae_all_iff.2 fun i => hv.bound K i
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hA'] with ω hω hωA
    refine sum_mul_mul_le_of_symm s (fun i => w i ω) (fun i j => c i j ω) _
      (fun i j => by rw [hYc]) fun i hi => ?_
    have h3 : ENNReal.ofReal (∑ j ∈ s, |c i j ω|) ≤ ENNReal.ofReal (C' ω) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      exact (sum_le_tsum s).trans (hω i (hCK ω hωA))
    rcases ENNReal.ofReal_le_ofReal_iff'.1 h3 with h4 | h4
    · exact h4.trans (le_max_left _ _)
    · exact h4.trans (le_max_right _ _)
  have hnn : 0 ≤ᵐ[P.restrict A] fun ω => ∑ i ∈ s, ∑ j ∈ s, w i ω * w j ω * Y i j ω := by
    filter_upwards [ae_restrict_mem hA'] with ω hω
    rw [Pi.zero_apply, ← hpt ω hω]
    exact sq_nonneg _
  calc ∫⁻ ω in A, ENNReal.ofReal ((∑ t ∈ s, w t ω * (E.sig2 (t + 1) ω - sigEps)) ^ 2) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ s, w i ω * w j ω * Y i j ω) ∂P :=
        setLIntegral_congr_fun hA' fun ω hω => by simp only [hpt ω hω]
    _ = ENNReal.ofReal (∫ ω in A, ∑ i ∈ s, ∑ j ∈ s, w i ω * w j ω * Y i j ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hYs hnn).symm
    _ = ENNReal.ofReal (∫ ω in A, G ω ∂P) := by
        congr 1
        rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj,
          integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hintc i hi j hj]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [integral_finsetSum _ fun j hj => hint i hi j hj,
          integral_finsetSum _ fun j hj => hintc i hi j hj]
        exact Finset.sum_congr rfl fun j hj => hsub i hi j hj
    _ ≤ ENNReal.ofReal (∫ ω in A, max (G ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hG hG.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω in A, ENNReal.ofReal (max (G ω) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hG.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (max (C' ω) 0 * ∑ t ∈ s, w t ω ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        exact ENNReal.ofReal_le_ofReal (max_le hω (by positivity))

/-- `condLE_sum` for `Fin`-indexed sums, with the time index shifted by `a`. -/
theorem condLE_sum_fin [IsFiniteMeasure P] (hv : VolMixing P E C C' sigEps)
    (h : AssHet P E C sigLow) (a : ℕ) {n : ℕ} (s : Finset (Fin n)) (w : Fin n → Ω → ℝ)
    (hw : ∀ i ∈ s, Measurable[E.H] (w i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, w i ω * (E.sig2 (a + i + 1) ω - sigEps)) ^ 2)
      (fun ω => max (C' ω) 0 * ∑ i ∈ s, w i ω ^ 2) := by
  let e : Fin n ↪ ℕ := Fin.valEmbedding.trans (addLeftEmbedding a)
  let w' : ℕ → Ω → ℝ := fun k ω => if hk : k - a < n then w ⟨k - a, hk⟩ ω else 0
  have key := hv.condLE_sum h (s.map e) w' (fun k hk => by
    rw [Finset.mem_map] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    simpa [w', e] using hw i hi)
  refine key.mono (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_) <;>
    simp [w', e, Finset.sum_map]

end VolMixing

namespace RobustPieces

variable {E : Experiment Ω}

/-- `N − σ_ε² 𝓛̂ = ∑_s w_s (σ_s² − σ_ε²)` (proof of Theorem 1, case (a)). -/
noncomputable def Nvol (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (sigEps : ℝ) (ω : Ω) : ℝ :=
  ∑ s : Fin T', (E.sampleK K ω).w s * (E.sig2 (0 + (s : ℕ) + 1) ω - sigEps)

/-- `m⁻¹ ∑_r (σ²_{T+r} − σ_ε²)`, equal to `b − σ_ε²` when `m ≥ 1` (proof of Theorem 1,
case (a)). -/
noncomputable def bvol (E : Experiment Ω) (sigEps : ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin E.m, ((E.m : ℝ)⁻¹) * (E.sig2 (E.T + (t : ℕ) + 1) ω - sigEps)

omit mΩ in
lemma Nvol_eq {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) (sigEps : ℝ) (ω : Ω) :
    Nvol E K sigEps ω = Nk E K ω - sigEps * (E.sampleK K ω).Lhat := by
  simp only [Nvol, Nk, Sample.Lhat_eq, zero_add, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

omit mΩ in
lemma bvol_eq (sigEps : ℝ) (hm : E.m ≠ 0) (ω : Ω) : bvol E sigEps ω = E.b ω - sigEps := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  simp only [bvol, Experiment.b, avgO, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end RobustPieces

/-- Lemma B.1 for a causal kernel `K`: under Assumption 2 and Assumption 5 for `K`,
`MSE_OOS ≥ b + N − o_p(1)` and `N̂ = N + q + o_p(1)`; the first is `= … + o_p(1)` if `f ≡ 0`.
`paper_lem_robust_pieces` is the instance `K = E.K`. -/
theorem robust_pieces_causal [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {T' : ℕ → ℕ}
    (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ) (hK : ∀ n, CausalKernel (E n) (K n))
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
    (hL : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Lhat))
    (hopA : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A))
    (hq : BigOP P (fun n ω => ((E n).sampleK (K n) ω).q)) :
    LiminfGeInProb P (fun n ω => ((E n).sampleK (K n) ω).mse)
      (fun n ω => (E n).b ω + RobustPieces.Nk (E n) (K n) ω) ∧
    LittleOP P (fun n ω => ((E n).sampleK (K n) ω).Nhat - RobustPieces.Nk (E n) (K n) ω
      - ((E n).sampleK (K n) ω).q) ∧
    ((∀ n t ω, (E n).f t ω = 0) →
      LittleOP P (fun n ω => ((E n).sampleK (K n) ω).mse - (E n).b ω
        - RobustPieces.Nk (E n) (K n) ω)) := by
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hsqC : BigOP P (fun n ω => √(C n ω)) := hC.sqrt
  have hAC : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A * |C n ω|
      * ((E n).sampleK (K n) ω).Lhat) :=
    (hopA.mul_bigOP hC.abs).mul_bigOP hL
  have hmC : LittleOP P (fun n ω => ((E n).m : ℝ)⁻¹ * |C n ω| * ((E n).sampleK (K n) ω).Lhat) :=
    (hminv.mul_bigOP hC.abs).mul_bigOP hL
  have hAq : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A * √(C n ω) * ((E n).sampleK (K n) ω).q) :=
    (hopA.mul_bigOP hsqC).mul_bigOP hq
  -- `E_OOS[ε²] − b = o_p(1)`
  have hnoise : LittleOP P (fun n ω => avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_noise (hA n)) (fun n => (hA n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hA n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    simp only [Pi.mul_apply]
    have : ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this, mul_comm]
  -- `∑ w_s (ε_s² − σ_s²) = o_p(1)`
  have hD1 : LittleOP P (fun n ω => RobustPieces.D1 (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_D1 (hA n) (hK n))
      (fun n => (hA n).C_meas.mul (Finset.measurable_sum _ fun s _ =>
        (RobustPieces.meas_w (hK n) s).pow_const 2))
      (fun n => RobustPieces.condLE_D1 (hA n) (hK n)) (LittleOP.of_abs_le hAC fun n ω => ?_)
    have h1 := ((E n).sampleK (K n) ω).sum_w_sq_le
    have h2 : 0 ≤ ∑ s, ((E n).sampleK (K n) ω).w s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    show |C n ω * ∑ s, ((E n).sampleK (K n) ω).w s ^ 2|
      ≤ |opNorm ((E n).sampleK (K n) ω).A * |C n ω| * ((E n).sampleK (K n) ω).Lhat|
    rw [abs_mul, abs_of_nonneg h2]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [abs_nonneg (C n ω)]
  -- `2 ∑_t ε_t Y_t = o_p(1)`
  have hO : LittleOP P (fun n ω => RobustPieces.Ooff (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_Ooff (hA n) (hK n))
      (fun n => RobustPieces.meas_UO (hA n) (hK n)) (fun n => RobustPieces.condLE_Ooff (hA n) (hK n))
      (LittleOP.of_abs_le (hAC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_O (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  -- `(2/m) η'Kε = o_p(1)`
  have hR : LittleOP P (fun n ω => RobustPieces.Rterm (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_Rterm (hA n) (hK n))
      (fun n => RobustPieces.meas_UR (hA n) (hK n)) (fun n => RobustPieces.condLE_Rterm (hA n) (hK n))
      (LittleOP.of_abs_le (hmC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_R (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  -- `𝓑̂ + (2/m) g'(η − Kε) ≥ −o_p(1)`
  have hBZ : LiminfGeInProb P (fun n ω => ((E n).sampleK (K n) ω).Bhat
      + (RobustPieces.Z1 (E n) (K n) ω + RobustPieces.Z2 (E n) (K n) ω)) (fun _ _ => 0) :=
    LiminfGeInProb.of_condLE_sq_scaled
      (V := fun n ω => 8 * ((((E n).m : ℝ)⁻¹ + opNorm ((E n).sampleK (K n) ω).A) * √(C n ω)))
      (fun n => (hA n).H_le)
      (fun n => (RobustPieces.meas_Z1 (hA n) (hK n)).add (RobustPieces.meas_Z2 (hA n) (hK n)))
      (fun n => RobustPieces.meas_Bhat (hA n) (hK n)) (fun n ω => (paper_dec _).2.1)
      (fun n => RobustPieces.meas_UZ (hA n) (hK n)) (fun n ω => by positivity)
      (fun n => RobustPieces.condLE_Z (hA n) (hK n))
      (fun n ω => ((E n).sampleK (K n) ω).bound_Z (RobustPieces.g (E n) (K n) ω) (C n ω))
      (((hminv.add hopA).mul_bigOP hsqC).const_mul 8)
  have hrest : LittleOP P (fun n ω =>
      (avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) - RobustPieces.Rterm (E n) (K n) ω
        + (RobustPieces.D1 (E n) (K n) ω + RobustPieces.Ooff (E n) (K n) ω)) :=
    (hnoise.sub hR).add (hD1.add hO)
  refine ⟨?_, ?_, ?_⟩
  · exact LiminfGeInProb.of_sub_eq (hBZ.add_littleOP hrest) fun n ω =>
      RobustPieces.mse_sub (E n) (K n) ω
  · -- `N̂ − N − q = o_p(1)`
    have hN : LittleOP P (fun n ω => RobustPieces.Ncross (E n) (K n) ω + RobustPieces.D1 (E n) (K n) ω) := by
      refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
        (fun n => (RobustPieces.meas_Ncross (hA n) (hK n)).add (RobustPieces.meas_D1 (hA n) (hK n)))
        (fun n => RobustPieces.meas_UN (hA n) (hK n)) (fun n => RobustPieces.condLE_N (hA n) (hK n))
        (LittleOP.of_abs_le ((hAq.const_mul 8).add (hAC.const_mul 2)) fun n ω => ?_)
      rw [abs_of_nonneg (by positivity)]
      refine (((E n).sampleK (K n) ω).bound_N (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
      simp only [Pi.add_apply]
      ring
    exact LittleOP.of_abs_le hN fun n ω =>
      le_of_eq (congrArg abs (RobustPieces.Nhat_sub (E n) (K n) ω))
  · intro hf
    refine LittleOP.of_abs_le hrest fun n ω => le_of_eq (congrArg abs ?_)
    have h1 := RobustPieces.mse_sub (E n) (K n) ω
    rw [RobustPieces.Bhat_eq_zero (hf n) ω, RobustPieces.Z_eq_zero (hf n) ω] at h1
    linarith

/-- Theorem 1, case (a), for a causal kernel `K`: under Assumption 1 and Assumption 3 for `K`,
with `𝓛̂/m = o_p(1)`, `liminf MSE_OOS/(1+𝓛̂) ≥ σ_ε²` in probability, with
equality up to `o_p(1)` if `f ≡ 0`. `paper_llg1_case_a` is the instance `K = E.K`. -/
theorem llg1_case_a_causal [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {T' : ℕ → ℕ}
    (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ) (hK : ∀ n, CausalKernel (E n) (K n))
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, Ass1 P (E n) (C n) sigLow sigEps) (hC : BigOP P C)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (htrA : LittleOP P (fun n ω => (((E n).sampleK (K n) ω).A * ((E n).sampleK (K n) ω).A).trace))
    (hLm : LittleOP P (fun n ω => ((E n).m : ℝ)⁻¹ * ((E n).sampleK (K n) ω).Lhat)) :
    LiminfGeInProb P (fun n ω => ((E n).sampleK (K n) ω).mse / (1 + ((E n).sampleK (K n) ω).Lhat))
      (fun _ _ => sigEps) ∧
    ((∀ n t ω, (E n).f t ω = 0) →
      LittleOP P (fun n ω => ((E n).sampleK (K n) ω).mse / (1 + ((E n).sampleK (K n) ω).Lhat)
        - sigEps)) := by
  have hH : ∀ n, AssHet P (E n) (C n) sigLow := fun n => (hA n).toAssHet
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hsqC : BigOP P (fun n ω => √(C n ω)) := hC.sqrt
  -- the three facts of the proof of Theorem 1, case (a)
  have hopA : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A) :=
    LittleOP.of_sq_le htrA fun n ω =>
      ((E n).sampleK (K n) ω).opNorm_sq_le_trace.trans (le_abs_self _)
  have htC : LittleOP P (fun n ω => (((E n).sampleK (K n) ω).A * ((E n).sampleK (K n) ω).A).trace * |C n ω|) :=
    htrA.mul_bigOP hC.abs
  have hmC : LittleOP P (fun n ω => ((E n).m : ℝ)⁻¹ * ((E n).sampleK (K n) ω).Lhat * |C n ω|) :=
    hLm.mul_bigOP hC.abs
  -- `E_OOS[ε²] − b = o_p(1)`
  have hnoise : LittleOP P (fun n ω => avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
      (fun n => RobustPieces.meas_noise (hH n)) (fun n => (hH n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hH n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    simp only [Pi.mul_apply]
    have : ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this, mul_comm]
  -- `∑ w_s (ε_s² − σ_s²) = o_p(1)`, from `∑ w_s² ≤ tr(A²)`
  have hD1 : LittleOP P (fun n ω => RobustPieces.D1 (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le) (fun n => RobustPieces.meas_D1 (hH n) (hK n))
      (fun n => (hH n).C_meas.mul (Finset.measurable_sum _ fun s _ =>
        (RobustPieces.meas_w (hK n) s).pow_const 2))
      (fun n => RobustPieces.condLE_D1 (hH n) (hK n)) (LittleOP.of_abs_le htC fun n ω => ?_)
    have h1 := ((E n).sampleK (K n) ω).sum_w_sq_le_trace
    have h2 : 0 ≤ ∑ s, ((E n).sampleK (K n) ω).w s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    show abs (C n ω * ∑ s, ((E n).sampleK (K n) ω).w s ^ 2)
      ≤ abs ((((E n).sampleK (K n) ω).A * ((E n).sampleK (K n) ω).A).trace * abs (C n ω))
    rw [abs_mul, abs_of_nonneg h2]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [abs_nonneg (C n ω)]
  -- `2 ∑_t ε_t Y_t = o_p(1)`, from `‖A‖_F² = tr(A²)`
  have hO : LittleOP P (fun n ω => RobustPieces.Ooff (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le) (fun n => RobustPieces.meas_Ooff (hH n) (hK n))
      (fun n => RobustPieces.meas_UO (hH n) (hK n)) (fun n => RobustPieces.condLE_Ooff (hH n) (hK n))
      (LittleOP.of_abs_le (htC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_O_frob (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    rw [← Sample.trace_A_sq]
    ring
  -- `(2/m) η'Kε = o_p(1)`, from `𝓛̂/m = o_p(1)`
  have hR : LittleOP P (fun n ω => RobustPieces.Rterm (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le) (fun n => RobustPieces.meas_Rterm (hH n) (hK n))
      (fun n => RobustPieces.meas_UR (hH n) (hK n)) (fun n => RobustPieces.condLE_Rterm (hH n) (hK n))
      (LittleOP.of_abs_le (hmC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_R (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  -- `𝓑̂ + (2/m) g'(η − Kε) ≥ −o_p(1)`, from `‖A‖_op = o_p(1)`
  have hBZ : LiminfGeInProb P (fun n ω => ((E n).sampleK (K n) ω).Bhat
      + (RobustPieces.Z1 (E n) (K n) ω + RobustPieces.Z2 (E n) (K n) ω)) (fun _ _ => 0) :=
    LiminfGeInProb.of_condLE_sq_scaled
      (V := fun n ω => 8 * ((((E n).m : ℝ)⁻¹ + opNorm ((E n).sampleK (K n) ω).A) * √(C n ω)))
      (fun n => (hH n).H_le)
      (fun n => (RobustPieces.meas_Z1 (hH n) (hK n)).add (RobustPieces.meas_Z2 (hH n) (hK n)))
      (fun n => RobustPieces.meas_Bhat (hH n) (hK n)) (fun n ω => (paper_dec _).2.1)
      (fun n => RobustPieces.meas_UZ (hH n) (hK n)) (fun n ω => by positivity)
      (fun n => RobustPieces.condLE_Z (hH n) (hK n))
      (fun n ω => ((E n).sampleK (K n) ω).bound_Z (RobustPieces.g (E n) (K n) ω) (C n ω))
      (((hminv.add hopA).mul_bigOP hsqC).const_mul 8)
  have hrest : LittleOP P (fun n ω =>
      (avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) - RobustPieces.Rterm (E n) (K n) ω
        + (RobustPieces.D1 (E n) (K n) ω + RobustPieces.Ooff (E n) (K n) ω)) :=
    (hnoise.sub hR).add (hD1.add hO)
  -- `N − σ_ε² 𝓛̂ = o_p(1)`
  have hNvol : LittleOP P (fun n ω => RobustPieces.Nvol (E n) (K n) sigEps ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
      (fun n => Finset.measurable_sum _ fun s _ =>
        ((hH n).meas_H (RobustPieces.meas_w (hK n) s)).mul (((hH n).meas_sig2 _).sub_const _))
      (fun n => ((hmix n).C'_meas.max measurable_const).mul (Finset.measurable_sum _ fun s _ =>
        (RobustPieces.meas_w (hK n) s).pow_const 2))
      (fun n => (hmix n).condLE_sum_fin (hH n) 0 Finset.univ (fun s ω => ((E n).sampleK (K n) ω).w s)
        (fun s _ => RobustPieces.meas_w (hK n) s))
      (LittleOP.of_abs_le (htrA.mul_bigOP hC'.abs) fun n ω => ?_)
    have h1 := ((E n).sampleK (K n) ω).sum_w_sq_le_trace
    have h2 : 0 ≤ ∑ s, ((E n).sampleK (K n) ω).w s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : max (C' n ω) 0 ≤ |C' n ω| := max_le (le_abs_self _) (abs_nonneg _)
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) h2)]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [abs_nonneg (C' n ω), le_max_right (C' n ω) 0]
  -- `b − σ_ε² = o_p(1)`
  have hbvol : LittleOP P (fun n ω => (E n).b ω - sigEps) := by
    have h0 : LittleOP P (fun n ω => RobustPieces.bvol (E n) sigEps ω) := by
      refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
        (fun n => Finset.measurable_sum _ fun t _ =>
          measurable_const.mul (((hH n).meas_sig2 _).sub_const _))
        (fun n => ((hmix n).C'_meas.max measurable_const).mul measurable_const)
        (fun n => (hmix n).condLE_sum_fin (hH n) (E n).T Finset.univ
          (fun _ _ => ((E n).m : ℝ)⁻¹) (fun _ _ => measurable_const))
        (LittleOP.of_abs_le (hminv.mul_bigOP hC'.abs) fun n ω => ?_)
      have : ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
    exact RobustPieces.bvol_eq sigEps (by omega) ω
  have hvol := hNvol.add hbvol
  have hD : ∀ n ω, 1 ≤ 1 + ((E n).sampleK (K n) ω).Lhat := fun n ω => by
    linarith [((E n).sampleK (K n) ω).Lhat_nonneg]
  -- `MSE_OOS − σ_ε²(1 + 𝓛̂) = (MSE_OOS − b − N) + (N − σ_ε² 𝓛̂) + (b − σ_ε²)`
  have hid : ∀ n ω, ((E n).sampleK (K n) ω).mse - sigEps * (1 + ((E n).sampleK (K n) ω).Lhat)
      = (((E n).sampleK (K n) ω).Bhat + (RobustPieces.Z1 (E n) (K n) ω + RobustPieces.Z2 (E n) (K n) ω)
        + ((avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) - RobustPieces.Rterm (E n) (K n) ω
          + (RobustPieces.D1 (E n) (K n) ω + RobustPieces.Ooff (E n) (K n) ω)))
        + (RobustPieces.Nvol (E n) (K n) sigEps ω + ((E n).b ω - sigEps)) := fun n ω => by
    have h1 := RobustPieces.mse_sub (E n) (K n) ω
    have h2 := RobustPieces.Nvol_eq (E := E n) (K n) sigEps ω
    linarith
  have hdiv : ∀ n ω, ((E n).sampleK (K n) ω).mse / (1 + ((E n).sampleK (K n) ω).Lhat) - sigEps
      = (((E n).sampleK (K n) ω).mse - sigEps * (1 + ((E n).sampleK (K n) ω).Lhat))
        / (1 + ((E n).sampleK (K n) ω).Lhat) := fun n ω => by
    have h0 : (1 + ((E n).sampleK (K n) ω).Lhat) ≠ 0 := (lt_of_lt_of_le one_pos (hD n ω)).ne'
    field_simp
  refine ⟨?_, ?_⟩
  · refine LiminfGeInProb.of_sub_eq
      (((hBZ.add_littleOP hrest).add_littleOP hvol).div_of_one_le hD) fun n ω => ?_
    rw [hdiv, hid]
    rfl
  · intro hf
    refine LittleOP.of_abs_le (hrest.add hvol) fun n ω => ?_
    rw [hdiv, hid, RobustPieces.Bhat_eq_zero (hf n) ω, RobustPieces.Z_eq_zero (hf n) ω,
      abs_div, abs_of_pos (lt_of_lt_of_le one_pos (hD n ω))]
    refine (div_le_self (abs_nonneg _) (hD n ω)).trans (le_of_eq ?_)
    simp only [Pi.add_apply, zero_add]

/-- Lemma B.1: under Assumption 2 and Assumption 5, as `T_OOS → ∞`,
`MSE_OOS ≥ b + N − o_p(1)` and `N̂ = N + q + o_p(1)`; the first is `= … + o_p(1)` if `f ≡ 0`. -/
theorem paper_lem_robust_pieces [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (hreg : HetReg P E) :
    LiminfGeInProb P (fun n ω => ((E n).sample ω).mse) (fun n ω => (E n).b ω + (E n).N ω) ∧
    LittleOP P (fun n ω => ((E n).sample ω).Nhat - (E n).N ω - ((E n).sample ω).q) ∧
    ((∀ n t ω, (E n).f t ω = 0) →
      LittleOP P (fun n ω => ((E n).sample ω).mse - (E n).b ω - (E n).N ω)) := by
  exact robust_pieces_causal E (fun n => (E n).K) (fun n => (hA n).causalKernel) C sigLow hm hA
    hC hreg.Lhat hreg.opA hreg.q

/-- Theorem 1, case (a): under Assumption 1 and Assumption 3, as `T_OOS → ∞` with
`T/T_OOS = O(1)`, `liminf MSE_OOS/(1+𝓛̂) ≥ σ_ε²` in probability, with equality up to `o_p(1)`
if `f ≡ 0`. -/
theorem paper_llg1_case_a [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hratio : BigO1 (fun n => ((E n).T : ℝ) / (E n).m))
    (hA : ∀ n, Ass1 P (E n) (C n) sigLow sigEps) (hC : BigOP P C)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (htrA : LittleOP P (fun n ω => (((E n).sample ω).A * ((E n).sample ω).A).trace)) :
    LiminfGeInProb P (fun n ω => ((E n).sample ω).mse / (1 + ((E n).sample ω).Lhat))
      (fun _ _ => sigEps) ∧
    ((∀ n t ω, (E n).f t ω = 0) →
      LittleOP P (fun n ω => ((E n).sample ω).mse / (1 + ((E n).sample ω).Lhat) - sigEps)) := by
  have hH : ∀ n, AssHet P (E n) (C n) sigLow := fun n => (hA n).toAssHet
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hLm : LittleOP P (fun n ω => ((E n).m : ℝ)⁻¹ * ((E n).sample ω).Lhat) := by
    refine LittleOP.of_sq_le ((hminv.mul_bigOP htrA.bigOP).mul_bigOP
      (BigOP.of_bigO1 hratio)) fun n ω => ?_
    have h1 := ((E n).sample ω).Lhat_sq_le
    have h2 := ((E n).sample ω).trace_A_sq_nonneg
    have h3 : (0 : ℝ) ≤ ((E n).m : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.mul_apply]
    calc (((E n).m : ℝ)⁻¹ * ((E n).sample ω).Lhat) ^ 2
        = ((E n).m : ℝ)⁻¹ ^ 2 * ((E n).sample ω).Lhat ^ 2 := by ring
      _ ≤ ((E n).m : ℝ)⁻¹ ^ 2 * (((E n).T : ℝ) * (((E n).sample ω).A * ((E n).sample ω).A).trace) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((E n).m : ℝ)⁻¹ * (((E n).sample ω).A * ((E n).sample ω).A).trace
            * (((E n).T : ℝ) / (E n).m) := by ring
  exact llg1_case_a_causal E (fun n => (E n).K) (fun n => (hH n).causalKernel) C C' sigLow
    sigEps hm hA hC hmix hC' htrA hLm

/-! ### Helpers for Theorem 2, case (a) -/

section RobustLLG

open Matrix

/-- The bound on `E[(∑_s ε_s Y_s)² | 𝓗]` in terms of `‖A − W‖_F²` only: `Y_s` uses only the
strictly lower off-diagonal entries of `A` (proof of Theorem 2, case (a)). -/
lemma Sample.bound_O_off {T m : ℕ} (x : Sample T m) (c : ℝ) :
    √c * ∑ s, √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2)
      ≤ 16 * |c| * frobSq (x.A - Matrix.diagonal x.w) := by
  have hS : ∀ s, ∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2
      ≤ 4 * ∑ j, (x.A - Matrix.diagonal x.w) s j ^ 2 := by
    intro s
    calc ∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2
        = ∑ j ∈ Finset.univ.filter (· < s), (2 * (x.A - Matrix.diagonal x.w) s j) ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            have hjs : s ≠ j := (ne_of_lt (Finset.mem_filter.1 hj).2).symm
            rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hjs, sub_zero]
      _ ≤ ∑ j, (2 * (x.A - Matrix.diagonal x.w) s j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      _ = 4 * ∑ j, (x.A - Matrix.diagonal x.w) s j ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  calc √c * ∑ s, √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2)
      = ∑ s, √c * √(16 * c * (∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2) ^ 2) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ s, 4 * |c| * ∑ j ∈ Finset.univ.filter (· < s), (2 * x.A s j) ^ 2 :=
        Finset.sum_le_sum fun s _ =>
          sqrt_mul_sqrt_burk c _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ s, 4 * |c| * (4 * ∑ j, (x.A - Matrix.diagonal x.w) s j ^ 2) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hS s) (by positivity)
    _ = 16 * |c| * frobSq (x.A - Matrix.diagonal x.w) := by
        rw [frobSq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring

/-- `b = E_OOS[σ²] ≥ σ̲²` when the evaluation sample is nonempty. -/
lemma AssHet.sigLow_le_b {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHet P E C sigLow) (hm : E.m ≠ 0) (ω : Ω) : sigLow ≤ E.b ω := by
  have hm0 : (0 : ℝ) < E.m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  rw [Experiment.b, avgO, le_div_iff₀ hm0]
  have := Finset.sum_le_sum (s := Finset.univ)
    fun (t : Fin E.m) _ => h.sig2_low (E.T + (t : ℕ)) ω
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this

/-- `X = o_p(1)` if `|X| ≤ |Y|` off events `B n` with `P(B n) → 0` and `Y = o_p(1)`. -/
lemma LittleOP.of_abs_le_off {X Y : ℕ → Ω → ℝ} {B : ℕ → Set Ω} (hY : LittleOP P Y)
    (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ n ω, ω ∉ B n → |X n ω| ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  have h' := (hY ε hε).add hB
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
    fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hb : ω ∈ B n
  · exact Or.inr hb
  · exact Or.inl (le_trans hω (h n ω hb))

/-- If `X − Y = o_p(1)` and eventually `Y ≥ c > 0`, then `P(X < c/2) → 0`. -/
lemma tendsto_measure_lt_half {X Y : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (h : LittleOP P (fun n ω => X n ω - Y n ω)) (hY : ∀ᶠ n in atTop, ∀ ω, c ≤ Y n ω) :
    Tendsto (fun n => P {ω | X n ω < c / 2}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h (c / 2) (half_pos hc))
    (Eventually.of_forall fun _ => zero_le) (hY.mono fun n hn => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := hn ω
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

/-- The deterministic step of the proof of Theorem 2(ii), case (a):
on the event where the four `o_p(1)` errors are below `η ≤ σ̲²/2`,
`(R²_OOS + 𝓛̂_rob)/(1 + κ𝓛̂) ≤ R̃²_* + 10η/σ̲²`. -/
lemma robust_bound_det {a b D mse Nhat N q k s η : ℝ} (ha : 0 ≤ a) (hb : s ≤ b) (hs : 0 < s)
    (hk : 0 ≤ k) (hη : 0 < η) (hηs : η ≤ s / 2)
    (h1 : |D - a - b| < η) (h2 : b + N - η ≤ mse) (h3 : |Nhat - N - q| < η)
    (h4 : q - η ≤ k * a) :
    (1 - mse / D + Nhat / D) / (1 + k) ≤ a / (a + b) + 10 * η / s := by
  have h1' := abs_lt.1 h1
  have h3' := abs_lt.1 h3
  have hD : s / 2 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hab : 0 < a + b := by linarith
  have hK : 0 < 1 + k := by linarith
  have hQ : D - mse + Nhat ≤ a * (1 + k) + 4 * η := by
    have : a * (1 + k) = a + k * a := by ring
    rw [this]
    linarith
  have e1 : 1 - mse / D + Nhat / D = (D - mse + Nhat) / D := by
    field_simp
  -- `Q/(D(1+κ𝓛̂)) ≤ a/D + 4η/D`
  have s1 : (D - mse + Nhat) / D / (1 + k) ≤ a / D + 4 * η / D := by
    rw [div_div, div_le_iff₀ (mul_pos hD0 hK)]
    have : (a / D + 4 * η / D) * (D * (1 + k)) = a * (1 + k) + 4 * η * (1 + k) := by
      field_simp
    rw [this]
    nlinarith
  -- `4η/D ≤ 8η/σ̲²`
  have s2 : 4 * η / D ≤ 8 * η / s := by
    rw [div_le_div_iff₀ hD0 hs]
    nlinarith
  -- `a/D ≤ a/(a+b) + η/D`
  have s3 : a / D ≤ a / (a + b) + η / D := by
    have key : a * (a + b - D) ≤ (a + b) * η := by
      have := mul_le_mul_of_nonneg_left (show a + b - D ≤ η by linarith) ha
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ b by linarith) hη.le]
    rw [div_add_div _ _ hab.ne' hD0.ne', div_le_div_iff₀ hD0 (mul_pos hab hD0)]
    nlinarith [mul_le_mul_of_nonneg_right key hD0.le]
  have s4 : η / D ≤ 2 * η / s := by
    rw [div_le_div_iff₀ hD0 hs]
    nlinarith
  have e2 : 10 * η / s = 2 * η / s + 8 * η / s := by ring
  rw [e1, e2]
  linarith

end RobustLLG

/-- Theorem 2(i), case (a), for a causal kernel `K`.
`paper_thm_robust_llg_case_a_i` is the instance `K = E.K`. -/
theorem robust_llg_case_a_i_causal [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {T' : ℕ → ℕ}
    (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ) (hK : ∀ n, CausalKernel (E n) (K n))
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
    (hf : ∀ n t ω, (E n).f t ω = 0)
    (hL : LittleOP P (fun n ω => ((E n).sampleK (K n) ω).Lhat / (E n).m))
    (hoff : LittleOP P (fun n ω =>
      frobSq (((E n).sampleK (K n) ω).A - Matrix.diagonal ((E n).sampleK (K n) ω).w))) :
    LittleOP P (fun n ω => ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob) := by
  have hsig : 0 < sigLow := (hA 0).sigLow_pos
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  -- `E_OOS[ε²] − b = o_p(1)`
  have hnoise : LittleOP P (fun n ω => avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_noise (hA n)) (fun n => (hA n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hA n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    simp only [Pi.mul_apply]
    have : ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this, mul_comm]
  -- `(2/m) η'Kε = o_p(1)`, from `𝓛̂/m = o_p(1)` (B.23)
  have hR : LittleOP P (fun n ω => RobustPieces.Rterm (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_Rterm (hA n) (hK n))
      (fun n => RobustPieces.meas_UR (hA n) (hK n)) (fun n => RobustPieces.condLE_Rterm (hA n) (hK n))
      (LittleOP.of_abs_le ((hL.mul_bigOP hC.abs).const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_R (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    simp only [Pi.mul_apply]
    ring
  -- `ε'(A − W)ε = 2 ∑_t ε_t Y_t = o_p(1)`, from `‖A − W‖_F² = o_p(1)` (B.23)
  have hO : LittleOP P (fun n ω => RobustPieces.Ooff (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_Ooff (hA n) (hK n))
      (fun n => RobustPieces.meas_UO (hA n) (hK n)) (fun n => RobustPieces.condLE_Ooff (hA n) (hK n))
      (LittleOP.of_abs_le ((hoff.mul_bigOP hC.abs).const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_O_off (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    simp only [Pi.mul_apply]
    ring
  -- under `f ≡ 0`, `D = E_OOS[ε²]`, so `P(D < σ̲²/2) → 0`
  have hDe : ∀ n ω, ((E n).sampleK (K n) ω).D = avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) :=
    fun n ω => by simp [Sample.D, Sample.yO, Experiment.sampleK, hf]
  have hDlow : Tendsto (fun n => P {ω | ((E n).sampleK (K n) ω).D < sigLow / 2}) atTop (𝓝 0) :=
    tendsto_measure_lt_half hsig (LittleOP.of_abs_le hnoise fun n ω => by rw [hDe])
      ((hm.eventually_ge_atTop 1).mono fun n hn ω => (hA n).sigLow_le_b (by omega) ω)
  -- `Q = D − MSE_OOS + N̂ = (2/m) η'Kε − ε'(A − W)ε` ((B.21), f ≡ 0)
  have hQ : ∀ n ω, ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).mse + ((E n).sampleK (K n) ω).Nhat
      = RobustPieces.Rterm (E n) (K n) ω - RobustPieces.Ooff (E n) (K n) ω := fun n ω => by
    have h1 := RobustPieces.mse_sub (E n) (K n) ω
    have h2 := RobustPieces.Nhat_sub (E n) (K n) ω
    rw [RobustPieces.Bhat_eq_zero (hf n) ω, RobustPieces.Z_eq_zero (hf n) ω] at h1
    have hq : ((E n).sampleK (K n) ω).q = 0 := by simp [Sample.q, Experiment.sampleK, hf]
    have hN : RobustPieces.Ncross (E n) (K n) ω = 0 := by simp [RobustPieces.Ncross, hf]
    rw [hq, hN] at h2
    rw [hDe]
    linarith
  refine LittleOP.of_abs_le_off (B := fun n => {ω | ((E n).sampleK (K n) ω).D < sigLow / 2})
    ((hR.sub hO).const_mul (2 / sigLow)) hDlow fun n ω hω => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  have hD0 : 0 < ((E n).sampleK (K n) ω).D := lt_of_lt_of_le (half_pos hsig) hω
  have e : ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob
      = (RobustPieces.Rterm (E n) (K n) ω - RobustPieces.Ooff (E n) (K n) ω) / ((E n).sampleK (K n) ω).D := by
    rw [← hQ, Sample.R2, Sample.Lrob]
    field_simp
  rw [e, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  simp only [Pi.sub_apply, abs_mul, abs_of_pos (div_pos two_pos hsig)]
  have h2 : 2 / sigLow * (sigLow / 2) = 1 := by field_simp
  nlinarith [abs_nonneg (RobustPieces.Rterm (E n) (K n) ω - RobustPieces.Ooff (E n) (K n) ω),
    mul_le_mul_of_nonneg_left hω (mul_nonneg (div_pos two_pos hsig).le
      (abs_nonneg (RobustPieces.Rterm (E n) (K n) ω - RobustPieces.Ooff (E n) (K n) ω)))]

/-- Theorem 2(ii), case (a), for a causal kernel `K`.
`paper_thm_robust_llg_case_a_ii` is the instance `K = E.K`. -/
theorem robust_llg_case_a_ii_causal [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {T' : ℕ → ℕ}
    (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ) (hK : ∀ n, CausalKernel (E n) (K n))
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
    (hL : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Lhat))
    (hopA : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A))
    (hq : BigOP P (fun n ω => ((E n).sampleK (K n) ω).q))
    (ha : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a))
    (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (hkappa : LiminfGeInProb P
      (fun n ω => κ n * ((E n).sampleK (K n) ω).Lhat * ((E n).sampleK (K n) ω).a)
      (fun n ω => ((E n).sampleK (K n) ω).q)) :
    LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
      (fun n ω => (((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob)
        / (1 + κ n * ((E n).sampleK (K n) ω).Lhat)) := by
  have hsig : 0 < sigLow := (hA 0).sigLow_pos
  obtain ⟨hmse, hNhat, -⟩ := robust_pieces_causal E K hK C sigLow hm hA hC hL hopA hq
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  -- `E_OOS[ε²] − b = o_p(1)`
  have hnoise : LittleOP P (fun n ω => avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_noise (hA n)) (fun n => (hA n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hA n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    simp only [Pi.mul_apply]
    have : ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this, mul_comm]
  -- `2 E_OOS[fε] = o_p(1)`: its conditional second moment is `≤ 4 C^{1/2} a/m`
  have hfe : LittleOP P (fun n ω => ∑ t : Fin (E n).m,
      (E n).eps ((E n).T + t + 1) ω * (2 / ((E n).m : ℝ) * (E n).f ((E n).T + t) ω)) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => Finset.measurable_sum _ fun t _ => ((hA n).eps_meas _).mul
        ((hA n).meas_H (((hA n).f_meas _).const_mul _)))
      (fun n => (hA n).C_meas.sqrt.mul (Finset.measurable_sum _ fun t _ =>
        ((((hA n).f_meas _).const_mul _).pow_const 4).sqrt))
      (fun n => (hA n).garch_cs_fin (E n).T Finset.univ
        (fun t ω => 2 / ((E n).m : ℝ) * (E n).f ((E n).T + t) ω)
        (fun t ω => (2 / ((E n).m : ℝ) * (E n).f ((E n).T + t) ω) ^ 4)
        (fun t _ => (((hA n).f_meas _).const_mul _).mono ((E n).H_le_G _) le_rfl)
        (fun t _ => (((hA n).f_meas _).const_mul _).pow_const 4) (fun _ _ _ _ => le_rfl))
      (LittleOP.of_abs_le ((hminv.mul_bigOP (hC.sqrt.mul ha)).const_mul 4)
        fun n ω => le_of_eq (congrArg abs ?_))
    simp only [sqrt_pow_four, Pi.mul_apply, Sample.a, avgO, Experiment.sampleK]
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  -- `D = a + b + o_p(1)`
  have he1 : LittleOP P (fun n ω =>
      ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).a - (E n).b ω) := by
    refine LittleOP.of_abs_le (hfe.add hnoise) fun n ω => le_of_eq (congrArg abs ?_)
    simp only [Pi.add_apply, Sample.D, Sample.a, Sample.yO, Pi.add_apply, avgO,
      Experiment.sampleK]
    have : (∑ t : Fin (E n).m, ((E n).f ((E n).T + t) ω + (E n).eps ((E n).T + t + 1) ω) ^ 2)
        / ((E n).m : ℝ)
        = (∑ t : Fin (E n).m, (E n).f ((E n).T + t) ω ^ 2) / ((E n).m : ℝ)
          + ∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω
              * (2 / ((E n).m : ℝ) * (E n).f ((E n).T + t) ω)
          + (∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω ^ 2) / ((E n).m : ℝ) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this]
    ring
  intro δ hδ
  set η := min (sigLow / 2) (δ * sigLow / 20) with hηdef
  have hη : 0 < η := lt_min (half_pos hsig) (by positivity)
  have hηs : η ≤ sigLow / 2 := min_le_left _ _
  have hηδ : 10 * η / sigLow ≤ δ / 2 := by
    rw [div_le_iff₀ hsig]
    have := min_le_right (sigLow / 2) (δ * sigLow / 20)
    linarith
  have hsum := (((he1 η hη).add (hmse η hη)).add (hNhat η hη)).add (hkappa η hη)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ((hm.eventually_ge_atTop 1).mono fun n hn => ?_)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  intro ω hω
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hc hω
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have ha : 0 ≤ ((E n).sampleK (K n) ω).a :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hk : 0 ≤ κ n * ((E n).sampleK (K n) ω).Lhat :=
    mul_nonneg (hκ n) ((E n).sampleK (K n) ω).Lhat_nonneg
  have key := robust_bound_det ha ((hA n).sigLow_le_b (by omega) ω) hsig hk hη hηs c1 c2 c3 c4
  have e : (E n).Rstar2 ω = ((E n).sampleK (K n) ω).a / (((E n).sampleK (K n) ω).a + (E n).b ω) := rfl
  have e' : ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob
      = 1 - ((E n).sampleK (K n) ω).mse / ((E n).sampleK (K n) ω).D
        + ((E n).sampleK (K n) ω).Nhat / ((E n).sampleK (K n) ω).D := rfl
  rw [e, e'] at hω
  linarith

/-- Theorem 2, case (a), part (i): under Assumption 2, as `T_OOS → ∞`, if `f ≡ 0`,
`𝓛̂/T_OOS = o_p(1)` and `‖A − W‖_F² = o_p(1)` (33), then `R²_OOS + 𝓛̂_rob = o_p(1)`. -/
theorem paper_thm_robust_llg_case_a_i [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
    (hf : ∀ n t ω, (E n).f t ω = 0)
    (hL : LittleOP P (fun n ω => ((E n).sample ω).Lhat / (E n).m))
    (hoff : LittleOP P (fun n ω =>
      frobSq (((E n).sample ω).A - Matrix.diagonal ((E n).sample ω).w))) :
    LittleOP P (fun n ω => ((E n).sample ω).R2 + ((E n).sample ω).Lrob) := by
  exact robust_llg_case_a_i_causal E (fun n => (E n).K) (fun n => (hA n).causalKernel) C sigLow hm hA
    hC hf hL hoff

/-- Theorem 2, case (a), part (ii): under Assumption 2 and Assumption 5, as `T_OOS → ∞`, if
`κ_n ≥ 0` and `∑ w_s f_{s-1}² ≤ κ_n 𝓛̂ E_OOS[f²] + o_p(1)` (35), then
`R̃²_* ≥ (R²_OOS + 𝓛̂_rob)/(1 + κ_n 𝓛̂) − o_p(1)` (36). Stated for a sequence `κ_n ≥ 0`; the
paper's constant `κ` is the case `κ_n ≡ κ`. -/
theorem paper_thm_robust_llg_case_a_ii [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (hreg : HetReg P E)
    (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (hkappa : LiminfGeInProb P
      (fun n ω => κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a)
      (fun n ω => ((E n).sample ω).q)) :
    LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
      (fun n ω => (((E n).sample ω).R2 + ((E n).sample ω).Lrob)
        / (1 + κ n * ((E n).sample ω).Lhat)) := by
  exact robust_llg_case_a_ii_causal E (fun n => (E n).K) (fun n => (hA n).causalKernel) C sigLow hm
    hA hC hreg.Lhat hreg.opA hreg.q hreg.a κ hκ hkappa


end LimitsToLearning
