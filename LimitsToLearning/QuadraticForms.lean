import LimitsToLearning.CondMoments
import LimitsToLearning.Sample

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Hypotheses of Lemma E.1 for one `n`. `u i` (`i : Fin n`) is the paper's `u_{i+1}`.
The explicit `H : MeasurableSpace Ω` would otherwise be picked up as the ambient instance,
so the ambient `mΩ` is passed by name wherever it is meant. -/
structure QuadHyp (P : Measure Ω) {n : ℕ} (u : Fin n → Ω → ℝ) (H : MeasurableSpace Ω)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (σ2 C4 : ℝ) : Prop where
  H_le : H ≤ mΩ
  u_meas : ∀ i, Measurable[mΩ] (u i)
  A_meas : ∀ i j, Measurable[H] (fun ω => A ω i j)
  A_symm : ∀ ω, (A ω).IsSymm
  /-- `σ² ≥ 0`: `σ²` is the conditional variance of each `u_i`. -/
  σ2_nonneg : 0 ≤ σ2
  mean : ∀ i, CondMeanZeroLoc (mΩ := mΩ) P (arrayFiltration H u i) (u i) (fun _ => 0)
  var : ∀ i, CondEq (mΩ := mΩ) P (arrayFiltration H u i) (fun ω => u i ω ^ 2) (fun _ => σ2)
  fourth : ∀ i, CondLE (mΩ := mΩ) P (arrayFiltration H u i) (fun ω => u i ω ^ 4) (fun _ => C4)

/-! ### Proof of Lemma E.1 -/

section Algebra

/-- A symmetric double sum is its diagonal plus twice its strictly lower part. -/
lemma sum_sum_symm {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), f i j := by
  have h1 : ∀ i, ∑ j, f i j = ∑ j, (if j < i then f i j else 0) + f i i
      + ∑ j, (if i < j then f i j else 0) := by
    intro i
    have : ∀ j, f i j = (if j < i then f i j else 0) + (if j = i then f i j else 0)
        + (if i < j then f i j else 0) := by
      intro j
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp [hji, hji.ne, not_lt.2 hji.le]
      · simp
      · simp [hij, hij.ne', not_lt.2 hij.le]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp
  have h2 : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, (if j < i then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_add_distrib, h2]
  simp only [Finset.sum_filter]
  ring

/-- `v'Mv − σ² tr M = ∑ M_ii (v_i² − σ²) + 2 ∑_i v_i ∑_{j<i} M_ij v_j` (paper's `D + O`). -/
lemma quadForm_sub_trace_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (v : Fin n → ℝ) (σ2 : ℝ) :
    quadForm M v - σ2 * M.trace = ∑ i, M i i * (v i ^ 2 - σ2)
      + 2 * ∑ i, v i * ∑ j ∈ Finset.univ.filter (· < i), M i j * v j := by
  have hq : quadForm M v = ∑ i, ∑ j, v i * M i j * v j := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hq, sum_sum_symm _ (fun i j => by rw [hM.apply i j]; ring)]
  have e1 : ∑ i, M i i * (v i ^ 2 - σ2) = ∑ i, v i * M i i * v i - σ2 * M.trace := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, v i * ∑ j ∈ Finset.univ.filter (· < i), M i j * v j
      = ∑ i, ∑ j ∈ Finset.univ.filter (· < i), v i * M i j * v j :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

/-- `tr(M²) = ∑ M_ii² + 2 ∑_{j<i} M_ij²` for symmetric `M`. -/
lemma trace_mul_self_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (M * M).trace = ∑ i, M i i ^ 2 + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), M i j ^ 2 := by
  have : (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hM.apply i j]; ring
  rw [this, sum_sum_symm _ fun i j => by rw [hM.apply i j]]


end Algebra

/-- `w_k = ∑_{j<k} A_kj u_j` (paper's `w_i`). -/
noncomputable def wsum {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Ω → ℝ)
    (k : Fin n) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < k), A ω k j * u j ω


section QuadProof

variable {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {u : Fin n → Ω → ℝ}
  {H : MeasurableSpace Ω} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {σ2 C4 : ℝ}

namespace QuadHyp

omit [IsProbabilityMeasure P] in
lemma filtration_le (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) :
    arrayFiltration H u i ≤ mΩ := by
  let _ : MeasurableSpace Ω := mΩ
  exact arrayFiltration_le (mΩ := mΩ) h.H_le h.u_meas i

lemma integrable_u2 (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) :
    Integrable (fun ω => u i ω ^ 2) P := by
  let _ : MeasurableSpace Ω := mΩ
  exact CondLE.integrable_of_const (mΩ := mΩ) (fun s hs => (h.var i s hs).le)
    ((h.u_meas i).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => show (0 : ℝ) ≤ u i ω ^ 2 from sq_nonneg _)

lemma integrable_u4 (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) :
    Integrable (fun ω => u i ω ^ 4) P := by
  let _ : MeasurableSpace Ω := mΩ
  exact CondLE.integrable_of_const (mΩ := mΩ) (h.fourth i)
    ((h.u_meas i).pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun ω => show (0 : ℝ) ≤ u i ω ^ 4 by positivity)

omit [IsProbabilityMeasure P] in
lemma integrable_u (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) : Integrable (u i) P := by
  let _ : MeasurableSpace Ω := mΩ
  have := ((h.mean i) 0 Set.univ MeasurableSet.univ).1
  simpa using this

omit [IsProbabilityMeasure P] in
lemma setIntegral_u (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) {s : Set Ω}
    (hs : MeasurableSet[arrayFiltration H u i] s) : ∫ ω in s, u i ω ∂P = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have := ((h.mean i) 0 s hs).2
  simpa using this

lemma setIntegral_u2_sub (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) {s : Set Ω}
    (hs : MeasurableSet[arrayFiltration H u i] s) : ∫ ω in s, (u i ω ^ 2 - σ2) ∂P = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  exact CondEq.setIntegral_sub_eq_zero (mΩ := mΩ) (h.var i) (fun ω => sq_nonneg _)
    (fun _ => h.σ2_nonneg) (QuadHyp.integrable_u2 (mΩ := mΩ) h i) (integrable_const σ2) hs

/-- `E[g u_i²] = σ² E[g]` for `𝒢_i`-measurable `g`. -/
lemma integral_mul_sq (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) {g : Ω → ℝ}
    (hg : Measurable[arrayFiltration H u i] g) (hgi : Integrable g P)
    (hgu : Integrable (fun ω => g ω * u i ω ^ 2) P) :
    ∫ ω, g ω * u i ω ^ 2 ∂P = σ2 * ∫ ω, g ω ∂P := by
  have hZ : Integrable (fun ω => u i ω ^ 2 - σ2) P :=
    (QuadHyp.integrable_u2 (mΩ := mΩ) h i).sub (integrable_const σ2)
  have h2 : Integrable (fun ω => g ω * (u i ω ^ 2 - σ2)) P :=
    (hgu.sub (hgi.const_mul σ2)).congr (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  have hz := integral_mul_eq_zero_of_setIntegral_eq_zero (mΩ := mΩ)
    (QuadHyp.filtration_le (mΩ := mΩ) h i) hZ
    (fun s hs => QuadHyp.setIntegral_u2_sub (mΩ := mΩ) h i hs) hg.stronglyMeasurable h2
  rw [integral_congr_ae (ae_of_all _ fun ω =>
      (by ring : g ω * u i ω ^ 2 = g ω * (u i ω ^ 2 - σ2) + σ2 * g ω)),
    integral_add h2 (hgi.const_mul σ2), integral_const_mul, hz, zero_add]

/-- `E[g (u_i² − σ²)²] ≤ (C₄⁺ − σ⁴) E[g]` for bounded `𝒢_i`-measurable `g ≥ 0`. -/
lemma integral_diag_le (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) {g : Ω → ℝ}
    (hg : Measurable[arrayFiltration H u i] g) (hg0 : ∀ ω, 0 ≤ g ω) {K : ℝ}
    (hgK : ∀ ω, g ω ≤ K) :
    ∫ ω, g ω * (u i ω ^ 2 - σ2) ^ 2 ∂P ≤ (max C4 0 - σ2 ^ 2) * ∫ ω, g ω ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hGi := QuadHyp.filtration_le (mΩ := mΩ) h i
  have hgm : Measurable[mΩ] g := hg.mono hGi le_rfl
  have hb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ K :=
    ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hg0 ω)]; exact hgK ω
  have hgi : Integrable g P := (integrable_const K).mono' hgm.aestronglyMeasurable hb
  have h4 : Integrable (fun ω => g ω * u i ω ^ 4) P :=
    (QuadHyp.integrable_u4 (mΩ := mΩ) h i).bdd_mul hgm.aestronglyMeasurable hb
  have h2 : Integrable (fun ω => g ω * u i ω ^ 2) P :=
    (QuadHyp.integrable_u2 (mΩ := mΩ) h i).bdd_mul hgm.aestronglyMeasurable hb
  have hs := QuadHyp.integral_mul_sq (mΩ := mΩ) h i hg hgi h2
  have hle : ∫ ω, g ω * u i ω ^ 4 ∂P ≤ max C4 0 * ∫ ω, g ω ∂P :=
    CondLE.integral_mul_le (mΩ := mΩ) hGi (h.fourth i) ((h.u_meas i).pow_const 4)
      (fun ω => by positivity) hg hg0 hgi h4
  have e1 : ∫ ω, g ω * (u i ω ^ 2 - σ2) ^ 2 ∂P
      = ∫ ω, (g ω * u i ω ^ 4 - 2 * σ2 * (g ω * u i ω ^ 2)) + σ2 ^ 2 * g ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => by ring)
  have e2 : ∫ ω, (g ω * u i ω ^ 4 - 2 * σ2 * (g ω * u i ω ^ 2)) + σ2 ^ 2 * g ω ∂P
      = ∫ ω, (g ω * u i ω ^ 4 - 2 * σ2 * (g ω * u i ω ^ 2)) ∂P + ∫ ω, σ2 ^ 2 * g ω ∂P :=
    integral_add (h4.sub (h2.const_mul _)) (hgi.const_mul _)
  have e3 : ∫ ω, (g ω * u i ω ^ 4 - 2 * σ2 * (g ω * u i ω ^ 2)) ∂P
      = ∫ ω, g ω * u i ω ^ 4 ∂P - ∫ ω, 2 * σ2 * (g ω * u i ω ^ 2) ∂P :=
    integral_sub h4 (h2.const_mul _)
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, hs]
  nlinarith [hle]

omit [IsProbabilityMeasure P] in
lemma measurable_quadForm (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) :
    Measurable[mΩ] fun ω => quadForm (A ω) (fun i => u i ω) := by
  let _ : MeasurableSpace Ω := mΩ
  have hAm : ∀ a b, Measurable[mΩ] (fun ω => A ω a b) :=
    fun a b => (h.A_meas a b).mono h.H_le le_rfl
  simp only [quadForm, dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ =>
    (h.u_meas i).mul (Finset.measurable_sum _ fun j _ => (hAm i j).mul (h.u_meas j))

omit [IsProbabilityMeasure P] in
lemma measurable_trace (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) :
    Measurable[mΩ] fun ω => (A ω).trace := by
  let _ : MeasurableSpace Ω := mΩ
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ fun i _ => (h.A_meas i i).mono h.H_le le_rfl


omit [IsProbabilityMeasure P] in
lemma measurable_A (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (a b : Fin n) :
    Measurable[mΩ] (fun ω => A ω a b) := by
  let _ : MeasurableSpace Ω := mΩ
  exact (h.A_meas a b).mono h.H_le le_rfl

omit [IsProbabilityMeasure P] in
lemma measurable_A_G (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (k a b : Fin n) :
    Measurable[arrayFiltration H u k] (fun ω => A ω a b) := by
  let _ : MeasurableSpace Ω := mΩ
  exact (h.A_meas a b).mono (le_arrayFiltration H u k) le_rfl

omit [IsProbabilityMeasure P] in
lemma measurable_wsum (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) {k i : Fin n} (hik : i ≤ k) :
    Measurable[arrayFiltration H u k] (wsum A u i) := by
  have : wsum A u i = fun ω => ∑ j ∈ Finset.univ.filter (· < i), A ω i j * u j ω := rfl
  rw [this]
  exact Finset.measurable_sum _ fun j hj => (QuadHyp.measurable_A_G (mΩ := mΩ) h k i j).mul
    (measurable_arrayFiltration H u (lt_of_lt_of_le (Finset.mem_filter.1 hj).2 hik))

lemma memLp_u (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i : Fin n) : MemLp (u i) 2 P := by
  let _ : MeasurableSpace Ω := mΩ
  exact (memLp_two_iff_integrable_sq (h.u_meas i).aestronglyMeasurable).2
    (QuadHyp.integrable_u2 (mΩ := mΩ) h i)

lemma memLp_uu (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (i j : Fin n) :
    MemLp (fun ω => u i ω * u j ω) 2 P := by
  let _ : MeasurableSpace Ω := mΩ
  refine (memLp_two_iff_integrable_sq ((h.u_meas i).mul (h.u_meas j)).aestronglyMeasurable).2 ?_
  refine ((QuadHyp.integrable_u4 (mΩ := mΩ) h i).add
    (QuadHyp.integrable_u4 (mΩ := mΩ) h j)).mono'
    (((h.u_meas i).mul (h.u_meas j)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply, Pi.mul_apply]
  nlinarith [sq_nonneg (u i ω ^ 2 - u j ω ^ 2), sq_nonneg (u i ω * u j ω)]

section Bounded

variable {K : ℝ}

omit [IsProbabilityMeasure P] in
lemma memLp_Au (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K)
    {f : Ω → ℝ} (hf : MemLp f 2 P) (k j : Fin n) : MemLp (fun ω => A ω k j * f ω) 2 P :=
  memLp_two_bdd_mul (mΩ := mΩ) (QuadHyp.measurable_A (mΩ := mΩ) h k j).aestronglyMeasurable
    (fun ω => hK ω k j) hf

lemma integrable_A2 (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K)
    (a b : Fin n) : Integrable (fun ω => A ω a b ^ 2) P := by
  let _ : MeasurableSpace Ω := mΩ
  refine (integrable_const (K ^ 2)).mono'
    ((QuadHyp.measurable_A (mΩ := mΩ) h a b).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hK ω a b) 2

lemma memLp_d (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K)
    (i : Fin n) : MemLp (fun ω => A ω i i * (u i ω ^ 2 - σ2)) 2 P := by
  let _ : MeasurableSpace Ω := mΩ
  exact QuadHyp.memLp_Au (mΩ := mΩ) h hK
    (((QuadHyp.memLp_uu (mΩ := mΩ) h i i).sub (memLp_const σ2)).ae_eq
      (ae_of_all _ fun ω => by simp [sq])) i i

lemma memLp_wsum (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K)
    (k : Fin n) : MemLp (wsum A u k) 2 P := by
  let _ : MeasurableSpace Ω := mΩ
  have : wsum A u k = fun ω => ∑ j ∈ Finset.univ.filter (· < k), A ω k j * u j ω := rfl
  rw [this]
  exact memLp_finsetSum _ fun j _ =>
    QuadHyp.memLp_Au (mΩ := mΩ) h hK (QuadHyp.memLp_u (mΩ := mΩ) h j) k j

lemma memLp_o (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K)
    (k : Fin n) : MemLp (fun ω => u k ω * wsum A u k ω) 2 P := by
  let _ : MeasurableSpace Ω := mΩ
  refine (memLp_finsetSum (Finset.univ.filter (· < k)) fun j _ =>
    QuadHyp.memLp_Au (mΩ := mΩ) h hK (QuadHyp.memLp_uu (mΩ := mΩ) h k j) k j).ae_eq
    (ae_of_all _ fun ω => ?_)
  simp only [wsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `E[D²] ≤ (C₄⁺ − σ⁴) ∑ E[A_ii²]`. -/
lemma integral_D_le (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K) :
    ∫ ω, (∑ i, A ω i i * (u i ω ^ 2 - σ2)) ^ 2 ∂P
      ≤ (max C4 0 - σ2 ^ 2) * ∑ i, ∫ ω, A ω i i ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  rw [integral_sq_sum_of_orth (mΩ := mΩ) (ξ := fun i ω => A ω i i * (u i ω ^ 2 - σ2))
    Finset.univ (fun i _ => QuadHyp.memLp_d (mΩ := mΩ) h hK i) ?_, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ => ?_
    have := QuadHyp.integral_diag_le (mΩ := mΩ) h i
      ((QuadHyp.measurable_A_G (mΩ := mΩ) h i i i).pow_const 2)
      (fun ω => sq_nonneg (A ω i i)) (K := K ^ 2) (fun ω => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK ω i i) 2)
    calc ∫ ω, (A ω i i * (u i ω ^ 2 - σ2)) ^ 2 ∂P
        = ∫ ω, A ω i i ^ 2 * (u i ω ^ 2 - σ2) ^ 2 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ ≤ _ := this
  · intro i _ k _ hik
    have hZ : Integrable (fun ω => u k ω ^ 2 - σ2) P :=
      (QuadHyp.integrable_u2 (mΩ := mΩ) h k).sub (integrable_const σ2)
    have hgm : Measurable[arrayFiltration H u k]
        (fun ω => A ω i i * (u i ω ^ 2 - σ2) * A ω k k) :=
      ((QuadHyp.measurable_A_G (mΩ := mΩ) h k i i).mul
        (((measurable_arrayFiltration H u hik).pow_const 2).sub_const σ2)).mul
        (QuadHyp.measurable_A_G (mΩ := mΩ) h k k k)
    have hgZ : Integrable
        (fun ω => A ω i i * (u i ω ^ 2 - σ2) * A ω k k * (u k ω ^ 2 - σ2)) P :=
      ((QuadHyp.memLp_d (mΩ := mΩ) h hK i).integrable_mul
        (QuadHyp.memLp_d (mΩ := mΩ) h hK k)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (integral_mul_eq_zero_of_setIntegral_eq_zero (mΩ := mΩ)
        (QuadHyp.filtration_le (mΩ := mΩ) h k) hZ
        (fun s hs => QuadHyp.setIntegral_u2_sub (mΩ := mΩ) h k hs) hgm.stronglyMeasurable hgZ)
    ring

/-- `E[w_k²] = σ² ∑_{j<k} E[A_kj²]`. -/
lemma integral_wsum_sq (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K)
    (k : Fin n) :
    ∫ ω, wsum A u k ω ^ 2 ∂P
      = σ2 * ∑ j ∈ Finset.univ.filter (· < k), ∫ ω, A ω k j ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hAuL := fun j => QuadHyp.memLp_Au (mΩ := mΩ) h hK (QuadHyp.memLp_u (mΩ := mΩ) h j) k j
  simp only [wsum]
  rw [integral_sq_sum_of_orth (mΩ := mΩ) (ξ := fun j ω => A ω k j * u j ω) _
    (fun j _ => hAuL j) ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hgu : Integrable (fun ω => A ω k j ^ 2 * u j ω ^ 2) P :=
      (hAuL j).integrable_sq.congr (ae_of_all _ fun ω => by ring)
    rw [← QuadHyp.integral_mul_sq (mΩ := mΩ) h j
      ((QuadHyp.measurable_A_G (mΩ := mΩ) h j k j).pow_const 2)
      (QuadHyp.integrable_A2 (mΩ := mΩ) h hK k j) hgu]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · intro j _ l _ hjl
    have hgm : Measurable[arrayFiltration H u l] (fun ω => A ω k j * u j ω * A ω k l) :=
      ((QuadHyp.measurable_A_G (mΩ := mΩ) h l k j).mul
        (measurable_arrayFiltration H u hjl)).mul (QuadHyp.measurable_A_G (mΩ := mΩ) h l k l)
    have hgZ : Integrable (fun ω => A ω k j * u j ω * A ω k l * u l ω) P :=
      ((hAuL j).integrable_mul (hAuL l)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (integral_mul_eq_zero_of_setIntegral_eq_zero (mΩ := mΩ)
        (QuadHyp.filtration_le (mΩ := mΩ) h l) (QuadHyp.integrable_u (mΩ := mΩ) h l)
        (fun s hs => QuadHyp.setIntegral_u (mΩ := mΩ) h l hs) hgm.stronglyMeasurable hgZ)
    ring

/-- `E[O²] = σ⁴ ∑_k ∑_{j<k} E[A_kj²]` for `O = ∑_k u_k w_k`. -/
lemma integral_O_eq (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K) :
    ∫ ω, (∑ k, u k ω * wsum A u k ω) ^ 2 ∂P
      = σ2 ^ 2 * ∑ k, ∑ j ∈ Finset.univ.filter (· < k), ∫ ω, A ω k j ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hoL := QuadHyp.memLp_o (mΩ := mΩ) h hK
  rw [integral_sq_sum_of_orth (mΩ := mΩ) (ξ := fun k ω => u k ω * wsum A u k ω) Finset.univ
    (fun k _ => hoL k) ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hgu : Integrable (fun ω => wsum A u k ω ^ 2 * u k ω ^ 2) P :=
      (hoL k).integrable_sq.congr (ae_of_all _ fun ω => by ring)
    calc ∫ ω, (u k ω * wsum A u k ω) ^ 2 ∂P = ∫ ω, wsum A u k ω ^ 2 * u k ω ^ 2 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = σ2 * ∫ ω, wsum A u k ω ^ 2 ∂P :=
          QuadHyp.integral_mul_sq (mΩ := mΩ) h k
            ((QuadHyp.measurable_wsum (mΩ := mΩ) h le_rfl).pow_const 2)
            (QuadHyp.memLp_wsum (mΩ := mΩ) h hK k).integrable_sq hgu
      _ = _ := by rw [QuadHyp.integral_wsum_sq (mΩ := mΩ) h hK k]; ring
  · intro i _ k _ hik
    have hgm : Measurable[arrayFiltration H u k]
        (fun ω => u i ω * wsum A u i ω * wsum A u k ω) :=
      ((measurable_arrayFiltration H u hik).mul
        (QuadHyp.measurable_wsum (mΩ := mΩ) h hik.le)).mul
        (QuadHyp.measurable_wsum (mΩ := mΩ) h le_rfl)
    have hgZ : Integrable (fun ω => u i ω * wsum A u i ω * wsum A u k ω * u k ω) P :=
      ((hoL i).integrable_mul (hoL k)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (integral_mul_eq_zero_of_setIntegral_eq_zero (mΩ := mΩ)
        (QuadHyp.filtration_le (mΩ := mΩ) h k) (QuadHyp.integrable_u (mΩ := mΩ) h k)
        (fun s hs => QuadHyp.setIntegral_u (mΩ := mΩ) h k hs) hgm.stronglyMeasurable hgZ)
    ring

/-- `E[tr(A²)] = ∑ E[A_ii²] + 2 ∑_{j<i} E[A_ij²]`, and `tr(A²)` is integrable. -/
lemma integral_trace (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hK : ∀ ω i j, |A ω i j| ≤ K) :
    Integrable (fun ω => (A ω * A ω).trace) P ∧
    ∫ ω, (A ω * A ω).trace ∂P = ∑ i, ∫ ω, A ω i i ^ 2 ∂P
      + 2 * ∑ k, ∑ j ∈ Finset.univ.filter (· < k), ∫ ω, A ω k j ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hA2i := QuadHyp.integrable_A2 (mΩ := mΩ) h hK
  have htr_eq : ∀ ω, (A ω * A ω).trace
      = ∑ i, A ω i i ^ 2 + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), A ω i j ^ 2 :=
    fun ω => trace_mul_self_eq _ (h.A_symm ω)
  have hI1 : Integrable (fun ω => ∑ i, A ω i i ^ 2) P :=
    integrable_finsetSum _ fun i _ => hA2i i i
  have hI2 : Integrable (fun ω => ∑ i, ∑ j ∈ Finset.univ.filter (· < i), A ω i j ^ 2) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hA2i i j
  refine ⟨(hI1.add (hI2.const_mul 2)).congr
    (ae_of_all _ fun ω => by simp only [Pi.add_apply, htr_eq]), ?_⟩
  have e1 : ∫ ω, ∑ i, A ω i i ^ 2 ∂P = ∑ i, ∫ ω, A ω i i ^ 2 ∂P :=
    integral_finsetSum _ fun i _ => hA2i i i
  have e2 : ∫ ω, ∑ i, ∑ j ∈ Finset.univ.filter (· < i), A ω i j ^ 2 ∂P
      = ∑ k, ∑ j ∈ Finset.univ.filter (· < k), ∫ ω, A ω k j ^ 2 ∂P := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hA2i i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hA2i i j
  have e3 : ∫ ω, (A ω * A ω).trace ∂P = ∫ ω, ∑ i, A ω i i ^ 2
      + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), A ω i j ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ htr_eq)
  have e4 : ∫ ω, ∑ i, A ω i i ^ 2
      + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), A ω i j ^ 2 ∂P
      = ∫ ω, ∑ i, A ω i i ^ 2 ∂P
        + ∫ ω, 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), A ω i j ^ 2 ∂P :=
    integral_add hI1 (hI2.const_mul 2)
  rw [e3, e4, integral_const_mul, e1, e2]

end Bounded

/-- If `C₄ < 0` and `n > 0` then `σ² = 0` (Jensen: `σ⁴ ≤ E u⁴ ≤ C₄⁺`). -/
lemma sigma_eq_zero (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) (hC : C4 < 0) (hn : 0 < n) :
    σ2 = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have h1 := QuadHyp.integral_diag_le (mΩ := mΩ) h ⟨0, hn⟩ (g := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have h2 : 0 ≤ ∫ ω, (1 : ℝ) * (u ⟨0, hn⟩ ω ^ 2 - σ2) ^ 2 ∂P :=
    integral_nonneg fun ω => by positivity
  rw [max_eq_right hC.le] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  nlinarith [sq_nonneg σ2, h.σ2_nonneg]

end QuadHyp

lemma add_two_mul_sq_le (x y : ℝ) : (x + 2 * y) ^ 2 ≤ 2 * x ^ 2 + 8 * y ^ 2 := by
  nlinarith [sq_nonneg (x - 2 * y)]

/-- Bounded case of Lemma E.1 (all entries of `A` bounded by `K`), before dividing by `n²`. -/
private theorem core (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) {K : ℝ}
    (hK : ∀ ω i j, |A ω i j| ≤ K) :
    ∫⁻ ω, ENNReal.ofReal ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2) * ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨D, hDdef⟩ : ∃ D : Ω → ℝ, D = fun ω => ∑ i, A ω i i * (u i ω ^ 2 - σ2) := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O : Ω → ℝ, O = fun ω => ∑ k, u k ω * wsum A u k ω := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ i, ∫ ω, A ω i i ^ 2 ∂P := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      b = ∑ k, ∑ j ∈ Finset.univ.filter (· < k), ∫ ω, A ω k j ^ 2 ∂P := ⟨_, rfl⟩
  have hD : ∫ ω, D ω ^ 2 ∂P ≤ (max C4 0 - σ2 ^ 2) * a := by
    rw [hDdef, ha]; exact QuadHyp.integral_D_le (mΩ := mΩ) h hK
  have hO : ∫ ω, O ω ^ 2 ∂P = σ2 ^ 2 * b := by
    rw [hOdef, hb]; exact QuadHyp.integral_O_eq (mΩ := mΩ) h hK
  obtain ⟨htr_int, htr⟩ := QuadHyp.integral_trace (mΩ := mΩ) h hK
  rw [← ha, ← hb] at htr
  have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hb0 : 0 ≤ b := hb ▸ Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun ω => sq_nonneg _
  have hF : ∀ ω, quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace = D ω + 2 * O ω := by
    intro ω; rw [hDdef, hOdef]; exact quadForm_sub_trace_eq _ (h.A_symm ω) _ σ2
  have hDL : MemLp D 2 P := by
    rw [hDdef]; exact memLp_finsetSum _ fun i _ => QuadHyp.memLp_d (mΩ := mΩ) h hK i
  have hOL : MemLp O 2 P := by
    rw [hOdef]; exact memLp_finsetSum _ fun k _ => QuadHyp.memLp_o (mΩ := mΩ) h hK k
  have hR1 : Integrable (fun ω => 2 * D ω ^ 2) P := hDL.integrable_sq.const_mul 2
  have hR2 : Integrable (fun ω => 8 * O ω ^ 2) P := hOL.integrable_sq.const_mul 8
  have hR : Integrable (fun ω => 2 * D ω ^ 2 + 8 * O ω ^ 2) P :=
    (hR1.add hR2).congr (ae_of_all _ fun ω => by simp only [Pi.add_apply])
  have hRint : ∫ ω, 2 * D ω ^ 2 + 8 * O ω ^ 2 ∂P
      = 2 * ∫ ω, D ω ^ 2 ∂P + 8 * ∫ ω, O ω ^ 2 ∂P := by
    rw [integral_add hR1 hR2, integral_const_mul, integral_const_mul]
  have htr0 : ∀ ω, 0 ≤ (A ω * A ω).trace := fun ω => by
    rw [trace_mul_self_eq _ (h.A_symm ω)]; positivity
  have hfin : ENNReal.ofReal (2 * ((max C4 0 - σ2 ^ 2) * a) + 8 * (σ2 ^ 2 * b))
      ≤ ENNReal.ofReal ((2 * C4 + 4 * σ2 ^ 2) * (a + 2 * b)) := by
    by_cases hC : 0 ≤ C4
    · apply ENNReal.ofReal_le_ofReal
      rw [max_eq_left hC]
      nlinarith [mul_nonneg hC hb0, mul_nonneg (sq_nonneg σ2) ha0]
    · have hC' : C4 < 0 := lt_of_not_ge hC
      have hzero : 2 * ((max C4 0 - σ2 ^ 2) * a) + 8 * (σ2 ^ 2 * b) ≤ 0 := by
        rw [max_eq_right hC'.le]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · have ha' : a = 0 := by
            rw [ha]; exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
          have hb' : b = 0 := by
            rw [hb]; exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
          rw [ha', hb']; simp
        · rw [QuadHyp.sigma_eq_zero (mΩ := mΩ) h hC' hn]; simp
      rw [ENNReal.ofReal_of_nonpos hzero]
      exact zero_le
  calc ∫⁻ ω, ENNReal.ofReal ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (2 * D ω ^ 2 + 8 * O ω ^ 2) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        rw [hF ω]
        exact add_two_mul_sq_le _ _
    _ = ENNReal.ofReal (∫ ω, 2 * D ω ^ 2 + 8 * O ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hR
          (ae_of_all _ fun ω => show (0 : ℝ) ≤ 2 * D ω ^ 2 + 8 * O ω ^ 2 by positivity)).symm
    _ ≤ ENNReal.ofReal ((2 * C4 + 4 * σ2 ^ 2) * (a + 2 * b)) := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hfin
        rw [hRint, hO]
        linarith
    _ = ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2) * ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P := by
        rw [← ofReal_integral_eq_lintegral_ofReal htr_int (ae_of_all _ fun ω => htr0 ω),
          htr, ENNReal.ofReal_mul' (by linarith : (0 : ℝ) ≤ a + 2 * b)]

/-- Truncation `{∑ |A_ij| ≤ M}` and monotone convergence: the bounded case gives the general one. -/
private theorem lintegral_bound (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) :
    ∫⁻ ω, ENNReal.ofReal ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2) * ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P := by
  classical
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set Ω, S = fun (M : ℕ) => {ω | ∑ i, ∑ j, |A ω i j| ≤ (M : ℝ)} :=
    ⟨_, rfl⟩
  have hmemS : ∀ M ω, ω ∈ S M ↔ ∑ i, ∑ j, |A ω i j| ≤ (M : ℝ) := fun M ω => by
    rw [hS]; rfl
  have hSm : ∀ M, MeasurableSet[H] (S M) := fun M => by
    rw [hS]
    exact measurableSet_le (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      continuous_abs.measurable.comp (h.A_meas i j)) measurable_const
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ,
      B = fun M ω => if ω ∈ S M then A ω else 0 := ⟨_, rfl⟩
  have hBij : ∀ M ω i j, B M ω i j = if ω ∈ S M then A ω i j else 0 := fun M ω i j => by
    rw [hB]; dsimp only; split_ifs <;> rfl
  have hT : ∀ M, QuadHyp (mΩ := mΩ) P u H (B M) σ2 C4 := fun M =>
    { H_le := h.H_le, u_meas := h.u_meas
      A_meas := fun i j => by
        simp only [hBij]
        exact Measurable.ite (hSm M) (h.A_meas i j) measurable_const
      A_symm := fun ω => by
        rw [hB]; dsimp only; split_ifs
        · exact h.A_symm ω
        · exact Matrix.isSymm_zero
      σ2_nonneg := h.σ2_nonneg, mean := h.mean, var := h.var, fourth := h.fourth }
  have hBK : ∀ M ω i j, |B M ω i j| ≤ M := by
    intro M ω i j
    rw [hBij]
    split_ifs with hω
    · refine le_trans ?_ ((hmemS M ω).1 hω)
      calc |A ω i j| ≤ ∑ j', |A ω i j'| :=
            Finset.single_le_sum (f := fun j' => |A ω i j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ ∑ i', ∑ j', |A ω i' j'| :=
            Finset.single_le_sum (f := fun i' => ∑ j', |A ω i' j'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    · simp
  obtain ⟨f, hf⟩ : ∃ f : Ω → ENNReal, f = fun ω =>
      ENNReal.ofReal ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) := ⟨_, rfl⟩
  have hfm : Measurable[mΩ] f := by
    rw [hf]
    exact (((QuadHyp.measurable_quadForm (mΩ := mΩ) h).sub
      ((QuadHyp.measurable_trace (mΩ := mΩ) h).const_mul σ2)).pow_const 2).ennreal_ofReal
  have hlim : ∀ ω, f ω = ⨆ M : ℕ, (S M).indicator f ω := fun ω => by
    obtain ⟨M, hM⟩ := exists_nat_ge (∑ i, ∑ j, |A ω i j|)
    refine le_antisymm (le_iSup_of_le M ?_) (iSup_le fun M' => Set.indicator_le_self _ _ ω)
    rw [Set.indicator_of_mem ((hmemS M ω).2 hM)]
  have hmono : Monotone fun M : ℕ => (S M).indicator f := by
    intro M M' hMM' ω
    refine Set.indicator_le_indicator_of_subset (fun ω' hω' => ?_) (fun _ => zero_le) ω
    rw [hmemS] at hω' ⊢
    exact le_trans hω' (Nat.cast_le.2 hMM')
  have hstep : ∀ M : ℕ, ∫⁻ ω, (S M).indicator f ω ∂P
      ≤ ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2) * ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P := by
    intro M
    calc ∫⁻ ω, (S M).indicator f ω ∂P
        = ∫⁻ ω, ENNReal.ofReal ((quadForm (B M ω) (fun i => u i ω)
            - σ2 * (B M ω).trace) ^ 2) ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ S M
          · simp [hB, hf, hω]
          · simp [hB, hω, quadForm]
      _ ≤ ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2)
            * ∫⁻ ω, ENNReal.ofReal ((B M ω * B M ω).trace) ∂P := core (hT M) (hBK M)
      _ ≤ ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2)
            * ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P := by
          gcongr with ω
          have htr0 : 0 ≤ (A ω * A ω).trace := by
            rw [trace_mul_self_eq _ (h.A_symm ω)]; positivity
          by_cases hω : ω ∈ S M
          · simp [hB, hω]
          · simp [hB, hω, htr0]
  calc ∫⁻ ω, ENNReal.ofReal ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) ∂P
      = ∫⁻ ω, f ω ∂P := by rw [hf]
    _ = ∫⁻ ω, ⨆ M : ℕ, (S M).indicator f ω ∂P := lintegral_congr hlim
    _ = ⨆ M : ℕ, ∫⁻ ω, (S M).indicator f ω ∂P :=
        lintegral_iSup (fun M => hfm.indicator (h.H_le _ (hSm M))) hmono
    _ ≤ _ := iSup_le hstep

end QuadProof

/-- Lemma E.1, (E.2): `E[(u'Au/n − σ² tr(A)/n)²] ≤ (C/n²) E[tr(A²)]` with the explicit
constant `C = 2C₄ + 4σ⁴`, stated in `[0, ∞]`. -/
theorem paper_lem_quad {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {u : Fin n → Ω → ℝ}
    {H : MeasurableSpace Ω} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {σ2 C4 : ℝ}
    (h : QuadHyp (mΩ := mΩ) P u H A σ2 C4) :
    ∫⁻ ω, ENNReal.ofReal
        ((quadForm (A ω) (fun i => u i ω) / n - σ2 * (A ω).trace / n) ^ 2) ∂P
      ≤ ENNReal.ofReal ((2 * C4 + 4 * σ2 ^ 2) / (n : ℝ) ^ 2) *
        ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P := by
  have e : ∀ ω, ENNReal.ofReal
      ((quadForm (A ω) (fun i => u i ω) / n - σ2 * (A ω).trace / n) ^ 2)
      = ENNReal.ofReal (1 / (n : ℝ) ^ 2)
        * ENNReal.ofReal ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (1 / (n : ℝ) ^ 2) * ∫⁻ ω, ENNReal.ofReal
        ((quadForm (A ω) (fun i => u i ω) - σ2 * (A ω).trace) ^ 2) ∂P
      ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) * (ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2)
        * ∫⁻ ω, ENNReal.ofReal ((A ω * A ω).trace) ∂P) := by
        gcongr
        exact lintegral_bound (mΩ := mΩ) h
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- Lemma E.1, second part: if `n⁻² E[tr(A_n²)] → 0` then
`u'Au/n − σ² tr(A)/n → 0` in `L²` and in probability. -/
theorem paper_lem_quad_conv {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ → ℕ)
    (u : (k : ℕ) → Fin (n k) → Ω → ℝ) (H : ℕ → MeasurableSpace Ω)
    (A : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ) (σ2 C4 : ℝ)
    (h : ∀ k, QuadHyp P (u k) (H k) (A k) σ2 C4)
    (hA : Tendsto (fun k => ENNReal.ofReal (1 / (n k : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal ((A k ω * A k ω).trace) ∂P) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal ((quadForm (A k ω) (fun i => u k i ω) / n k
      - σ2 * (A k ω).trace / n k) ^ 2) ∂P) atTop (𝓝 0) ∧
    LittleOP P (fun k ω => quadForm (A k ω) (fun i => u k i ω) / n k
      - σ2 * (A k ω).trace / n k) := by
  have hb : ∀ k, ∫⁻ ω, ENNReal.ofReal ((quadForm (A k ω) (fun i => u k i ω) / n k
      - σ2 * (A k ω).trace / n k) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * C4 + 4 * σ2 ^ 2) * (ENNReal.ofReal (1 / (n k : ℝ) ^ 2) *
        ∫⁻ ω, ENNReal.ofReal ((A k ω * A k ω).trace) ∂P) := fun k => by
    refine (paper_lem_quad (h k)).trans_eq ?_
    rw [show (2 * C4 + 4 * σ2 ^ 2) / (n k : ℝ) ^ 2
        = (2 * C4 + 4 * σ2 ^ 2) * (1 / (n k : ℝ) ^ 2) by ring,
      ENNReal.ofReal_mul' (by positivity), mul_assoc]
  have hlim := ENNReal.Tendsto.const_mul hA
    (Or.inr (ENNReal.ofReal_ne_top (r := 2 * C4 + 4 * σ2 ^ 2)))
  rw [mul_zero] at hlim
  have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hb
  refine ⟨h1, LittleOP.of_lintegral_sq (fun k => ?_) h1⟩
  exact (((QuadHyp.measurable_quadForm (h k)).div_const _).sub
    (((QuadHyp.measurable_trace (h k)).const_mul σ2).div_const _)).aemeasurable

end LimitsToLearning
