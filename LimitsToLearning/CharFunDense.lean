import Mathlib

/-!
# Lévy convergence from characteristic functions on a dense set plus the coordinate axes

If the characteristic functions of probability measures `μ n` on `EuclideanSpace ℝ ι` converge
to that of `ν` along every line `s • q` with `q` in a dense set `D` that contains the standard
basis vectors, then `μ n → ν` weakly.

Proof: the basis directions give weak convergence of every coordinate marginal (Lévy on `ℝ`).
This yields the uniform bound `‖φ_m(q) − φ_m(q')‖ ≤ ∑_j ∫ min 2 |a x_j| dm` for `‖q − q'‖ ≤ a`,
whose right side converges along `μ n` and is small for small `a` under `ν`. An ε/3 argument then
gives convergence of `φ_{μ n}(q)` at every `q`, and Lévy's theorem on `EuclideanSpace ℝ ι`
finishes.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

section CharFunDenseAux

variable {ι : Type*} [Fintype ι]

lemma min_two_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 2 (a + b) ≤ min 2 a + min 2 b := by
  simp only [min_def]; split_ifs <;> linarith

lemma min_two_sum_le {κ : Type*} (s : Finset κ) (f : κ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    min 2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, min 2 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc min 2 (f i + ∑ j ∈ s, f j) ≤ min 2 (f i) + min 2 (∑ j ∈ s, f j) :=
          min_two_add_le (hf i) (Finset.sum_nonneg fun j _ => hf j)
      _ ≤ min 2 (f i) + ∑ j ∈ s, min 2 (f j) := by gcongr

omit [Fintype ι] in
lemma continuous_euclidean_coord (j : ι) : Continuous (fun x : EuclideanSpace ℝ ι => x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

omit [Fintype ι] in
lemma continuous_min_two_abs_mul_coord (a : ℝ) (j : ι) :
    Continuous (fun x : EuclideanSpace ℝ ι => min 2 |a * x j|) :=
  continuous_const.min (continuous_const.mul (continuous_euclidean_coord j)).abs

lemma integrable_min_two_abs_mul_coord (m : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure m]
    (a : ℝ) (j : ι) : Integrable (fun x : EuclideanSpace ℝ ι => min 2 |a * x j|) m :=
  Integrable.of_bound (continuous_min_two_abs_mul_coord a j).aestronglyMeasurable 2
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (abs_nonneg _))]
      exact min_le_left _ _)

/-- The characteristic function of a coordinate marginal. -/
lemma charFun_map_euclidean_coord [DecidableEq ι] (m : Measure (EuclideanSpace ℝ ι)) (j : ι)
    (s : ℝ) :
    charFun (m.map (fun x => x j)) s = charFun m (s • EuclideanSpace.single j (1 : ℝ)) := by
  rw [charFun_apply_real, charFun_apply,
    integral_map (continuous_euclidean_coord j).aemeasurable (by fun_prop)]
  congr 1
  ext x
  simp [inner_smul_right, EuclideanSpace.inner_single_right]

/-- Coordinate marginals converge, by Lévy's theorem on `ℝ`. -/
lemma tendsto_map_euclidean_coord [DecidableEq ι] {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ ι)} (j : ι)
    (h : ∀ s : ℝ, Tendsto (fun n => charFun (μ n : Measure (EuclideanSpace ℝ ι))
      (s • EuclideanSpace.single j (1 : ℝ))) atTop
      (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ ι)) (s • EuclideanSpace.single j (1 : ℝ))))) :
    Tendsto (fun n => (μ n).map (fun x => x j)) atTop (𝓝 (ν.map (fun x => x j))) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun s => ?_
  simp only [ProbabilityMeasure.toMeasure_map, charFun_map_euclidean_coord]
  exact h s

/-- The bounded continuous function `y ↦ min 2 |a y|`. -/
noncomputable def minTwoAbsMul (a : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => min 2 |a * y|)
    (continuous_const.min (continuous_const.mul continuous_id).abs) 2
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (abs_nonneg _))]
      exact min_le_left _ _)

lemma tendsto_integral_min_two_abs_mul_coord {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ ι)} {j : ι}
    (hmarg : Tendsto (fun n => (μ n).map (fun x => x j)) atTop (𝓝 (ν.map (fun x => x j))))
    (a : ℝ) :
    Tendsto (fun n => ∫ x, min 2 |a * x j| ∂(μ n : Measure (EuclideanSpace ℝ ι))) atTop
      (𝓝 (∫ x, min 2 |a * x j| ∂(ν : Measure (EuclideanSpace ℝ ι)))) := by
  have e : ∀ m : Measure (EuclideanSpace ℝ ι),
      ∫ y, minTwoAbsMul a y ∂(m.map (fun x => x j)) = ∫ x, min 2 |a * x j| ∂m := fun m => by
    rw [integral_map (continuous_euclidean_coord j).aemeasurable
      (minTwoAbsMul a).continuous.aestronglyMeasurable]
    rfl
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmarg (minTwoAbsMul a)
  simpa only [ProbabilityMeasure.toMeasure_map, e] using this

lemma tendsto_integral_min_two_abs_mul_coord_zero (m : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure m] (j : ι) :
    Tendsto (fun a : ℝ => ∫ x, min 2 |a * x j| ∂m) (𝓝 0) (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := 𝓝 (0 : ℝ))
    (F := fun a x => min 2 |a * x j|) (f := fun x => min 2 |0 * x j|) (fun _ => 2)
    (Eventually.of_forall fun a => (continuous_min_two_abs_mul_coord a j).aestronglyMeasurable)
    (Eventually.of_forall fun a => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (abs_nonneg _))]
      exact min_le_left _ _)
    (integrable_const 2)
    (ae_of_all _ fun x =>
      (continuous_const.min (continuous_id.mul continuous_const).abs).tendsto 0)
  have hf : (fun x : EuclideanSpace ℝ ι => min 2 |0 * x j|) = fun _ => 0 := by
    funext x; rw [zero_mul, abs_zero, min_eq_right zero_le_two]
  rwa [hf, integral_zero] at this

lemma norm_exp_mul_I_sub_exp_mul_I_le (s t : ℝ) :
    ‖Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)‖ ≤ min 2 |s - t| := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)‖
        ≤ ‖Complex.exp (s * Complex.I)‖ + ‖Complex.exp (t * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  · have e : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)
        = Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

lemma abs_inner_le_sum_abs_mul_coord (x h : EuclideanSpace ℝ ι) (a : ℝ) (ha : ‖h‖ ≤ a) :
    |⟪x, h⟫| ≤ ∑ j, |a * x j| := by
  have ha0 : 0 ≤ a := (norm_nonneg h).trans ha
  have hj : ∀ j, |h j| ≤ a := fun j =>
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j : |h j| ≤ ‖h‖).trans ha
  rw [PiLp.inner_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have e : ⟪x j, h j⟫ = x j * h j := by simp [mul_comm]
  rw [e, abs_mul, abs_mul, abs_of_nonneg ha0]
  nlinarith [abs_nonneg (x j), hj j]

/-- Uniform modulus of continuity of a characteristic function, through coordinate marginals. -/
lemma norm_charFun_sub_le (m : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure m]
    (q q' : EuclideanSpace ℝ ι) (a : ℝ) (ha : ‖q - q'‖ ≤ a) :
    ‖charFun m q - charFun m q'‖ ≤ ∑ j, ∫ x, min 2 |a * x j| ∂m := by
  rw [charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar,
    ← integral_sub ((BoundedContinuousFunction.innerProbChar q).integrable m)
      ((BoundedContinuousFunction.innerProbChar q').integrable m),
    ← integral_finsetSum Finset.univ fun j _ => integrable_min_two_abs_mul_coord m a j]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ fun j _ => integrable_min_two_abs_mul_coord m a j)
    (ae_of_all _ fun x => ?_))
  simp only [BoundedContinuousFunction.innerProbChar_apply]
  calc ‖Complex.exp (⟪x, q⟫ * Complex.I) - Complex.exp (⟪x, q'⟫ * Complex.I)‖
      ≤ min 2 |⟪x, q⟫ - ⟪x, q'⟫| := norm_exp_mul_I_sub_exp_mul_I_le _ _
    _ = min 2 |⟪x, q - q'⟫| := by rw [inner_sub_right]
    _ ≤ min 2 (∑ j, |a * x j|) := min_le_min_left _ (abs_inner_le_sum_abs_mul_coord x _ a ha)
    _ ≤ ∑ j, min 2 |a * x j| := min_two_sum_le _ _ (fun j => abs_nonneg _)

end CharFunDenseAux

open MeasureTheory Filter Topology in
/-- Cramér–Wold-type Lévy theorem: convergence of characteristic functions along the lines through
a dense set containing the standard basis implies weak convergence. -/
theorem tendsto_of_tendsto_charFun_dense {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)} {ν : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    {D : Set (EuclideanSpace ℝ ι)} (hD : Dense D)
    (hbasis : ∀ j, EuclideanSpace.single j (1 : ℝ) ∈ D)
    (h : ∀ q ∈ D, ∀ s : ℝ, Tendsto (fun n => charFun (μ n : Measure (EuclideanSpace ℝ ι)) (s • q))
      atTop (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ ι)) (s • q)))) :
    Tendsto μ atTop (𝓝 ν) := by
  have hmarg : ∀ j, Tendsto (fun n => (μ n).map (fun x => x j)) atTop
      (𝓝 (ν.map (fun x => x j))) :=
    fun j => tendsto_map_euclidean_coord j (h _ (hbasis j))
  have hS : ∀ a : ℝ, Tendsto
      (fun n => ∑ j, ∫ x, min 2 |a * x j| ∂(μ n : Measure (EuclideanSpace ℝ ι))) atTop
      (𝓝 (∑ j, ∫ x, min 2 |a * x j| ∂(ν : Measure (EuclideanSpace ℝ ι)))) :=
    fun a => tendsto_finsetSum _ fun j _ => tendsto_integral_min_two_abs_mul_coord (hmarg j) a
  have hS0 : Tendsto
      (fun a : ℝ => ∑ j, ∫ x, min 2 |a * x j| ∂(ν : Measure (EuclideanSpace ℝ ι)))
      (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
      tendsto_integral_min_two_abs_mul_coord_zero (ν : Measure (EuclideanSpace ℝ ι)) j
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun q => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff.mp (hS0.eventually (gt_mem_nhds hε4))
  have ha : 0 < δ / 2 := by positivity
  have hSa : ∑ j, ∫ x, min 2 |δ / 2 * x j| ∂(ν : Measure (EuclideanSpace ℝ ι)) < ε / 4 :=
    hδS (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; linarith)
  obtain ⟨q', hq'D, hqq'⟩ := hD.exists_dist_lt q ha
  have hqq'a : ‖q - q'‖ ≤ δ / 2 := by rw [← dist_eq_norm]; exact hqq'.le
  have hq'qa : ‖q' - q‖ ≤ δ / 2 := by rw [norm_sub_rev]; exact hqq'a
  have h1 := (hS (δ / 2)).eventually (gt_mem_nhds hSa)
  have h2 := Metric.tendsto_nhds.mp (by simpa using h q' hq'D 1) (ε / 4) hε4
  filter_upwards [h1, h2] with n hn1 hn2
  rw [dist_eq_norm] at hn2 ⊢
  have e1 := norm_charFun_sub_le (μ n : Measure (EuclideanSpace ℝ ι)) q q' (δ / 2) hqq'a
  have e3 := norm_charFun_sub_le (ν : Measure (EuclideanSpace ℝ ι)) q' q (δ / 2) hq'qa
  have k1 := norm_sub_le_norm_sub_add_norm_sub
    (charFun (μ n : Measure (EuclideanSpace ℝ ι)) q)
    (charFun (μ n : Measure (EuclideanSpace ℝ ι)) q')
    (charFun (ν : Measure (EuclideanSpace ℝ ι)) q)
  have k2 := norm_sub_le_norm_sub_add_norm_sub
    (charFun (μ n : Measure (EuclideanSpace ℝ ι)) q')
    (charFun (ν : Measure (EuclideanSpace ℝ ι)) q')
    (charFun (ν : Measure (EuclideanSpace ℝ ι)) q)
  linarith

end LimitsToLearning
