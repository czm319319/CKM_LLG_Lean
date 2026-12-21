import LimitsToLearning.Asymptotics
import LimitsToLearning.CondMoments
import LimitsToLearning.CondKernel
import LimitsToLearning.WeakConvLP
import LimitsToLearning.Subseq
import LimitsToLearning.CharFunDense
import LimitsToLearning.HallHeydeSeq

/-! # Conditional laws and their convergence in probability

The conditional law `condLaw` (the image of the regular conditional probability) and its
convergence in probability in the Lévy–Prokhorov distance, to a deterministic target
(`CondLawTendsto`) or to a random target (`CondLawTendstoRandom`). Properties: (a) transfer to the
regular conditional probability, (b) the conditional CLT bridge from the martingale CLT
(`condLawTendsto_of_martingale`), (c) smaller σ-fields, (d) random projections, (e) the
unconditional limit. -/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
open scoped Matrix

variable {Ω : Type} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Conditional law of `Z` given `m` at `ω`: the image of the regular conditional
probability `condExpKernel P m ω` under `Z`. -/
noncomputable def condLaw {E : Type} [MeasurableSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (Z : Ω → E) (ω : Ω) : Measure E :=
  @Measure.map Ω E mΩ _ Z (@condExpKernel Ω mΩ _ P _ m ω)

/-- The conditional law of `Z n` given `m n` converges in probability to `ν n`, in the
Lévy–Prokhorov distance. The target may move with `n`, as in Proposition K.2. -/
def CondLawTendsto {E : Type} [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ → MeasurableSpace Ω) (Z : ℕ → Ω → E)
    (ν : ℕ → Measure E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => P {ω | ε ≤ levyProkhorovDist (condLaw P (m n) (Z n) ω) (ν n)}) atTop (𝓝 0)

/-- **Random target** (the reading of (K.9) in Proposition K.2): the conditional
law of `Z n` given `m n` is close to a *random* target `ν n ω` in probability, in the
Lévy–Prokhorov distance (Mathlib's `levyProkhorovDist`):
`d_LP(condLaw_n(ω), ν_n(ω)) →_p 0`. The target kernel `ν n : Ω → Measure E` must be
`m n`-measurable (for the Giry σ-algebra on `Measure E`), so it is known given `m n`, as the
paper's `N(0, Σ_n)` with `𝓗`-measurable `Σ_n` is. A constant target `ν n ω = ν n` gives
`CondLawTendsto` (plus the trivial measurability). -/
def CondLawTendstoRandom {E : Type} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ → MeasurableSpace Ω)
    (Z : ℕ → Ω → E) (ν : ℕ → Ω → Measure E) : Prop :=
  (∀ n, Measurable[m n] (ν n)) ∧
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => P {ω | ε ≤ levyProkhorovDist (condLaw P (m n) (Z n) ω) (ν n ω)}) atTop (𝓝 0)

/-! ## Conditional laws as random probability measures -/

section Basic

variable {E : Type} [MeasurableSpace E]

theorem isProbabilityMeasure_condLaw (P : Measure Ω) [IsFiniteMeasure P]
    {Z : Ω → E} (hZ : Measurable Z) (ω : Ω) : IsProbabilityMeasure (condLaw P m₀ Z ω) := by
  unfold condLaw
  exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance

/-- The conditional law as a `ProbabilityMeasure`. -/
noncomputable def condLawPM (P : Measure Ω) [IsFiniteMeasure P]
    {Z : Ω → E} (hZ : Measurable Z) (ω : Ω) : ProbabilityMeasure E :=
  ⟨condLaw P m₀ Z ω, isProbabilityMeasure_condLaw P hZ ω⟩

theorem integral_condLaw [TopologicalSpace E] [OpensMeasurableSpace E] (P : Measure Ω)
    [IsFiniteMeasure P] {Z : Ω → E} (hZ : Measurable Z) (f : E →ᵇ ℝ)
    (ω : Ω) :
    ∫ x, f x ∂(condLaw P m₀ Z ω) = ∫ ω', f (Z ω') ∂(condExpKernel P m₀ ω) := by
  unfold condLaw
  exact integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable

/-- `|∫ f dμ| ≤ ‖f‖` for a probability measure. -/
theorem abs_integral_bcf_le {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α →ᵇ ℝ) : |∫ x, f x ∂μ| ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x) (C := ‖f‖)
    (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  simpa [Real.norm_eq_abs] using this

theorem abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])

theorem stronglyMeasurable_integral_condLaw [TopologicalSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (hm : m₀ ≤ mΩ) {Z : Ω → E} (hZ : Measurable Z)
    (f : E →ᵇ ℝ) : StronglyMeasurable (fun ω => ∫ x, f x ∂(condLaw P m₀ Z ω)) := by
  have h1 : StronglyMeasurable[m₀] (fun ω => ∫ ω', f (Z ω') ∂(condExpKernel P m₀ ω)) :=
    (f.continuous.measurable.comp hZ).stronglyMeasurable.integral_condExpKernel
  have : (fun ω => ∫ x, f x ∂(condLaw P m₀ Z ω)) =
      fun ω => ∫ ω', f (Z ω') ∂(condExpKernel P m₀ ω) :=
    funext fun ω => integral_condLaw P hZ f ω
  rw [this]
  exact h1.mono hm

end Basic

section Characterization

variable {E : Type} [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {m : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E} {ν : Measure E}

/-- Conditional convergence in law gives convergence in probability of every conditional
integral of a bounded continuous function. -/
theorem CondLawTendsto.tendsto_integral [IsFiniteMeasure P] [IsProbabilityMeasure ν]
    (hZ : ∀ n, Measurable (Z n)) (h : CondLawTendsto P m Z (fun _ => ν)) (f : E →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ |∫ x, f x ∂(condLaw P (m n) (Z n) ω) - ∫ x, f x ∂ν|})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδf⟩ := exists_levyProkhorovDist_lt_abs_integral_sub_lt
    (⟨ν, inferInstance⟩ : ProbabilityMeasure E) f hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  exact absurd hω (not_le.2 (hδf (condLawPM (m₀ := m n) P (hZ n) ω) hlt))

/-- Conversely, convergence in probability of the conditional integrals of all bounded continuous
functions gives `CondLawTendsto` (separable `E`). -/
theorem condLawTendsto_of_tendsto_integral [TopologicalSpace.SeparableSpace E] [IsFiniteMeasure P]
    [IsProbabilityMeasure ν] (hZ : ∀ n, Measurable (Z n))
    (h : ∀ f : E →ᵇ ℝ, ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P {ω | ε ≤ |∫ x, f x ∂(condLaw P (m n) (Z n) ω) - ∫ x, f x ∂ν|}) atTop (𝓝 0)) :
    CondLawTendsto P m Z (fun _ => ν) := by
  intro ε hε
  obtain ⟨I, δ, hδ, hI⟩ := exists_finset_levyProkhorovDist_lt
    (⟨ν, inferInstance⟩ : ProbabilityMeasure E) hε
  have hsum : Tendsto (fun n => ∑ f ∈ I,
      P {ω | δ ≤ |∫ x, f x ∂(condLaw P (m n) (Z n) ω) - ∫ x, f x ∂ν|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum I fun f _ => h f δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono ?_).trans (measure_biUnion_finset_le I _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  by_contra hne
  push Not at hne
  exact absurd hω (not_le.2 (hI (condLawPM (m₀ := m n) P (hZ n) ω) fun f hf => hne f hf))

/-- Conditional convergence in law gives `L¹` convergence of conditional integrals. -/
theorem CondLawTendsto.tendsto_integral_abs [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (hm : ∀ n, m n ≤ mΩ) (hZ : ∀ n, Measurable (Z n))
    (h : CondLawTendsto P m Z (fun _ => ν)) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(condLaw P (m n) (Z n) ω) - ∫ x, f x ∂ν| ∂P)
      atTop (𝓝 0) := by
  set φ : ℕ → Ω → ℝ := fun n ω => ∫ x, f x ∂(condLaw P (m n) (Z n) ω) - ∫ x, f x ∂ν with hφ
  have hφm : ∀ n, StronglyMeasurable (φ n) := fun n =>
    (stronglyMeasurable_integral_condLaw (m₀ := m n) P (hm n) (hZ n) f).sub
      stronglyMeasurable_const
  have hbd : ∀ n ω, |φ n ω| ≤ 2 * ‖f‖ := by
    intro n ω
    have := isProbabilityMeasure_condLaw (m₀ := m n) P (hZ n) ω
    calc |φ n ω| ≤ |∫ x, f x ∂(condLaw P (m n) (Z n) ω)| + |∫ x, f x ∂ν| :=
        abs_sub_le_add_abs _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (abs_integral_bcf_le _ f) (abs_integral_bcf_le _ f)
      _ = 2 * ‖f‖ := by ring
  have hmin := tendsto_integral_min_one_abs (P := P) φ (fun n => (hφm n).aestronglyMeasurable)
    fun ε hε => h.tendsto_integral hZ f hε
  set C : ℝ := max 1 (2 * ‖f‖)
  have hle : ∀ n ω, |φ n ω| ≤ C * min 1 |φ n ω| := by
    intro n ω
    rcases le_total |φ n ω| 1 with h1 | h1
    · rw [min_eq_right h1]
      nlinarith [le_max_left 1 (2 * ‖f‖), abs_nonneg (φ n ω)]
    · rw [min_eq_left h1, mul_one]
      exact (hbd n ω).trans (le_max_right _ _)
  have hint : ∀ n, Integrable (fun ω => |φ n ω|) P := fun n =>
    Integrable.of_bound (hφm n).aestronglyMeasurable.norm (2 * ‖f‖)
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hbd n ω)
  have hint' : ∀ n, Integrable (fun ω => C * min 1 |φ n ω|) P := fun n =>
    Integrable.of_bound
      (measurable_const.mul (measurable_const.min
        (continuous_abs.measurable.comp (hφm n).measurable))).aestronglyMeasurable (C * 1)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
          (le_min zero_le_one (abs_nonneg _)))]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (le_trans zero_le_one (le_max_left _ _)))
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_)
    (by simpa using hmin.const_mul C)
  rw [← integral_const_mul]
  exact integral_mono (hint n) (hint' n) (hle n)

/-- **(e) Unconditional limit.** Conditional convergence in law implies convergence in
distribution, by bounded convergence. -/
theorem CondLawTendsto.tendstoInDistribution [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (hm : ∀ n, m n ≤ mΩ) (hZ : ∀ n, Measurable (Z n))
    (h : CondLawTendsto P m Z (fun _ => ν)) :
    TendstoInDistribution Z atTop id (fun _ => P) ν := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hZ n).aemeasurable) aemeasurable_id]
  intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (h.tendsto_integral_abs hm hZ f)
  have hfZ : Integrable (fun ω => f (Z n ω)) P :=
    Integrable.of_bound (f.continuous.measurable.comp (hZ n)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have h1 : ∫ ω, f (Z n ω) ∂P - ∫ ω, f (id ω) ∂ν
      = ∫ ω, (∫ x, f x ∂(condLaw P (m n) (Z n) ω) - ∫ x, f x ∂ν) ∂P := by
    simp_rw [integral_condLaw (m₀ := m n) P (hZ n) f]
    rw [integral_sub (hfZ.integral_condExpKernel (m := m n)) (integrable_const _), integral_const,
      integral_integral_condExpKernel (hm n) hfZ]
    simp
  rw [h1]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs]

/-- **(c) Smaller σ-fields.** Conditional convergence in law given `m n` implies it given any
`m' n ≤ m n`, by `|E[φ | m'] − φ_∞| ≤ E[|φ − φ_∞| | m']`. -/
theorem CondLawTendsto.mono_sigma [TopologicalSpace.SeparableSpace E]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {m' : ℕ → MeasurableSpace Ω}
    (hm : ∀ n, m n ≤ mΩ) (hm' : ∀ n, m' n ≤ m n) (hZ : ∀ n, Measurable (Z n))
    (h : CondLawTendsto P m Z (fun _ => ν)) : CondLawTendsto P m' Z (fun _ => ν) := by
  refine condLawTendsto_of_tendsto_integral hZ fun f ε hε => ?_
  set c := ∫ x, f x ∂ν
  have hfZ : ∀ n, Integrable (fun ω => f (Z n ω)) P := fun n =>
    Integrable.of_bound (f.continuous.measurable.comp (hZ n)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have hm'le : ∀ n, m' n ≤ mΩ := fun n => (hm' n).trans (hm n)
  -- `ψ n` (given `m' n`) is a version of `P[φ n | m' n]` (`φ n` given `m n`)
  have hψ : ∀ n, (fun ω => ∫ x, f x ∂(condLaw P (m' n) (Z n) ω) - c) =ᵐ[P]
      P[fun ω => ∫ x, f x ∂(condLaw P (m n) (Z n) ω) - c | m' n] := by
    intro n
    have e1 := condExp_ae_eq_integral_condExpKernel (hm'le n) (hfZ n)
    have e2 := condExp_condExp_of_le (μ := P) (f := fun ω => f (Z n ω)) (hm' n) (hm n)
    have e3 := condExp_congr_ae (m := m' n)
      (condExp_ae_eq_integral_condExpKernel (hm n) (hfZ n))
    have hfun : (fun ω => ∫ x, f x ∂(condLaw P (m n) (Z n) ω) - c) =
        (fun ω => ∫ ω', f (Z n ω') ∂(condExpKernel P (m n) ω)) - fun _ => c := by
      funext ω
      simp [integral_condLaw (m₀ := m n) P (hZ n) f ω]
    rw [hfun]
    filter_upwards [e1, e2, e3, condExp_sub ((hfZ n).integral_condExpKernel (m := m n))
      (integrable_const c) (m' n)] with ω h1 h2 h3 h4
    rw [h4]
    simp only [Pi.sub_apply]
    rw [condExp_const (hm'le n), ← h3, h2, h1,
      integral_condLaw (m₀ := m' n) P (hZ n) f ω]
  have hψm : ∀ n, StronglyMeasurable
      (fun ω => ∫ x, f x ∂(condLaw P (m' n) (Z n) ω) - c) := fun n =>
    (stronglyMeasurable_integral_condLaw (m₀ := m' n) P (hm'le n) (hZ n) f).sub
      stronglyMeasurable_const
  have hψb : ∀ n ω, |∫ x, f x ∂(condLaw P (m' n) (Z n) ω) - c| ≤ 2 * ‖f‖ := by
    intro n ω
    have := isProbabilityMeasure_condLaw (m₀ := m' n) P (hZ n) ω
    calc _ ≤ |∫ x, f x ∂(condLaw P (m' n) (Z n) ω)| + |c| :=
        abs_sub_le_add_abs _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (abs_integral_bcf_le _ f) (abs_integral_bcf_le _ f)
      _ = 2 * ‖f‖ := by ring
  refine tendsto_measure_abs_ge_of_integral (P := P)
    (fun n ω => ∫ x, f x ∂(condLaw P (m' n) (Z n) ω) - c)
    (fun n => (hψm n).aestronglyMeasurable)
    (fun n => Integrable.of_bound (hψm n).aestronglyMeasurable (2 * ‖f‖)
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hψb n ω)) ?_ hε
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_)
    (h.tendsto_integral_abs hm hZ f)
  exact (integral_congr_ae ((hψ n).mono fun ω h => congrArg (fun x => |x|) h)).trans_le
    (integral_abs_condExp_le _)

end Characterization

/-! ## (d) Random projections -/

/-- **(d) Random projections.** If the conditional law of `Z n` given `H n`
tends to `N(0, I)` and `w n` is `H n`-measurable with `‖w n‖ = 1`, then the conditional law of
`⟪w n, Z n⟫` given `H n` tends to `N(0, 1)`. -/
theorem CondLawTendsto.inner_of_norm_eq_one {ι : Type} [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → MeasurableSpace Ω}
    (hH : ∀ n, H n ≤ mΩ) {Z : ℕ → Ω → EuclideanSpace ℝ ι} (hZ : ∀ n, Measurable (Z n))
    {w : ℕ → Ω → EuclideanSpace ℝ ι} (hw : ∀ n, Measurable[H n] (w n))
    (hw1 : ∀ n ω, ‖w n ω‖ = 1)
    (h : CondLawTendsto P H Z (fun _ => multivariateGaussian 0 1)) :
    CondLawTendsto P H (fun n ω => inner ℝ (w n ω) (Z n ω)) (fun _ => gaussianReal 0 1) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le)
    fun n => measure_mono_ae ?_
  -- freeze `w n` under the regular conditional probability
  have hfreeze : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P (H n) ω), w n ω' = w n ω := by
    have hcoord : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P (H n) ω), w n ω' i = w n ω i := by
      intro i
      exact ae_condExpKernel_eq_self (hH n)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hw n))
    rw [← ae_all_iff] at hcoord
    filter_upwards [hcoord] with ω hω
    rw [← ae_all_iff] at hω
    filter_upwards [hω] with ω' h'
    ext i
    exact h' i
  filter_upwards [hfreeze] with ω hω hmem
  refine hmem.trans ?_
  set w₀ := w n ω
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι => inner ℝ w₀ x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← inner_sub_right, NNReal.coe_one, one_mul, dist_eq_norm]
    calc |inner ℝ w₀ (x - y)| ≤ ‖w₀‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ = ‖x - y‖ := by rw [hw1, one_mul]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι => inner ℝ w₀ x) :=
    (continuous_const.inner continuous_id).measurable
  have hlaw : condLaw P (H n) (fun ω' => inner ℝ (w n ω') (Z n ω')) ω =
      (condLaw P (H n) (Z n) ω).map (fun x => inner ℝ w₀ x) := by
    unfold condLaw
    rw [Measure.map_map hmeas (hZ n)]
    refine Measure.map_congr ?_
    filter_upwards [hω] with ω' h'
    simp [Function.comp, h', w₀]
  have hgauss : (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map
      (fun x => inner ℝ w₀ x) = gaussianReal 0 1 := by
    rw [(measurePreserving_inner_multivariateGaussian Matrix.PosSemidef.one w₀).map_eq]
    congr 1
    · simp
    · have hd : WithLp.ofLp w₀ ⬝ᵥ WithLp.ofLp w₀ = 1 := by
        have h := EuclideanSpace.inner_eq_star_dotProduct w₀ w₀
        rw [star_trivial, real_inner_self_eq_norm_sq, hw1] at h
        rw [← h]; norm_num
      rw [Matrix.one_mulVec, hd]
      simp
  rw [hlaw, ← hgauss]
  have := isProbabilityMeasure_condLaw (m₀ := H n) P (hZ n) ω
  exact levyProkhorovDist_map_le hlip hmeas _ _

/-! ## (b) The conditional CLT -/

section OmegaLevel

omit [StandardBorelSpace Ω]

/-- Integrability of `X` from integrability of `X²` (probability measure). -/
theorem integrable_of_integrable_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX2 : Integrable (fun ω => X ω ^ 2) μ) :
    Integrable X μ :=
  ((memLp_two_iff_integrable_sq hXm).2 hX2).integrable one_le_two

/-- **(b) at one `ω`.** The martingale CLT (`HallHeydeCor31`) for arrays that live under a
sequence of probability measures `μ l`, with conditional moments in set-integral form and a
positive limit `v` of the predictable quadratic variation. Conclusion: the characteristic
function of the row sum converges to that of `N(0, v)`. -/
theorem tendsto_charFun_sum_of_setIntegral (hHH : Assumed.HallHeydeCor31)
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)] (k : ℕ → ℕ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ l i, F l i ≤ mΩ)
    (hF_mono : ∀ l i, F l i ≤ F l (i + 1))
    (X V : ℕ → ℕ → Ω → ℝ) (hXm : ∀ l i, Measurable[F l (i + 1)] (X l i))
    (hX2 : ∀ l i, Integrable (fun ω => X l i ω ^ 2) (μ l))
    (hmds : ∀ l i C, MeasurableSet[F l i] C → ∫ ω in C, X l i ω ∂(μ l) = 0)
    (hVm : ∀ l i, Measurable[F l i] (V l i)) (hVi : ∀ l i, Integrable (V l i) (μ l))
    (hV : ∀ l i C, MeasurableSet[F l i] C →
      ∫ ω in C, X l i ω ^ 2 ∂(μ l) = ∫ ω in C, V l i ω ∂(μ l))
    {v : ℝ} (hv : 0 < v)
    (hpqv : ∀ c : ℝ, 0 < c → Tendsto (fun l => μ l {ω | c ≤
      |∑ i ∈ Finset.range (k l), V l i ω - v|}) atTop (𝓝 0))
    (hlind : ∀ j : ℕ, ∃ L : ℕ → ℕ → Ω → ℝ,
      (∀ l i, Measurable[F l i] (L l i)) ∧ (∀ l i, Integrable (L l i) (μ l)) ∧
      (∀ l i C, MeasurableSet[F l i] C →
        ∫ ω in C, Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|} (fun x => x ^ 2) (X l i ω)
          ∂(μ l) = ∫ ω in C, L l i ω ∂(μ l)) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun l => μ l {ω | c ≤
        ∑ i ∈ Finset.range (k l), L l i ω}) atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun l => ∫ ω, Complex.exp ((s : ℂ) * ((∑ i ∈ Finset.range (k l), X l i ω : ℝ) : ℂ)
      * Complex.I)
      ∂(μ l)) atTop (𝓝 (Complex.exp (-((v : ℂ) * (s : ℂ) ^ 2 / 2)))) := by
  set r := Real.sqrt v with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hv
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv.le
  have hXsm : ∀ l i, StronglyMeasurable (X l i) := fun l i =>
    ((hXm l i).mono (hF_le l (i + 1)) le_rfl).stronglyMeasurable
  have hXi : ∀ l i, Integrable (X l i) (μ l) := fun l i =>
    integrable_of_integrable_sq (hXsm l i).aestronglyMeasurable (hX2 l i)
  -- the rescaled array, indexed from `1` as in `HallHeydeCor31`
  let X' : ℕ → ℕ → Ω → ℝ := fun l i ω => match i with
    | 0 => 0
    | i + 1 => X l i ω / r
  have hX' : ∀ l i ω, X' l (i + 1) ω = X l i ω / r := fun _ _ _ => rfl
  have hsq : ∀ l i ω, X' l (i + 1) ω ^ 2 = X l i ω ^ 2 / v := by
    intro l i ω; rw [hX', div_pow, hr2]
  have hX'2 : ∀ l i, Integrable (fun ω => X' l (i + 1) ω ^ 2) (μ l) := by
    intro l i; simp_rw [hsq]; exact (hX2 l i).div_const v
  -- (i) martingale differences
  have hmds' : ∀ l i, (μ l)[X' l (i + 1) | F l i] =ᵐ[μ l] 0 := by
    intro l i
    refine condExp_ae_eq_of_setIntegral_eq (hF_le l i) ((hXi l i).div_const r)
      (integrable_zero _ _ _) stronglyMeasurable_zero fun C hC => ?_
    simp only [hX', integral_div, hmds l i C hC, zero_div, Pi.zero_apply, integral_zero]
  -- (ii) predictable quadratic variation
  have hpq_ce : ∀ l i, (μ l)[fun ω => X' l (i + 1) ω ^ 2 | F l i] =ᵐ[μ l]
      fun ω => V l i ω / v := by
    intro l i
    refine condExp_ae_eq_of_setIntegral_eq (hF_le l i) (hX'2 l i) ((hVi l i).div_const v)
      ((hVm l i).div_const v).stronglyMeasurable fun C hC => ?_
    simp_rw [hsq]
    rw [integral_div, integral_div, hV l i C hC]
  have hpqv' : ∀ ε : ℝ, 0 < ε → Tendsto (fun l => μ l {ω | ε ≤
      |∑ i ∈ Finset.range (k l), ((μ l)[fun ω => X' l (i + 1) ω ^ 2 | F l i]) ω - 1|})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hpqv (ε * v) (mul_pos hε hv)) (fun _ => zero_le) fun l => measure_mono_ae ?_
    have hall : ∀ᵐ ω ∂(μ l), ∀ i, ((μ l)[fun ω => X' l (i + 1) ω ^ 2 | F l i]) ω = V l i ω / v :=
      ae_all_iff.2 fun i => hpq_ce l i
    filter_upwards [hall] with ω hω hmem
    rw [Finset.sum_congr rfl fun i _ => hω i, ← Finset.sum_div, div_sub_one hv.ne',
      abs_div, abs_of_pos hv, le_div_iff₀ hv] at hmem
    exact hmem
  -- (iii) conditional Lindeberg, by comparison with the level `1/(j+1) < ε r`
  have hlind' : ∀ ε : ℝ, 0 < ε → ∀ ε' : ℝ, 0 < ε' → Tendsto (fun l => μ l {ω | ε' ≤
      |∑ i ∈ Finset.range (k l),
        ((μ l)[{ω | ε < |X' l (i + 1) ω|}.indicator (fun ω => X' l (i + 1) ω ^ 2) | F l i]) ω|})
      atTop (𝓝 0) := by
    intro ε hε ε' hε'
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (mul_pos hε hr)
    obtain ⟨L, hLm, hLi, hLC, hLlim⟩ := hlind j
    set η : ℝ := 1 / ((j : ℝ) + 1)
    have hη : 0 < η := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLlim (ε' * v) (mul_pos hε' hv)) (fun _ => zero_le) fun l => measure_mono_ae ?_
    -- comparison functions
    let A : ℕ → Ω → ℝ := fun i =>
      {ω | ε < |X' l (i + 1) ω|}.indicator (fun ω => X' l (i + 1) ω ^ 2)
    let B : ℕ → Ω → ℝ := fun i ω =>
      Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2) (X l i ω) / v
    have hAB : ∀ i ω, A i ω ≤ B i ω := by
      intro i ω
      simp only [A, B, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h1 : ε < |X' l (i + 1) ω|
      · have h2 : η < |X l i ω| := by
          rw [hX', abs_div, abs_of_pos hr, lt_div_iff₀ hr] at h1
          linarith
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          hsq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        split_ifs <;> positivity
    have hA0 : ∀ i ω, 0 ≤ A i ω := by
      intro i ω
      simp only [A, Set.indicator_apply]
      split_ifs <;> positivity
    have hAm : ∀ i, MeasurableSet {ω | ε < |X' l (i + 1) ω|} := fun i =>
      measurableSet_lt measurable_const (((hXsm l i).measurable.div_const r).abs)
    have hAi : ∀ i, Integrable (A i) (μ l) := fun i => (hX'2 l i).indicator (hAm i)
    have hg : Measurable (Set.indicator {x : ℝ | η < |x|} (fun x : ℝ => x ^ 2)) :=
      (measurable_id.pow_const 2).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    have hBi : ∀ i, Integrable (B i) (μ l) := by
      intro i
      refine Integrable.div_const ?_ v
      refine (hX2 l i).mono' (hg.comp (hXsm l i).measurable).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]
      · simp only [abs_zero]; positivity
    have hBce : ∀ i, (μ l)[B i | F l i] =ᵐ[μ l] fun ω => L l i ω / v := by
      intro i
      refine condExp_ae_eq_of_setIntegral_eq (hF_le l i) (hBi i) ((hLi l i).div_const v)
        ((hLm l i).div_const v).stronglyMeasurable fun C hC => ?_
      simp only [B]
      rw [integral_div, integral_div, hLC l i C hC]
    have hall : ∀ᵐ ω ∂(μ l), ∀ i, 0 ≤ ((μ l)[A i | F l i]) ω ∧
        ((μ l)[A i | F l i]) ω ≤ L l i ω / v := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [condExp_nonneg (m := F l i) (Eventually.of_forall (hA0 i)),
        condExp_mono (m := F l i) (hAi i) (hBi i) (Eventually.of_forall (hAB i)), hBce i]
        with ω h1 h2 h3
      exact ⟨h1, h2.trans_eq h3⟩
    filter_upwards [hall] with ω hω hmem
    have hmem' : ε' ≤ |∑ i ∈ Finset.range (k l), ((μ l)[A i | F l i]) ω| := hmem
    have key0 : 0 ≤ ∑ i ∈ Finset.range (k l), ((μ l)[A i | F l i]) ω :=
      Finset.sum_nonneg fun i _ => (hω i).1
    have key : ∑ i ∈ Finset.range (k l), ((μ l)[A i | F l i]) ω ≤
        (∑ i ∈ Finset.range (k l), L l i ω) / v := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => (hω i).2
    rw [abs_of_nonneg key0] at hmem'
    show ε' * v ≤ ∑ i ∈ Finset.range (k l), L l i ω
    rw [← le_div_iff₀ hv]
    exact hmem'.trans key
  -- apply the martingale CLT
  have hTD := hallHeyde_seq hHH μ k F X' hF_le hF_mono
    (fun l i => ((hXm l i).div_const r).stronglyMeasurable) hX'2 hmds' hpqv' hlind'
  have h1 := hTD.tendsto_charFun (s * r)
  have hr2c : (r : ℂ) ^ 2 = v := by exact_mod_cast hr2
  have hlim : charFun ((gaussianReal 0 1).map id) (s * r) =
      Complex.exp (-((v : ℂ) * (s : ℂ) ^ 2 / 2)) := by
    rw [Measure.map_id, charFun_gaussianReal]
    congr 1
    push_cast
    rw [mul_pow, hr2c]
    ring
  rw [hlim] at h1
  refine h1.congr fun l => ?_
  have hSm : Measurable (fun ω => ∑ i ∈ Finset.range (k l), X' l (i + 1) ω) :=
    Finset.measurable_sum _ fun i _ => (hXsm l i).measurable.div_const r
  rw [charFun_apply_real, integral_map hSm.aemeasurable (by fun_prop)]
  congr 1
  funext ω
  have hreal : s * r * (∑ i ∈ Finset.range (k l), X' l (i + 1) ω) =
      s * ∑ i ∈ Finset.range (k l), X l i ω := by
    simp only [hX']
    rw [← Finset.sum_div]
    field_simp
  rw [← Complex.ofReal_mul, hreal, Complex.ofReal_mul]

end OmegaLevel

/-! ## (a) Transfer to the regular conditional probability -/

section Transfer

/-- `σ(e_j : j < i)` for a finite array of real variables, indexed by `i : ℕ`. For `t : Fin T`,
`arrayFiltration H e t = H ⊔ eFil e t` definitionally. -/
def eFil {T : ℕ} (e : Fin T → Ω → ℝ) (i : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : Fin T) (_ : (j : ℕ) < i), MeasurableSpace.comap (e j) inferInstance

omit [StandardBorelSpace Ω] in
theorem eFil_le {T : ℕ} {e : Fin T → Ω → ℝ} (he : ∀ j, Measurable (e j)) (i : ℕ) :
    eFil e i ≤ mΩ :=
  iSup₂_le fun j _ => (he j).comap_le

omit mΩ [StandardBorelSpace Ω] in
theorem eFil_mono {T : ℕ} (e : Fin T → Ω → ℝ) {i i' : ℕ} (h : i ≤ i') :
    eFil e i ≤ eFil e i' :=
  iSup₂_mono' fun j hj => ⟨j, lt_of_lt_of_le hj h, le_rfl⟩

omit mΩ [StandardBorelSpace Ω] in
theorem arrayFiltration_eq {T : ℕ} (H : MeasurableSpace Ω) (e : Fin T → Ω → ℝ) (t : Fin T) :
    arrayFiltration H e t = H ⊔ eFil e t := rfl

/-- **Freezing** an `H ∨ σ(e_j : j < i)`-measurable function under `condExpKernel P H ω`: a
`σ(e_j : j < i)`-measurable version, for `P`-a.e. `ω`. -/
theorem exists_frozen {P : Measure Ω} [IsFiniteMeasure P] (hH : m₀ ≤ mΩ) {T : ℕ}
    {e : Fin T → Ω → ℝ} (he : ∀ j, Measurable (e j)) (i : ℕ) {g : Ω → ℝ}
    (hg : Measurable[m₀ ⊔ eFil e i] g) :
    ∃ gf : Ω → Ω → ℝ, (∀ ω, Measurable[eFil e i] (gf ω)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m₀ ω), g ω' = gf ω ω' := by
  have heq := iSup_comap_eq_comap_pi e (fun j => (j : ℕ) < i)
  have hg' : Measurable[m₀ ⊔ MeasurableSpace.comap
      (fun ω (j : {j : Fin T // (j : ℕ) < i}) => e j ω) MeasurableSpace.pi] g := by
    rw [← heq]; exact hg
  obtain ⟨Φ, hΦ, hgΦ⟩ := exists_factor_of_measurable_sup_comap hg'
  refine ⟨fun ω ω' => Φ (ω, fun j => e j ω'), fun ω => ?_, ?_⟩
  · have h1 : Measurable (fun y : {j : Fin T // (j : ℕ) < i} → ℝ => Φ (ω, y)) :=
      hΦ.comp (measurable_const.prodMk measurable_id)
    have h2 := h1.comp (comap_measurable (fun ω' (j : {j : Fin T // (j : ℕ) < i}) => e j ω'))
    change Measurable[⨆ (j : Fin T) (_ : (j : ℕ) < i), MeasurableSpace.comap (e j) inferInstance] _
    rw [heq]
    exact h2
  · have hY : Measurable (fun ω' (j : {j : Fin T // (j : ℕ) < i}) => e j ω') :=
      measurable_pi_iff.mpr fun j => he _
    filter_upwards [ae_condExpKernel_freeze (P := P) hH hY hΦ] with ω hω
    filter_upwards [hω] with ω' h'
    rw [hgΦ ω']
    exact h'

/-- **Transfer** of a zero-set-integral property from `P` (on `H ∨ σ(e_j : j < i)`) to
`condExpKernel P H ω` (on `σ(e_j : j < i)`), for `P`-a.e. `ω`. -/
theorem ae_transfer_zero {P : Measure Ω} [IsFiniteMeasure P] (hH : m₀ ≤ mΩ) {T : ℕ}
    {e : Fin T → Ω → ℝ} (he : ∀ j, Measurable (e j)) (i : ℕ) {f : Ω → ℝ}
    (hf : Integrable f P) (h0 : ∀ A, MeasurableSet[m₀ ⊔ eFil e i] A → ∫ ω in A, f ω ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ C, MeasurableSet[eFil e i] C →
      ∫ ω' in C, f ω' ∂(condExpKernel P m₀ ω) = 0 := by
  filter_upwards [ae_setIntegral_condExpKernel_eq_zero hH (eFil_le he i)
    (countablyGenerated_iSup_comap e _) le_sup_left le_sup_right hf h0] with ω hω
  exact hω.2

omit [StandardBorelSpace Ω] in
/-- A `CondEq` statement between nonnegative functions, in signed set-integral form. -/
theorem CondEq.setIntegral_eq {P : Measure Ω} (hG : m₀ ≤ mΩ) {f g : Ω → ℝ}
    (hf : Integrable f P) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hgm : Measurable[m₀] g)
    (h : CondEq P m₀ f g) :
    Integrable g P ∧ ∀ A, MeasurableSet[m₀] A → ∫ ω in A, f ω ∂P = ∫ ω in A, g ω ∂P := by
  have hgm' : Measurable g := hgm.mono hG le_rfl
  have hfin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P < ⊤ := by
    have := h Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [← this]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).1 hf.2
  have hgi : Integrable g P :=
    ⟨hgm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)).2 hfin⟩
  refine ⟨hgi, fun A hA => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgi.aestronglyMeasurable.restrict,
    h A hA]

omit [StandardBorelSpace Ω] in
/-- Markov's inequality with the bounded transform `min 1 |·|`. -/
theorem measure_le_abs_le_integral_min {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ}
    (hW : Measurable W) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |W ω|} ≤ ENNReal.ofReal ((∫ ω, min 1 |W ω| ∂μ) / min 1 c) := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hWm : Measurable (fun ω => min 1 |W ω|) :=
    measurable_const.min (continuous_abs.measurable.comp hW)
  have hint : Integrable (fun ω => min 1 |W ω|) μ :=
    Integrable.of_bound hWm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => le_min zero_le_one (abs_nonneg (W ω))) hint (min 1 c)
  have hsub : {ω | c ≤ |W ω|} ⊆ {ω | min 1 c ≤ min 1 |W ω|} := fun ω hω => by
    show min 1 c ≤ min 1 |W ω|
    exact min_le_min_left 1 hω
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hm1]
  calc μ.real {ω | c ≤ |W ω|} * min 1 c ≤ μ.real {ω | min 1 c ≤ min 1 |W ω|} * min 1 c :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) hm1.le
    _ ≤ ∫ ω, min 1 |W ω| ∂μ := by linarith [h1]

omit mΩ [StandardBorelSpace Ω] in
/-- `∑ i < N, (if h : i < N then f ⟨i, h⟩ else 0) = ∑ t, f t`. -/
theorem sum_range_dite {N : ℕ} (f : Fin N → ℝ) :
    ∑ i ∈ Finset.range N, (if h : i < N then f ⟨i, h⟩ else 0) = ∑ t, f t := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < N then f ⟨i, h⟩ else 0)]
  simp

omit mΩ [StandardBorelSpace Ω] in
theorem sum_range_dite_fun {N : ℕ} (f : Fin N → Ω → ℝ) (ω : Ω) :
    ∑ i ∈ Finset.range N, (if h : i < N then f ⟨i, h⟩ else 0) ω = ∑ t, f t ω := by
  rw [← sum_range_dite (fun t => f t ω)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

end Transfer

/-! ## (b) The conditional CLT bridge -/

section Bridge

/-- **(a) + (b) for one direction `q`.** Under the regular conditional probability given `H n`,
for `P`-a.e. `ω`, along any subsequence `σ` on which the conditional (given `H`) mean of
`min 1 |PQV − v|` and of `min 1 |Lindeberg sum|` (levels `1/(k+1)`) tend to `0` at `ω`, the
conditional characteristic function of `⟪q, Z⟫` converges to that of `N(0, v)`. The
`H`-measurable argument of the array is fixed at `ω` (`exists_frozen`), and its
martingale-difference, PQV and Lindeberg identities are transferred (`ae_transfer_zero`) to
`σ(e_j : j < t)` under `condExpKernel`, where `HallHeydeCor31` applies
(`tendsto_charFun_sum_of_setIntegral`). -/
theorem ae_tendsto_charFun_condLaw (hHH : Assumed.HallHeydeCor31) {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type} [Fintype ι]
    (T : ℕ → ℕ) (H : ℕ → MeasurableSpace Ω) (hH : ∀ n, H n ≤ mΩ)
    (e : (n : ℕ) → Fin (T n) → Ω → ℝ) (he : ∀ n t, Measurable (e n t))
    (Z : ℕ → Ω → EuclideanSpace ℝ ι) (hZ : ∀ n, Measurable (Z n))
    (q : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v)
    (X V : (n : ℕ) → Fin (T n) → Ω → ℝ) (L : ℕ → (n : ℕ) → Fin (T n) → Ω → ℝ)
    (hXm : ∀ n (t : Fin (T n)), Measurable[H n ⊔ eFil (e n) ((t : ℕ) + 1)] (X n t))
    (hX2 : ∀ n t, Integrable (fun ω => X n t ω ^ 2) P)
    (hmds : ∀ n t A, MeasurableSet[arrayFiltration (H n) (e n) t] A →
      ∫ ω in A, X n t ω ∂P = 0)
    (hVm : ∀ n t, Measurable[arrayFiltration (H n) (e n) t] (V n t))
    (hV0 : ∀ n t ω, 0 ≤ V n t ω)
    (hV : ∀ n t, CondEq P (arrayFiltration (H n) (e n) t) (fun ω => X n t ω ^ 2) (V n t))
    (hLm : ∀ (k : ℕ) n t, Measurable[arrayFiltration (H n) (e n) t] (L k n t))
    (hL0 : ∀ (k : ℕ) n t ω, 0 ≤ L k n t ω)
    (hLC : ∀ (k : ℕ) n t, CondEq P (arrayFiltration (H n) (e n) t)
      (fun ω => Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2) (X n t ω))
      (L k n t))
    (hsum : ∀ n, ∀ᵐ ω ∂P, inner ℝ q (Z n ω) = ∑ t, X n t ω) :
    ∀ᵐ ω ∂P, ∀ σ : ℕ → ℕ,
      Tendsto (fun l => ∫ ω', min 1 |∑ t, V (σ l) t ω' - v|
        ∂(condExpKernel P (H (σ l)) ω)) atTop (𝓝 0) →
      (∀ k, Tendsto (fun l => ∫ ω', min 1 |∑ t, L k (σ l) t ω'|
        ∂(condExpKernel P (H (σ l)) ω)) atTop (𝓝 0)) →
      ∀ s : ℝ, Tendsto (fun l => charFun (condLaw P (H (σ l)) (Z (σ l)) ω) (s • q))
        atTop (𝓝 (Complex.exp (-((v : ℂ) * (s : ℂ) ^ 2 / 2)))) := by
  -- `P`-level facts
  have hGle : ∀ n (t : Fin (T n)), arrayFiltration (H n) (e n) t ≤ mΩ := fun n t =>
    sup_le (hH n) (eFil_le (he n) _)
  have hXsm : ∀ n t, Measurable (X n t) := fun n t =>
    (hXm n t).mono (sup_le (hH n) (eFil_le (he n) _)) le_rfl
  have hXi : ∀ n t, Integrable (X n t) P := fun n t =>
    integrable_of_integrable_sq (hXsm n t).aestronglyMeasurable (hX2 n t)
  have hVP := fun n (t : Fin (T n)) => (hV n t).setIntegral_eq (hGle n t) (hX2 n t)
    (fun ω => sq_nonneg _) (hV0 n t) (hVm n t)
  have hgk : ∀ k : ℕ, Measurable
      (Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x : ℝ => x ^ 2)) := fun k =>
    (measurable_id.pow_const 2).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hZki : ∀ (k : ℕ) n (t : Fin (T n)), Integrable (fun ω =>
      Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2) (X n t ω)) P :=
    fun k n t => (hX2 n t).mono' ((hgk k).comp (hXsm n t)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg (sq_nonneg _)]
        · simp only [abs_zero]; positivity)
  have hZk0 : ∀ (k : ℕ) n (t : Fin (T n)) ω, 0 ≤
      Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2) (X n t ω) :=
    fun k n t ω => by simp only [Set.indicator_apply]; split_ifs <;> positivity
  have hLP := fun (k : ℕ) n (t : Fin (T n)) => (hLC k n t).setIntegral_eq (hGle n t) (hZki k n t) (hZk0 k n t)
    (hL0 k n t) (hLm k n t)
  -- the arrays with their `H n`-measurable argument fixed at `ω`
  choose Xf hXfm hXf using fun n (t : Fin (T n)) =>
    exists_frozen (P := P) (hH n) (he n) ((t : ℕ) + 1) (hXm n t)
  choose Vf hVfm hVf using fun n (t : Fin (T n)) =>
    exists_frozen (P := P) (hH n) (he n) (t : ℕ) (hVm n t)
  choose Lf hLfm hLf using fun k n (t : Fin (T n)) =>
    exists_frozen (P := P) (hH n) (he n) (t : ℕ) (hLm k n t)
  -- transferred identities, for `P`-a.e. `ω`
  have aX : ∀ᵐ ω ∂P, ∀ n (t : Fin (T n)), ∀ᵐ ω' ∂(condExpKernel P (H n) ω), X n t ω' = Xf n t ω ω' :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun t => hXf n t
  have aV : ∀ᵐ ω ∂P, ∀ n (t : Fin (T n)), ∀ᵐ ω' ∂(condExpKernel P (H n) ω), V n t ω' = Vf n t ω ω' :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun t => hVf n t
  have aL : ∀ᵐ ω ∂P, ∀ (k : ℕ) n (t : Fin (T n)), ∀ᵐ ω' ∂(condExpKernel P (H n) ω),
      L k n t ω' = Lf k n t ω ω' :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun t => hLf k n t
  have aX2 : ∀ᵐ ω ∂P, ∀ n (t : Fin (T n)), Integrable (fun ω' => X n t ω' ^ 2) (condExpKernel P (H n) ω) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun t => (hX2 n t).condExpKernel_ae
  have aVi : ∀ᵐ ω ∂P, ∀ n (t : Fin (T n)), Integrable (V n t) (condExpKernel P (H n) ω) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun t => (hVP n t).1.condExpKernel_ae
  have aLi : ∀ᵐ ω ∂P, ∀ (k : ℕ) n (t : Fin (T n)), Integrable (L k n t) (condExpKernel P (H n) ω) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun t =>
      (hLP k n t).1.condExpKernel_ae
  have aZi : ∀ᵐ ω ∂P, ∀ (k : ℕ) n (t : Fin (T n)), Integrable (fun ω' =>
      Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2) (X n t ω'))
      (condExpKernel P (H n) ω) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun t =>
      (hZki k n t).condExpKernel_ae
  have aM : ∀ᵐ ω ∂P, ∀ n (t : Fin (T n)) C, MeasurableSet[eFil (e n) t] C →
      ∫ ω' in C, X n t ω' ∂(condExpKernel P (H n) ω) = 0 :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun t =>
      ae_transfer_zero (hH n) (he n) t (hXi n t) (hmds n t)
  have aQ : ∀ᵐ ω ∂P, ∀ n (t : Fin (T n)) C, MeasurableSet[eFil (e n) t] C →
      ∫ ω' in C, (X n t ω' ^ 2 - V n t ω') ∂(condExpKernel P (H n) ω) = 0 :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun t =>
      ae_transfer_zero (hH n) (he n) t ((hX2 n t).sub (hVP n t).1) fun A hA => by
        rw [integral_sub (hX2 n t).integrableOn (hVP n t).1.integrableOn, (hVP n t).2 A hA,
          sub_self]
  have aG : ∀ᵐ ω ∂P, ∀ (k : ℕ) n (t : Fin (T n)) C, MeasurableSet[eFil (e n) t] C →
      ∫ ω' in C, (Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2) (X n t ω')
        - L k n t ω') ∂(condExpKernel P (H n) ω) = 0 :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun t =>
      ae_transfer_zero (hH n) (he n) t ((hZki k n t).sub (hLP k n t).1) fun A hA => by
        rw [integral_sub (hZki k n t).integrableOn (hLP k n t).1.integrableOn,
          (hLP k n t).2 A hA, sub_self]
  have aS : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ ω' ∂(condExpKernel P (H n) ω),
      inner ℝ q (Z n ω') = ∑ t, X n t ω' :=
    ae_all_iff.2 fun n => ae_ae_condExpKernel_of_ae (hH n) (hsum n)
  filter_upwards [aX, aV, aL, aX2, aVi, aLi, aZi, aM, aQ, aG, aS] with ω hX hV' hL hX2' hVi hLi
    hZi hM hQ hG hS
  intro σ hpq hli s
  -- the array at `ω`, under `μ l = condExpKernel P (H (σ l)) ω`
  let Xa : ℕ → ℕ → Ω → ℝ := fun l i =>
    if h : i < T (σ l) then Xf (σ l) ⟨i, h⟩ ω else 0
  let Va : ℕ → ℕ → Ω → ℝ := fun l i =>
    if h : i < T (σ l) then Vf (σ l) ⟨i, h⟩ ω else 0
  let La : ℕ → ℕ → ℕ → Ω → ℝ := fun k l i =>
    if h : i < T (σ l) then Lf k (σ l) ⟨i, h⟩ ω else 0
  have hXa : ∀ l i (h : i < T (σ l)), Xa l i = Xf (σ l) ⟨i, h⟩ ω := fun l i h => by
    simp only [Xa, h, ↓reduceDIte]
  have hXa' : ∀ l i, ¬ i < T (σ l) → Xa l i = 0 := fun l i h => by
    simp only [Xa, h, ↓reduceDIte]
  have hVa : ∀ l i (h : i < T (σ l)), Va l i = Vf (σ l) ⟨i, h⟩ ω := fun l i h => by
    simp only [Va, h, ↓reduceDIte]
  have hVa' : ∀ l i, ¬ i < T (σ l) → Va l i = 0 := fun l i h => by
    simp only [Va, h, ↓reduceDIte]
  have hLa : ∀ k l i (h : i < T (σ l)), La k l i = Lf k (σ l) ⟨i, h⟩ ω :=
    fun k l i h => by simp only [La, h, ↓reduceDIte]
  have hLa' : ∀ k l i, ¬ i < T (σ l) → La k l i = 0 := fun k l i h => by
    simp only [La, h, ↓reduceDIte]
  have hsumX : ∀ l, ∀ᵐ ω' ∂(condExpKernel P (H (σ l)) ω),
      ∑ i ∈ Finset.range (T (σ l)), Xa l i ω' = inner ℝ q (Z (σ l) ω') := by
    intro l
    filter_upwards [hS (σ l), ae_all_iff.2 (hX (σ l))] with ω' h1 h2
    rw [h1]
    simp only [Xa]
    rw [sum_range_dite_fun (fun t => Xf (σ l) t ω) ω']
    exact Finset.sum_congr rfl fun t _ => (h2 t).symm
  have hsumV : ∀ l, ∀ᵐ ω' ∂(condExpKernel P (H (σ l)) ω),
      ∑ i ∈ Finset.range (T (σ l)), Va l i ω' = ∑ t, V (σ l) t ω' := by
    intro l
    filter_upwards [ae_all_iff.2 (hV' (σ l))] with ω' h2
    simp only [Va]
    rw [sum_range_dite_fun (fun t => Vf (σ l) t ω) ω']
    exact Finset.sum_congr rfl fun t _ => (h2 t).symm
  have hsumL : ∀ (k : ℕ) l, ∀ᵐ ω' ∂(condExpKernel P (H (σ l)) ω),
      ∑ i ∈ Finset.range (T (σ l)), La k l i ω' = ∑ t, L k (σ l) t ω' := by
    intro k l
    filter_upwards [ae_all_iff.2 (hL k (σ l))] with ω' h2
    simp only [La]
    rw [sum_range_dite_fun (fun t => Lf k (σ l) t ω) ω']
    exact Finset.sum_congr rfl fun t _ => (h2 t).symm
  have hlim : ∀ (c : ℝ), 0 < c → ∀ (W : ℕ → Ω → ℝ) (Wa : ℕ → Ω → ℝ),
      (∀ l, Measurable (W l)) →
      (∀ l, ∀ᵐ ω' ∂(condExpKernel P (H (σ l)) ω), Wa l ω' = W l ω') →
      Tendsto (fun l => ∫ ω', min 1 |W l ω'| ∂(condExpKernel P (H (σ l)) ω)) atTop (𝓝 0) →
      Tendsto (fun l => condExpKernel P (H (σ l)) ω {ω' | c ≤ |Wa l ω'|}) atTop (𝓝 0) := by
    intro c hc W Wa hW hWa hint
    have h0 : Tendsto (fun l => ENNReal.ofReal
        ((∫ ω', min 1 |W l ω'| ∂(condExpKernel P (H (σ l)) ω)) / min 1 c)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hint.div_const (min 1 c))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun l => (measure_mono_ae ?_).trans (measure_le_abs_le_integral_min (hW l) hc)
    filter_upwards [hWa l] with ω' h hmem
    rwa [← h]
  have hlindA : ∀ k : ℕ, ∃ L' : ℕ → ℕ → Ω → ℝ,
      (∀ l i, Measurable[eFil (e (σ l)) i] (L' l i)) ∧
      (∀ l i, Integrable (L' l i) (condExpKernel P (H (σ l)) ω)) ∧
      (∀ l i C, MeasurableSet[eFil (e (σ l)) i] C →
        ∫ ω' in C, Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2) (Xa l i ω')
          ∂(condExpKernel P (H (σ l)) ω) = ∫ ω' in C, L' l i ω' ∂(condExpKernel P (H (σ l)) ω)) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun l => condExpKernel P (H (σ l)) ω {ω' | c ≤
        ∑ i ∈ Finset.range (T (σ l)), L' l i ω'}) atTop (𝓝 0) := by
    intro k
    refine ⟨La k, ?_, ?_, ?_, ?_⟩
    · intro l i
      by_cases h : i < T (σ l)
      · rw [hLa k l i h]; exact hLfm k (σ l) ⟨i, h⟩ ω
      · rw [hLa' k l i h]; exact measurable_const
    · intro l i
      by_cases h : i < T (σ l)
      · rw [hLa k l i h]; exact (hLi k (σ l) ⟨i, h⟩).congr (hL k (σ l) ⟨i, h⟩)
      · rw [hLa' k l i h]; exact integrable_zero _ _ _
    · intro l i C hC
      by_cases h : i < T (σ l)
      · rw [hXa l i h, hLa k l i h]
        have e1 := hG k (σ l) ⟨i, h⟩ C hC
        rw [integral_sub ((hZi k (σ l) ⟨i, h⟩).integrableOn) (hLi k (σ l) ⟨i, h⟩).integrableOn,
          sub_eq_zero] at e1
        rw [integral_congr_ae (ae_restrict_of_ae ((hX (σ l) ⟨i, h⟩).mono fun ω' h' =>
            congrArg (Set.indicator {x : ℝ | 1 / ((k : ℝ) + 1) < |x|} (fun x => x ^ 2))
              h'.symm)), e1]
        exact integral_congr_ae (ae_restrict_of_ae (hL k (σ l) ⟨i, h⟩))
      · rw [hXa' l i h, hLa' k l i h]; simp
    · intro c hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hlim c hc (fun l ω' => ∑ t, L k (σ l) t ω')
          (fun l ω' => ∑ i ∈ Finset.range (T (σ l)), La k l i ω')
          (fun l => Finset.measurable_sum _ fun t _ =>
            (hLm k (σ l) t).mono (hGle (σ l) t) le_rfl)
          (hsumL k) (hli k)) (fun _ => zero_le) fun l => measure_mono fun ω' hω' => ?_
      exact (show c ≤ _ from hω').trans (le_abs_self _)
  have : ∀ l, IsProbabilityMeasure (condExpKernel P (H (σ l)) ω) := fun l => inferInstance
  have hmain := tendsto_charFun_sum_of_setIntegral hHH
    (fun l => condExpKernel P (H (σ l)) ω) (fun l => T (σ l)) (fun l i => eFil (e (σ l)) i)
    (fun l i => eFil_le (he (σ l)) i) (fun l i => eFil_mono (e (σ l)) (Nat.le_succ i)) Xa Va
    (fun l i => by
      by_cases h : i < T (σ l)
      · rw [hXa l i h]; exact hXfm (σ l) ⟨i, h⟩ ω
      · rw [hXa' l i h]; exact measurable_const)
    (fun l i => by
      by_cases h : i < T (σ l)
      · rw [hXa l i h]
        exact (hX2' (σ l) ⟨i, h⟩).congr
          ((hX (σ l) ⟨i, h⟩).mono fun ω' h' => congrArg (· ^ 2) h')
      · rw [hXa' l i h]; simp)
    (fun l i C hC => by
      by_cases h : i < T (σ l)
      · rw [hXa l i h, ← hM (σ l) ⟨i, h⟩ C hC]
        exact integral_congr_ae (ae_restrict_of_ae ((hX (σ l) ⟨i, h⟩).mono fun _ h' => h'.symm))
      · rw [hXa' l i h]; simp)
    (fun l i => by
      by_cases h : i < T (σ l)
      · rw [hVa l i h]; exact hVfm (σ l) ⟨i, h⟩ ω
      · rw [hVa' l i h]; exact measurable_const)
    (fun l i => by
      by_cases h : i < T (σ l)
      · rw [hVa l i h]; exact (hVi (σ l) ⟨i, h⟩).congr (hV' (σ l) ⟨i, h⟩)
      · rw [hVa' l i h]; exact integrable_zero _ _ _)
    (fun l i C hC => by
      by_cases h : i < T (σ l)
      · rw [hXa l i h, hVa l i h]
        have hCm : MeasurableSet C := eFil_le (he (σ l)) _ _ hC
        have e1 := hQ (σ l) ⟨i, h⟩ C hC
        rw [integral_sub ((hX2' (σ l) ⟨i, h⟩).integrableOn) (hVi (σ l) ⟨i, h⟩).integrableOn,
          sub_eq_zero] at e1
        rw [integral_congr_ae (ae_restrict_of_ae
            ((hX (σ l) ⟨i, h⟩).mono fun ω' h' => congrArg (· ^ 2) h'.symm)), e1]
        exact integral_congr_ae (ae_restrict_of_ae (hV' (σ l) ⟨i, h⟩))
      · rw [hXa' l i h, hVa' l i h]; simp)
    hv
    (fun c hc => hlim c hc (fun l ω' => ∑ t, V (σ l) t ω' - v)
      (fun l ω' => ∑ i ∈ Finset.range (T (σ l)), Va l i ω' - v)
      (fun l => (Finset.measurable_sum _ fun t _ =>
        (hVm (σ l) t).mono (hGle (σ l) t) le_rfl).sub_const _)
      (fun l => (hsumV l).mono fun ω' h' => by simp only [h'])
      hpq)
    hlindA s
  refine hmain.congr fun l => ?_
  unfold condLaw
  rw [charFun_apply, integral_map (hZ (σ l)).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [hsumX l] with ω' h'
  rw [real_inner_smul_right, real_inner_comm, ← h', Complex.ofReal_mul]

end Bridge

section Main

omit [StandardBorelSpace Ω] in
/-- Expansion of a quadratic form along a line. -/
theorem quad_add_smul {ι : Type} [Fintype ι] (Γ : Matrix ι ι ℝ) (x y : ι → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ Γ *ᵥ (x + t • y) =
      x ⬝ᵥ Γ *ᵥ x + t * (x ⬝ᵥ Γ *ᵥ y + y ⬝ᵥ Γ *ᵥ x) + t ^ 2 * (y ⬝ᵥ Γ *ᵥ y) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [StandardBorelSpace Ω] in
/-- For positive semidefinite `Γ` with a positive diagonal, the directions with `q'Γq > 0` are
dense. -/
theorem dense_quad_pos {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Γ : Matrix ι ι ℝ}
    (hΓ : Γ.PosSemidef) (hΓd : ∀ j, 0 < Γ j j) :
    Dense {q : EuclideanSpace ℝ ι | 0 < (q : ι → ℝ) ⬝ᵥ Γ *ᵥ (q : ι → ℝ)} := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hnn : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ Γ *ᵥ x := fun x => by
    simpa using hΓ.dotProduct_mulVec_nonneg x
  set y : ι → ℝ := Pi.single j0 1
  have hyy : y ⬝ᵥ Γ *ᵥ y = Γ j0 j0 := by simp [y, Matrix.mulVec_single]
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hx : 0 < (x : ι → ℝ) ⬝ᵥ Γ *ᵥ (x : ι → ℝ)
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  have hx0 : (x : ι → ℝ) ⬝ᵥ Γ *ᵥ (x : ι → ℝ) = 0 := le_antisymm (not_lt.1 hx) (hnn _)
  set c := (x : ι → ℝ) ⬝ᵥ Γ *ᵥ y + y ⬝ᵥ Γ *ᵥ (x : ι → ℝ)
  -- the cross term vanishes, since `t ↦ t c + t² Γ_jj ≥ 0`
  have hc : c = 0 := by
    have h := hnn ((x : ι → ℝ) + (-c / (2 * Γ j0 j0)) • y)
    rw [quad_add_smul, hx0, hyy] at h
    have hpos := hΓd j0
    have : -c ^ 2 / (4 * Γ j0 j0) ≥ 0 := by
      have e : (0 : ℝ) + -c / (2 * Γ j0 j0) * c + (-c / (2 * Γ j0 j0)) ^ 2 * Γ j0 j0 =
          -c ^ 2 / (4 * Γ j0 j0) := by field_simp; ring
      linarith
    have : c ^ 2 ≤ 0 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)] at this; linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg c))
  set t := r / 2
  refine ⟨x + t • EuclideanSpace.single j0 (1 : ℝ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · show 0 < (((x + t • EuclideanSpace.single j0 (1 : ℝ)) : EuclideanSpace ℝ ι) : ι → ℝ) ⬝ᵥ
      Γ *ᵥ (((x + t • EuclideanSpace.single j0 (1 : ℝ)) : EuclideanSpace ℝ ι) : ι → ℝ)
    have : (((x + t • EuclideanSpace.single j0 (1 : ℝ)) : EuclideanSpace ℝ ι) : ι → ℝ) =
        (x : ι → ℝ) + t • y := by
      ext i; simp [y, Pi.single_apply, PiLp.single_apply]
    have hc' : (x : ι → ℝ) ⬝ᵥ Γ *ᵥ y + y ⬝ᵥ Γ *ᵥ (x : ι → ℝ) = 0 := hc
    rw [this, quad_add_smul, hx0, hyy, hc']
    have := hΓd j0
    have : 0 < t := half_pos hr
    positivity

/-- **(b) Conditional CLT bridge.** Let `Z n` be `ℝ^ι`-valued and, for every direction `q`, let
`X q n t` (`t < T n`) be a martingale-difference array with respect to
`𝒢_t = H n ∨ σ(e_j : j < t)` whose row sum is `⟪q, Z n⟫` a.s., with predictable quadratic
variation (versions `V`) tending to `q'Γq` in probability and the conditional Lindeberg
condition (versions `L`, as in `MartCond`). Then, given `H n`, the conditional law of `Z n`
converges in probability to `N(0, Γ)`.

`Γ` is positive semidefinite with a positive diagonal; the positive diagonal is used for the
tightness that extends characteristic-function convergence from a countable dense set of
directions to all directions. -/
theorem condLawTendsto_of_martingale (hHH : Assumed.HallHeydeCor31) {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ℕ → ℕ) (H : ℕ → MeasurableSpace Ω) (hH : ∀ n, H n ≤ mΩ)
    (e : (n : ℕ) → Fin (T n) → Ω → ℝ) (he : ∀ n t, Measurable (e n t))
    (Z : ℕ → Ω → EuclideanSpace ℝ ι) (hZ : ∀ n, Measurable (Z n))
    (Γ : Matrix ι ι ℝ) (hΓ : Γ.PosSemidef) (hΓd : ∀ j, 0 < Γ j j)
    (X V : EuclideanSpace ℝ ι → (n : ℕ) → Fin (T n) → Ω → ℝ)
    (hXm : ∀ q n (t : Fin (T n)), Measurable[H n ⊔ eFil (e n) ((t : ℕ) + 1)] (X q n t))
    (hX2 : ∀ q n t, Integrable (fun ω => X q n t ω ^ 2) P)
    (hmds : ∀ q n t A, MeasurableSet[arrayFiltration (H n) (e n) t] A →
      ∫ ω in A, X q n t ω ∂P = 0)
    (hVm : ∀ q n t, Measurable[arrayFiltration (H n) (e n) t] (V q n t))
    (hV0 : ∀ q n t ω, 0 ≤ V q n t ω)
    (hV : ∀ q n t, CondEq P (arrayFiltration (H n) (e n) t) (fun ω => X q n t ω ^ 2) (V q n t))
    (hpqv : ∀ q, LittleOP P (fun n ω =>
      ∑ t, V q n t ω - (q : ι → ℝ) ⬝ᵥ Γ *ᵥ (q : ι → ℝ)))
    (hlind : ∀ q, ∀ η : ℝ, 0 < η → ∃ L : (n : ℕ) → Fin (T n) → Ω → ℝ,
      (∀ n t ω, 0 ≤ L n t ω) ∧ (∀ n t, Measurable[arrayFiltration (H n) (e n) t] (L n t)) ∧
      (∀ n t, CondEq P (arrayFiltration (H n) (e n) t)
        (fun ω => Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2) (X q n t ω)) (L n t)) ∧
      LittleOP P (fun n ω => ∑ t, L n t ω))
    (hsum : ∀ q n, ∀ᵐ ω ∂P, inner ℝ q (Z n ω) = ∑ t, X q n t ω) :
    CondLawTendsto P H Z (fun _ => multivariateGaussian 0 Γ) := by
  classical
  set v : EuclideanSpace ℝ ι → ℝ := fun q => (q : ι → ℝ) ⬝ᵥ Γ *ᵥ (q : ι → ℝ) with hv_def
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ with hν
  have hchar : ∀ (q : EuclideanSpace ℝ ι) (s : ℝ),
      charFun ν (s • q) = Complex.exp (-((v q : ℂ) * (s : ℂ) ^ 2 / 2)) := by
    intro q s
    rw [hν, charFun_multivariateGaussian hΓ]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hv_def,
      WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring
  -- Lindeberg versions at the levels `1/(k+1)`
  choose L hL0 hLm hLC hLlim using fun q (k : ℕ) =>
    hlind q (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  -- the countable set of directions
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ ι)
  set B : Set (EuclideanSpace ℝ ι) := Set.range fun j => EuclideanSpace.single j (1 : ℝ)
  set Q : Set (EuclideanSpace ℝ ι) := insert 0 ((D ∩ {q | 0 < v q}) ∪ B) with hQ
  have hQc : Q.Countable :=
    ((hDc.mono Set.inter_subset_left).union (Set.countable_range _)).insert 0
  have hvB : ∀ j, v (EuclideanSpace.single j (1 : ℝ)) = Γ j j := by
    intro j; simp [hv_def, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]
  have hQv : ∀ q ∈ Q, q = 0 ∨ 0 < v q := by
    rintro q (rfl | ⟨-, hq⟩ | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr hq
    · exact Or.inr (by rw [hvB]; exact hΓd j)
  have hQd : Dense Q := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · intro x
      have : x = 0 := by ext i; exact isEmptyElim i
      exact subset_closure (by rw [this]; exact Set.mem_insert _ _)
    · have hU : IsOpen {q : EuclideanSpace ℝ ι | 0 < v q} :=
        isOpen_lt continuous_const (by simp only [hv_def]; fun_prop)
      exact (hDd.inter_of_isOpen_right (dense_quad_pos hΓ hΓd) hU).mono
        fun x hx => Set.mem_insert_of_mem _ (Or.inl hx)
  have hQB : ∀ j, EuclideanSpace.single j (1 : ℝ) ∈ Q := fun j =>
    Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)
  -- one direction at a time
  have hdir : ∀ q ∈ Q, ∀ᵐ ω ∂P, ∀ σ : ℕ → ℕ,
      Tendsto (fun l => ∫ ω', min 1 |∑ t, V q (σ l) t ω' - v q|
        ∂(condExpKernel P (H (σ l)) ω)) atTop (𝓝 0) →
      (∀ k, Tendsto (fun l => ∫ ω', min 1 |∑ t, L q k (σ l) t ω'|
        ∂(condExpKernel P (H (σ l)) ω)) atTop (𝓝 0)) →
      ∀ s : ℝ, Tendsto (fun l => charFun (condLaw P (H (σ l)) (Z (σ l)) ω) (s • q))
        atTop (𝓝 (charFun ν (s • q))) := by
    intro q hq
    rcases hQv q hq with rfl | hpos
    · refine ae_of_all _ fun ω σ _ _ s => ?_
      have h1 : ∀ l, charFun (condLaw P (H (σ l)) (Z (σ l)) ω)
          (s • (0 : EuclideanSpace ℝ ι)) = 1 := fun l => by
        have := isProbabilityMeasure_condLaw (m₀ := H (σ l)) P (hZ (σ l)) ω
        simp
      have h2 : charFun ν (s • (0 : EuclideanSpace ℝ ι)) = 1 := by simp [hν]
      simp only [h1, h2]
      exact tendsto_const_nhds
    · filter_upwards [ae_tendsto_charFun_condLaw hHH T H hH e he Z hZ q hpos (X q) (V q) (L q)
        (hXm q) (hX2 q) (hmds q) (hVm q) (hV0 q) (hV q) (fun k => hLm q k) (fun k => hL0 q k)
        (fun k => hLC q k) (hsum q)] with ω hω σ h1 h2 s
      rw [hchar]
      exact hω σ h1 h2 s
  have : Countable Q := hQc.to_subtype
  have hdirall := ae_all_iff.2 fun q : Q => hdir q.1 q.2
  -- the conditional means of the PQV and Lindeberg deviations
  let W : Q × Option ℕ → ℕ → Ω → ℝ := fun j n ω' => match j.2 with
    | none => ∑ t, V j.1 n t ω' - v j.1
    | some k => ∑ t, L j.1 k n t ω'
  have hWm : ∀ j n, Measurable (W j n) := by
    rintro ⟨q, _ | k⟩ n
    · exact (Finset.measurable_sum _ fun t _ =>
        (hVm q n t).mono (sup_le (hH n) (eFil_le (he n) _)) le_rfl).sub_const _
    · exact Finset.measurable_sum _ fun t _ =>
        (hLm q k n t).mono (sup_le (hH n) (eFil_le (he n) _)) le_rfl
  have hWp : ∀ j, LittleOP P (W j) := by
    rintro ⟨q, _ | k⟩
    · exact hpqv q
    · exact hLlim q k
  let g : Q × Option ℕ → ℕ → Ω → ℝ := fun j n ω =>
    ∫ ω', min 1 |W j n ω'| ∂(condExpKernel P (H n) ω)
  have hmin_m : ∀ j n, Measurable (fun ω' => min 1 |W j n ω'|) := fun j n =>
    measurable_const.min (continuous_abs.measurable.comp (hWm j n))
  have hmin_i : ∀ j n (μ : Measure Ω) [IsProbabilityMeasure μ],
      Integrable (fun ω' => min 1 |W j n ω'|) μ := fun j n μ _ =>
    Integrable.of_bound (hmin_m j n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)
  have hg_meas : ∀ j n, Measurable (g j n) := fun j n =>
    (((hmin_m j n).stronglyMeasurable.integral_condExpKernel (μ := P) (m := H n)).mono
      (hH n)).measurable
  have hg0 : ∀ j n ω, 0 ≤ g j n ω := fun j n ω =>
    integral_nonneg fun ω' => le_min zero_le_one (abs_nonneg _)
  have hg1 : ∀ j n ω, g j n ω ≤ 1 := fun j n ω => by
    calc g j n ω ≤ ∫ _, (1 : ℝ) ∂(condExpKernel P (H n) ω) :=
          integral_mono (hmin_i j n _) (integrable_const _) fun ω' => min_le_left _ _
      _ = 1 := by simp
  have hg_lim : ∀ j, Tendsto (fun n => ∫ ω, g j n ω ∂P) atTop (𝓝 0) := by
    intro j
    have := tendsto_integral_min_one_abs (P := P) (W j)
      (fun n => (hWm j n).aestronglyMeasurable) (hWp j)
    refine this.congr fun n => ?_
    exact (integral_integral_condExpKernel (hH n) (hmin_i j n P)).symm
  -- sub-subsequences along which the conditional laws converge weakly, a.s.
  set ν' : ProbabilityMeasure (EuclideanSpace ℝ ι) := ⟨ν, inferInstance⟩
  have key : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun l => condLawPM (m₀ := H (φ (ψ l))) P (hZ (φ (ψ l))) ω) atTop (𝓝 ν') := by
    intro φ hφ
    obtain ⟨ψ, hψ, hae⟩ := exists_subseq_ae_tendsto_zero (P := P) (fun j n => g j (φ n))
      (fun j n => hg_meas j (φ n)) (fun j n => hg0 j (φ n)) (fun j n => hg1 j (φ n))
      fun j => (hg_lim j).comp hφ.tendsto_atTop
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hae, hdirall] with ω h1 h2
    refine tendsto_of_tendsto_charFun_dense hQd hQB fun q hq s => ?_
    exact h2 ⟨q, hq⟩ (fun l => φ (ψ l)) (h1 (⟨q, hq⟩, none)) (fun k => h1 (⟨q, hq⟩, some k)) s
  -- conclusion via bounded test functions
  refine condLawTendsto_of_tendsto_integral hZ fun f ε hε => ?_
  have hhm : ∀ n, StronglyMeasurable (fun ω => ∫ x, f x ∂(condLaw P (H n) (Z n) ω) -
      ∫ x, f x ∂ν) := fun n =>
    (stronglyMeasurable_integral_condLaw (m₀ := H n) P (hH n) (hZ n) f).sub
      stronglyMeasurable_const
  have hhb : ∀ n ω, |∫ x, f x ∂(condLaw P (H n) (Z n) ω) - ∫ x, f x ∂ν| ≤ 2 * ‖f‖ := by
    intro n ω
    have := isProbabilityMeasure_condLaw (m₀ := H n) P (hZ n) ω
    calc _ ≤ |∫ x, f x ∂(condLaw P (H n) (Z n) ω)| + |∫ x, f x ∂ν| := by
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (abs_integral_bcf_le _ f) (abs_integral_bcf_le _ f)
      _ = 2 * ‖f‖ := by ring
  refine tendsto_measure_abs_ge_of_integral _ (fun n => (hhm n).aestronglyMeasurable)
    (fun n => Integrable.of_bound (hhm n).aestronglyMeasurable (2 * ‖f‖)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hhb n ω)) ?_ hε
  refine tendsto_integral_abs_of_forall_subseq _ (fun n => (hhm n).aestronglyMeasurable)
    (2 * ‖f‖) hhb fun φ hφ => ?_
  obtain ⟨ψ, hψ, hae⟩ := key φ hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hae] with ω hω
  have := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hω) f).sub_const
    (∫ x, f x ∂ν)
  have h0 : ∫ x, f x ∂(ν' : Measure (EuclideanSpace ℝ ι)) = ∫ x, f x ∂ν := rfl
  rw [h0, sub_self] at this
  exact this

end Main

end LimitsToLearning
