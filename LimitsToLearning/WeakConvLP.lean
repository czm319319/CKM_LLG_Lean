import Mathlib

/-!
# Lévy–Prokhorov distance and weak convergence: three auxiliary facts

* `levyProkhorovEDist_map_le`, `levyProkhorovDist_map_le` (W1): pushforward by a 1-Lipschitz
  measurable map does not increase the Lévy–Prokhorov (e)distance.
* `exists_finset_levyProkhorovDist_lt` (W2): in a separable space, an LP-ball around a probability
  measure `ν` contains a weak neighbourhood of `ν` cut out by finitely many bounded continuous
  test functions.
* `exists_levyProkhorovDist_lt_abs_integral_sub_lt` (W3): integrals of a fixed bounded continuous
  function are LP-continuous (no separability needed).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology BoundedContinuousFunction

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
/-- (W1, for the edistance) Pushforward by a 1-Lipschitz map does not increase the
Lévy–Prokhorov edistance. -/
theorem levyProkhorovEDist_map_le {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {f : E → F} (hf : LipschitzWith 1 f) (hfm : Measurable f)
    (μ ν : Measure E) :
    levyProkhorovEDist (μ.map f) (ν.map f) ≤ levyProkhorovEDist μ ν := by
  apply levyProkhorovEDist_le_of_forall
  intro ε B hε _ hB
  have hsub : Metric.thickening ε.toReal (f ⁻¹' B) ⊆ f ⁻¹' Metric.thickening ε.toReal B := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    refine Metric.mem_thickening_iff.mpr ⟨f y, hy, ?_⟩
    have := hf.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans_lt hxy
  have hT : MeasurableSet (Metric.thickening ε.toReal B) :=
    Metric.isOpen_thickening.measurableSet
  have h1 := left_measure_le_of_levyProkhorovEDist_lt hε (hfm hB)
  have h2 := right_measure_le_of_levyProkhorovEDist_lt hε (hfm hB)
  rw [Measure.map_apply hfm hB, Measure.map_apply hfm hB, Measure.map_apply hfm hT,
    Measure.map_apply hfm hT]
  exact ⟨h1.trans (add_le_add (measure_mono hsub) le_rfl),
    h2.trans (add_le_add (measure_mono hsub) le_rfl)⟩

omit [OpensMeasurableSpace E] in
/-- (W1) Pushforward by a 1-Lipschitz map does not increase the Lévy–Prokhorov distance. -/
theorem levyProkhorovDist_map_le {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {f : E → F} (hf : LipschitzWith 1 f) (hfm : Measurable f)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovDist (μ.map f) (ν.map f) ≤ levyProkhorovDist μ ν :=
  ENNReal.toReal_mono (levyProkhorovEDist_ne_top μ ν) (levyProkhorovEDist_map_le hf hfm μ ν)

/-- (W3) Integrals of a fixed bounded continuous function are LP-continuous at `ν`. -/
theorem exists_levyProkhorovDist_lt_abs_integral_sub_lt (ν : ProbabilityMeasure E)
    (f : E →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : ProbabilityMeasure E,
      levyProkhorovDist (μ : Measure E) (ν : Measure E) < ε →
        |∫ x, f x ∂(μ : Measure E) - ∫ x, f x ∂(ν : Measure E)| < η := by
  have hcont : Continuous fun P : LevyProkhorov (ProbabilityMeasure E) =>
      ∫ x, f x ∂(P.toMeasure : Measure E) :=
    (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f).comp
      LevyProkhorov.continuous_toMeasure_probabilityMeasure
  obtain ⟨ε, hε, h⟩ := Metric.continuous_iff.mp hcont (LevyProkhorov.ofMeasure ν) η hη
  refine ⟨ε, hε, fun μ hμ => ?_⟩
  have := h (LevyProkhorov.ofMeasure μ) hμ
  rwa [Real.dist_eq] at this

/-- (W2) An LP-ball around `ν` contains a weak neighbourhood given by finitely many test
functions. No `[BorelSpace E]` assumption is needed. -/
theorem exists_finset_levyProkhorovDist_lt [TopologicalSpace.SeparableSpace E]
    (ν : ProbabilityMeasure E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (E →ᵇ ℝ)) (δ : ℝ), 0 < δ ∧ ∀ μ : ProbabilityMeasure E,
      (∀ f ∈ I, |∫ x, f x ∂(μ : Measure E) - ∫ x, f x ∂(ν : Measure E)| < δ) →
        levyProkhorovDist (μ : Measure E) (ν : Measure E) < ε := by
  classical
  -- basic weak neighbourhoods indexed by a finite set of test functions and a tolerance `1/(n+1)`
  let T : Finset (E →ᵇ ℝ) × ℕ → Set (ProbabilityMeasure E) := fun p =>
    {μ | ∀ f ∈ p.1, |∫ x, f x ∂(μ : Measure E) - ∫ x, f x ∂(ν : Measure E)| < 1 / ((p.2 : ℝ) + 1)}
  let 𝓕 : Filter (ProbabilityMeasure E) := ⨅ p, 𝓟 (T p)
  have hdir : Directed (· ≥ ·) (fun p => 𝓟 (T p)) := by
    intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), ?_, ?_⟩
    · refine principal_mono.mpr fun μ hμ f hf => (hμ f (Finset.mem_union_left _ hf)).trans_le ?_
      gcongr
      exact_mod_cast le_max_left _ _
    · refine principal_mono.mpr fun μ hμ f hf => (hμ f (Finset.mem_union_right _ hf)).trans_le ?_
      gcongr
      exact_mod_cast le_max_right _ _
  have hle : Tendsto id 𝓕 (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    refine mem_of_superset (mem_iInf_of_mem (({f} : Finset _), n) (mem_principal_self _)) ?_
    intro μ hμ
    have := hμ f (Finset.mem_singleton_self f)
    simp only [Set.mem_ofPred_eq, id, Real.dist_eq]
    exact this.trans hn
  have hS : {μ : ProbabilityMeasure E | levyProkhorovDist (μ : Measure E) (ν : Measure E) < ε}
      ∈ 𝓝 ν := by
    have hc := LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := E)
    have := hc.continuousAt (x := ν) (Metric.ball_mem_nhds (LevyProkhorov.ofMeasure ν) hε)
    exact this
  obtain ⟨p, hp⟩ := (mem_iInf_of_directed hdir _).mp (hle hS)
  refine ⟨p.1, 1 / ((p.2 : ℝ) + 1), by positivity, fun μ hμ => ?_⟩
  exact mem_principal.mp hp hμ

end LimitsToLearning
