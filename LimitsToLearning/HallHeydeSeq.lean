import LimitsToLearning.Assumed

/-!
# Martingale CLT for arrays living under a sequence of probability measures

`Assumed.HallHeydeCor31` is stated for arrays on a single probability space. Here each row `l`
lives under its own probability measure `μ l` on a common measurable space. We couple all rows on
the product space `ℕ → Ω` with the product measure `Measure.infinitePi μ`, putting row `l` on
coordinate `l`, apply `HallHeydeCor31` there, and transfer the conclusion back (the law of the
row sum is unchanged by the coupling).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology

/-- Conditional expectations commute with pulling back along a measure-preserving map:
`μ'[f ∘ π | m.comap π] = ν[f | m] ∘ π` almost everywhere. -/
lemma condExp_comp_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} {ν : Measure Ω}
    [IsFiniteMeasure μ'] [IsFiniteMeasure ν] {π : Ω' → Ω} (hπ : MeasurePreserving π μ' ν)
    (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν) :
    μ'[f ∘ π | m.comap π] =ᵐ[μ'] (ν[f | m]) ∘ π := by
  have hm' : m.comap π ≤ mΩ' := (MeasurableSpace.comap_mono hm).trans hπ.measurable.comap_le
  by_cases hfi : Integrable f ν
  · have hfi' : Integrable (f ∘ π) μ' := (hπ.integrable_comp hf).2 hfi
    have hgi : Integrable ((ν[f | m]) ∘ π) μ' :=
      (hπ.integrable_comp integrable_condExp.aestronglyMeasurable).2 integrable_condExp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hfi' (fun s _ _ => hgi.integrableOn)
      ?_ ?_).symm
    · rintro s ⟨C, hC, rfl⟩ _
      have hCm : MeasurableSet C := hm C hC
      have h1 : ∫ x in π ⁻¹' C, ((ν[f | m]) ∘ π) x ∂μ' = ∫ y in C, (ν[f | m]) y ∂ν := by
        rw [← hπ.map_eq, setIntegral_map hCm _ hπ.measurable.aemeasurable]
        · rfl
        · rw [hπ.map_eq]; exact integrable_condExp.aestronglyMeasurable
      have h2 : ∫ x in π ⁻¹' C, (f ∘ π) x ∂μ' = ∫ y in C, f y ∂ν := by
        rw [← hπ.map_eq, setIntegral_map hCm _ hπ.measurable.aemeasurable]
        · rfl
        · rw [hπ.map_eq]; exact hf
      rw [h1, h2, setIntegral_condExp hm hfi hC]
    · exact (stronglyMeasurable_condExp.comp_measurable
        (comap_measurable π)).aestronglyMeasurable
  · have hfi' : ¬ Integrable (f ∘ π) μ' := fun h => hfi ((hπ.integrable_comp hf).1 h)
    rw [condExp_of_not_integrable hfi, condExp_of_not_integrable hfi']
    rfl

/-- Transfer of a convergence-in-probability statement from the rows `(Ω, μ l)` to the product
space. -/
lemma tendstoInMeasure_of_coord {Ω : Type} [mΩ : MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (G : ℕ → Ω → ℝ) (hG : ∀ l, Measurable (G l)) (G' : ℕ → (ℕ → Ω) → ℝ)
    (hG' : ∀ l, G' l =ᵐ[Measure.infinitePi μ] fun x => G l (x l)) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun l => μ l {ω | ε ≤ |G l ω - c|}) atTop (𝓝 0)) :
    TendstoInMeasure (Measure.infinitePi μ) G' atTop (fun _ => c) := by
  intro ε hε
  by_cases hεtop : ε = ⊤
  · have : ∀ l, {x | ε ≤ edist (G' l x) c} = ∅ := by
      intro l
      ext x
      simp [hεtop, edist_dist]
    simp only [this, measure_empty]
    exact tendsto_const_nhds
  · have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    refine (h ε.toReal hr).congr fun l => ?_
    have hset : {x | ε ≤ edist (G' l x) c} =ᵐ[Measure.infinitePi μ]
        (fun x : ℕ → Ω => x l) ⁻¹' {ω | ε.toReal ≤ |G l ω - c|} := by
      filter_upwards [hG' l] with x hx
      have : ε ≤ edist (G' l x) c ↔ ε.toReal ≤ |G l (x l) - c| := by
        rw [hx, edist_dist, Real.dist_eq, ENNReal.le_ofReal_iff_toReal_le hεtop (abs_nonneg _)]
      exact this
    rw [measure_congr hset, (measurePreserving_eval_infinitePi μ l).measure_preimage]
    exact (measurableSet_le measurable_const
      (((hG l).sub measurable_const).abs)).nullMeasurableSet

theorem hallHeyde_seq (hHH : Assumed.HallHeydeCor31) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (k : ℕ → ℕ) (F : ℕ → ℕ → MeasurableSpace Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hF_le : ∀ l i, F l i ≤ mΩ) (hF_mono : ∀ l i, F l i ≤ F l (i + 1))
    (hX_meas : ∀ l i, StronglyMeasurable[F l (i + 1)] (X l (i + 1)))
    (hX_sq : ∀ l i, Integrable (fun ω => X l (i + 1) ω ^ 2) (μ l))
    (hmds : ∀ l i, (μ l)[X l (i + 1) | F l i] =ᵐ[μ l] 0)
    (hpqv : ∀ ε : ℝ, 0 < ε → Tendsto (fun l => μ l {ω | ε ≤
      |∑ i ∈ Finset.range (k l), ((μ l)[fun ω => X l (i + 1) ω ^ 2 | F l i]) ω - 1|}) atTop (𝓝 0))
    (hlind : ∀ ε : ℝ, 0 < ε → ∀ ε' : ℝ, 0 < ε' → Tendsto (fun l => μ l {ω | ε' ≤
      |∑ i ∈ Finset.range (k l),
        ((μ l)[{ω | ε < |X l (i + 1) ω|}.indicator (fun ω => X l (i + 1) ω ^ 2) | F l i]) ω|})
      atTop (𝓝 0)) :
    TendstoInDistribution (fun l ω => ∑ i ∈ Finset.range (k l), X l (i + 1) ω) atTop id μ
      (gaussianReal 0 1) := by
  -- the coupling: row `l` sits on coordinate `l` of `ℕ → Ω` under the product measure
  have hπ : ∀ l, MeasurePreserving (fun x : ℕ → Ω => x l) (Measure.infinitePi μ) (μ l) :=
    fun l => measurePreserving_eval_infinitePi μ l
  have hXm : ∀ l i, StronglyMeasurable (X l (i + 1)) :=
    fun l i => (hX_meas l i).mono (hF_le l (i + 1))
  -- key transfer of conditional expectations
  have hce : ∀ l i (f : Ω → ℝ), StronglyMeasurable f →
      (Measure.infinitePi μ)[fun x => f (x l) | (F l i).comap (fun x : ℕ → Ω => x l)]
        =ᵐ[Measure.infinitePi μ] fun x => ((μ l)[f | F l i]) (x l) :=
    fun l i f hf => condExp_comp_measurePreserving (hπ l) (hF_le l i) hf.aestronglyMeasurable
  have hsum : ∀ l (f : ℕ → Ω → ℝ), (∀ i, StronglyMeasurable (f i)) →
      (∑ i ∈ Finset.range (k l), (Measure.infinitePi μ)[fun x => f i (x l) |
          (F l i).comap (fun x : ℕ → Ω => x l)]) =ᵐ[Measure.infinitePi μ]
        fun x => ∑ i ∈ Finset.range (k l), ((μ l)[f i | F l i]) (x l) := by
    intro l f hf
    filter_upwards [ae_all_iff.2 fun i => hce l i (f i) (hf i)] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hx i
  have hXsq : ∀ l i, StronglyMeasurable (fun ω => X l (i + 1) ω ^ 2) :=
    fun l i => ((hXm l i).measurable.pow_const 2).stronglyMeasurable
  have hsumm : ∀ l (f : ℕ → Ω → ℝ),
      Measurable fun ω => ∑ i ∈ Finset.range (k l), ((μ l)[f i | F l i]) ω := by
    intro l f
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (stronglyMeasurable_condExp.mono (hF_le l i)).measurable
  have h1 : ∀ l i, (F l i).comap (fun x : ℕ → Ω => x l) ≤ MeasurableSpace.pi :=
    fun l i => (MeasurableSpace.comap_mono (hF_le l i)).trans (hπ l).measurable.comap_le
  have h2 : ∀ l i, (F l i).comap (fun x : ℕ → Ω => x l) ≤
      (F l (i + 1)).comap (fun x : ℕ → Ω => x l) :=
    fun l i => MeasurableSpace.comap_mono (hF_mono l i)
  have h3 : ∀ l i, StronglyMeasurable[(F l (i + 1)).comap (fun x : ℕ → Ω => x l)]
      (fun x : ℕ → Ω => X l (i + 1) (x l)) :=
    fun l i => (hX_meas l i).comp_measurable (comap_measurable _)
  have h4 : ∀ l i, Integrable (fun x : ℕ → Ω => X l (i + 1) (x l) ^ 2) (Measure.infinitePi μ) :=
    fun l i => ((hπ l).integrable_comp (hXsq l i).aestronglyMeasurable).2 (hX_sq l i)
  have h5 : ∀ l i, (Measure.infinitePi μ)[fun x : ℕ → Ω => X l (i + 1) (x l) |
      (F l i).comap (fun x : ℕ → Ω => x l)] =ᵐ[Measure.infinitePi μ] 0 :=
    fun l i => (hce l i (X l (i + 1)) (hXm l i)).trans
      ((hπ l).quasiMeasurePreserving.ae_eq_comp (hmds l i))
  have h6 : TendstoInMeasure (Measure.infinitePi μ)
      (fun l => ∑ i ∈ Finset.range (k l), (Measure.infinitePi μ)[fun x : ℕ → Ω =>
        X l (i + 1) (x l) ^ 2 | (F l i).comap (fun x : ℕ → Ω => x l)]) atTop (fun _ => 1) :=
    tendstoInMeasure_of_coord μ
      (fun l ω => ∑ i ∈ Finset.range (k l), ((μ l)[fun ω => X l (i + 1) ω ^ 2 | F l i]) ω)
      (fun l => hsumm l fun i ω => X l (i + 1) ω ^ 2) _
      (fun l => hsum l (fun i ω => X l (i + 1) ω ^ 2) (hXsq l)) 1 hpqv
  have h7 : ∀ ε : ℝ, 0 < ε → TendstoInMeasure (Measure.infinitePi μ)
      (fun l => ∑ i ∈ Finset.range (k l), (Measure.infinitePi μ)[
        {x : ℕ → Ω | ε < |X l (i + 1) (x l)|}.indicator (fun x => X l (i + 1) (x l) ^ 2) |
          (F l i).comap (fun x : ℕ → Ω => x l)]) atTop (fun _ => 0) := by
    intro ε hε
    have hind : ∀ l i, {x : ℕ → Ω | ε < |X l (i + 1) (x l)|}.indicator
        (fun x => X l (i + 1) (x l) ^ 2) = fun x =>
          ({ω | ε < |X l (i + 1) ω|}.indicator (fun ω => X l (i + 1) ω ^ 2)) (x l) := by
      intro l i
      funext x
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simp only [hind]
    have hfm : ∀ l i, StronglyMeasurable ({ω | ε < |X l (i + 1) ω|}.indicator
        (fun ω => X l (i + 1) ω ^ 2)) := by
      intro l i
      have hm : Measurable (X l (i + 1)) := (hXm l i).measurable
      refine StronglyMeasurable.indicator ?_ ?_
      · exact (hm.pow_const 2).stronglyMeasurable
      · exact measurableSet_lt measurable_const hm.abs
    refine tendstoInMeasure_of_coord μ
      (fun l ω => ∑ i ∈ Finset.range (k l), ((μ l)[{ω | ε < |X l (i + 1) ω|}.indicator
        (fun ω => X l (i + 1) ω ^ 2) | F l i]) ω)
      (fun l => hsumm l fun i => {ω | ε < |X l (i + 1) ω|}.indicator
        (fun ω => X l (i + 1) ω ^ 2)) _
      (fun l => hsum l (fun i => {ω | ε < |X l (i + 1) ω|}.indicator
        (fun ω => X l (i + 1) ω ^ 2)) (hfm l)) 0 ?_
    intro ε' hε'
    simpa only [sub_zero] using hlind ε hε ε' hε'
  have key := hHH (ℕ → Ω) (Measure.infinitePi μ) k
    (fun l i => (F l i).comap (fun x : ℕ → Ω => x l))
    (fun l i x => X l i (x l)) h1 h2 h3 h4 h5 h6 h7
  -- transfer the conclusion back: the law of the row sum is unchanged by the coupling
  have hSm : ∀ l, Measurable fun ω => ∑ i ∈ Finset.range (k l), X l (i + 1) ω :=
    fun l => Finset.measurable_sum _ fun i _ => (hXm l i).measurable
  refine ⟨fun l => (hSm l).aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine key.tendsto.congr fun l => ?_
  have hmap : (Measure.infinitePi μ).map
      (fun x : ℕ → Ω => ∑ i ∈ Finset.range (k l), X l (i + 1) (x l)) =
      (μ l).map (fun ω => ∑ i ∈ Finset.range (k l), X l (i + 1) ω) := by
    have : (fun x : ℕ → Ω => ∑ i ∈ Finset.range (k l), X l (i + 1) (x l)) =
        (fun ω => ∑ i ∈ Finset.range (k l), X l (i + 1) ω) ∘ (fun x : ℕ → Ω => x l) := rfl
    rw [this, ← Measure.map_map (hSm l) (hπ l).measurable, (hπ l).map_eq]
  exact (Measure.toProbabilityMeasure_inj _ _).2 hmap

end LimitsToLearning
