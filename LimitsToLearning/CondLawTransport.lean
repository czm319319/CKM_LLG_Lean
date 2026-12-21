import LimitsToLearning.ConditionalLaw

/-!
# Transport of conditional-law convergence and conditional Slutsky

Tools for case (i) of Proposition K.2 (`Merged.lean`). The statement "given `𝓗`,
`(√m(R̂²_j − ϑ_j))_j ⇒ N(0, Σ + o_p(1))`" of (K.9) is read with a random, `𝓗`-measurable target
(`CondLawTendstoRandom`).

* **Lévy–Prokhorov facts.** `levyProkhorovDist_map_le_mul`: an `L`-Lipschitz pushforward
  (`L ≥ 1`) multiplies the distance by at most `L`. `levyProkhorovDist_map_le_of_measure_dist`
  (coupling bound): if `μ(dist(Y, Z) > δ) ≤ δ` then `d_LP(law Y, law Z) ≤ δ`.
* **Transport.** `CondLawTendstoRandom.map_param`: conditional-law
  convergence is preserved by `𝓗`-measurable random maps whose Lipschitz constants are `O_p(1)`;
  the target is pushed forward. Instances: matrices (`CondLawTendstoRandom.map_mulVec`) and inner
  products (`CondLawTendstoRandom.map_inner`), and their Gaussian forms
  (`CondLawTendstoRandom.map_mulVec_gaussian`: target `N(0, A S Aᵀ)`;
  `CondLawTendstoRandom.map_inner_gaussian`: target `N(0, w'Sw)`). A deterministic target enters
  through `CondLawTendsto.toRandom`.
* **Conditional Slutsky.** `CondLawTendstoRandom.of_dist`: if `Y − Z →_p 0` then
  `Y` has the conditional limit of `Z`. The proof goes through `P(|Y − Z| > δ | 𝓗) →_p 0`
  (Markov) and the coupling bound; `Y − Z` need not be `𝓗`-measurable (division by `D`).
* **Specialization.** `CondLawTendstoRandom.condLawTendsto_of_dist`: a random target that is
  close in probability to a deterministic one gives `CondLawTendsto`, and then
  `TendstoInDistribution` (`CondLawTendstoRandom.tendstoInDistribution`,
  `CondLawTendstoRandom.tendstoInDistribution_of_eq`).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

/-! ## Lévy–Prokhorov distance: Lipschitz pushforward and coupling -/

section LP

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [PseudoMetricSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Pushforward by an `L`-Lipschitz measurable map, `L ≥ 1`, multiplies the Lévy–Prokhorov
distance by at most `L`. -/
theorem levyProkhorovDist_map_le_mul {f : E → F} {L : ℝ} (hL : 1 ≤ L)
    (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (hfm : Measurable f)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovDist (μ.map f) (ν.map f) ≤ L * levyProkhorovDist μ ν := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hd0 : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  set r := a / L with hr_def
  have hr : levyProkhorovDist μ ν < r := by
    rw [hr_def, lt_div_iff₀ hL0]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt hd0 hr
  have hLr : L * r = a := by rw [hr_def]; field_simp
  have hlt : levyProkhorovEDist μ ν < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top μ ν)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 hr
  have key : levyProkhorovEDist (μ.map f) (ν.map f) ≤ ENNReal.ofReal (L * r) := by
    apply levyProkhorovEDist_le_of_forall
    intro ε B hε hεtop hB
    have hεr : L * r < ε.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hεtop.ne).1 hε
    have hrε : ENNReal.ofReal r ≤ ε :=
      (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hε.le
    have hsub : Metric.thickening r (f ⁻¹' B) ⊆ f ⁻¹' Metric.thickening ε.toReal B := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
      refine Metric.mem_thickening_iff.mpr ⟨f y, hy, ?_⟩
      calc dist (f x) (f y) ≤ L * dist x y := hf x y
        _ < L * r := mul_lt_mul_of_pos_left hxy hL0
        _ < ε.toReal := hεr
    have hT : MeasurableSet (Metric.thickening ε.toReal B) :=
      Metric.isOpen_thickening.measurableSet
    have h1 := left_measure_le_of_levyProkhorovEDist_lt hlt (hfm hB)
    have h2 := right_measure_le_of_levyProkhorovEDist_lt hlt (hfm hB)
    rw [ENNReal.toReal_ofReal hr0.le] at h1 h2
    rw [Measure.map_apply hfm hB, Measure.map_apply hfm hB, Measure.map_apply hfm hT,
      Measure.map_apply hfm hT]
    exact ⟨h1.trans (add_le_add (measure_mono hsub) hrε),
      h2.trans (add_le_add (measure_mono hsub) hrε)⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rwa [ENNReal.toReal_ofReal (by positivity), hLr] at this

omit [PseudoMetricSpace E] [MeasurableSpace E] in
/-- **Coupling bound.** If `μ(dist(Y, Z) > δ) ≤ δ`, the laws of `Y` and `Z` under `μ` are within
Lévy–Prokhorov distance `δ`. -/
theorem levyProkhorovDist_map_le_of_measure_dist {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {Y Z : α → F} (hY : Measurable Y) (hZ : Measurable Z)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : μ {a | δ < dist (Y a) (Z a)} ≤ ENNReal.ofReal δ) :
    levyProkhorovDist (μ.map Y) (μ.map Z) ≤ δ := by
  have key : levyProkhorovEDist (μ.map Y) (μ.map Z) ≤ ENNReal.ofReal δ := by
    apply levyProkhorovEDist_le_of_forall
    intro ε B hε hεtop hB
    have hδε : δ < ε.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hδ hεtop.ne).1 hε
    have hT : MeasurableSet (Metric.thickening ε.toReal B) :=
      Metric.isOpen_thickening.measurableSet
    have hmass : ∀ {U V : α → F}, Measurable U → Measurable V →
        μ {a | δ < dist (U a) (V a)} ≤ ENNReal.ofReal δ →
        μ (U ⁻¹' B) ≤ μ (V ⁻¹' Metric.thickening ε.toReal B) + ε := by
      intro U V hU hV hUV
      calc μ (U ⁻¹' B) ≤ μ (V ⁻¹' Metric.thickening ε.toReal B ∪ {a | δ < dist (U a) (V a)}) := by
            refine measure_mono fun a ha => ?_
            by_cases hd : δ < dist (U a) (V a)
            · exact Or.inr hd
            · refine Or.inl (Metric.mem_thickening_iff.mpr ⟨U a, ha, ?_⟩)
              rw [dist_comm]
              exact lt_of_le_of_lt (not_lt.1 hd) hδε
        _ ≤ μ (V ⁻¹' Metric.thickening ε.toReal B) + μ {a | δ < dist (U a) (V a)} :=
            measure_union_le _ _
        _ ≤ μ (V ⁻¹' Metric.thickening ε.toReal B) + ε := add_le_add le_rfl (hUV.trans hε.le)
    have h' : μ {a | δ < dist (Z a) (Y a)} ≤ ENNReal.ofReal δ := by
      simpa only [dist_comm] using h
    rw [Measure.map_apply hY hB, Measure.map_apply hZ hB, Measure.map_apply hY hT,
      Measure.map_apply hZ hT]
    exact ⟨hmass hY hZ h, hmass hZ hY h'⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rwa [ENNReal.toReal_ofReal hδ] at this

end LP

/-! ## `O_p` helpers -/

section OP

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem BigOP.abs {X : ℕ → Ω → ℝ} (h : BigOP P X) : BigOP P (fun n ω => |X n ω|) := by
  intro ε hε
  simpa only [abs_abs] using h ε hε

theorem BigOP.finset_sum [IsFiniteMeasure P] {ι : Type} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, BigOP P (X i)) : BigOP P (fun n ω => ∑ i ∈ s, X i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨0, Eventually.of_forall fun n => by simp⟩
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact h1

end OP

/-! ## Euclidean norms of matrix–vector products -/

section Euclid

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `‖v‖₂ ≤ ∑ᵢ |vᵢ|`. -/
theorem norm_euclidean_le_sum_abs (v : EuclideanSpace ℝ κ) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
    fun i _ => abs_nonneg _
  simpa only [Real.norm_eq_abs, sq_abs] using this

/-- `‖A x‖₂ ≤ (∑ᵢⱼ |Aᵢⱼ|) ‖x‖₂`. -/
theorem norm_toLp_mulVec_le (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ (∑ i, ∑ j, |A i j|) * ‖x‖ := by
  refine (norm_euclidean_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  change |∑ j, A i j * x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
    (abs_nonneg _)

end Euclid

/-! ## Conditional laws: transport, Slutsky, specialization -/

variable {Ω : Type} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- A deterministic target is a random target. -/
theorem CondLawTendsto.toRandom {E : Type} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ → MeasurableSpace Ω}
    {Z : ℕ → Ω → E} {ν : ℕ → Measure E} (h : CondLawTendsto P m Z ν) :
    CondLawTendstoRandom P m Z (fun n _ => ν n) :=
  ⟨fun _ => measurable_const, h⟩

omit mΩ [StandardBorelSpace Ω] in
/-- Pushing an `H`-measurable family of probability measures forward by an `H`-measurable
parametrized map gives an `H`-measurable family. -/
theorem measurable_map_param {E F Θ : Type} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace Θ] {ν : Ω → Measure E} (hν : Measurable[m₀] ν)
    (hν1 : ∀ ω, IsProbabilityMeasure (ν ω)) {θ : Ω → Θ} (hθ : Measurable[m₀] θ) {g : Θ → E → F}
    (hg : Measurable (Function.uncurry g)) :
    Measurable[m₀] (fun ω => (ν ω).map (g (θ ω))) := by
  let κ : @Kernel Ω E m₀ _ := @Kernel.mk Ω E m₀ _ ν hν
  have : @IsMarkovKernel Ω E m₀ _ κ := @IsMarkovKernel.mk Ω E m₀ _ κ hν1
  have hgm : ∀ a, Measurable (g a) := fun a => hg.comp measurable_prodMk_left
  refine @Measure.measurable_of_measurable_coe F Ω _ m₀ _ fun s hs => ?_
  have hS : MeasurableSet[m₀.prod ‹MeasurableSpace E›] {p : Ω × E | g (θ p.1) p.2 ∈ s} := by
    have hm : @Measurable (Ω × E) F (m₀.prod ‹MeasurableSpace E›) _ (fun p => g (θ p.1) p.2) :=
      hg.comp ((hθ.comp (@measurable_fst Ω E m₀ _)).prodMk (@measurable_snd Ω E m₀ _))
    exact hm hs
  have := @Kernel.measurable_kernel_prodMk_left Ω E m₀ _ κ _ _ hS
  convert this using 1
  funext ω
  rw [Measure.map_apply (hgm _) hs]
  rfl

/-- Freezing an `H`-measurable matrix under the regular conditional probability. -/
theorem ae_condExpKernel_eq_self_matrix {P : Measure Ω} [IsFiniteMeasure P]
    (hH : m₀ ≤ mΩ) {ι κ : Type} [Countable ι] [Countable κ]
    {A : Ω → Matrix κ ι ℝ} (hA : ∀ i j, Measurable[m₀] (fun ω => A ω i j)) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m₀ ω), A ω' = A ω := by
  have h : ∀ p : κ × ι, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m₀ ω), A ω' p.1 p.2 = A ω p.1 p.2 :=
    fun p => ae_condExpKernel_eq_self hH (hA p.1 p.2)
  rw [← ae_all_iff] at h
  filter_upwards [h] with ω hω
  filter_upwards [ae_all_iff.2 hω] with ω' h'
  ext i j
  exact h' (i, j)

/-- Freezing an `H`-measurable Euclidean vector under the regular conditional probability. -/
theorem ae_condExpKernel_eq_self_euclidean {P : Measure Ω} [IsFiniteMeasure P]
    (hH : m₀ ≤ mΩ) {ι : Type} [Countable ι]
    {w : Ω → EuclideanSpace ℝ ι} (hw : ∀ i, Measurable[m₀] (fun ω => w ω i)) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m₀ ω), w ω' = w ω := by
  have h : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m₀ ω), w ω' i = w ω i :=
    fun i => ae_condExpKernel_eq_self hH (hw i)
  rw [← ae_all_iff] at h
  filter_upwards [h] with ω hω
  filter_upwards [ae_all_iff.2 hω] with ω' h'
  ext i
  exact h' i

section Transport

variable {E F : Type} [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
  [MeasurableSpace F] [PseudoMetricSpace F] [OpensMeasurableSpace F]

/-- **Transport by random Lipschitz maps.** Let the conditional law of
`Z n` given `H n` be close in probability to the random target `ν n ω` (`CondLawTendstoRandom`).
Let `θ n` be an `H n`-measurable parameter (fixed under the regular conditional probability, as
`ae_condExpKernel_eq_self_matrix` provides), `g` a jointly measurable family of maps with
`dist (g a x) (g a y) ≤ L a * dist x y`, and `L (θ n) = O_p(1)`. Then the conditional law of
`g (θ n) (Z n)` is close in probability to `(ν n ω).map (g (θ n ω))`. -/
theorem CondLawTendstoRandom.map_param {Θ : Type} [MeasurableSpace Θ] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E}
    (hZ : ∀ n, Measurable (Z n)) {ν : ℕ → Ω → Measure E}
    (hν : ∀ n ω, IsProbabilityMeasure (ν n ω)) {θ : ℕ → Ω → Θ}
    (hθ : ∀ n, Measurable[H n] (θ n))
    (hfr : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P (H n) ω), θ n ω' = θ n ω)
    {g : Θ → E → F} (hg : Measurable (Function.uncurry g)) {L : Θ → ℝ}
    (hgL : ∀ a x y, dist (g a x) (g a y) ≤ L a * dist x y)
    (hL : BigOP P (fun n ω => L (θ n ω))) (h : CondLawTendstoRandom P H Z ν) :
    CondLawTendstoRandom P H (fun n ω => g (θ n ω) (Z n ω))
      (fun n ω => (ν n ω).map (g (θ n ω))) := by
  have hgm : ∀ a, Measurable (g a) := fun a => hg.comp measurable_prodMk_left
  refine ⟨fun n => measurable_map_param (h.1 n) (hν n) (hθ n) hg, fun ε hε => ?_⟩
  refine tendsto_zero_of_forall_eventually_le_ofReal fun η hη => ?_
  obtain ⟨M, hM⟩ := hL (η / 2) (half_pos hη)
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos hM'1
  have h2 := eventually_le_ofReal_of_tendsto_zero (h.2 (ε / M') (by positivity)) (half_pos hη)
  filter_upwards [hM, h2] with n hn1 hn2
  calc P {ω | ε ≤ levyProkhorovDist (condLaw P (H n) (fun ω' => g (θ n ω') (Z n ω')) ω)
        ((ν n ω).map (g (θ n ω)))}
      ≤ P ({ω | M < |L (θ n ω)|} ∪
          {ω | ε / M' ≤ levyProkhorovDist (condLaw P (H n) (Z n) ω) (ν n ω)}) := by
        refine measure_mono_ae ?_
        filter_upwards [hfr n] with ω hω hmem
        by_cases hLM : M < |L (θ n ω)|
        · exact Or.inl hLM
        right
        have hLle : L (θ n ω) ≤ M' :=
          (le_abs_self _).trans ((not_lt.1 hLM).trans (le_max_left _ _))
        have hlaw : condLaw P (H n) (fun ω' => g (θ n ω') (Z n ω')) ω =
            (condLaw P (H n) (Z n) ω).map (g (θ n ω)) := by
          unfold condLaw
          rw [Measure.map_map (hgm _) (hZ n)]
          refine Measure.map_congr ?_
          filter_upwards [hω] with ω' h'
          simp [Function.comp, h']
        have := isProbabilityMeasure_condLaw (m₀ := H n) P (hZ n) ω
        have := hν n ω
        have hlip := levyProkhorovDist_map_le_mul hM'1
          (fun x y => (hgL (θ n ω) x y).trans (mul_le_mul_of_nonneg_right hLle dist_nonneg))
          (hgm (θ n ω)) (condLaw P (H n) (Z n) ω) (ν n ω)
        have hmem' : ε ≤ levyProkhorovDist (condLaw P (H n) (fun ω' => g (θ n ω') (Z n ω')) ω)
            ((ν n ω).map (g (θ n ω))) := hmem
        rw [hlaw] at hmem'
        show ε / M' ≤ _
        rw [div_le_iff₀ hM'0]
        linarith
    _ ≤ P {ω | M < |L (θ n ω)|} +
          P {ω | ε / M' ≤ levyProkhorovDist (condLaw P (H n) (Z n) ω) (ν n ω)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn1 hn2
    _ = ENNReal.ofReal η := ofReal_half_add_half hη

/-- **Conditional Slutsky.** If the conditional law of `Z n` given `H n` is close
in probability to `ν n ω` and `dist (Y n) (Z n) →_p 0` (`Y − Z` need not be `H n`-measurable),
the same holds for `Y n`. Proof: `P(dist(Y, Z) > δ | H n) →_p 0` by Markov's inequality, and the
coupling bound `levyProkhorovDist_map_le_of_measure_dist` under the regular conditional
probability. -/
theorem CondLawTendstoRandom.of_dist [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ)
    {Y Z : ℕ → Ω → E} (hY : ∀ n, Measurable (Y n)) (hZ : ∀ n, Measurable (Z n))
    {ν : ℕ → Ω → Measure E} (hν : ∀ n ω, IsFiniteMeasure (ν n ω))
    (hYZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ dist (Y n ω) (Z n ω)}) atTop (𝓝 0))
    (h : CondLawTendstoRandom P H Z ν) : CondLawTendstoRandom P H Y ν := by
  refine ⟨h.1, fun ε hε => ?_⟩
  set δ := ε / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  set S : ℕ → Set Ω := fun n => {ω' | δ < dist (Y n ω') (Z n ω')} with hS_def
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_lt measurable_const ((hY n).dist (hZ n))
  -- `P(dist(Y, Z) > δ | H n) →_p 0`
  have hcond : Tendsto (fun n => P {ω | ENNReal.ofReal δ < condExpKernel P (H n) ω (S n)})
      atTop (𝓝 0) := by
    have hint : ∀ n, ∫⁻ ω, condExpKernel P (H n) ω (S n) ∂P = P (S n) := by
      intro n
      have hmeas : Measurable[H n] (fun ω => condExpKernel P (H n) ω (S n)) :=
        Kernel.measurable_coe _ (hSm n)
      rw [← lintegral_trim (hH n) hmeas, ← Measure.bind_apply (hSm n)
        (Kernel.aemeasurable _), condExpKernel_comp_trim (hH n)]
    have hbound : ∀ n, P {ω | ENNReal.ofReal δ < condExpKernel P (H n) ω (S n)} ≤
        P (S n) / ENNReal.ofReal δ := by
      intro n
      refine (measure_mono (Set.ofPred_subset_ofPred.2 fun ω (hω : ENNReal.ofReal δ < _) =>
        (le_of_lt hω : ENNReal.ofReal δ ≤ _))).trans ?_
      rw [← hint n]
      exact meas_ge_le_lintegral_div
        ((Kernel.measurable_coe _ (hSm n)).mono (hH n) le_rfl).aemeasurable
        (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
    have hPS : Tendsto (fun n => P (S n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hYZ δ hδ)
        (fun _ => zero_le) fun n =>
          measure_mono (Set.ofPred_subset_ofPred.2 fun ω (hω : δ < _) => hω.le)
    have := ENNReal.Tendsto.div_const hPS (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')
    rw [ENNReal.zero_div] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun _ => zero_le) hbound
  have hsum := (h.2 (ε / 2) (half_pos hε)).add hcond
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_cases hq : ENNReal.ofReal δ < condExpKernel P (H n) ω (S n)
  · exact Or.inr hq
  left
  have := hν n ω
  have := isProbabilityMeasure_condLaw (m₀ := H n) P (hY n) ω
  have := isProbabilityMeasure_condLaw (m₀ := H n) P (hZ n) ω
  have hc : levyProkhorovDist (condLaw P (H n) (Y n) ω) (condLaw P (H n) (Z n) ω) ≤ δ :=
    levyProkhorovDist_map_le_of_measure_dist _ (hY n) (hZ n) hδ.le (not_lt.1 hq)
  have htri := levyProkhorovDist_triangle (condLaw P (H n) (Y n) ω) (condLaw P (H n) (Z n) ω)
    (ν n ω)
  linarith

/-- **Specialization to a deterministic target.** If the conditional law of `Z n` is close in
probability to the random target `ν n ω`, and `ν n ω` is close in probability to a
deterministic `μ n`, then `CondLawTendsto P H Z μ`. -/
theorem CondLawTendstoRandom.condLawTendsto_of_dist {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → E} (hZ : ∀ n, Measurable (Z n))
    {ν : ℕ → Ω → Measure E} (hν : ∀ n ω, IsFiniteMeasure (ν n ω)) {μ : ℕ → Measure E}
    (hμ : ∀ n, IsFiniteMeasure (μ n)) (h : CondLawTendstoRandom P H Z ν)
    (hνμ : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε ≤ levyProkhorovDist (ν n ω) (μ n)}) atTop (𝓝 0)) :
    CondLawTendsto P H Z μ := by
  intro ε hε
  have hsum := (h.2 (ε / 2) (half_pos hε)).add (hνμ (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  have := hν n ω
  have := hμ n
  have := isProbabilityMeasure_condLaw (m₀ := H n) P (hZ n) ω
  have := levyProkhorovDist_triangle (condLaw P (H n) (Z n) ω) (ν n ω) (μ n)
  by_contra hc
  push Not at hc
  linarith [hc.1, hc.2]

/-- **Specialization to `TendstoInDistribution`.** A random target that is close in
probability to a fixed probability measure `μ` gives convergence in distribution to `μ`. -/
theorem CondLawTendstoRandom.tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ) {Z : ℕ → Ω → E}
    (hZ : ∀ n, Measurable (Z n)) {ν : ℕ → Ω → Measure E} (hν : ∀ n ω, IsFiniteMeasure (ν n ω))
    {μ : Measure E} [IsProbabilityMeasure μ] (h : CondLawTendstoRandom P H Z ν)
    (hνμ : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε ≤ levyProkhorovDist (ν n ω) μ}) atTop (𝓝 0)) :
    TendstoInDistribution Z atTop id (fun _ => P) μ :=
  (h.condLawTendsto_of_dist hZ hν (fun _ => inferInstance) hνμ).tendstoInDistribution hH hZ

/-- `TendstoInDistribution` when the random target equals a fixed `μ` outside events of
vanishing probability. -/
theorem CondLawTendstoRandom.tendstoInDistribution_of_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ)
    {Z : ℕ → Ω → E} (hZ : ∀ n, Measurable (Z n)) {ν : ℕ → Ω → Measure E}
    (hν : ∀ n ω, IsFiniteMeasure (ν n ω)) {μ : Measure E} [IsProbabilityMeasure μ]
    (h : CondLawTendstoRandom P H Z ν)
    (hνμ : Tendsto (fun n => P {ω | ν n ω ≠ μ}) atTop (𝓝 0)) :
    TendstoInDistribution Z atTop id (fun _ => P) μ := by
  refine h.tendstoInDistribution hH hZ hν fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hνμ (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro heq
  rw [heq, levyProkhorovDist_self] at hω
  linarith

end Transport

/-! ## Instances: matrices and inner products, Gaussian targets -/

section Instances

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Transport by random matrices.** If the conditional law of `Z n` given `H n` is close in
probability to `ν n ω`, and `A n` is an `H n`-measurable random matrix with `O_p(1)` entries,
then the conditional law of `A n Z n` is close in probability to the pushforward of `ν n ω` by
`x ↦ A n ω x`. -/
theorem CondLawTendstoRandom.map_mulVec {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ) {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ n, Measurable (Z n)) {ν : ℕ → Ω → Measure (EuclideanSpace ℝ ι)}
    (hν : ∀ n ω, IsProbabilityMeasure (ν n ω)) {A : ℕ → Ω → Matrix κ ι ℝ}
    (hA : ∀ n i j, Measurable[H n] (fun ω => A n ω i j))
    (hAb : ∀ i j, BigOP P (fun n ω => A n ω i j)) (h : CondLawTendstoRandom P H Z ν) :
    CondLawTendstoRandom P H (fun n ω => WithLp.toLp 2 (A n ω *ᵥ WithLp.ofLp (Z n ω)))
      (fun n ω => (ν n ω).map (fun x => WithLp.toLp 2 (A n ω *ᵥ WithLp.ofLp x))) := by
  have hθ : ∀ n, Measurable[H n] (A n) := fun n =>
    @Measurable.of_eval Ω κ (fun _ => ι → ℝ) (H n) _ _ fun i =>
      @Measurable.of_eval Ω ι (fun _ => ℝ) (H n) _ _ fun j => hA n i j
  have hg : Measurable (Function.uncurry
      (fun (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) => WithLp.toLp 2 (B *ᵥ WithLp.ofLp x))) :=
    by
      apply Continuous.measurable
      fun_prop
  refine h.map_param hZ hν hθ
    (fun n => ae_condExpKernel_eq_self_matrix (P := P) (hH n) (hA n)) hg
    (L := fun B => ∑ i, ∑ j, |B i j|) (fun B x y => ?_) ?_
  · rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub, ← Matrix.mulVec_sub, ← WithLp.ofLp_sub]
    exact norm_toLp_mulVec_le B (x - y)
  · exact BigOP.finset_sum _ fun i _ => BigOP.finset_sum _ fun j _ => (hAb i j).abs

/-- **Transport by random inner products** (generalizes `CondLawTendsto.inner_of_norm_eq_one`).
If the conditional law of `Z n` given `H n` is close in probability to `ν n ω`, and `w n` is an
`H n`-measurable random vector with `‖w n‖ = O_p(1)`, then the conditional law of `⟪w n, Z n⟫`
is close in probability to the pushforward of `ν n ω` by `x ↦ ⟪w n ω, x⟫`. -/
theorem CondLawTendstoRandom.map_inner {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ) {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ n, Measurable (Z n)) {ν : ℕ → Ω → Measure (EuclideanSpace ℝ ι)}
    (hν : ∀ n ω, IsProbabilityMeasure (ν n ω)) {w : ℕ → Ω → EuclideanSpace ℝ ι}
    (hw : ∀ n i, Measurable[H n] (fun ω => w n ω i)) (hwb : BigOP P (fun n ω => ‖w n ω‖))
    (h : CondLawTendstoRandom P H Z ν) :
    CondLawTendstoRandom P H (fun n ω => inner ℝ (w n ω) (Z n ω))
      (fun n ω => (ν n ω).map (fun x => inner ℝ (w n ω) x)) := by
  have hθ : ∀ n, Measurable[H n] (w n) := by
    intro n
    have : Measurable[H n] (fun ω => WithLp.ofLp (w n ω)) :=
      @Measurable.of_eval Ω ι (fun _ => ℝ) (H n) _ _ fun i => hw n i
    exact @Measurable.comp Ω (ι → ℝ) (EuclideanSpace ℝ ι) (H n) _ _ _ _
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable this
  have hg : Measurable (Function.uncurry
      (fun (v x : EuclideanSpace ℝ ι) => inner ℝ v x)) := by
    apply Continuous.measurable
    fun_prop
  refine h.map_param hZ hν hθ
    (fun n => ae_condExpKernel_eq_self_euclidean (P := P) (hH n) (hw n)) hg
    (L := fun v => ‖v‖) (fun v x y => ?_) hwb
  rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
  exact abs_real_inner_le_norm _ _

/-- The continuous linear map `x ↦ A x` between Euclidean spaces. -/
noncomputable def mulVecCLM (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)
      map_add' := fun x y => by simp [Matrix.mulVec_add]
      map_smul' := fun c x => by simp [Matrix.mulVec_smul] }

theorem mulVecCLM_apply (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVecCLM A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := rfl

/-- The image of `N(0, S)` under `x ↦ A x` is `N(0, A S Aᵀ)`. -/
theorem map_mulVec_multivariateGaussian [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (fun x => WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  have hfun : (fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)) =
      ⇑(mulVecCLM A) := rfl
  rw [hfun]
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  · ext u v
    have hadj : (mulVecCLM A).adjoint = mulVecCLM Aᵀ := by
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simp only [mulVecCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
      exact dotProduct_comm _ _
    have hS' : (A * S * Aᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
    rw [covarianceBilin_map IsGaussian.memLp_two_id, hadj,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hS']
    simp only [mulVecCLM_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]

/-- **Gaussian transport by random matrices.** If the conditional law of `Z n` given `H n` is
close in probability to `N(0, S n ω)` (`S n ω` positive semidefinite, possibly random), and
`A n` is `H n`-measurable with `O_p(1)` entries, then the conditional law of `A n Z n` is close
in probability to `N(0, A n S n A nᵀ)`. With `S n ω = Γ` deterministic (input from
`CondLawTendsto.toRandom`) the output covariance is `A Γ Aᵀ`, as in (K.9). -/
theorem CondLawTendstoRandom.map_mulVec_gaussian [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ) {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ n, Measurable (Z n)) {S : ℕ → Ω → Matrix ι ι ℝ} (hS : ∀ n ω, (S n ω).PosSemidef)
    {A : ℕ → Ω → Matrix κ ι ℝ} (hA : ∀ n i j, Measurable[H n] (fun ω => A n ω i j))
    (hAb : ∀ i j, BigOP P (fun n ω => A n ω i j))
    (h : CondLawTendstoRandom P H Z (fun n ω => multivariateGaussian 0 (S n ω))) :
    CondLawTendstoRandom P H (fun n ω => WithLp.toLp 2 (A n ω *ᵥ WithLp.ofLp (Z n ω)))
      (fun n ω => multivariateGaussian 0 (A n ω * S n ω * (A n ω)ᵀ)) := by
  have h' := h.map_mulVec hH hZ (fun _ _ => inferInstance) hA hAb
  have heq : (fun n ω => (multivariateGaussian 0 (S n ω)).map
      (fun x => WithLp.toLp 2 (A n ω *ᵥ WithLp.ofLp x))) =
      fun n ω => multivariateGaussian 0 (A n ω * S n ω * (A n ω)ᵀ) :=
    funext fun n => funext fun ω => map_mulVec_multivariateGaussian (hS n ω) (A n ω)
  rwa [heq] at h'

/-- **Gaussian transport by random inner products.** If the conditional law of `Z n` given
`H n` is close in probability to `N(0, S n ω)` (`S n ω` positive semidefinite), and `w n` is
`H n`-measurable with `‖w n‖ = O_p(1)`, then the conditional law of `⟪w n, Z n⟫` is close in
probability to `N(0, w n' S n w n)`. -/
theorem CondLawTendstoRandom.map_inner_gaussian [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ)
    {Z : ℕ → Ω → EuclideanSpace ℝ ι} (hZ : ∀ n, Measurable (Z n))
    {S : ℕ → Ω → Matrix ι ι ℝ} (hS : ∀ n ω, (S n ω).PosSemidef)
    {w : ℕ → Ω → EuclideanSpace ℝ ι} (hw : ∀ n i, Measurable[H n] (fun ω => w n ω i))
    (hwb : BigOP P (fun n ω => ‖w n ω‖))
    (h : CondLawTendstoRandom P H Z (fun n ω => multivariateGaussian 0 (S n ω))) :
    CondLawTendstoRandom P H (fun n ω => inner ℝ (w n ω) (Z n ω))
      (fun n ω => gaussianReal 0
        (WithLp.ofLp (w n ω) ⬝ᵥ S n ω *ᵥ WithLp.ofLp (w n ω)).toNNReal) := by
  have h' := h.map_inner hH hZ (fun _ _ => inferInstance) hw hwb
  have heq : (fun n ω => (multivariateGaussian 0 (S n ω)).map (fun x => inner ℝ (w n ω) x)) =
      fun n ω => gaussianReal 0
        (WithLp.ofLp (w n ω) ⬝ᵥ S n ω *ᵥ WithLp.ofLp (w n ω)).toNNReal := by
    refine funext fun n => funext fun ω => ?_
    rw [(measurePreserving_inner_multivariateGaussian (hS n ω) (w n ω)).map_eq]
    simp
  rwa [heq] at h'

end Instances

omit [StandardBorelSpace Ω] in
/-- Coordinatewise `o_p(1)` differences give `dist (Y n) (Z n) →_p 0` (the hypothesis of
`CondLawTendstoRandom.of_dist`). -/
theorem tendsto_measure_dist_of_littleOP {ι : Type} [Fintype ι] {P : Measure Ω}
    {Y Z : ℕ → Ω → EuclideanSpace ℝ ι} (h : ∀ i, LittleOP P (fun n ω => Y n ω i - Z n ω i))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ dist (Y n ω) (Z n ω)}) atTop (𝓝 0) := by
  have hs := LittleOP.finset_sum (P := P) Finset.univ
    (X := fun i n ω => abs (Y n ω i - Z n ω i))
    fun i _ => (h i).of_abs_le fun n ω => by rw [abs_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω (hω : ε ≤ _) => ?_
  show ε ≤ |∑ i, abs (Y n ω i - Z n ω i)|
  refine hω.trans ?_
  rw [dist_eq_norm, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  refine (norm_euclidean_le_sum_abs _).trans (le_of_eq ?_)
  simp

end LimitsToLearning
