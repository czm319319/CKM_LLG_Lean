import Mathlib

/-! # Subsequence and convergence-in-probability tools

* (S1) `exists_subseq_ae_tendsto_zero`: countably many `[0,1]`-valued sequences whose integrals
  tend to `0` converge to `0` almost surely along one common subsequence.
* (S2) `tendsto_integral_abs_of_forall_subseq`: sub-subsequence criterion for `L¹` convergence of
  uniformly bounded sequences.
* (S3) `tendsto_measure_abs_ge_of_integral`: `L¹` convergence implies convergence in probability.
* (S4) `tendsto_integral_min_one_abs`: convergence in probability implies `∫ min 1 |X n| → 0`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- (S3) `L¹` convergence to `0` implies convergence in probability (real thresholds). -/
theorem tendsto_measure_abs_ge_of_integral (h : ℕ → Ω → ℝ) (_hm : ∀ n, AEStronglyMeasurable (h n) P)
    (hint : ∀ n, Integrable (h n) P)
    (hL1 : Tendsto (fun n => ∫ ω, |h n ω| ∂P) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ |h n ω|}) atTop (𝓝 0) := by
  rw [← ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)]
  have hle : ∀ n, (P {ω | ε ≤ |h n ω|}).toReal ≤ ε⁻¹ * ∫ ω, |h n ω| ∂P := by
    intro n
    have := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => |h n ω|)
      (Eventually.of_forall fun ω => abs_nonneg _) (hint n).abs ε
    rw [← measureReal_def]
    exact (le_inv_mul_iff₀ hε).2 this
  have hlim : Tendsto (fun n => ε⁻¹ * ∫ ω, |h n ω| ∂P) atTop (𝓝 0) := by
    simpa using hL1.const_mul ε⁻¹
  exact squeeze_zero (fun n => ENNReal.toReal_nonneg) hle hlim

/-- (S4) Convergence in probability implies `∫ min 1 |X n| → 0`. -/
theorem tendsto_integral_min_one_abs (X : ℕ → Ω → ℝ) (_hm : ∀ n, AEStronglyMeasurable (X n) P)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, min 1 |X n ω| ∂P) atTop (𝓝 0) := by
  -- `∫ min 1 |X| ≤ ε + P.real {ε ≤ |X|}`
  have key : ∀ ε : ℝ, 0 < ε → ∀ n,
      ∫ ω, min 1 |X n ω| ∂P ≤ ε + P.real {ω | ε ≤ |X n ω|} := by
    intro ε hε n
    set S := {ω | ε ≤ |X n ω|} with hS
    set T := toMeasurable P S with hTdef
    have hT : MeasurableSet T := measurableSet_toMeasurable P S
    have hST : S ⊆ T := subset_toMeasurable P S
    have hPT : P.real T = P.real S := by
      simp only [measureReal_def, hTdef, measure_toMeasurable]
    have hInd : Integrable (T.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hT
    calc ∫ ω, min 1 |X n ω| ∂P ≤ ∫ ω, (ε + T.indicator (1 : Ω → ℝ) ω) ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_)
            ((integrable_const ε).add hInd) (Eventually.of_forall fun ω => ?_)
          · exact le_min zero_le_one (abs_nonneg _)
          · by_cases hω : ω ∈ S
            · have hωT : ω ∈ T := hST hω
              have h1 : T.indicator (1 : Ω → ℝ) ω = 1 := by
                simp [Set.indicator_of_mem hωT]
              have := min_le_left 1 |X n ω|
              show min 1 |X n ω| ≤ ε + T.indicator (1 : Ω → ℝ) ω
              linarith
            · have hlt : |X n ω| < ε := by
                simp only [hS, Set.mem_ofPred_eq, not_le] at hω
                exact hω
              have h1 : 0 ≤ T.indicator (1 : Ω → ℝ) ω :=
                Set.indicator_nonneg (fun _ _ => zero_le_one) ω
              have := min_le_right 1 |X n ω|
              show min 1 |X n ω| ≤ ε + T.indicator (1 : Ω → ℝ) ω
              linarith
      _ = ε + P.real S := by
          rw [integral_add (integrable_const ε) hInd, integral_indicator_one hT, hPT]
          simp
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h2 := h (δ / 2) (by positivity)
  rw [← ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)] at h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h2) (δ / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hk := key (δ / 2) (by positivity) n
  have hN' := hN n hn
  have hnn : 0 ≤ ∫ ω, min 1 |X n ω| ∂P :=
    integral_nonneg fun ω => le_min zero_le_one (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN'
  rw [measureReal_def] at hk
  linarith

/-- (S2) Sub-subsequence criterion in `L¹` for uniformly bounded sequences. -/
theorem tendsto_integral_abs_of_forall_subseq (h : ℕ → Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (h n) P) (C : ℝ) (hb : ∀ n ω, |h n ω| ≤ C)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, Tendsto (fun l => h (φ (ψ l)) ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |h n ω| ∂P) atTop (𝓝 0) := by
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  have hfr : ∃ᶠ n in atTop, ε ≤ dist (∫ ω, |h n ω| ∂P) 0 := by
    rw [frequently_atTop]; exact hfreq
  obtain ⟨φ, hφ, hφε⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ψ, hψ, hae⟩ := hsub φ hφ
  have hlim : Tendsto (fun l => ∫ ω, |h (φ (ψ l)) ω| ∂P) atTop (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun l => continuous_abs.comp_aestronglyMeasurable (hm _)) (integrable_const C)
      (fun l => Eventually.of_forall fun ω => ?_) ?_
    · simpa [Real.norm_eq_abs, abs_abs] using hb (φ (ψ l)) ω
    · filter_upwards [hae] with ω hω
      simpa using hω.abs
  rw [integral_zero] at hlim
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  exact absurd (hφε (ψ L)) (not_le.2 (hL L le_rfl))

/-- (S1) for `ℕ`-indexed families. -/
theorem exists_subseq_ae_tendsto_zero_nat (g : ℕ → ℕ → Ω → ℝ)
    (hg_meas : ∀ j n, Measurable (g j n)) (hg0 : ∀ j n ω, 0 ≤ g j n ω)
    (hg1 : ∀ j n ω, g j n ω ≤ 1)
    (hlim : ∀ j, Tendsto (fun n => ∫ ω, g j n ω ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ j, Tendsto (fun l => g j (φ l) ω) atTop (𝓝 0) := by
  set w : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by simp only [hw]; positivity
  have hwsum : Summable w := summable_geometric_two
  have hterm0 : ∀ k n ω, 0 ≤ w k * g k n ω := fun k n ω => mul_nonneg (hw0 k) (hg0 k n ω)
  have hterm1 : ∀ k n ω, w k * g k n ω ≤ w k := fun k n ω =>
    mul_le_of_le_one_right (hw0 k) (hg1 k n ω)
  have hsumm : ∀ n ω, Summable (fun k => w k * g k n ω) := fun n ω =>
    Summable.of_nonneg_of_le (fun k => hterm0 k n ω) (fun k => hterm1 k n ω) hwsum
  set G : ℕ → Ω → ℝ := fun n ω => ∑' k, w k * g k n ω with hG
  have hG0 : ∀ n ω, 0 ≤ G n ω := fun n ω => tsum_nonneg fun k => hterm0 k n ω
  have hG2 : ∀ n ω, G n ω ≤ 2 := fun n ω => by
    have h2 : ∑' k, w k = 2 := tsum_geometric_two
    rw [← h2]
    exact (hsumm n ω).tsum_le_tsum (fun k => hterm1 k n ω) hwsum
  have hGmeas : ∀ n, Measurable (G n) := by
    intro n
    refine measurable_of_tendsto_metrizable
      (f := fun N ω => ∑ k ∈ Finset.range N, w k * g k n ω) (fun N => ?_) ?_
    · exact Finset.measurable_sum _ fun k _ => (hg_meas k n).const_mul _
    · rw [tendsto_pi_nhds]
      intro ω
      exact (hsumm n ω).hasSum.tendsto_sum_nat
  have hGint : ∀ n, Integrable (G n) P := fun n =>
    Integrable.of_bound (μ := P) (hGmeas n).aestronglyMeasurable 2 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 n ω)]; exact hG2 n ω)
  -- exchange of `∫` and `∑'`
  have hGsum : ∀ n, HasSum (fun k => ∫ ω, w k * g k n ω ∂P) (∫ ω, G n ω ∂P) := by
    intro n
    refine hasSum_integral_of_dominated_convergence (fun k _ => w k)
      (fun k => ((hg_meas k n).const_mul _).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => hwsum)
      (integrable_const _) (Eventually.of_forall fun ω => (hsumm n ω).hasSum)
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm0 k n ω)]
    exact hterm1 k n ω
  have hint_g : ∀ k n, 0 ≤ ∫ ω, g k n ω ∂P ∧ ∫ ω, g k n ω ∂P ≤ 1 := by
    intro k n
    refine ⟨integral_nonneg (hg0 k n), ?_⟩
    have := integral_mono_of_nonneg (μ := P) (Eventually.of_forall (hg0 k n))
      (integrable_const (1 : ℝ)) (Eventually.of_forall (hg1 k n))
    simpa using this
  have hIG : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 0) := by
    have hEq : ∀ n, ∫ ω, G n ω ∂P = ∑' k, w k * ∫ ω, g k n ω ∂P := by
      intro n
      rw [← (hGsum n).tsum_eq]
      congr 1
      ext k
      exact integral_const_mul _ _
    simp_rw [hEq]
    have hbd : ∀ᶠ n in atTop, ∀ k, ‖w k * ∫ ω, g k n ω ∂P‖ ≤ w k :=
      Eventually.of_forall fun n k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 k) (hint_g k n).1)]
        exact mul_le_of_le_one_right (hw0 k) (hint_g k n).2
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n k => w k * ∫ ω, g k n ω ∂P) (g := fun _ => (0 : ℝ)) (bound := w) hwsum
      (fun k => by simpa using (hlim k).const_mul (w k)) hbd
    simpa using this
  -- convergence in measure and an a.e. convergent subsequence
  have hGmeasure : TendstoInMeasure P G atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hIGabs : Tendsto (fun n => ∫ ω, |G n ω| ∂P) atTop (𝓝 0) :=
      hIG.congr fun n =>
        (integral_congr_ae (Eventually.of_forall fun ω => abs_of_nonneg (hG0 n ω))).symm
    have := tendsto_measure_abs_ge_of_integral G (fun n => (hGmeas n).aestronglyMeasurable)
      hGint hIGabs hε
    simpa [Real.norm_eq_abs] using this
  obtain ⟨φ, hφ, hae⟩ := hGmeasure.exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hae] with ω hω
  intro j
  have h2w : (2 : ℝ) ^ j * w j = 1 := by
    simp only [hw]
    rw [← mul_pow]
    norm_num
  have hle : ∀ l, g j (φ l) ω ≤ 2 ^ j * G (φ l) ω := by
    intro l
    have h1 : w j * g j (φ l) ω ≤ G (φ l) ω :=
      (hsumm (φ l) ω).le_tsum j (fun k _ => hterm0 k (φ l) ω)
    calc g j (φ l) ω = ((2 : ℝ) ^ j * w j) * g j (φ l) ω := by rw [h2w, one_mul]
      _ = 2 ^ j * (w j * g j (φ l) ω) := by ring
      _ ≤ 2 ^ j * G (φ l) ω := by gcongr
  have hlim2 : Tendsto (fun l => (2 : ℝ) ^ j * G (φ l) ω) atTop (𝓝 0) := by
    simpa using hω.const_mul ((2 : ℝ) ^ j)
  exact squeeze_zero (fun l => hg0 j (φ l) ω) hle hlim2

/-- (S1) Common subsequence: countably many `[0,1]`-valued sequences whose integrals tend to `0`
converge to `0` almost surely along one common subsequence. -/
theorem exists_subseq_ae_tendsto_zero {J : Type*} [Countable J] (g : J → ℕ → Ω → ℝ)
    (hg_meas : ∀ j n, Measurable (g j n)) (hg0 : ∀ j n ω, 0 ≤ g j n ω)
    (hg1 : ∀ j n ω, g j n ω ≤ 1)
    (hlim : ∀ j, Tendsto (fun n => ∫ ω, g j n ω ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ j, Tendsto (fun l => g j (φ l) ω) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨id, strictMono_id, Eventually.of_forall fun ω j => isEmptyElim j⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat J
    obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_zero_nat (P := P) (fun k => g (e k))
      (fun k => hg_meas (e k)) (fun k => hg0 (e k)) (fun k => hg1 (e k)) (fun k => hlim (e k))
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [hae] with ω hω
    intro j
    obtain ⟨k, rfl⟩ := he j
    exact hω k

end LimitsToLearning
