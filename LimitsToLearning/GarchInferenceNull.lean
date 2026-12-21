import LimitsToLearning.GarchInference

/-!
# Theorem J.1(i): the test of no predictability under stochastic volatility

Theorem J.1(i) (Appendix J), `paper_thm_garch_inference_i`: under Assumption 2, the null
`f_t = 0` for all `t`, and conditions (b)–(d) of Assumption 12, `Q/V̂_0^{1/2} ⇒ N(0, 1)`. The
hypotheses are `AssHet` with `C_𝓗 = O_p(1)`, the null, and `AssGarchCltNull` = conditions
(b)–(d) with the explicit versions of `E[ξ_t² | 𝒢_{t−1}]`, `v̄² = E[v² | 𝓗]` and the Lindeberg
conditional moments (the convention of `AssGarchClt`, see GarchSetup.lean). The rest of
Assumption 12 is not assumed: the moment bounds `κ𝓛̂ = O_p(1)`, `a = O_p(1)`,
`m⁻¹ ∑_r (f⁴ + ŷ⁴) = O_p(1)`, conditions (a) `b − b̄ →_p 0` and (e) (law of large numbers for
`V̂(c̄)`), and the versions `b̄` and `E[V̂(c̄) | 𝓗]` that enter only (a) and (e). The increments
`ξ_t` are `Experiment.garchXi κ b̄` for an arbitrary `κ` and an arbitrary `b̄`, with no condition
on either: under the null `a = 0`, so `ρ̄ = 0` and `ξ_t` does not depend on them.

The proof is Steps 2–3 of the proof of Theorem J.1: the martingale CLT of Step 2 from (b)–(d)
only (`garch_clt_null`; the same argument as `garch_clt` of GarchInference.lean, which uses
only the fields `bbar_meas`, `s_*`, `vbar2_meas`, `vbar2_nonneg`, `Lind_*`, `cond_b`, `cond_c`,
`cond_d` of `AssGarchClt`), then `V̂_0/v̄² →_p 1` (Step 3). Named input:
`Assumed.HallHeydeCor31` (Hall and Heyde (1980), Corollary 3.1).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Conditions (b)–(d) of Assumption 12, for a sequence of experiments, the increments
`ξ_{i+1} = (E n).garchXi (κ n) (bbar n) i` (J.5), and explicit real versions (as in
`AssGarchClt`):
* `s n i` of `E[ξ_{i+1}² | 𝒢_i]` (`𝒢_i`-measurable, `≥ 0`), so `v² = ∑_{i<T+m} s n i`;
* `vbar2 n` of `v̄² = E[v² | 𝓗]` (`𝓗`-measurable, `≥ 0`);
* `Lind n δ i` of `E[ξ_{i+1}² 1{|ξ_{i+1}| > δ v̄} | 𝒢_i]` (`𝒢_i`-measurable, `≥ 0`), `δ > 0`.
Conditions: (b) `(m v̄²)⁻¹ = O_p(1)`, stated without division as `1 = O_p(m v̄²)`, where
`{v̄ = 0}` counts as an infinite inverse (as in `AssGarchClt.cond_b`); (c) `v²/v̄² →_p 1`;
(d) `v̄⁻² ∑_t E[ξ_t² 1{|ξ_t| > δ v̄} | 𝒢_{t−1}] →_p 0` for every `δ > 0`. Divisions by
`v̄² = 0` give `0`, the paper's convention. The fields are identical to those of `AssGarchClt`
that define `v²`, `v̄²`, the Lindeberg terms and (b)–(d); the fields for `b̄`,
`E[V̂(c̄) | 𝓗]`, the moment bounds and (a), (e) are absent. -/
structure AssGarchCltNull (P : Measure Ω) (E : ℕ → Experiment Ω) (κ : ℕ → ℝ)
    (bbar : ℕ → Ω → ℝ) (s : ℕ → ℕ → Ω → ℝ) (vbar2 : ℕ → Ω → ℝ)
    (Lind : ℕ → ℝ → ℕ → Ω → ℝ) : Prop where
  s_meas : ∀ n i, Measurable[(E n).G i] (s n i)
  s_nonneg : ∀ n i ω, 0 ≤ s n i ω
  /-- `s n i = E[ξ_{i+1}² | 𝒢_i]`. -/
  s_def : ∀ n i, CondEq P ((E n).G i)
    (fun ω => (E n).garchXi (κ n) (bbar n) i ω ^ 2) (s n i)
  vbar2_meas : ∀ n, Measurable[(E n).H] (vbar2 n)
  vbar2_nonneg : ∀ n ω, 0 ≤ vbar2 n ω
  /-- `v̄² = E[v² | 𝓗]` with `v² = ∑_{t=1}^{T+m} E[ξ_t² | 𝒢_{t−1}]`. -/
  vbar2_def : ∀ n, CondEq P (E n).H
    (fun ω => ∑ i ∈ Finset.range ((E n).T + (E n).m), s n i ω) (vbar2 n)
  Lind_meas : ∀ n δ i, 0 < δ → Measurable[(E n).G i] (Lind n δ i)
  Lind_nonneg : ∀ n δ i ω, 0 < δ → 0 ≤ Lind n δ i ω
  /-- `Lind n δ i = E[ξ_{i+1}² 1{|ξ_{i+1}| > δ v̄} | 𝒢_i]`. -/
  Lind_def : ∀ n δ i, 0 < δ → CondEq P ((E n).G i)
    (fun ω => if δ * Real.sqrt (vbar2 n ω) < |(E n).garchXi (κ n) (bbar n) i ω|
      then (E n).garchXi (κ n) (bbar n) i ω ^ 2 else 0) (Lind n δ i)
  /-- (b) `(m v̄²)⁻¹ = O_p(1)`, as `1 = O_p(m v̄²)`. -/
  cond_b : BigOPScale P (fun _ _ => 1) (fun n ω => ((E n).m : ℝ) * vbar2 n ω)
  /-- (c) `v²/v̄² →_p 1`. -/
  cond_c : LittleOP P (fun n ω =>
    (∑ i ∈ Finset.range ((E n).T + (E n).m), s n i ω) / vbar2 n ω - 1)
  /-- (d) `v̄⁻² ∑_t E[ξ_t² 1{|ξ_t| > δ v̄} | 𝒢_{t−1}] →_p 0` for every `δ > 0`. -/
  cond_d : ∀ δ : ℝ, 0 < δ → LittleOP P (fun n ω =>
    (∑ i ∈ Finset.range ((E n).T + (E n).m), Lind n δ i ω) / vbar2 n ω)

/-- Step 2 of the proof of Theorem J.1: `v̄⁻¹ ∑_t ξ_t ⇒ N(0, 1)` from conditions (b)–(d) only,
for a measurable `b̄`. Same argument as `garch_clt` (GarchInference.lean), with `AssGarchClt`
replaced by `AssGarchCltNull`. -/
theorem garch_clt_null (hHH : Assumed.HallHeydeCor31) {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (κ : ℕ → ℝ)
    (bbar vbar2 : ℕ → Ω → ℝ) (hb : ∀ n, Measurable[(E n).H] (bbar n))
    (s : ℕ → ℕ → Ω → ℝ) (Lind : ℕ → ℝ → ℕ → Ω → ℝ)
    (hG : AssGarchCltNull P E κ bbar s vbar2 Lind) :
    TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range ((E n).T + (E n).m),
        (E n).garchXi (κ n) (bbar n) i ω) / Real.sqrt (vbar2 n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  classical
  -- coefficient levels `L_n` with `P(coefBd > L_n) ≤ 1/(n+1)`
  have hLex : ∀ n : ℕ, ∃ L : ℝ, P {ω | L < coefBd (E n) (κ n) (bbar n) ω}
      ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hZ : Measurable (coefBd (E n) (κ n) (bbar n)) :=
      (hA n).meas_H (meas_coefBd (hA n) (hb n) (κ n))
    have hanti : Antitone fun k : ℕ => {ω | (k : ℝ) < coefBd (E n) (κ n) (bbar n) ω} := by
      intro k l hkl ω hω
      have h' : (l : ℝ) < coefBd (E n) (κ n) (bbar n) ω := hω
      show (k : ℝ) < coefBd (E n) (κ n) (bbar n) ω
      exact lt_of_le_of_lt (Nat.cast_le.2 hkl) h'
    have hlim := tendsto_measure_iInter_atTop (μ := P)
      (fun k => (measurableSet_lt measurable_const hZ).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ k : ℕ, {ω | (k : ℝ) < coefBd (E n) (κ n) (bbar n) ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      exact exists_nat_ge _
    rw [hempty, measure_empty] at hlim
    obtain ⟨k, hk⟩ := (eventually_le_ofReal_of_tendsto_zero hlim
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).exists
    exact ⟨k, hk⟩
  choose Lv hLv using hLex
  -- the localizing events
  set Γ : ℕ → Set Ω := fun n => {ω | C n ω ≤ (n : ℝ)} ∩ {ω | coefBd (E n) (κ n) (bbar n) ω ≤ Lv n}
    ∩ {ω | 1 ≤ (n : ℝ) * ((E n).m * vbar2 n ω)} with hΓdef
  have hΓH : ∀ n, MeasurableSet[(E n).H] (Γ n) := fun n =>
    ((measurableSet_le (hA n).C_meas measurable_const).inter
      (measurableSet_le (meas_coefBd (hA n) (hb n) (κ n)) measurable_const)).inter
      (measurableSet_le measurable_const (measurable_const.mul (measurable_const.mul
        (hG.vbar2_meas n))))
  have hΓm : ∀ n, MeasurableSet (Γ n) := fun n => (hA n).H_le _ (hΓH n)
  have hloc : ∀ n : ℕ, GLoc (E n) (C n) (κ n) (bbar n) (Γ n) (n : ℝ) (Lv n) := fun n =>
    ⟨hΓH n, fun ω hω => hω.1.1, fun ω hω => hω.1.2⟩
  have hvpos : ∀ n : ℕ, ∀ ω ∈ Γ n, 0 < vbar2 n ω ∧ 1 / vbar2 n ω ≤ (n : ℝ) * (E n).m := by
    intro n ω hω
    have h1 : 1 ≤ (n : ℝ) * ((E n).m * vbar2 n ω) := hω.2
    have hv0 := hG.vbar2_nonneg n ω
    have hpos : 0 < vbar2 n ω := by
      rcases hv0.eq_or_lt with h | h
      · rw [← h] at h1; simp at h1; linarith
      · exact h
    refine ⟨hpos, ?_⟩
    rw [div_le_iff₀ hpos, mul_assoc]
    exact h1
  -- `P(Γ_nᶜ) → 0`
  have hΓc : Tendsto (fun n => P (Γ n)ᶜ) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => P {ω | (n : ℝ) < C n ω}) atTop (𝓝 0) := by
      refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
      obtain ⟨M, hM⟩ := hC r hr
      filter_upwards [hM, eventually_ge_atTop ⌈M⌉₊] with n hn hnM
      refine (measure_mono fun ω hω => ?_).trans hn
      have hMn : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.2 hnM)
      have : (n : ℝ) < C n ω := hω
      show M < |C n ω|
      linarith [le_abs_self (C n ω)]
    have t2 : Tendsto (fun n => P {ω | Lv n < coefBd (E n) (κ n) (bbar n) ω}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
        hLv
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have t3 : Tendsto (fun n : ℕ => P {ω | (n : ℝ) * ((E n).m * vbar2 n ω) < 1}) atTop
        (𝓝 0) := by
      refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
      obtain ⟨M, hM0, hM⟩ := tail_of_bigOPScale (m := fun n => (E n).m) hG.vbar2_nonneg
        hG.cond_b r hr
      filter_upwards [hM, eventually_ge_atTop ⌈M⌉₊] with n hn hnM
      refine (measure_mono fun ω hω => ?_).trans hn
      have hMn : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.2 hnM)
      have h0 : 0 ≤ ((E n).m : ℝ) * vbar2 n ω :=
        mul_nonneg (Nat.cast_nonneg _) (hG.vbar2_nonneg n ω)
      have : (n : ℝ) * ((E n).m * vbar2 n ω) < 1 := hω
      show M * (((E n).m : ℝ) * vbar2 n ω) < 1
      nlinarith
    have hsum := (t1.add t2).add t3
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
    simp only [hΓdef, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or,
      not_le] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  -- the weight `w = 1_Γ / v̄`
  set w : ℕ → Ω → ℝ := fun n => (Γ n).indicator fun ω => 1 / Real.sqrt (vbar2 n ω) with hw
  have hw_on : ∀ n ω, ω ∈ Γ n → w n ω = 1 / Real.sqrt (vbar2 n ω) := fun n ω hω =>
    Set.indicator_of_mem hω _
  have hw_off : ∀ n ω, ω ∉ Γ n → w n ω = 0 := fun n ω hω => Set.indicator_of_notMem hω _
  have hw2 : ∀ n ω, w n ω ^ 2 = (Γ n).indicator (fun ω => 1 / vbar2 n ω) ω := by
    intro n ω
    by_cases hω : ω ∈ Γ n
    · rw [hw_on n ω hω, Set.indicator_of_mem hω, div_pow, one_pow,
        Real.sq_sqrt (hG.vbar2_nonneg n ω)]
    · rw [hw_off n ω hω, Set.indicator_of_notMem hω]; simp
  have hw2le : ∀ (n : ℕ) ω, w n ω ^ 2 ≤ (n : ℝ) * (E n).m := by
    intro n ω
    rw [hw2]
    by_cases hω : ω ∈ Γ n
    · rw [Set.indicator_of_mem hω]; exact (hvpos n ω hω).2
    · rw [Set.indicator_of_notMem hω]; positivity
  have hwle : ∀ (n : ℕ) ω, |w n ω| ≤ (n : ℝ) * (E n).m + 1 := fun n ω =>
    (abs_le_sq_add_one _).trans (by linarith [hw2le n ω])
  have hwH : ∀ n, Measurable[(E n).H] (w n) := fun n =>
    (measurable_const.div (hG.vbar2_meas n).sqrt).indicator (hΓH n)
  have hwG : ∀ n i, Measurable[(E n).G i] (w n) := fun n i =>
    (hwH n).mono ((E n).H_le_G i) le_rfl
  have hF_le : ∀ n i, (E n).G i ≤ mΩ := fun n i => (hA n).G_le i
  have hF_mono : ∀ n i, (E n).G i ≤ (E n).G (i + 1) := fun n i => (E n).G_mono (Nat.le_succ i)
  have hξm : ∀ n i, Measurable[(E n).G (i + 1)] ((E n).garchXi (κ n) (bbar n) i) :=
    fun n i => garchXi_meas (hA n) (hb n) i
  have hXm : ∀ n i, Measurable[(E n).G (i + 1)]
      (fun ω => w n ω * (E n).garchXi (κ n) (bbar n) i ω) := fun n i =>
    (hwG n (i + 1)).mul (hξm n i)
  -- square integrability
  have hX2 : ∀ n i, Integrable (fun ω => (w n ω * (E n).garchXi (κ n) (bbar n) i ω) ^ 2) P := by
    intro n i
    have e : (fun ω => (w n ω * (E n).garchXi (κ n) (bbar n) i ω) ^ 2) = (Γ n).indicator
        (fun ω => w n ω ^ 2 * (E n).garchXi (κ n) (bbar n) i ω ^ 2) := by
      funext ω
      by_cases hω : ω ∈ Γ n
      · rw [Set.indicator_of_mem hω]; ring
      · rw [Set.indicator_of_notMem hω, hw_off n ω hω]; ring
    rw [e, integrable_indicator_iff (hΓm n)]
    have hxi := memLp_garchXi (hA n) (hb n) (hloc n) i
    have hxi2 : Integrable (fun ω => (E n).garchXi (κ n) (bbar n) i ω ^ 2) (P.restrict (Γ n)) :=
      (memLp_two_iff_integrable_sq hxi.aestronglyMeasurable).1 hxi
    have hw2m : MemLp (fun ω => w n ω ^ 2) ∞ (P.restrict (Γ n)) :=
      memLp_top_of_abs_le (((hA n).meas_H (hwH n)).pow_const 2) (hΓm n) fun ω _ => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hw2le n ω
    exact hw2m.integrable_mul (memLp_one_iff_integrable.2 hxi2)
  -- martingale differences
  have hmds : ∀ n i (B : Set Ω), MeasurableSet[(E n).G i] B →
      ∫ ω in B, w n ω * (E n).garchXi (κ n) (bbar n) i ω ∂P = 0 := by
    intro n i B hB
    have e : (fun ω => w n ω * (E n).garchXi (κ n) (bbar n) i ω) = (Γ n).indicator
        (fun ω => w n ω * (E n).garchXi (κ n) (bbar n) i ω) := by
      funext ω
      by_cases hω : ω ∈ Γ n
      · rw [Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω, hw_off n ω hω, zero_mul]
    rw [e, setIntegral_indicator (hΓm n)]
    exact garchXi_setIntegral_eq_zero (hA n) (hb n) (hloc n) i hB (hwG n i)
      ((memLp_top_of_abs_le ((hA n).meas_H (hwH n)) (hΓm n) fun ω _ => hwle n ω).mono_exponent
        le_top)
  -- conditional variances
  have hVce : ∀ n i, CondEq P ((E n).G i)
      (fun ω => (w n ω * (E n).garchXi (κ n) (bbar n) i ω) ^ 2)
      (fun ω => w n ω ^ 2 * s n i ω) := by
    intro n i
    have key := CondEq.mul_left (hF_le n i) (hG.s_def n i)
      (((hA n).meas_G (hξm n i)).pow_const 2) ((hA n).meas_G (hG.s_meas n i))
      ((hwG n i).pow_const 2) (fun ω => sq_nonneg _)
    have e : (fun ω => (w n ω * (E n).garchXi (κ n) (bbar n) i ω) ^ 2)
        = fun ω => w n ω ^ 2 * (E n).garchXi (κ n) (bbar n) i ω ^ 2 :=
      funext fun ω => by ring
    rw [e]; exact key
  have hVP := fun n i => CondEq.setIntegral_eq (hF_le n i) (hX2 n i) (fun ω => sq_nonneg _)
    (fun ω => mul_nonneg (sq_nonneg _) (hG.s_nonneg n i ω))
    (((hwG n i).pow_const 2).mul (hG.s_meas n i)) (hVce n i)
  have hpqv : ∀ c : ℝ, 0 < c → Tendsto (fun n => P {ω | c ≤
      |∑ i ∈ Finset.range ((E n).T + (E n).m), w n ω ^ 2 * s n i ω - 1|}) atTop (𝓝 0) := by
    intro c hc
    have hsum : Tendsto (fun n => P (Γ n)ᶜ + P {ω | c ≤
        |(∑ i ∈ Finset.range ((E n).T + (E n).m), s n i ω) / vbar2 n ω - 1|}) atTop (𝓝 0) := by
      simpa using hΓc.add (hG.cond_c c hc)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hωΓ : ω ∈ Γ n
    · right
      have hω' : c ≤ |∑ i ∈ Finset.range ((E n).T + (E n).m), w n ω ^ 2 * s n i ω - 1| := hω
      rw [← Finset.mul_sum, hw2, Set.indicator_of_mem hωΓ, one_div, inv_mul_eq_div] at hω'
      exact hω'
    · left; exact hωΓ
  -- conditional Lindeberg
  have hlind : ∀ j : ℕ, ∃ L' : ℕ → ℕ → Ω → ℝ,
      (∀ n i, Measurable[(E n).G i] (L' n i)) ∧ (∀ n i, Integrable (L' n i) P) ∧
      (∀ n i B, MeasurableSet[(E n).G i] B →
        ∫ ω in B, Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|} (fun x => x ^ 2)
          (w n ω * (E n).garchXi (κ n) (bbar n) i ω) ∂P = ∫ ω in B, L' n i ω ∂P) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun n => P {ω | c ≤
        ∑ i ∈ Finset.range ((E n).T + (E n).m), L' n i ω}) atTop (𝓝 0) := by
    intro j
    have hη : 0 < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hgI : Measurable (Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|}
        (fun x : ℝ => x ^ 2)) :=
      (measurable_id.pow_const 2).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    have hLP : ∀ n i, Integrable (fun ω => w n ω ^ 2 * Lind n (1 / ((j : ℝ) + 1)) i ω) P ∧
        ∀ B, MeasurableSet[(E n).G i] B →
          ∫ ω in B, Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|} (fun x => x ^ 2)
            (w n ω * (E n).garchXi (κ n) (bbar n) i ω) ∂P
          = ∫ ω in B, w n ω ^ 2 * Lind n (1 / ((j : ℝ) + 1)) i ω ∂P := by
      intro n i
      have hξ' : Measurable ((E n).garchXi (κ n) (bbar n) i) := (hA n).meas_G (hξm n i)
      have hite : Measurable fun ω => if 1 / ((j : ℝ) + 1) * Real.sqrt (vbar2 n ω)
          < |(E n).garchXi (κ n) (bbar n) i ω| then (E n).garchXi (κ n) (bbar n) i ω ^ 2
          else 0 :=
        Measurable.ite (measurableSet_lt (measurable_const.mul
          ((hA n).meas_H (hG.vbar2_meas n)).sqrt) (meas_abs' hξ')) (hξ'.pow_const 2)
          measurable_const
      have hLd := CondEq.mul_left (hF_le n i) (hG.Lind_def n _ i hη) hite
        ((hA n).meas_G (hG.Lind_meas n _ i hη)) ((hwG n i).pow_const 2) (fun ω => sq_nonneg _)
      have e : (fun ω => Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|} (fun x => x ^ 2)
          (w n ω * (E n).garchXi (κ n) (bbar n) i ω)) = fun ω => w n ω ^ 2 *
          (if 1 / ((j : ℝ) + 1) * Real.sqrt (vbar2 n ω) < |(E n).garchXi (κ n) (bbar n) i ω|
            then (E n).garchXi (κ n) (bbar n) i ω ^ 2 else 0) := by
        funext ω
        by_cases hω : ω ∈ Γ n
        · obtain ⟨hvp, -⟩ := hvpos n ω hω
          have hsp : 0 < Real.sqrt (vbar2 n ω) := Real.sqrt_pos.2 hvp
          rw [hw_on n ω hω]
          have hiff : 1 / ((j : ℝ) + 1) < |1 / Real.sqrt (vbar2 n ω) *
              (E n).garchXi (κ n) (bbar n) i ω| ↔ 1 / ((j : ℝ) + 1) * Real.sqrt (vbar2 n ω)
              < |(E n).garchXi (κ n) (bbar n) i ω| := by
            rw [abs_mul, abs_of_pos (one_div_pos.2 hsp), one_div_mul_eq_div, lt_div_iff₀ hsp]
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases hc : 1 / ((j : ℝ) + 1) * Real.sqrt (vbar2 n ω)
              < |(E n).garchXi (κ n) (bbar n) i ω|
          · simp only [hiff.2 hc, hc, ↓reduceIte]; ring
          · have hc' : ¬ 1 / ((j : ℝ) + 1) < |1 / Real.sqrt (vbar2 n ω) *
                (E n).garchXi (κ n) (bbar n) i ω| := fun h => hc (hiff.1 h)
            simp only [hc', hc, ↓reduceIte]; ring
        · rw [hw_off n ω hω]
          simp [Set.indicator_apply]
      have hint : Integrable (fun ω => Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|}
          (fun x => x ^ 2) (w n ω * (E n).garchXi (κ n) (bbar n) i ω)) P :=
        (hX2 n i).mono' (hgI.comp ((hA n).meas_G (hXm n i))).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.norm_eq_abs]
            split_ifs
            · rw [abs_of_nonneg (sq_nonneg _)]
            · simp only [abs_zero]; positivity)
      rw [e] at hint ⊢
      exact CondEq.setIntegral_eq (hF_le n i) hint (fun ω => mul_nonneg (sq_nonneg _)
        (by split_ifs <;> positivity)) (fun ω => mul_nonneg (sq_nonneg _)
          (hG.Lind_nonneg n _ i ω hη)) (((hwG n i).pow_const 2).mul (hG.Lind_meas n _ i hη)) hLd
    refine ⟨fun n i ω => w n ω ^ 2 * Lind n (1 / ((j : ℝ) + 1)) i ω,
      fun n i => ((hwG n i).pow_const 2).mul (hG.Lind_meas n _ i hη),
      fun n i => (hLP n i).1, fun n i B hB => (hLP n i).2 B hB, fun c hc => ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hG.cond_d _ hη c hc)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    have hω' : c ≤ ∑ i ∈ Finset.range ((E n).T + (E n).m),
        w n ω ^ 2 * Lind n (1 / ((j : ℝ) + 1)) i ω := hω
    rw [← Finset.mul_sum, hw2] at hω'
    show c ≤ |(∑ i ∈ Finset.range ((E n).T + (E n).m), Lind n (1 / ((j : ℝ) + 1)) i ω)
      / vbar2 n ω|
    by_cases hωΓ : ω ∈ Γ n
    · rw [Set.indicator_of_mem hωΓ, one_div, inv_mul_eq_div] at hω'
      exact hω'.trans (le_abs_self _)
    · rw [Set.indicator_of_notMem hωΓ, zero_mul] at hω'
      linarith
  -- the martingale CLT
  have hcf := fun t => tendsto_charFun_sum_of_setIntegral hHH (fun _ => P)
    (fun n => (E n).T + (E n).m) (fun n i => (E n).G i) hF_le hF_mono
    (fun n i ω => w n ω * (E n).garchXi (κ n) (bbar n) i ω) (fun n i ω => w n ω ^ 2 * s n i ω)
    hXm hX2 hmds (fun n i => ((hwG n i).pow_const 2).mul (hG.s_meas n i))
    (fun n i => (hVP n i).1) (fun n i C hC => (hVP n i).2 C hC) one_pos hpqv hlind t
  have hSm : ∀ n, Measurable (fun ω => ∑ i ∈ Finset.range ((E n).T + (E n).m),
      w n ω * (E n).garchXi (κ n) (bbar n) i ω) := fun n =>
    Finset.measurable_sum _ fun i _ => (hA n).meas_G (hXm n i)
  have hTD : TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range ((E n).T + (E n).m),
      w n ω * (E n).garchXi (κ n) (bbar n) i ω) atTop id (fun _ => P) (gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hSm n).aemeasurable)
      measurable_id.aemeasurable fun t => ?_
    have hlim : charFun ((gaussianReal 0 1).map id) t =
        Complex.exp (-(((1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [Measure.map_id, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rw [hlim]
    refine (hcf t).congr fun n => ?_
    rw [charFun_apply_real, integral_map (hSm n).aemeasurable (by fun_prop)]
  refine tendstoInDistribution_of_eqOn hTD (fun n => ?_) Γ hΓc fun n ω hω => ?_
  · exact ((Finset.measurable_sum _ fun i _ => (hA n).meas_G (hξm n i)).div
      ((hA n).meas_H (hG.vbar2_meas n)).sqrt).aemeasurable
  · show ∑ i ∈ Finset.range ((E n).T + (E n).m), w n ω * (E n).garchXi (κ n) (bbar n) i ω
      = (∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω)
        / Real.sqrt (vbar2 n ω)
    rw [← Finset.mul_sum, hw_on n ω hω, one_div_mul_eq_div]

omit mΩ in
/-- Under the null, `ξ_t` does not depend on `κ` or `b̄` (`a = 0`, so `ρ̄ = 0`). -/
lemma garchXi_null_eq (E : Experiment Ω) (hf : ∀ t ω, E.f t ω = 0) (κ κ' : ℝ)
    (bbar bbar' : Ω → ℝ) : E.garchXi κ bbar = E.garchXi κ' bbar' := by
  funext i ω
  simp only [Experiment.garchXi, rhoBar_zero E κ hf, rhoBar_zero E κ' hf]

/-- Theorem J.1(i) for a measurable `b̄`: Steps 2–3 of the proof, with the CLT
`garch_clt_null`. Used by `paper_thm_garch_inference_i`, which drops the measurability of `b̄`
by `garchXi_null_eq`. -/
theorem garch_inference_i_null_of_meas (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (κ : ℕ → ℝ)
    (bbar vbar2 : ℕ → Ω → ℝ) (hb : ∀ n, Measurable[(E n).H] (bbar n))
    (s : ℕ → ℕ → Ω → ℝ) (Lind : ℕ → ℝ → ℕ → Ω → ℝ)
    (hG : AssGarchCltNull P E κ bbar s vbar2 Lind)
    (hf : ∀ n t ω, (E n).f t ω = 0) :
    TendstoInDistribution
      (fun n ω => ((E n).sample ω).garchQ / Real.sqrt (((E n).sample ω).garchV0))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hclt := garch_clt_null hHH E C sigLow hA hC κ bbar vbar2 hb s Lind hG
  have hξm : ∀ n i, Measurable[(E n).G (i + 1)] ((E n).garchXi (κ n) (bbar n) i) :=
    fun n i => garchXi_meas (hA n) (hb n) i
  -- Step 3: `V̂_0/v̄² →_p 1`
  have hqv := qv_ratio_tendsto_one (fun n i => (E n).G i) (fun n i => (hA n).G_le i)
    (fun n i => (E n).G_mono (Nat.le_succ i)) (fun n => (E n).T + (E n).m)
    (fun n i => (E n).garchXi (κ n) (bbar n) i) s Lind vbar2
    (fun n => (hG.vbar2_meas n).mono ((E n).H_le_G 0) le_rfl) hG.vbar2_nonneg hξm
    hG.s_meas hG.s_nonneg hG.s_def (fun n δ i hδ => hG.Lind_meas n δ i hδ)
    (fun n δ i ω hδ => hG.Lind_nonneg n δ i ω hδ)
    (fun n δ i hδ => CondEq.condLE (hG.Lind_def n δ i hδ)) hG.cond_c hG.cond_d
  have hRm : ∀ n, Measurable fun ω =>
      (∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω ^ 2)
        / vbar2 n ω := fun n =>
    (Finset.measurable_sum _ fun i _ => ((hA n).meas_G (hξm n i)).pow_const 2).div
      ((hA n).meas_H (hG.vbar2_meas n))
  have hY : TendstoInMeasure P (fun n ω => (Real.sqrt
      ((∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω ^ 2)
        / vbar2 n ω))⁻¹) atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hqv _ (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε))) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    have hω' : ε ≤ dist (Real.sqrt ((∑ i ∈ Finset.range ((E n).T + (E n).m),
        (E n).garchXi (κ n) (bbar n) i ω ^ 2) / vbar2 n ω))⁻¹ 1 := hω
    rw [Real.dist_eq] at hω'
    show min (1 / 2) (ε / 2) ≤ |(∑ i ∈ Finset.range ((E n).T + (E n).m),
        (E n).garchXi (κ n) (bbar n) i ω ^ 2) / vbar2 n ω - 1|
    by_contra hc
    exact absurd hω' (not_le.2 (abs_inv_sqrt_sub_one_lt hε (not_le.1 hc)))
  have hsl := TendstoInDistribution.mul_of_tendstoInMeasure_one hclt hY
    fun n => ((hRm n).sqrt.inv).aemeasurable
  refine tendstoInDistribution_of_eqOn hsl (fun n => ?_) (fun n => {ω | 0 < vbar2 n ω}) ?_
    fun n ω hω => ?_
  · have e : (fun ω => ((E n).sample ω).garchQ / Real.sqrt (((E n).sample ω).garchV0)) =
        fun ω => (∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω)
          / Real.sqrt (∑ i ∈ Finset.range ((E n).T + (E n).m),
            (E n).garchXi (κ n) (bbar n) i ω ^ 2) := by
      funext ω
      rw [garchQ_eq_sum (E n) (κ n) (bbar n) (hf n) ω,
        garchV0_eq_sum (E n) (κ n) (bbar n) (hf n) ω]
    rw [e]
    exact ((Finset.measurable_sum _ fun i _ => (hA n).meas_G (hξm n i)).div
      (Finset.measurable_sum _ fun i _ =>
        ((hA n).meas_G (hξm n i)).pow_const 2).sqrt).aemeasurable
  · have := tendsto_vbar2_nonpos (m := fun n => (E n).m) hG.vbar2_nonneg hG.cond_b
    simpa [Set.compl_ofPred, not_lt] using this
  · have hv : 0 < vbar2 n ω := hω
    have hsv : 0 < Real.sqrt (vbar2 n ω) := Real.sqrt_pos.2 hv
    show (Real.sqrt ((∑ i ∈ Finset.range ((E n).T + (E n).m),
        (E n).garchXi (κ n) (bbar n) i ω ^ 2) / vbar2 n ω))⁻¹ *
        ((∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω)
          / Real.sqrt (vbar2 n ω))
      = ((E n).sample ω).garchQ / Real.sqrt (((E n).sample ω).garchV0)
    rw [garchQ_eq_sum (E n) (κ n) (bbar n) (hf n) ω,
      garchV0_eq_sum (E n) (κ n) (bbar n) (hf n) ω,
      Real.sqrt_div (Finset.sum_nonneg fun i _ => sq_nonneg _), inv_div, div_mul_div_comm,
      mul_comm (Real.sqrt (vbar2 n ω)), mul_div_mul_right _ _ hsv.ne']

/-- **Theorem J.1(i).** Under Assumption 2 (`AssHet` for every `n`, with `C_𝓗 = O_p(1)`), if
`f_t = 0` for all `t` and conditions (b)–(d) of Assumption 12 hold (`AssGarchCltNull`), then
`Q/V̂_0^{1/2} ⇒ N(0, 1)`, with the ratio `0` on `{V̂_0 = 0}` (Lean's `x/0 = 0`, the paper's
convention).

`κ` and `b̄` are arbitrary (no measurability, sign or limit condition), since under the null
`ξ_t` does not depend on them. The paper's `T, m → ∞` is not assumed; the proof does not use
it. Named input `Assumed.HallHeydeCor31`. -/
theorem paper_thm_garch_inference_i (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
    (hf : ∀ n t ω, (E n).f t ω = 0)
    (κ : ℕ → ℝ) (bbar vbar2 : ℕ → Ω → ℝ) (s : ℕ → ℕ → Ω → ℝ) (Lind : ℕ → ℝ → ℕ → Ω → ℝ)
    (hG : AssGarchCltNull P E κ bbar s vbar2 Lind) :
    TendstoInDistribution
      (fun n ω => ((E n).sample ω).garchQ / Real.sqrt (((E n).sample ω).garchV0))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have e : ∀ n, (E n).garchXi (κ n) (bbar n) = (E n).garchXi (κ n) (fun _ => (0 : ℝ)) :=
    fun n => garchXi_null_eq (E n) (hf n) _ _ _ _
  have hG' : AssGarchCltNull P E κ (fun _ _ => 0) s vbar2 Lind :=
    { s_meas := hG.s_meas
      s_nonneg := hG.s_nonneg
      s_def := fun n i => by have h := hG.s_def n i; rw [e n] at h; exact h
      vbar2_meas := hG.vbar2_meas
      vbar2_nonneg := hG.vbar2_nonneg
      vbar2_def := hG.vbar2_def
      Lind_meas := hG.Lind_meas
      Lind_nonneg := hG.Lind_nonneg
      Lind_def := fun n δ i hδ => by have h := hG.Lind_def n δ i hδ; rw [e n] at h; exact h
      cond_b := hG.cond_b
      cond_c := hG.cond_c
      cond_d := hG.cond_d }
  exact garch_inference_i_null_of_meas hHH E C sigLow hA hC κ (fun _ _ => 0) vbar2
    (fun _ => measurable_const) s Lind hG' hf

end LimitsToLearning
