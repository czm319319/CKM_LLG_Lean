import LimitsToLearning.GarchSetup
import LimitsToLearning.Assumed
import LimitsToLearning.Pivotal
import LimitsToLearning.MartingaleTools

/-!
# Theorem J.1: inference under stochastic volatility

Theorem J.1 (Appendix J). This module proves part (ii), `paper_thm_garch_inference_ii`, under
Assumption 2 and the bundle `AssGarchClt` of Assumption 12, and the steps of the proof that part
(i) shares: the martingale CLT of Step 2 (`garch_clt`) and the identities `Q = ∑ ξ_t`,
`V̂_0 = ∑ ξ_t²` under the null. Part (i), under conditions (b)–(d) of Assumption 12 only, is
`paper_thm_garch_inference_i` (GarchInferenceNull.lean). Definitions and Assumption 12 are in
GarchSetup.lean. Both parts take the named input `Assumed.HallHeydeCor31` (the martingale CLT of
Step 2; Hall and Heyde (1980), Corollary 3.1).

Formulation choices:
* `κ = κ n` may vary with `n` (the paper fixes `κ`; a generalization). The sign condition
  `κ ≥ 0` and `T, m → ∞` are not assumed; the proofs do not use them. `AssGarchClt` does not
  require the identity `b̄ = E[b | 𝓗]`; the proof uses only condition (a).
* Part (i): on `{V̂_0 = 0}` the ratio is `Q/0 = 0` (Lean's convention), as in the paper; the
  event has vanishing probability (`V̂_0/v̄² →_p 1` and condition (b)).
* Part (ii): the condition `q ≤ κ𝓛̂a + o_p(m^{−1/2})` is `LiminfGeInProb` at scale `√m`:
  `P(√m q > √m κ𝓛̂a + δ) → 0` for every `δ > 0`. The critical value `z_{1−γ}` is any `zq` with
  `Φ(zq) = 1 − γ`. `R̂²_{LB}` is `EReal`-valued (`Sample.garchLB`).
  The event `{R̃²_* < R̂²_{LB}}` involves an infimum over `ℝ`, so its measurability is not
  established here; `P` applied to it is the outer measure (Mathlib measures are defined on all
  sets), so the conclusion bounds the outer probability, which is the stronger statement.
  Probabilities are `ℝ≥0∞`-valued (`≤ 1`), so `limsup` is that of the real probabilities.

Proof structure (Steps 1–5 of the proof of Theorem J.1):
* Step 2 (`garch_clt`): `v̄⁻¹ ∑ ξ_t ⇒ N(0, 1)` from `HallHeydeCor31`. The paper's array `ξ_t/v̄`
  is square integrable (`E[∑ ξ_t²/v̄²] = P(v̄ > 0) ≤ 1`), but Assumption 2 gives the conditional
  moments of `ξ_t` only on `{C_𝓗 ≤ M}`; the array is therefore localized on an `𝓗`-event `Γ_n`
  (`C_𝓗 ≤ n`, coefficients `≤ L_n`, `n m v̄² ≥ 1`) whose probability tends to one; on `Γ_n`
  every increment is in `L²`, and the martingale, variance and Lindeberg conditions follow from
  Assumption 2 and (b)–(d).
* Step 3, part (i): `Q = ∑ ξ`, `V̂_0 = ∑ ξ²` when `f ≡ 0` (section E); `V̂_0/v̄² →_p 1` by
  `qv_ratio_tendsto_one` (Hall and Heyde (1980), Theorem 2.23; MartingaleTools.lean); Slutsky.
  The argument is in GarchInferenceNull.lean.
* Steps 1, 4 and 5, part (ii): section F.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## A. Probability helpers -/

section Helpers

/-- Changing a sequence on events of vanishing probability preserves convergence in
distribution (Slutsky with a difference that is `0` off those events). -/
theorem tendstoInDistribution_of_eqOn {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : TendstoInDistribution X atTop id (fun _ => P) μ) (hYm : ∀ n, AEMeasurable (Y n) P)
    (G : ℕ → Set Ω) (hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0))
    (hXY : ∀ n, ∀ ω ∈ G n, X n ω = Y n ω) :
    TendstoInDistribution Y atTop id (fun _ => P) μ := by
  have hD : TendstoInMeasure P (fun n ω => Y n ω - X n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => zero_le)
      fun n => measure_mono fun ω hω hωG => ?_
    have h0 : dist (Y n ω - X n ω) 0 = 0 := by rw [hXY n ω hωG, sub_self, dist_self]
    have : ε ≤ dist (Y n ω - X n ω) 0 := hω
    linarith
  have := hX.add_of_tendstoInMeasure_const hD fun n => (hYm n).sub (hX.forall_aemeasurable n)
  refine this.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simp
  · simp

/-- Conditional Markov: a nonnegative sequence whose conditional mean is bounded by an `O_p(1)`
sequence is `O_p(1)`. -/
theorem BigOP.of_condLE {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ n, m n ≤ mΩ) {X U : ℕ → Ω → ℝ} (hXm : ∀ n, Measurable (X n))
    (hX0 : ∀ n ω, 0 ≤ X n ω) (hUm : ∀ n, Measurable[m n] (U n))
    (hcond : ∀ n, CondLE P (m n) (X n) (U n)) (hU : BigOP P U) : BigOP P X := by
  intro ε hε
  obtain ⟨K, hK⟩ := hU (ε / 2) (half_pos hε)
  set K' : ℝ := max K 0 + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  have hM0 : 0 < 2 * K' / ε := by positivity
  refine ⟨2 * K' / ε, ?_⟩
  filter_upwards [hK] with n hn
  set A := {ω | U n ω ≤ K'} with hA
  have hAm : MeasurableSet[m n] A := hUm n measurableSet_Iic
  have hAm' : MeasurableSet A := hm n _ hAm
  have h1 : P ({ω | 2 * K' / ε < |X n ω|} ∩ A) ≤ ENNReal.ofReal (ε / 2) := by
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P.restrict A)
      ((hXm n).ennreal_ofReal.aemeasurable) (ENNReal.ofReal (2 * K' / ε))
    have hsub : {ω | 2 * K' / ε < |X n ω|} ∩ A
        ⊆ {ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} ∩ A := by
      intro ω hω
      refine ⟨?_, hω.2⟩
      have : 2 * K' / ε < |X n ω| := hω.1
      rw [abs_of_nonneg (hX0 n ω)] at this
      exact ENNReal.ofReal_le_ofReal this.le
    have hmeasS : MeasurableSet {ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} :=
      measurableSet_le measurable_const (hXm n).ennreal_ofReal
    rw [Measure.restrict_apply hmeasS] at hmk
    have hint : ∫⁻ ω in A, ENNReal.ofReal (X n ω) ∂P ≤ ENNReal.ofReal K' := by
      calc ∫⁻ ω in A, ENNReal.ofReal (X n ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (U n ω) ∂P :=
            hcond n A hAm
        _ ≤ ∫⁻ _ in A, ENNReal.ofReal K' ∂P :=
            setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal hω
        _ = ENNReal.ofReal K' * P A := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal K' * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal K' := mul_one _
    have key : ENNReal.ofReal (2 * K' / ε) *
        P ({ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} ∩ A)
        ≤ ENNReal.ofReal K' := hmk.trans hint
    have hpos : ENNReal.ofReal (2 * K' / ε) ≠ 0 := (ENNReal.ofReal_pos.2 hM0).ne'
    calc P ({ω | 2 * K' / ε < |X n ω|} ∩ A)
        ≤ P ({ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} ∩ A) :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal K' / ENNReal.ofReal (2 * K' / ε) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact key
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_div_of_pos hM0]
          congr 1
          field_simp
  calc P {ω | 2 * K' / ε < |X n ω|}
      ≤ P ({ω | 2 * K' / ε < |X n ω|} ∩ A) + P {ω | K < |U n ω|} := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hωA : ω ∈ A
        · exact Or.inl ⟨hω, hωA⟩
        · right
          simp only [hA, Set.mem_ofPred_eq, not_le] at hωA
          show K < |U n ω|
          have : K < K' := by rw [hK']; linarith [le_max_left K 0]
          linarith [le_abs_self (U n ω)]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 hn
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

/-- Condition (b) with a positive level: `P(M m v̄² < 1) ≤ ε` eventually, `M > 0`. -/
lemma tail_of_bigOPScale {P : Measure Ω} {m : ℕ → ℕ} {v : ℕ → Ω → ℝ}
    (hv0 : ∀ n ω, 0 ≤ v n ω)
    (hb : BigOPScale P (fun _ _ => 1) (fun n ω => (m n : ℝ) * v n ω)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P {ω | M * ((m n : ℝ) * v n ω) < 1} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := hb ε hε
  refine ⟨max M 1, by positivity, ?_⟩
  filter_upwards [hM] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [Set.mem_ofPred_eq, abs_one] at hω ⊢
  have : 0 ≤ (m n : ℝ) * v n ω := mul_nonneg (Nat.cast_nonneg _) (hv0 n ω)
  calc M * ((m n : ℝ) * v n ω) ≤ max M 1 * ((m n : ℝ) * v n ω) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) this
    _ < 1 := hω

/-- Condition (b) at scale `√m`: if `√m X` exceeds every `η > 0` with vanishing probability,
then `X ≤ o_p(v̄)` (one-sided). -/
lemma tendsto_scale_sqrt {P : Measure Ω} {m : ℕ → ℕ} {v X : ℕ → Ω → ℝ}
    (hv0 : ∀ n ω, 0 ≤ v n ω)
    (hb : BigOPScale P (fun _ _ => 1) (fun n ω => (m n : ℝ) * v n ω))
    (hX : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => P {ω | η < Real.sqrt (m n) * X n ω}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ * Real.sqrt (v n ω) < X n ω}) atTop (𝓝 0) := by
  intro δ hδ
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  obtain ⟨M, hM0, hM⟩ := tail_of_bigOPScale hv0 hb (r / 2) (half_pos hr)
  have ha := Real.sqrt_pos.2 hM0
  have hη : 0 < δ / Real.sqrt M := div_pos hδ ha
  filter_upwards [hM, eventually_le_ofReal_of_tendsto_zero (hX _ hη) (half_pos hr)] with n h1 h2
  calc P {ω | δ * Real.sqrt (v n ω) < X n ω}
      ≤ P {ω | M * ((m n : ℝ) * v n ω) < 1}
        + P {ω | δ / Real.sqrt M < Real.sqrt (m n) * X n ω} := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push_neg at hc
        obtain ⟨hc1, hc2⟩ := hc
        have hb0 := Real.sqrt_nonneg (m n : ℝ)
        have hc0 := Real.sqrt_nonneg (v n ω)
        have habc : 1 ≤ Real.sqrt M * Real.sqrt (m n) * Real.sqrt (v n ω) := by
          rw [← Real.sqrt_mul hM0.le, ← Real.sqrt_mul (mul_nonneg hM0.le (Nat.cast_nonneg _))]
          exact Real.one_le_sqrt.2 (by rw [mul_assoc]; exact hc1)
        have hbpos : 0 < Real.sqrt (m n) := by
          rcases hb0.eq_or_lt with h | h
          · rw [← h] at habc; simp at habc; linarith
          · exact h
        have h3 : Real.sqrt (m n) * (δ * Real.sqrt (v n ω)) < Real.sqrt (m n) * X n ω :=
          mul_lt_mul_of_pos_left hω hbpos
        have h4 : Real.sqrt (m n) * X n ω * Real.sqrt M ≤ δ := (le_div_iff₀ ha).1 hc2
        have h5 := mul_lt_mul_of_pos_left h3 ha
        have h6 := mul_le_mul_of_nonneg_left habc hδ.le
        have e1 : Real.sqrt M * (Real.sqrt (m n) * (δ * Real.sqrt (v n ω)))
            = δ * (Real.sqrt M * Real.sqrt (m n) * Real.sqrt (v n ω)) := by ring
        have e2 : Real.sqrt M * (Real.sqrt (m n) * X n ω)
            = Real.sqrt (m n) * X n ω * Real.sqrt M := by ring
        linarith
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := ofReal_half_add_half hr

/-- Condition (b) at scale `m`: if `m X` exceeds every `η > 0` with vanishing probability,
then `X ≤ o_p(v̄²)` (one-sided). -/
lemma tendsto_scale_lin {P : Measure Ω} {m : ℕ → ℕ} {v X : ℕ → Ω → ℝ}
    (hv0 : ∀ n ω, 0 ≤ v n ω)
    (hb : BigOPScale P (fun _ _ => 1) (fun n ω => (m n : ℝ) * v n ω))
    (hX : ∀ η : ℝ, 0 < η → Tendsto (fun n => P {ω | η < (m n : ℝ) * X n ω}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ * v n ω < X n ω}) atTop (𝓝 0) := by
  intro δ hδ
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  obtain ⟨M, hM0, hM⟩ := tail_of_bigOPScale hv0 hb (r / 2) (half_pos hr)
  have hη : 0 < δ / M := div_pos hδ hM0
  filter_upwards [hM, eventually_le_ofReal_of_tendsto_zero (hX _ hη) (half_pos hr)] with n h1 h2
  calc P {ω | δ * v n ω < X n ω}
      ≤ P {ω | M * ((m n : ℝ) * v n ω) < 1} + P {ω | δ / M < (m n : ℝ) * X n ω} := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push_neg at hc
        obtain ⟨hc1, hc2⟩ := hc
        have hm0 : (0 : ℝ) ≤ m n := Nat.cast_nonneg _
        have hmpos : (0 : ℝ) < m n := by
          rcases hm0.eq_or_lt with h | h
          · rw [← h] at hc1; simp at hc1; linarith
          · exact h
        have h3 : (m n : ℝ) * (δ * v n ω) < (m n : ℝ) * X n ω := mul_lt_mul_of_pos_left hω hmpos
        have h4 : (m n : ℝ) * X n ω * M ≤ δ := (le_div_iff₀ hM0).1 hc2
        have h5 := mul_lt_mul_of_pos_left h3 hM0
        have h6 := mul_le_mul_of_nonneg_left hc1 hδ.le
        have e1 : M * ((m n : ℝ) * (δ * v n ω)) = δ * (M * ((m n : ℝ) * v n ω)) := by ring
        have e2 : M * ((m n : ℝ) * X n ω) = (m n : ℝ) * X n ω * M := by ring
        linarith
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := ofReal_half_add_half hr

/-- Under (b), `P(v̄² = 0) → 0`. -/
lemma tendsto_vbar2_nonpos {P : Measure Ω} {m : ℕ → ℕ} {v : ℕ → Ω → ℝ}
    (hv0 : ∀ n ω, 0 ≤ v n ω)
    (hb : BigOPScale P (fun _ _ => 1) (fun n ω => (m n : ℝ) * v n ω)) :
    Tendsto (fun n => P {ω | v n ω ≤ 0}) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  obtain ⟨M, -, hM⟩ := tail_of_bigOPScale hv0 hb r hr
  filter_upwards [hM] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  have h0 : v n ω = 0 := le_antisymm hω (hv0 n ω)
  show M * ((m n : ℝ) * v n ω) < 1
  rw [h0]; simp

lemma abs_le_sq_add_one (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
  rcases le_total |x| 1 with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_abs x, abs_nonneg x]

/-- `|R − 1| < min(1/2, ε/2)` gives `|R^{−1/2} − 1| < ε`. -/
lemma abs_inv_sqrt_sub_one_lt {R ε : ℝ} (hε : 0 < ε) (h : |R - 1| < min (1 / 2) (ε / 2)) :
    |(Real.sqrt R)⁻¹ - 1| < ε := by
  have h1 : |R - 1| < 1 / 2 := h.trans_le (min_le_left _ _)
  have h2 : |R - 1| < ε / 2 := h.trans_le (min_le_right _ _)
  have h1' := (abs_lt.1 h1).1
  have hR : 1 / 2 < R := by linarith
  have hs : 1 / 2 ≤ Real.sqrt R := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspos : 0 < Real.sqrt R := by linarith
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
  have hinv : (Real.sqrt R)⁻¹ * Real.sqrt R = 1 := inv_mul_cancel₀ hspos.ne'
  have hden : 0 < Real.sqrt R * (1 + Real.sqrt R) := by positivity
  have key : (Real.sqrt R)⁻¹ - 1 = (1 - R) / (Real.sqrt R * (1 + Real.sqrt R)) := by
    rw [eq_div_iff hden.ne']
    linear_combination (1 + Real.sqrt R) * hinv - hsq
  rw [key, abs_div, abs_of_pos hden, div_lt_iff₀ hden, abs_sub_comm]
  have : 1 / 2 < Real.sqrt R * (1 + Real.sqrt R) := by nlinarith
  nlinarith [abs_nonneg (R - 1)]

end Helpers

/-! ## B. Coefficients, localization and `L^p` bounds -/

section Coef

omit mΩ in
/-- `|·|` of a measurable real function. -/
lemma meas_abs' {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable[m] f) :
    Measurable[m] fun ω => |f ω| :=
  continuous_abs.measurable.comp hf

lemma abs_le_sum_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : |f i| ≤ ∑ j, |f j| :=
  Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The `𝓗`-measurable coefficients of the increments `ξ_t` and of `V̂(c)`, added in absolute
value: `B`, `h`, `K`, `F`, `f_O`, `ρ̄`. -/
noncomputable def coefBd (E : Experiment Ω) (κ : ℝ) (bbar : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, ∑ j, |(E.sample ω).Bmat i j|) + (∑ i, |(E.sample ω).garchH i|)
    + (∑ r, ∑ s, |E.K ω r s|) + (∑ s, |(E.sample ω).fIS s|) + (∑ r, |(E.sample ω).fO r|)
    + |(E.sample ω).rhoBar κ (bbar ω)|

section CoefLemmas
variable (E : Experiment Ω) (κ : ℝ) (bbar : Ω → ℝ) (ω : Ω)

omit mΩ in
lemma coefBd_parts_nonneg :
    0 ≤ ∑ i, ∑ j, |(E.sample ω).Bmat i j| ∧ 0 ≤ ∑ i, |(E.sample ω).garchH i| ∧
    0 ≤ ∑ r, ∑ s, |E.K ω r s| ∧ 0 ≤ ∑ s, |(E.sample ω).fIS s| ∧
    0 ≤ ∑ r, |(E.sample ω).fO r| ∧ 0 ≤ |(E.sample ω).rhoBar κ (bbar ω)| :=
  ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    abs_nonneg _⟩

omit mΩ in
lemma abs_Bmat_le_coefBd (i j : Fin E.T) : |(E.sample ω).Bmat i j| ≤ coefBd E κ bbar ω := by
  have h1 : |(E.sample ω).Bmat i j| ≤ ∑ j, |(E.sample ω).Bmat i j| :=
    abs_le_sum_abs (fun j => (E.sample ω).Bmat i j) j
  have h2 : ∑ j, |(E.sample ω).Bmat i j| ≤ ∑ i, ∑ j, |(E.sample ω).Bmat i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |(E.sample ω).Bmat i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨-, p2, p3, p4, p5, p6⟩ := coefBd_parts_nonneg E κ bbar ω
  unfold coefBd
  linarith

omit mΩ in
lemma abs_garchH_le_coefBd (i : Fin E.T) : |(E.sample ω).garchH i| ≤ coefBd E κ bbar ω := by
  have h1 : |(E.sample ω).garchH i| ≤ ∑ i, |(E.sample ω).garchH i| :=
    abs_le_sum_abs (fun i => (E.sample ω).garchH i) i
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := coefBd_parts_nonneg E κ bbar ω
  unfold coefBd
  linarith

omit mΩ in
lemma abs_K_le_coefBd (r : Fin E.m) (s : Fin E.T) : |E.K ω r s| ≤ coefBd E κ bbar ω := by
  have h1 : |E.K ω r s| ≤ ∑ s, |E.K ω r s| := abs_le_sum_abs (fun s => E.K ω r s) s
  have h2 : ∑ s, |E.K ω r s| ≤ ∑ r, ∑ s, |E.K ω r s| :=
    Finset.single_le_sum (f := fun r => ∑ s, |E.K ω r s|)
      (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _) (Finset.mem_univ r)
  obtain ⟨p1, p2, -, p4, p5, p6⟩ := coefBd_parts_nonneg E κ bbar ω
  unfold coefBd
  linarith

omit mΩ in
lemma abs_fIS_le_coefBd (s : Fin E.T) : |(E.sample ω).fIS s| ≤ coefBd E κ bbar ω := by
  have h1 : |(E.sample ω).fIS s| ≤ ∑ s, |(E.sample ω).fIS s| :=
    abs_le_sum_abs (fun s => (E.sample ω).fIS s) s
  obtain ⟨p1, p2, p3, -, p5, p6⟩ := coefBd_parts_nonneg E κ bbar ω
  unfold coefBd
  linarith

omit mΩ in
lemma abs_fO_le_coefBd (r : Fin E.m) : |(E.sample ω).fO r| ≤ coefBd E κ bbar ω := by
  have h1 : |(E.sample ω).fO r| ≤ ∑ r, |(E.sample ω).fO r| :=
    abs_le_sum_abs (fun r => (E.sample ω).fO r) r
  obtain ⟨p1, p2, p3, p4, -, p6⟩ := coefBd_parts_nonneg E κ bbar ω
  unfold coefBd
  linarith

omit mΩ in
lemma abs_rhoBar_le_coefBd : |(E.sample ω).rhoBar κ (bbar ω)| ≤ coefBd E κ bbar ω := by
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := coefBd_parts_nonneg E κ bbar ω
  unfold coefBd
  linarith

end CoefLemmas

section Meas
variable {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}

lemma meas_Bmat (h : AssHet P E C sigLow) (i j : Fin E.T) :
    Measurable[E.H] fun ω => (E.sample ω).Bmat i j := by
  by_cases hij : i = j
  · subst hij
    have e : (fun ω => (E.sample ω).Bmat i i) = fun ω => (E.sample ω).A i i - (E.sample ω).w i := by
      funext ω; simp [Sample.Bmat, Matrix.sub_apply]
    rw [e]
    exact (RobustPieces.meas_A h.causalKernel i i).sub (RobustPieces.meas_w h.causalKernel i)
  · have e : (fun ω => (E.sample ω).Bmat i j) = fun ω => (E.sample ω).A i j := by
      funext ω; simp [Sample.Bmat, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
    rw [e]
    exact RobustPieces.meas_A h.causalKernel i j

lemma meas_garchH (h : AssHet P E C sigLow) (i : Fin E.T) :
    Measurable[E.H] fun ω => (E.sample ω).garchH i := by
  have e : (fun ω => (E.sample ω).garchH i) = fun ω =>
      1 / (E.m : ℝ) * ∑ r : Fin E.m, E.K ω r i * E.f (E.T + (r : ℕ)) ω
        - ∑ j : Fin E.T, (E.sample ω).Bmat i j * E.f (j : ℕ) ω := by
    funext ω
    simp only [Sample.garchH, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    rfl
  rw [e]
  exact (measurable_const.mul (Finset.measurable_sum _ fun r _ =>
    (h.K_meas r i).mul (h.f_meas _))).sub
    (Finset.measurable_sum _ fun j _ => (meas_Bmat h i j).mul (h.f_meas _))

lemma meas_a (h : AssHet P E C sigLow) : Measurable[E.H] fun ω => (E.sample ω).a := by
  have e : (fun ω => (E.sample ω).a) = fun ω =>
      (∑ t : Fin E.m, E.f (E.T + (t : ℕ)) ω ^ 2) / (E.m : ℝ) := by
    funext ω; rfl
  rw [e]
  exact (Finset.measurable_sum _ fun t _ => (h.f_meas _).pow_const 2).div_const _

lemma meas_Lhat (h : AssHet P E C sigLow) : Measurable[E.H] fun ω => (E.sample ω).Lhat := by
  have e : (fun ω => (E.sample ω).Lhat) = fun ω => ∑ s, (E.sample ω).w s := by
    funext ω; rfl
  rw [e]
  exact Finset.measurable_sum _ fun s _ => RobustPieces.meas_w h.causalKernel s

lemma meas_rhoBar (h : AssHet P E C sigLow) {bbar : Ω → ℝ} (hb : Measurable[E.H] bbar)
    (κ : ℝ) : Measurable[E.H] fun ω => (E.sample ω).rhoBar κ (bbar ω) := by
  have e : (fun ω => (E.sample ω).rhoBar κ (bbar ω)) = fun ω =>
      (E.sample ω).a / ((E.sample ω).a + bbar ω) * (1 + κ * (E.sample ω).Lhat) := by
    funext ω; rfl
  rw [e]
  exact ((meas_a h).div ((meas_a h).add hb)).mul
    (measurable_const.add (measurable_const.mul (meas_Lhat h)))

lemma meas_coefBd (h : AssHet P E C sigLow) {bbar : Ω → ℝ} (hb : Measurable[E.H] bbar)
    (κ : ℝ) : Measurable[E.H] (coefBd E κ bbar) := by
  unfold coefBd
  refine (((((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    meas_abs' (meas_Bmat h i j)).add (Finset.measurable_sum _ fun i _ =>
      meas_abs' (meas_garchH h i))).add (Finset.measurable_sum _ fun r _ =>
        Finset.measurable_sum _ fun s _ => meas_abs' (h.K_meas r s))).add
          (Finset.measurable_sum _ fun s _ => meas_abs' (h.f_meas _))).add
            (Finset.measurable_sum _ fun r _ => meas_abs' (h.f_meas _))).add
              (meas_abs' (meas_rhoBar h hb κ))

end Meas

/-- An `𝓗`-event `Γ` on which `C_𝓗 ≤ K` and every coefficient is bounded by `L`. -/
structure GLoc (E : Experiment Ω) (C : Ω → ℝ) (κ : ℝ) (bbar : Ω → ℝ) (Γ : Set Ω)
    (K L : ℝ) : Prop where
  meas : MeasurableSet[E.H] Γ
  C_le : ∀ ω ∈ Γ, C ω ≤ K
  coef_le : ∀ ω ∈ Γ, coefBd E κ bbar ω ≤ L

end Coef

section Lp

instance holderTriple442 : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h4, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma memLp_four_of_integrable {μ : Measure Ω} {u : Ω → ℝ} (hu : AEStronglyMeasurable u μ)
    (h : Integrable (fun ω => u ω ^ 4) μ) : MemLp u 4 μ := by
  refine (integrable_norm_rpow_iff hu (by norm_num) (by norm_num)).1 ?_
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [show ((4 : ℝ≥0∞).toReal) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (Even.pow_abs ⟨2, by norm_num⟩ (u ω)).symm

lemma memLp_sub' {μ : Measure Ω} {p : ℝ≥0∞} {f g : Ω → ℝ} (hf : MemLp f p μ)
    (hg : MemLp g p μ) : MemLp (fun ω => f ω - g ω) p μ := hf.sub hg

lemma memLp_add' {μ : Measure Ω} {p : ℝ≥0∞} {f g : Ω → ℝ} (hf : MemLp f p μ)
    (hg : MemLp g p μ) : MemLp (fun ω => f ω + g ω) p μ := hf.add hg

lemma memLp_top_of_abs_le {μ : Measure Ω} {c : Ω → ℝ} (hc : Measurable c) {Γ : Set Ω}
    (hΓ : MeasurableSet Γ) {W : ℝ} (hW : ∀ ω ∈ Γ, |c ω| ≤ W) : MemLp c ∞ (μ.restrict Γ) :=
  memLp_top_of_bound hc.aestronglyMeasurable W
    (ae_restrict_of_forall_mem hΓ fun ω hω => by rw [Real.norm_eq_abs]; exact hW ω hω)

variable {P : Measure Ω} [IsProbabilityMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
  {κ : ℝ} {bbar : Ω → ℝ} {Γ : Set Ω} {K L : ℝ}

lemma GLoc.measurableSet (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) :
    MeasurableSet Γ := h.H_le _ hΓ.meas

lemma memLp_eps (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : ℕ) :
    MemLp (E.eps (t + 1)) 4 (P.restrict Γ) :=
  memLp_four_of_integrable (h.eps_meas _).aestronglyMeasurable
    (h.integrable_eps4 t hΓ.meas hΓ.C_le)

lemma memLp_sig2 (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : ℕ) :
    MemLp (E.sig2 (t + 1)) 2 (P.restrict Γ) :=
  (memLp_two_iff_integrable_sq (h.meas_sig2 t).aestronglyMeasurable).2
    (h.integrable_sig4 t hΓ.meas hΓ.C_le)

lemma memLp_coef (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) {c : Ω → ℝ}
    (hc : Measurable[E.H] c) (hle : ∀ ω, |c ω| ≤ coefBd E κ bbar ω) :
    MemLp c ∞ (P.restrict Γ) :=
  memLp_top_of_abs_le (h.meas_H hc) (hΓ.measurableSet h) fun ω hω =>
    (hle ω).trans (hΓ.coef_le ω hω)

lemma memLp_piBar (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : Fin E.T) :
    MemLp (fun ω => (E.sample ω).garchPiBar t) 4 (P.restrict Γ) := by
  have h1 : MemLp (fun ω => 2 * (E.sample ω).garchH t) 4 (P.restrict Γ) :=
    ((memLp_coef h hΓ (meas_garchH h t) fun ω =>
      abs_garchH_le_coefBd E κ bbar ω t).mono_exponent le_top).const_mul 2
  have h2 : ∀ s : Fin E.T, MemLp (fun ω => (E.sample ω).Bmat t s * (E.sample ω).eIS s) 4
      (P.restrict Γ) := fun s =>
    (memLp_coef h hΓ (meas_Bmat h t s) fun ω => abs_Bmat_le_coefBd E κ bbar ω t s).fun_mul
      (memLp_eps h hΓ s)
  have h3 : MemLp (fun ω => 2 * ∑ s ∈ Finset.Iio t, (E.sample ω).Bmat t s * (E.sample ω).eIS s)
      4 (P.restrict Γ) := (memLp_finsetSum _ fun s _ => h2 s).const_mul 2
  exact memLp_sub' h1 h3

lemma memLp_fhat (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (r : Fin E.m) :
    MemLp (fun ω => (E.sample ω).fhat r) 4 (P.restrict Γ) := by
  have e : (fun ω => (E.sample ω).fhat r) = fun ω =>
      ∑ s : Fin E.T, (E.K ω r s * E.f (s : ℕ) ω + E.K ω r s * E.eps ((s : ℕ) + 1) ω) := by
    funext ω
    simp only [Sample.fhat, Matrix.mulVec, dotProduct, Sample.yIS, Pi.add_apply, mul_add]
    rfl
  rw [e]
  refine memLp_finsetSum _ fun s _ => memLp_add' ?_ ?_
  · exact ((memLp_coef h hΓ (h.K_meas r s) fun ω => abs_K_le_coefBd E κ bbar ω r s).fun_mul
      (memLp_coef h hΓ (h.f_meas _) fun ω => abs_fIS_le_coefBd E κ bbar ω s)).mono_exponent le_top
  · exact (memLp_coef h hΓ (h.K_meas r s) fun ω => abs_K_le_coefBd E κ bbar ω r s).fun_mul
      (memLp_eps h hΓ s)

end Lp

/-! ## C. The increments `ξ_t`: formulas, measurability, `L²`, martingale differences -/

section Xi

section Formulas
variable (E : Experiment Ω) (κ : ℝ) (bbar : Ω → ℝ)

omit mΩ in
lemma garchXi_train (t : Fin E.T) (ω : Ω) :
    E.garchXi κ bbar t ω = (E.sample ω).eIS t * (E.sample ω).garchPiBar t := by
  simp [Experiment.garchXi, t.isLt]

omit mΩ in
lemma garchXi_eval (r : Fin E.m) (ω : Ω) :
    E.garchXi κ bbar (E.T + r) ω = 1 / (E.m : ℝ) *
      (2 * (E.sample ω).eO r * ((E.sample ω).fhat r
          - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO r)
        - (E.sample ω).rhoBar κ (bbar ω) * ((E.sample ω).eO r ^ 2 - E.sig2 (E.T + r + 1) ω)) := by
  have h1 : ¬ (E.T + (r : ℕ) < E.T) := by omega
  have h2 : E.T + (r : ℕ) < E.T + E.m := by omega
  unfold Experiment.garchXi
  rw [dif_neg h1, dif_pos h2]
  have hr : (⟨E.T + (r : ℕ) - E.T, by omega⟩ : Fin E.m) = r := Fin.ext (by simp)
  simp only [hr]

omit mΩ in
lemma garchXi_out {i : ℕ} (hi : ¬ i < E.T + E.m) (ω : Ω) : E.garchXi κ bbar i ω = 0 := by
  have h1 : ¬ i < E.T := by omega
  unfold Experiment.garchXi
  rw [dif_neg h1, dif_neg hi]

end Formulas

variable {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ} {κ : ℝ} {bbar : Ω → ℝ}

lemma meas_fhat (h : AssHet P E C sigLow) (r : Fin E.m) :
    Measurable[E.G E.T] fun ω => (E.sample ω).fhat r := by
  have hHG := E.H_le_G E.T
  have e : (fun ω => (E.sample ω).fhat r) = fun ω =>
      ∑ s : Fin E.T, E.K ω r s * (E.f (s : ℕ) ω + E.eps ((s : ℕ) + 1) ω) := by
    funext ω; rfl
  rw [e]
  exact Finset.measurable_sum _ fun s _ => ((h.K_meas r s).mono hHG le_rfl).mul
    (((h.f_meas _).mono hHG le_rfl).add (E.measurable_eps_G (by omega) (by omega)))

lemma meas_piBar (h : AssHet P E C sigLow) (t : Fin E.T) :
    Measurable[E.G t] fun ω => (E.sample ω).garchPiBar t := by
  have hHG := E.H_le_G (t : ℕ)
  unfold Sample.garchPiBar
  refine (measurable_const.mul ((meas_garchH h t).mono hHG le_rfl)).sub
    (measurable_const.mul (Finset.measurable_sum _ fun s hs => ?_))
  have hs' : (s : ℕ) < t := Fin.lt_iff_val_lt_val.1 (Finset.mem_Iio.1 hs)
  exact ((meas_Bmat h t s).mono hHG le_rfl).mul (E.measurable_eps_G (by omega) (by omega))

theorem garchXi_meas (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar) (i : ℕ) :
    Measurable[E.G (i + 1)] (E.garchXi κ bbar i) := by
  have hHG : E.H ≤ E.G (i + 1) := E.H_le_G _
  by_cases hi : i < E.T
  · have e : E.garchXi κ bbar i = fun ω =>
        E.eps (i + 1) ω * (E.sample ω).garchPiBar ⟨i, hi⟩ :=
      funext fun ω => garchXi_train E κ bbar ⟨i, hi⟩ ω
    rw [e]
    exact (E.measurable_eps_G (by omega) le_rfl).mul
      ((meas_piBar h ⟨i, hi⟩).mono (E.G_mono (by simp)) le_rfl)
  · by_cases hi' : i < E.T + E.m
    · obtain ⟨r, rfl⟩ : ∃ r, i = E.T + r := ⟨i - E.T, by omega⟩
      have hr : r < E.m := by omega
      have e : E.garchXi κ bbar (E.T + r) = fun ω => 1 / (E.m : ℝ) *
          (2 * E.eps (E.T + r + 1) ω * ((E.sample ω).fhat ⟨r, hr⟩
              - (E.sample ω).rhoBar κ (bbar ω) * E.f (E.T + r) ω)
            - (E.sample ω).rhoBar κ (bbar ω) * (E.eps (E.T + r + 1) ω ^ 2
              - E.sig2 (E.T + r + 1) ω)) :=
        funext fun ω => garchXi_eval E κ bbar ⟨r, hr⟩ ω
      rw [e]
      have hε := E.measurable_eps_G (i := E.T + r + 1) (t := E.T + r + 1) (by omega) le_rfl
      have hρ := (meas_rhoBar h hb κ).mono hHG le_rfl
      have hfh := (meas_fhat h ⟨r, hr⟩).mono (E.G_mono (t' := E.T + r + 1) (by omega)) le_rfl
      have hfO := (h.f_meas (E.T + r)).mono hHG le_rfl
      have hσ := (h.sig2_meas (E.T + r)).mono (E.G_mono (t' := E.T + r + 1) (by omega)) le_rfl
      have hd : Measurable[E.G (E.T + r + 1)] fun ω =>
          E.eps (E.T + r + 1) ω ^ 2 - E.sig2 (E.T + r + 1) ω := (hε.pow_const 2).sub hσ
      have hd2 : Measurable[E.G (E.T + r + 1)] fun ω => (E.sample ω).fhat ⟨r, hr⟩
          - (E.sample ω).rhoBar κ (bbar ω) * E.f (E.T + r) ω := hfh.sub (hρ.mul hfO)
      exact measurable_const.mul (((measurable_const.mul hε).mul hd2).sub (hρ.mul hd))
    · have e : E.garchXi κ bbar i = fun _ => 0 := funext fun ω => garchXi_out E κ bbar hi' ω
      rw [e]
      exact measurable_const

variable [IsProbabilityMeasure P] {Γ : Set Ω} {K L : ℝ}

lemma memLp_eps_sq (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : ℕ) :
    MemLp (fun ω => E.eps (t + 1) ω ^ 2) 2 (P.restrict Γ) :=
  (memLp_two_iff_integrable_sq ((h.eps_meas _).pow_const 2).aestronglyMeasurable).2
    ((h.integrable_eps4 t hΓ.meas hΓ.C_le).congr (ae_of_all _ fun ω => by ring))

lemma integrable_mul_of_memLp4 {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : Integrable (fun ω => f ω * g ω) μ :=
  (hf.mono_exponent (p := 2) (by norm_num)).integrable_mul (hg.mono_exponent (p := 2) (by norm_num))

lemma memLp_fhat_sub (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar)
    (hΓ : GLoc E C κ bbar Γ K L) (r : Fin E.m) :
    MemLp (fun ω => (E.sample ω).fhat r - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO r)
      4 (P.restrict Γ) := by
  have hρ := memLp_coef h hΓ (meas_rhoBar h hb κ) fun ω => abs_rhoBar_le_coefBd E κ bbar ω
  have hfO := memLp_coef h hΓ (h.f_meas (E.T + r)) fun ω => abs_fO_le_coefBd E κ bbar ω r
  exact memLp_sub' (memLp_fhat h hΓ r) ((hρ.fun_mul hfO).mono_exponent le_top)

lemma memLp_garchXi (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar)
    (hΓ : GLoc E C κ bbar Γ K L) (i : ℕ) : MemLp (E.garchXi κ bbar i) 2 (P.restrict Γ) := by
  by_cases hi : i < E.T
  · have e : E.garchXi κ bbar i = fun ω =>
        E.eps (i + 1) ω * (E.sample ω).garchPiBar ⟨i, hi⟩ :=
      funext fun ω => garchXi_train E κ bbar ⟨i, hi⟩ ω
    rw [e]
    exact (memLp_eps h hΓ i).fun_mul (memLp_piBar h hΓ ⟨i, hi⟩)
  · by_cases hi' : i < E.T + E.m
    · obtain ⟨r, rfl⟩ : ∃ r, i = E.T + r := ⟨i - E.T, by omega⟩
      have hr : r < E.m := by omega
      have e : E.garchXi κ bbar (E.T + r) = fun ω => 1 / (E.m : ℝ) *
          (2 * E.eps (E.T + r + 1) ω * ((E.sample ω).fhat ⟨r, hr⟩
              - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨r, hr⟩)
            - (E.sample ω).rhoBar κ (bbar ω) * (E.eps (E.T + r + 1) ω ^ 2
              - E.sig2 (E.T + r + 1) ω)) :=
        funext fun ω => garchXi_eval E κ bbar ⟨r, hr⟩ ω
      rw [e]
      have hρ := memLp_coef h hΓ (meas_rhoBar h hb κ) fun ω => abs_rhoBar_le_coefBd E κ bbar ω
      have h1 : MemLp (fun ω => 2 * E.eps (E.T + r + 1) ω * ((E.sample ω).fhat ⟨r, hr⟩
          - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨r, hr⟩)) 2 (P.restrict Γ) :=
        ((memLp_eps h hΓ (E.T + r)).const_mul 2).fun_mul (memLp_fhat_sub h hb hΓ ⟨r, hr⟩)
      have h2 : MemLp (fun ω => (E.sample ω).rhoBar κ (bbar ω) * (E.eps (E.T + r + 1) ω ^ 2
          - E.sig2 (E.T + r + 1) ω)) 2 (P.restrict Γ) :=
        hρ.fun_mul (memLp_sub' (memLp_eps_sq h hΓ (E.T + r)) (memLp_sig2 h hΓ (E.T + r)))
      exact (memLp_sub' h1 h2).const_mul _
    · have e : E.garchXi κ bbar i = fun _ => 0 := funext fun ω => garchXi_out E κ bbar hi' ω
      rw [e]
      exact MemLp.zero'

/-- **Martingale differences** (the localized property stated below (J.5)): on an
`𝓗`-localization `Γ`, for `B ∈ 𝒢_i` and a `𝒢_i`-measurable weight `w` that is square
integrable on `Γ`, `∫_{B ∩ Γ} w ξ_{i+1} = 0`. -/
theorem garchXi_setIntegral_eq_zero (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar)
    (hΓ : GLoc E C κ bbar Γ K L) (i : ℕ) {B : Set Ω} (hB : MeasurableSet[E.G i] B)
    {w : Ω → ℝ} (hw : Measurable[E.G i] w) (hwL : MemLp w 2 (P.restrict Γ)) :
    ∫ ω in B ∩ Γ, w ω * E.garchXi κ bbar i ω ∂P = 0 := by
  have hA : MeasurableSet[E.G i] (B ∩ Γ) := hB.inter ((E.H_le_G i) _ hΓ.meas)
  have hAK : ∀ ω ∈ B ∩ Γ, C ω ≤ K := fun ω hω => hΓ.C_le ω hω.2
  have hsub : P.restrict (B ∩ Γ) ≤ P.restrict Γ :=
    Measure.restrict_mono Set.inter_subset_right le_rfl
  by_cases hi : i < E.T
  · have e : (fun ω => w ω * E.garchXi κ bbar i ω) = fun ω =>
        (w ω * (E.sample ω).garchPiBar ⟨i, hi⟩) * E.eps (i + 1) ω := by
      funext ω; rw [garchXi_train E κ bbar ⟨i, hi⟩ ω]; simp only [Experiment.sample]; ring
    rw [e]
    have hpe : MemLp (fun ω => (E.sample ω).garchPiBar ⟨i, hi⟩ * E.eps (i + 1) ω) 2
        (P.restrict Γ) := (memLp_piBar h hΓ ⟨i, hi⟩).fun_mul (memLp_eps h hΓ i)
    have hint : Integrable (fun ω => w ω * ((E.sample ω).garchPiBar ⟨i, hi⟩
        * E.eps (i + 1) ω)) (P.restrict Γ) := hwL.integrable_mul hpe
    refine CondMeanZeroLoc.setIntegral_mul_eq_zero (h.G_le i) (h.mds i) hA hAK
      (hw.mul ((meas_piBar h ⟨i, hi⟩).mono le_rfl le_rfl)) ?_
    exact (hint.congr (ae_of_all _ fun ω => by ring)).mono_measure hsub
  · by_cases hi' : i < E.T + E.m
    · obtain ⟨r, rfl⟩ : ∃ r, i = E.T + r := ⟨i - E.T, by omega⟩
      have hr : r < E.m := by omega
      have e : (fun ω => w ω * E.garchXi κ bbar (E.T + r) ω) = fun ω =>
          (w ω * (2 / (E.m : ℝ) * ((E.sample ω).fhat ⟨r, hr⟩
            - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨r, hr⟩))) * E.eps (E.T + r + 1) ω
            - (w ω * (1 / (E.m : ℝ) * (E.sample ω).rhoBar κ (bbar ω)))
              * (E.eps (E.T + r + 1) ω ^ 2 - E.sig2 (E.T + r + 1) ω) := by
        funext ω; rw [garchXi_eval E κ bbar ⟨r, hr⟩ ω]; simp only [Experiment.sample]
        ring
      have hHG := E.H_le_G (E.T + r)
      have hρ := memLp_coef h hΓ (meas_rhoBar h hb κ) fun ω => abs_rhoBar_le_coefBd E κ bbar ω
      have hg1m : Measurable[E.G (E.T + r)] fun ω => w ω * (2 / (E.m : ℝ) *
          ((E.sample ω).fhat ⟨r, hr⟩ - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨r, hr⟩)) :=
        hw.mul (measurable_const.mul ((meas_fhat h ⟨r, hr⟩).mono
          (E.G_mono (t' := E.T + r) (by omega)) le_rfl
          |>.sub (((meas_rhoBar h hb κ).mono hHG le_rfl).mul ((h.f_meas _).mono hHG le_rfl))))
      have hg2m : Measurable[E.G (E.T + r)] fun ω =>
          w ω * (1 / (E.m : ℝ) * (E.sample ω).rhoBar κ (bbar ω)) :=
        hw.mul (measurable_const.mul ((meas_rhoBar h hb κ).mono hHG le_rfl))
      have hdiff := memLp_sub' (memLp_eps_sq h hΓ (E.T + r)) (memLp_sig2 h hΓ (E.T + r))
      have k1 : MemLp (fun ω => 2 / (E.m : ℝ) * ((E.sample ω).fhat ⟨r, hr⟩
          - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨r, hr⟩) * E.eps (E.T + r + 1) ω)
          2 (P.restrict Γ) :=
        ((memLp_fhat_sub h hb hΓ ⟨r, hr⟩).const_mul _).fun_mul (memLp_eps h hΓ _)
      have k2 : MemLp (fun ω => 1 / (E.m : ℝ) * (E.sample ω).rhoBar κ (bbar ω)
          * (E.eps (E.T + r + 1) ω ^ 2 - E.sig2 (E.T + r + 1) ω)) 2 (P.restrict Γ) :=
        (hρ.const_mul _).fun_mul hdiff
      have i1 : Integrable (fun ω => (w ω * (2 / (E.m : ℝ) * ((E.sample ω).fhat ⟨r, hr⟩
          - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO ⟨r, hr⟩)))
            * E.eps (E.T + r + 1) ω) (P.restrict Γ) :=
        (hwL.integrable_mul k1).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
      have i2 : Integrable (fun ω => (w ω * (1 / (E.m : ℝ) * (E.sample ω).rhoBar κ (bbar ω)))
          * (E.eps (E.T + r + 1) ω ^ 2 - E.sig2 (E.T + r + 1) ω)) (P.restrict Γ) :=
        (hwL.integrable_mul k2).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
      rw [e, integral_sub (i1.mono_measure hsub) (i2.mono_measure hsub)]
      have z1 := CondMeanZeroLoc.setIntegral_mul_eq_zero (h.G_le _) (h.mds (E.T + r)) hA hAK
        hg1m (i1.mono_measure hsub)
      have z2 := CondEq.setIntegral_mul_sub_eq_zero (h.G_le _) (h.sig2_def (E.T + r))
        (fun ω => sq_nonneg _) (fun ω => h.sig2_nonneg _ ω) hA
        (((memLp_eps_sq h hΓ (E.T + r)).integrable one_le_two).mono_measure hsub)
        (((memLp_sig2 h hΓ (E.T + r)).integrable one_le_two).mono_measure hsub) hg2m
        (i2.mono_measure hsub)
      rw [z1, z2, sub_zero]
    · have e : (fun ω => w ω * E.garchXi κ bbar i ω) = fun _ => 0 := by
        funext ω; rw [garchXi_out E κ bbar hi' ω, mul_zero]
      rw [e, integral_zero]
end Xi

/-! ## D. Step 2: the martingale CLT for `v̄⁻¹ ∑ ξ_t` -/

/-- **Step 2** of the proof of Theorem J.1: `v̄⁻¹ ∑_t ξ_t ⇒ N(0, 1)`, from `HallHeydeCor31`.
The array is localized on the `𝓗`-events `Γ_n = {C_𝓗 ≤ n, coefficients ≤ L_n, n m v̄² ≥ 1}` with
`P(Γ_n) → 1` (`C_𝓗 = O_p(1)`, the choice of `L_n`, condition (b)); there the increments are
square integrable martingale differences with conditional variances `s/v̄²` and Lindeberg
terms `Lind/v̄²`, so (c) and (d) give the conditions of the martingale CLT. -/
theorem garch_clt (hHH : Assumed.HallHeydeCor31) {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (κ : ℕ → ℝ)
    (bbar vbar2 EVc : ℕ → Ω → ℝ) (s : ℕ → ℕ → Ω → ℝ) (Lind : ℕ → ℝ → ℕ → Ω → ℝ)
    (hG : AssGarchClt P E κ bbar s vbar2 EVc Lind) :
    TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range ((E n).T + (E n).m),
        (E n).garchXi (κ n) (bbar n) i ω) / Real.sqrt (vbar2 n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  classical
  -- coefficient levels `L_n` with `P(coefBd > L_n) ≤ 1/(n+1)`
  have hLex : ∀ n : ℕ, ∃ L : ℝ, P {ω | L < coefBd (E n) (κ n) (bbar n) ω}
      ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hZ : Measurable (coefBd (E n) (κ n) (bbar n)) :=
      (hA n).meas_H (meas_coefBd (hA n) (hG.bbar_meas n) (κ n))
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
      (measurableSet_le (meas_coefBd (hA n) (hG.bbar_meas n) (κ n)) measurable_const)).inter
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
    fun n i => garchXi_meas (hA n) (hG.bbar_meas n) i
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
    have hxi := memLp_garchXi (hA n) (hG.bbar_meas n) (hloc n) i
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
    exact garchXi_setIntegral_eq_zero (hA n) (hG.bbar_meas n) (hloc n) i hB (hwG n i)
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
          · rw [if_pos (hiff.2 hc), if_pos hc]; ring
          · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]; ring
        · rw [hw_off n ω hω]
          simp [Set.indicator_apply, hη.not_gt]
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

/-! ## E. Identities under the null (part (i)) -/

section NullIdentities

namespace Sample
variable {T m : ℕ} (x : Sample T m)

lemma Bmat_symm (i j : Fin T) : x.Bmat i j = x.Bmat j i := by
  unfold Sample.Bmat
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  rw [x.A_symm i j]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]

lemma Bmat_diag (t : Fin T) : x.Bmat t t = 0 := by
  simp [Sample.Bmat, Sample.w]

lemma sum_univ_split (t : Fin T) (f : Fin T → ℝ) :
    ∑ s, f s = ∑ s ∈ Finset.Iio t, f s + f t + ∑ s ∈ Finset.Ioi t, f s := by
  have h1 : (Finset.univ : Finset (Fin T)) = Finset.Iio t ∪ {t} ∪ Finset.Ioi t := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
      Finset.mem_Ioi, true_iff]
    rcases lt_trichotomy s t with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [h1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_Iio, Finset.mem_singleton] at ha hb
    exact (ne_of_lt ha) hb
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_Ioi] at ha hb
    rcases ha with h | rfl
    · exact lt_asymm h hb
    · exact lt_irrefl _ hb

lemma sum_Ioi_comm (g : Fin T → Fin T → ℝ) :
    ∑ t, ∑ s ∈ Finset.Ioi t, g t s = ∑ s, ∑ t ∈ Finset.Iio s, g t s := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun s => Finset.Iio s)]
  intro t s
  simp [Finset.mem_Ioi, Finset.mem_Iio]

/-- `y'By = 2 ∑_t y_t ∑_{s<t} B_ts y_s` (`B` symmetric with zero diagonal). -/
lemma quad_Bmat (v : Fin T → ℝ) :
    quadForm x.Bmat v = 2 * ∑ t, v t * ∑ s ∈ Finset.Iio t, x.Bmat t s * v s := by
  have hsplit : ∀ t, ∑ s, x.Bmat t s * v s = ∑ s ∈ Finset.Iio t, x.Bmat t s * v s
      + ∑ s ∈ Finset.Ioi t, x.Bmat t s * v s := by
    intro t
    rw [sum_univ_split t, x.Bmat_diag t, zero_mul, add_zero]
  have hswap : ∑ t, v t * ∑ s ∈ Finset.Ioi t, x.Bmat t s * v s
      = ∑ t, v t * ∑ s ∈ Finset.Iio t, x.Bmat t s * v s := by
    simp_rw [Finset.mul_sum]
    rw [sum_Ioi_comm (fun t s => v t * (x.Bmat t s * v s))]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [x.Bmat_symm s t]; ring
  have e : quadForm x.Bmat v = ∑ t, v t * ∑ s, x.Bmat t s * v s := rfl
  rw [e]
  simp only [hsplit, mul_add, Finset.sum_add_distrib, hswap]
  ring

end Sample

variable (E : Experiment Ω) (κ : ℝ) (bbar : Ω → ℝ)

omit mΩ in
lemma garchH_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) (t : Fin E.T) :
    (E.sample ω).garchH t = 0 := by
  have h1 : (E.sample ω).fO = 0 := funext fun r => hf _ _
  have h2 : (E.sample ω).fIS = 0 := funext fun s => hf _ _
  simp [Sample.garchH, h1, h2]

omit mΩ in
lemma rhoBar_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) (bb : ℝ) :
    (E.sample ω).rhoBar κ bb = 0 := by
  have h1 : (E.sample ω).a = 0 := by
    simp [Sample.a, avgO, Experiment.sample, hf]
  simp [Sample.rhoBar, Sample.rhoC, Sample.cbar, h1]

omit mΩ in
lemma yIS_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : (E.sample ω).yIS = (E.sample ω).eIS := by
  have h2 : (E.sample ω).fIS = 0 := funext fun s => hf _ _
  simp [Sample.yIS, h2]

omit mΩ in
lemma yO_zero (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) : (E.sample ω).yO = (E.sample ω).eO := by
  have h1 : (E.sample ω).fO = 0 := funext fun r => hf _ _
  simp [Sample.yO, h1]

omit mΩ in
/-- Under `f ≡ 0`, `Q = ∑ ξ_t`. -/
lemma garchQ_eq_sum (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) :
    (E.sample ω).garchQ = ∑ i ∈ Finset.range (E.T + E.m), E.garchXi κ bbar i ω := by
  rw [Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  simp only [garchXi_train, garchXi_eval]
  have h1 : ∑ t : Fin E.T, (E.sample ω).eIS t * (E.sample ω).garchPiBar t
      = -(2 * ∑ t, (E.sample ω).eIS t * ∑ s ∈ Finset.Iio t,
        (E.sample ω).Bmat t s * (E.sample ω).eIS s) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Sample.garchPiBar, garchH_zero E hf ω t]
    ring
  have h2 : ∑ r : Fin E.m, 1 / (E.m : ℝ) * (2 * (E.sample ω).eO r * ((E.sample ω).fhat r
        - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO r)
        - (E.sample ω).rhoBar κ (bbar ω) * ((E.sample ω).eO r ^ 2 - E.sig2 (E.T + r + 1) ω))
      = 2 / (E.m : ℝ) * ∑ r, (E.sample ω).eO r * (E.sample ω).fhat r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [rhoBar_zero E κ hf ω]
    ring
  rw [h1, h2, Sample.garchQ, Sample.quad_Bmat, yIS_zero E hf ω, yO_zero E hf ω]
  simp only [dotProduct]
  ring

omit mΩ in
/-- Under `f ≡ 0`, `V̂_0 = ∑ ξ_t²`. -/
lemma garchV0_eq_sum (hf : ∀ t ω, E.f t ω = 0) (ω : Ω) :
    (E.sample ω).garchV0 = ∑ i ∈ Finset.range (E.T + E.m), E.garchXi κ bbar i ω ^ 2 := by
  rw [Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  simp only [garchXi_train, garchXi_eval]
  have h1 : ∑ t : Fin E.T, ((E.sample ω).eIS t * (E.sample ω).garchPiBar t) ^ 2
      = 4 * ∑ t, (E.sample ω).eIS t ^ 2 * (∑ s ∈ Finset.Iio t,
        (E.sample ω).Bmat t s * (E.sample ω).eIS s) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Sample.garchPiBar, garchH_zero E hf ω t]
    ring
  have h2 : ∑ r : Fin E.m, (1 / (E.m : ℝ) * (2 * (E.sample ω).eO r * ((E.sample ω).fhat r
        - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO r)
        - (E.sample ω).rhoBar κ (bbar ω) * ((E.sample ω).eO r ^ 2
          - E.sig2 (E.T + r + 1) ω))) ^ 2
      = 4 / (E.m : ℝ) ^ 2 * ∑ r, (E.sample ω).eO r ^ 2 * (E.sample ω).fhat r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [rhoBar_zero E κ hf ω]
    ring
  rw [h1, h2, Sample.garchV0, yIS_zero E hf ω, yO_zero E hf ω]

end NullIdentities


/-! ## F. Part (ii) -/

/-! ### Algebra of `Λ`, `π` and `V̂` -/

namespace Sample
variable {T m : ℕ} (x : Sample T m)

lemma Bmat_transpose : x.Bmatᵀ = x.Bmat := by
  ext i j
  rw [Matrix.transpose_apply, x.Bmat_symm]

lemma dot_Bmat_comm (u v : Fin T → ℝ) : u ⬝ᵥ (x.Bmat *ᵥ v) = v ⬝ᵥ (x.Bmat *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, x.Bmat_transpose, dotProduct_comm]

lemma quad_Bmat_add (u v : Fin T → ℝ) :
    quadForm x.Bmat (u + v)
      = quadForm x.Bmat u + 2 * (v ⬝ᵥ (x.Bmat *ᵥ u)) + quadForm x.Bmat v := by
  simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [x.dot_Bmat_comm u v]
  ring

lemma quad_Bmat_fIS : quadForm x.Bmat x.fIS = 1 / (m : ℝ) * (x.fs ⬝ᵥ x.fs) - x.q := by
  have hB : x.Bmat *ᵥ x.fIS = x.A *ᵥ x.fIS - fun s => x.w s * x.fIS s := by
    rw [Sample.Bmat, Matrix.sub_mulVec]
    congr 1
    ext s
    simp [Matrix.mulVec_diagonal]
  have hA : x.fIS ⬝ᵥ (x.A *ᵥ x.fIS) = 1 / (m : ℝ) * (x.fs ⬝ᵥ x.fs) := by
    show x.fIS ⬝ᵥ (((1 / (m : ℝ)) • (x.Kᵀ * x.K)) *ᵥ x.fIS)
      = 1 / (m : ℝ) * ((x.K *ᵥ x.fIS) ⬝ᵥ (x.K *ᵥ x.fIS))
    rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, smul_eq_mul]
  rw [quadForm, hB, dotProduct_sub, hA]
  congr 1
  simp only [Sample.q, dotProduct]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Step 1 identity**: for any `σ²`-path `sig`, `ρ` and `ρ̄`,
`Q − ρD = (a − 𝓑̂ + q − ρ(a + b)) + ∑ξ(ρ̄) − (ρ − ρ̄)ζ`. -/
lemma garch_decomp (sig : Fin m → ℝ) (ρ ρb : ℝ) :
    x.garchQ - ρ * x.D = (x.a - x.Bhat + x.q - ρ * (x.a + avgO sig))
      + (∑ t, x.eIS t * x.garchPiBar t + ∑ r, 1 / (m : ℝ) *
          (2 * x.eO r * (x.fhat r - ρb * x.fO r) - ρb * (x.eO r ^ 2 - sig r)))
      - (ρ - ρb) * (1 / (m : ℝ) * ∑ r, (2 * x.fO r * x.eO r + x.eO r ^ 2 - sig r)) := by
  have f1 : ∑ t, x.eIS t * x.garchPiBar t
      = 2 * (x.eIS ⬝ᵥ x.garchH) - quadForm x.Bmat x.eIS := by
    rw [x.quad_Bmat x.eIS, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Sample.garchPiBar]
    ring
  have f2 : x.eIS ⬝ᵥ x.garchH
      = 1 / (m : ℝ) * (x.fO ⬝ᵥ x.fe) - x.eIS ⬝ᵥ (x.Bmat *ᵥ x.fIS) := by
    show x.eIS ⬝ᵥ ((1 / (m : ℝ)) • (x.Kᵀ *ᵥ x.fO) - x.Bmat *ᵥ x.fIS)
      = 1 / (m : ℝ) * (x.fO ⬝ᵥ (x.K *ᵥ x.eIS)) - x.eIS ⬝ᵥ (x.Bmat *ᵥ x.fIS)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm (x.K *ᵥ x.eIS)]
  have f3 : quadForm x.Bmat x.yIS = quadForm x.Bmat x.fIS
      + 2 * (x.eIS ⬝ᵥ (x.Bmat *ᵥ x.fIS)) + quadForm x.Bmat x.eIS :=
    x.quad_Bmat_add x.fIS x.eIS
  have f4 := x.quad_Bmat_fIS
  have hf : x.fhat = x.fs + x.fe := Matrix.mulVec_add _ _ _
  have f6 : x.yO ⬝ᵥ x.fhat = x.fO ⬝ᵥ x.fs + x.fO ⬝ᵥ x.fe + x.eO ⬝ᵥ x.fhat := by
    rw [Sample.yO, add_dotProduct, hf, dotProduct_add]
  have f7 : x.a - x.Bhat = (2 * (x.fO ⬝ᵥ x.fs) - x.fs ⬝ᵥ x.fs) / m := by
    simp only [Sample.a, Sample.Bhat, avgO, dotProduct]
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  have T2 : 2 / (m : ℝ) * (x.eO ⬝ᵥ x.fhat) - ρ * x.D + ρ * (x.a + avgO sig)
      - ∑ r, 1 / (m : ℝ) * (2 * x.eO r * (x.fhat r - ρb * x.fO r) - ρb * (x.eO r ^ 2 - sig r))
      + (ρ - ρb) * (1 / (m : ℝ) * ∑ r, (2 * x.fO r * x.eO r + x.eO r ^ 2 - sig r)) = 0 := by
    simp only [Sample.D, Sample.a, avgO, Sample.yO, Pi.add_apply, dotProduct, Finset.mul_sum,
      Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun r _ => by ring
  rw [Sample.garchQ, f6, f3, f1, f2]
  linear_combination T2 - f4 - f7

/-- `π_t = π̄_t + ν_t` with `ν_t = 2m⁻¹(K'η)_t − 2∑_{s>t} B_ts ε_s` (Step 4). -/
lemma garchPi_eq (t : Fin T) : x.garchPi t = x.garchPiBar t
    + (2 / (m : ℝ) * ∑ r, x.K r t * x.eO r - 2 * ∑ s ∈ Finset.Ioi t, x.Bmat t s * x.eIS s) := by
  have e3 := sum_univ_split t (fun s => x.Bmat t s * x.eIS s)
  rw [x.Bmat_diag t, zero_mul, add_zero] at e3
  show 2 * (1 / (m : ℝ) * ∑ r, x.K r t * (x.fO r + x.eO r)
      - ∑ s, x.Bmat t s * (x.fIS s + x.eIS s))
    = 2 * (1 / (m : ℝ) * ∑ r, x.K r t * x.fO r - ∑ s, x.Bmat t s * x.fIS s)
      - 2 * ∑ s ∈ Finset.Iio t, x.Bmat t s * x.eIS s
      + (2 / (m : ℝ) * ∑ r, x.K r t * x.eO r - 2 * ∑ s ∈ Finset.Ioi t, x.Bmat t s * x.eIS s)
  simp only [mul_add, Finset.sum_add_distrib]
  rw [e3]
  ring

lemma sq_sub_sq_le (y f ρ1 ρ2 : ℝ) :
    |(2 * y * f - ρ1 * y ^ 2) ^ 2 - (2 * y * f - ρ2 * y ^ 2) ^ 2|
      ≤ |ρ1 - ρ2| * (4 * (y ^ 4 + f ^ 4) + (|ρ1| + |ρ2|) * y ^ 4) := by
  have e : (2 * y * f - ρ1 * y ^ 2) ^ 2 - (2 * y * f - ρ2 * y ^ 2) ^ 2
      = (ρ2 - ρ1) * (4 * (y ^ 3 * f) - (ρ1 + ρ2) * y ^ 4) := by ring
  rw [e, abs_mul, abs_sub_comm]
  gcongr
  calc |4 * (y ^ 3 * f) - (ρ1 + ρ2) * y ^ 4| ≤ |4 * (y ^ 3 * f)| + |(ρ1 + ρ2) * y ^ 4| :=
        abs_sub _ _
    _ ≤ 4 * (y ^ 4 + f ^ 4) + (|ρ1| + |ρ2|) * y ^ 4 := by
        have h1 : |4 * (y ^ 3 * f)| ≤ 4 * (y ^ 4 + f ^ 4) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul_of_nonneg_left (abs_pow_three_mul_le y f) (by norm_num)
        have h2 : |(ρ1 + ρ2) * y ^ 4| ≤ (|ρ1| + |ρ2|) * y ^ 4 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 4)]
          exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
        linarith

/-- The derivative bound in `ρ_c` (Step 4): `m |V̂(c₁) − V̂(c₂)| ≤ |ρ₁ − ρ₂| M`. -/
lemma garchVc_sub_le (κ c1 c2 : ℝ) :
    (m : ℝ) * |x.garchVc κ c1 - x.garchVc κ c2| ≤ |x.rhoC κ c1 - x.rhoC κ c2| *
      (1 / (m : ℝ) * ∑ r, (4 * (x.yO r ^ 4 + x.fhat r ^ 4)
        + (|x.rhoC κ c1| + |x.rhoC κ c2|) * x.yO r ^ 4)) := by
  have e : x.garchVc κ c1 - x.garchVc κ c2 = 1 / (m : ℝ) ^ 2 *
      ∑ r, ((2 * x.yO r * x.fhat r - x.rhoC κ c1 * x.yO r ^ 2) ^ 2
        - (2 * x.yO r * x.fhat r - x.rhoC κ c2 * x.yO r ^ 2) ^ 2) := by
    simp only [Sample.garchVc, Finset.sum_sub_distrib]
    ring
  rw [e]
  rcases (Nat.cast_nonneg m : (0 : ℝ) ≤ m).eq_or_lt with hm | hm
  · rw [← hm]; simp
  · have hS : |∑ r, ((2 * x.yO r * x.fhat r - x.rhoC κ c1 * x.yO r ^ 2) ^ 2
        - (2 * x.yO r * x.fhat r - x.rhoC κ c2 * x.yO r ^ 2) ^ 2)|
        ≤ |x.rhoC κ c1 - x.rhoC κ c2| * ∑ r, (4 * (x.yO r ^ 4 + x.fhat r ^ 4)
          + (|x.rhoC κ c1| + |x.rhoC κ c2|) * x.yO r ^ 4) := by
      rw [Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ => sq_sub_sq_le _ _ _ _)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ) ^ 2)]
    calc (m : ℝ) * (1 / (m : ℝ) ^ 2 * |∑ r, ((2 * x.yO r * x.fhat r - x.rhoC κ c1 * x.yO r ^ 2) ^ 2
          - (2 * x.yO r * x.fhat r - x.rhoC κ c2 * x.yO r ^ 2) ^ 2)|)
        = 1 / (m : ℝ) * |∑ r, ((2 * x.yO r * x.fhat r - x.rhoC κ c1 * x.yO r ^ 2) ^ 2
          - (2 * x.yO r * x.fhat r - x.rhoC κ c2 * x.yO r ^ 2) ^ 2)| := by
          have hmm : (m : ℝ) * (1 / (m : ℝ) ^ 2) = 1 / m := by
            calc (m : ℝ) * (1 / (m : ℝ) ^ 2) = (m : ℝ) * (1 / m) * (1 / m) := by ring
              _ = 1 / m := by rw [mul_one_div_cancel hm.ne', one_mul]
          rw [← mul_assoc, hmm]
      _ ≤ 1 / (m : ℝ) * (|x.rhoC κ c1 - x.rhoC κ c2| * ∑ r, (4 * (x.yO r ^ 4 + x.fhat r ^ 4)
          + (|x.rhoC κ c1| + |x.rhoC κ c2|) * x.yO r ^ 4)) := by gcongr
      _ = _ := by ring

end Sample

/-! ### Real inequalities -/

lemma abs_frac_sub_le {a b bb s : ℝ} (ha : 0 ≤ a) (hb : s ≤ b) (hs : 0 < s) (hbb : 0 ≤ bb) :
    |a / (a + b) - a / (a + bb)| ≤ |b - bb| / s := by
  have hab : 0 < a + b := by linarith
  rcases (add_nonneg ha hbb).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    subst ha0
    simp only [zero_div, sub_zero, abs_zero]
    positivity
  · rw [div_sub_div _ _ hab.ne' hpos.ne', abs_div, abs_of_pos (mul_pos hab hpos),
      div_le_div_iff₀ (mul_pos hab hpos) hs]
    have e : a * (a + bb) - (a + b) * a = a * (bb - b) := by ring
    rw [e, abs_mul, abs_of_nonneg ha, abs_sub_comm bb b]
    have h1 : a * s ≤ (a + b) * (a + bb) := by
      have h1a : a * s ≤ (a + bb) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      have h1b : (a + bb) * s ≤ (a + bb) * (a + b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (b - bb))
    nlinarith [h2]

lemma frac_nonneg_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a / (a + b) ∧ a / (a + b) ≤ 1 := by
  refine ⟨div_nonneg ha (by linarith), ?_⟩
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]; linarith

lemma sqrt_mul_one_div (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x * (1 / x) = 1 / Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have hs := Real.sqrt_pos.2 h
    rw [eq_div_iff hs.ne']
    calc Real.sqrt x * (1 / x) * Real.sqrt x = (Real.sqrt x * Real.sqrt x) / x := by ring
      _ = 1 := by rw [Real.mul_self_sqrt hx, div_self h.ne']

lemma add_pow_four_le_eight (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 8 * (a ^ 4 + b ^ 4) := by linarith

/-! ### Step 1 for one experiment -/

section Step1
variable (E : Experiment Ω) (κ : ℝ) (bbar : Ω → ℝ)

/-- `ζ = m⁻¹ ∑_r (2 f_{T+r−1} η_r + η_r² − σ²_{T+r})` (Step 1). -/
noncomputable def garchZeta (ω : Ω) : ℝ :=
  1 / (E.m : ℝ) * ∑ r : Fin E.m, (2 * (E.sample ω).fO r * (E.sample ω).eO r
    + (E.sample ω).eO r ^ 2 - E.sig2 (E.T + r + 1) ω)

omit mΩ in
lemma sum_garchXi_eq (ω : Ω) : ∑ i ∈ Finset.range (E.T + E.m), E.garchXi κ bbar i ω
    = ∑ t, (E.sample ω).eIS t * (E.sample ω).garchPiBar t + ∑ r : Fin E.m, 1 / (E.m : ℝ) *
      (2 * (E.sample ω).eO r * ((E.sample ω).fhat r
          - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).fO r)
        - (E.sample ω).rhoBar κ (bbar ω) * ((E.sample ω).eO r ^ 2 - E.sig2 (E.T + r + 1) ω)) := by
  rw [Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  simp only [garchXi_train, garchXi_eval]

omit mΩ in
lemma garchLam_sub_sum (ω : Ω) :
    (E.sample ω).garchLam κ (E.Rstar2 ω) - ∑ i ∈ Finset.range (E.T + E.m), E.garchXi κ bbar i ω
      = ((E.sample ω).a - (E.sample ω).Bhat + (E.sample ω).q
          - (E.sample ω).rhoC κ (E.Rstar2 ω) * ((E.sample ω).a + E.b ω))
        - ((E.sample ω).rhoC κ (E.Rstar2 ω) - (E.sample ω).rhoBar κ (bbar ω))
          * garchZeta E ω := by
  rw [sum_garchXi_eq, Sample.garchLam,
    (E.sample ω).garch_decomp (fun r => E.sig2 (E.T + r + 1) ω) _
      ((E.sample ω).rhoBar κ (bbar ω))]
  have hb : avgO (fun r : Fin E.m => E.sig2 (E.T + r + 1) ω) = E.b ω := rfl
  rw [hb, garchZeta]
  ring

omit mΩ in
lemma a_nonneg' (ω : Ω) : 0 ≤ (E.sample ω).a := by
  simp only [Sample.a, avgO]
  positivity

lemma b_nonneg' {P : Measure Ω} {C : Ω → ℝ} {sigLow : ℝ} (h : AssHet P E C sigLow) (ω : Ω) :
    0 ≤ E.b ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => h.sig2_nonneg _ _) (Nat.cast_nonneg _)

lemma b_ge' {P : Measure Ω} {C : Ω → ℝ} {sigLow : ℝ} (h : AssHet P E C sigLow) (hm : 0 < E.m)
    (ω : Ω) : sigLow ≤ E.b ω := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  simp only [Experiment.b, avgO]
  rw [le_div_iff₀ hm']
  calc sigLow * E.m = ∑ _t : Fin E.m, sigLow := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t : Fin E.m, E.sig2 (E.T + t + 1) ω := Finset.sum_le_sum fun t _ => h.sig2_low _ ω

lemma rhoC_Rstar2_mul {P : Measure Ω} {C : Ω → ℝ} {sigLow : ℝ} (h : AssHet P E C sigLow)
    (ω : Ω) : (E.sample ω).rhoC κ (E.Rstar2 ω) * ((E.sample ω).a + E.b ω)
      = (1 + κ * (E.sample ω).Lhat) * (E.sample ω).a := by
  have ha := a_nonneg' E ω
  have hb := b_nonneg' E h ω
  simp only [Sample.rhoC, Experiment.Rstar2]
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have ha0 : (E.sample ω).a = 0 := by linarith
    rw [← h0, ha0]
    simp
  · field_simp

lemma garchLam_sub_sum_le {P : Measure Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHet P E C sigLow) (ω : Ω) :
    (E.sample ω).garchLam κ (E.Rstar2 ω) - ∑ i ∈ Finset.range (E.T + E.m), E.garchXi κ bbar i ω
      ≤ ((E.sample ω).q - κ * (E.sample ω).Lhat * (E.sample ω).a)
        + |(E.sample ω).rhoC κ (E.Rstar2 ω) - (E.sample ω).rhoBar κ (bbar ω)|
          * |garchZeta E ω| := by
  rw [garchLam_sub_sum, rhoC_Rstar2_mul E κ h ω]
  have hB : 0 ≤ (E.sample ω).Bhat := by
    simp only [Sample.Bhat, avgO]
    positivity
  have h1 : -(((E.sample ω).rhoC κ (E.Rstar2 ω) - (E.sample ω).rhoBar κ (bbar ω))
      * garchZeta E ω) ≤ |(E.sample ω).rhoC κ (E.Rstar2 ω) - (E.sample ω).rhoBar κ (bbar ω)|
        * |garchZeta E ω| := by
    rw [← abs_mul]; exact neg_le_abs _
  have e : (E.sample ω).a - (E.sample ω).Bhat + (E.sample ω).q
      - (1 + κ * (E.sample ω).Lhat) * (E.sample ω).a
      = ((E.sample ω).q - κ * (E.sample ω).Lhat * (E.sample ω).a) - (E.sample ω).Bhat := by ring
  rw [e]
  linarith

lemma abs_frac_mul_le {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a / (a + b) * (1 + k)| ≤ 1 + |k| := by
  obtain ⟨h0, h1⟩ := frac_nonneg_le_one ha hb
  rw [abs_mul, abs_of_nonneg h0]
  calc a / (a + b) * |1 + k| ≤ 1 * |1 + k| := by gcongr
    _ ≤ 1 + |k| := by rw [one_mul]; exact (abs_add_le _ _).trans (by rw [abs_one])

lemma abs_rhoC_Rstar2_le {P : Measure Ω} {C : Ω → ℝ} {sigLow : ℝ} (h : AssHet P E C sigLow)
    (ω : Ω) : |(E.sample ω).rhoC κ (E.Rstar2 ω)| ≤ 1 + |κ * (E.sample ω).Lhat| :=
  abs_frac_mul_le (a_nonneg' E ω) (b_nonneg' E h ω)

lemma abs_rhoBar_le (hb0 : ∀ ω, 0 ≤ bbar ω) (ω : Ω) :
    |(E.sample ω).rhoBar κ (bbar ω)| ≤ 1 + |κ * (E.sample ω).Lhat| :=
  abs_frac_mul_le (a_nonneg' E ω) (hb0 ω)

lemma abs_rho_sub_le {P : Measure Ω} {C : Ω → ℝ} {sigLow : ℝ} (h : AssHet P E C sigLow)
    (hb0 : ∀ ω, 0 ≤ bbar ω) (ω : Ω) :
    |(E.sample ω).rhoC κ (E.Rstar2 ω) - (E.sample ω).rhoBar κ (bbar ω)|
      ≤ (1 + |κ * (E.sample ω).Lhat|) * (|E.b ω - bbar ω| / sigLow) := by
  have ha := a_nonneg' E ω
  have e : (E.sample ω).rhoC κ (E.Rstar2 ω) - (E.sample ω).rhoBar κ (bbar ω)
      = (1 + κ * (E.sample ω).Lhat) * ((E.sample ω).a / ((E.sample ω).a + E.b ω)
        - (E.sample ω).a / ((E.sample ω).a + bbar ω)) := by
    simp only [Sample.rhoBar, Sample.rhoC, Sample.cbar, Experiment.Rstar2]
    ring
  rw [e, abs_mul]
  have h1 : |1 + κ * (E.sample ω).Lhat| ≤ 1 + |κ * (E.sample ω).Lhat| :=
    (abs_add_le _ _).trans (by rw [abs_one])
  have h2 : |(E.sample ω).a / ((E.sample ω).a + E.b ω)
      - (E.sample ω).a / ((E.sample ω).a + bbar ω)| ≤ |E.b ω - bbar ω| / sigLow := by
    by_cases hm : E.m = 0
    · have ha0 : (E.sample ω).a = 0 := by simp [Sample.a, avgO, hm]
      rw [ha0]
      simp only [zero_div, sub_zero, abs_zero]
      exact div_nonneg (abs_nonneg _) h.sigLow_pos.le
    · exact abs_frac_sub_le ha (b_ge' E h (Nat.pos_of_ne_zero hm) ω) h.sigLow_pos (hb0 ω)
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

end Step1

/-! ### Step 4: `E[V̂(c̄) | 𝓗] ≥ v̄²` -/

section Step4

lemma lintegral_sq_le_of_orth {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h0 : ∫ ω, f ω * g ω ∂μ = 0) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ 2) ∂μ := by
  have if2 := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hfg := memLp_add' hf hg
  have ifg2 := (memLp_two_iff_integrable_sq hfg.aestronglyMeasurable).1 hfg
  have ig2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have ifg : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have ifg' : Integrable (fun ω => 2 * (f ω * g ω)) μ := ifg.const_mul 2
  have isum : Integrable (fun ω => 2 * (f ω * g ω) + g ω ^ 2) μ := ifg'.add ig2
  rw [← ofReal_integral_eq_lintegral_ofReal if2 (ae_of_all _ fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal ifg2 (ae_of_all _ fun ω => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have e : (fun ω => (f ω + g ω) ^ 2) = fun ω => f ω ^ 2 + (2 * (f ω * g ω) + g ω ^ 2) :=
    funext fun ω => by ring
  rw [e, integral_add if2 isum, integral_add ifg' ig2, integral_const_mul, h0]
  have : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- `X ≤ Y` a.e. from `CondLE P m X Y` with `m`-measurable `X, Y` and `Y ≥ 0`. -/
lemma ae_le_of_condLE {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (hX : Measurable[m] X) (hY : Measurable[m] Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (h : CondLE (mΩ := mΩ) P m X Y) : ∀ᵐ ω ∂P, X ω ≤ Y ω := by
  have hXe : Measurable[m] fun ω => ENNReal.ofReal (X ω) := ENNReal.measurable_ofReal.comp hX
  have hYe : Measurable[m] fun ω => ENNReal.ofReal (Y ω) := ENNReal.measurable_ofReal.comp hY
  have key : (fun ω => ENNReal.ofReal (X ω)) ≤ᵐ[P.trim hm] fun ω => ENNReal.ofReal (Y ω) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hXe fun s hs _ => ?_
    rw [setLIntegral_trim hm hXe hs, setLIntegral_trim hm hYe hs]
    exact h s hs
  filter_upwards [ae_of_ae_trim hm key] with ω hω
  exact (ENNReal.ofReal_le_ofReal_iff (hY0 ω)).1 hω

variable {P : Measure Ω} [IsProbabilityMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
  {κ : ℝ} {bbar : Ω → ℝ} {Γ : Set Ω} {K L : ℝ}

lemma memLp_yIS (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : Fin E.T) :
    MemLp (fun ω => (E.sample ω).yIS t) 4 (P.restrict Γ) :=
  memLp_add' ((memLp_coef h hΓ (h.f_meas t) fun ω => abs_fIS_le_coefBd E κ bbar ω t).mono_exponent
    le_top) (memLp_eps h hΓ t)

lemma memLp_yO (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (r : Fin E.m) :
    MemLp (fun ω => (E.sample ω).yO r) 4 (P.restrict Γ) :=
  memLp_add' ((memLp_coef h hΓ (h.f_meas (E.T + r)) fun ω =>
    abs_fO_le_coefBd E κ bbar ω r).mono_exponent le_top) (memLp_eps h hΓ (E.T + r))

lemma memLp_nu (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : Fin E.T) :
    MemLp (fun ω => 2 / (E.m : ℝ) * ∑ r, (E.sample ω).K r t * (E.sample ω).eO r
      - 2 * ∑ s ∈ Finset.Ioi t, (E.sample ω).Bmat t s * (E.sample ω).eIS s) 4 (P.restrict Γ) := by
  have h1 : MemLp (fun ω => 2 / (E.m : ℝ) * ∑ r, (E.sample ω).K r t * (E.sample ω).eO r) 4
      (P.restrict Γ) := (memLp_finsetSum _ fun r _ =>
        (memLp_coef h hΓ (h.K_meas r t) fun ω => abs_K_le_coefBd E κ bbar ω r t).fun_mul
          (memLp_eps h hΓ (E.T + r))).const_mul _
  have h2 : MemLp (fun ω => 2 * ∑ s ∈ Finset.Ioi t, (E.sample ω).Bmat t s * (E.sample ω).eIS s)
      4 (P.restrict Γ) := (memLp_finsetSum _ fun s _ =>
        (memLp_coef h hΓ (meas_Bmat h t s) fun ω => abs_Bmat_le_coefBd E κ bbar ω t s).fun_mul
          (memLp_eps h hΓ s)).const_mul _
  exact memLp_sub' h1 h2

lemma memLp_pi (h : AssHet P E C sigLow) (hΓ : GLoc E C κ bbar Γ K L) (t : Fin E.T) :
    MemLp (fun ω => (E.sample ω).garchPi t) 4 (P.restrict Γ) := by
  have e : (fun ω => (E.sample ω).garchPi t) = fun ω => (E.sample ω).garchPiBar t
      + (2 / (E.m : ℝ) * ∑ r, (E.sample ω).K r t * (E.sample ω).eO r
        - 2 * ∑ s ∈ Finset.Ioi t, (E.sample ω).Bmat t s * (E.sample ω).eIS s) :=
    funext fun ω => (E.sample ω).garchPi_eq t
  rw [e]
  exact memLp_add' (memLp_piBar h hΓ t) (memLp_nu h hΓ t)

/-- Training rows of Step 4: `∫_Γ ξ_t² ≤ ∫_Γ y_t² π_t²`. -/
theorem setLIntegral_xi_train_le (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar)
    (hΓ : GLoc E C κ bbar Γ K L) (t : Fin E.T) :
    ∫⁻ ω in Γ, ENNReal.ofReal (E.garchXi κ bbar t ω ^ 2) ∂P
      ≤ ∫⁻ ω in Γ, ENNReal.ofReal (((E.sample ω).yIS t * (E.sample ω).garchPi t) ^ 2) ∂P := by
  have hΓG : ∀ j, MeasurableSet[E.G j] Γ := fun j => (E.H_le_G j) _ hΓ.meas
  have hξL : MemLp (E.garchXi κ bbar t) 2 (P.restrict Γ) := memLp_garchXi h hb hΓ t
  have hyπ : MemLp (fun ω => (E.sample ω).yIS t * (E.sample ω).garchPi t) 2 (P.restrict Γ) :=
    (memLp_yIS h hΓ t).fun_mul (memLp_pi h hΓ t)
  have hRL : MemLp (fun ω => (E.sample ω).yIS t * (E.sample ω).garchPi t
      - E.garchXi κ bbar t ω) 2 (P.restrict Γ) := memLp_sub' hyπ hξL
  -- `ξ R = (F π̄) ξ + ∑_r (ξ y c_r) η_r + ∑_{s>t} (ξ y c_s) ε_s`
  have hsplit : ∀ ω, E.garchXi κ bbar t ω * ((E.sample ω).yIS t * (E.sample ω).garchPi t
      - E.garchXi κ bbar t ω)
      = (E.sample ω).fIS t * (E.sample ω).garchPiBar t * E.garchXi κ bbar t ω
        + (∑ r : Fin E.m, E.garchXi κ bbar t ω * (E.sample ω).yIS t
            * (2 / (E.m : ℝ) * (E.sample ω).K r t) * E.eps (E.T + r + 1) ω
          - ∑ s ∈ Finset.Ioi t, E.garchXi κ bbar t ω * (E.sample ω).yIS t
            * (2 * (E.sample ω).Bmat t s) * E.eps ((s : ℕ) + 1) ω) := by
    intro ω
    have hx := garchXi_train E κ bbar t ω
    have hπ := (E.sample ω).garchPi_eq t
    have hy : (E.sample ω).yIS t = (E.sample ω).fIS t + (E.sample ω).eIS t := rfl
    have s1 : ∑ r : Fin E.m, E.garchXi κ bbar t ω * (E.sample ω).yIS t
        * (2 / (E.m : ℝ) * (E.sample ω).K r t) * E.eps (E.T + r + 1) ω
        = E.garchXi κ bbar t ω * (E.sample ω).yIS t
          * (2 / (E.m : ℝ) * ∑ r, (E.sample ω).K r t * (E.sample ω).eO r) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp only [Experiment.sample]; ring
    have s2 : ∑ s ∈ Finset.Ioi t, E.garchXi κ bbar t ω * (E.sample ω).yIS t
        * (2 * (E.sample ω).Bmat t s) * E.eps ((s : ℕ) + 1) ω
        = E.garchXi κ bbar t ω * (E.sample ω).yIS t
          * (2 * ∑ s ∈ Finset.Ioi t, (E.sample ω).Bmat t s * (E.sample ω).eIS s) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by simp only [Experiment.sample]; ring
    rw [s1, s2, hπ, hx, hy]
    ring
  have hwm : Measurable[E.G t] fun ω => (E.sample ω).fIS t * (E.sample ω).garchPiBar t :=
    ((h.f_meas t).mono (E.H_le_G t) le_rfl).mul (meas_piBar h t)
  have hwL4 : MemLp (fun ω => (E.sample ω).fIS t * (E.sample ω).garchPiBar t) 4
      (P.restrict Γ) :=
    (memLp_coef h hΓ (h.f_meas t) fun ω => abs_fIS_le_coefBd E κ bbar ω t).fun_mul
      (memLp_piBar h hΓ t)
  have hwL : MemLp (fun ω => (E.sample ω).fIS t * (E.sample ω).garchPiBar t) 2 (P.restrict Γ) :=
    hwL4.mono_exponent (by norm_num)
  have z0 : ∫ ω in Γ, (E.sample ω).fIS t * (E.sample ω).garchPiBar t * E.garchXi κ bbar t ω ∂P
      = 0 := by
    have := garchXi_setIntegral_eq_zero h hb hΓ t MeasurableSet.univ hwm hwL
    rwa [Set.univ_inter] at this
  have hξm : Measurable[E.G ((t : ℕ) + 1)] (E.garchXi κ bbar t) := garchXi_meas h hb t
  have hym : Measurable[E.G ((t : ℕ) + 1)] fun ω => (E.sample ω).yIS t :=
    ((h.f_meas t).mono (E.H_le_G _) le_rfl).add (E.measurable_eps_G (by omega) le_rfl)
  -- the evaluation-innovation terms
  have iR : ∀ r : Fin E.m, Integrable (fun ω => E.garchXi κ bbar t ω * (E.sample ω).yIS t
      * (2 / (E.m : ℝ) * (E.sample ω).K r t) * E.eps (E.T + r + 1) ω) (P.restrict Γ) := by
    intro r
    have kc : MemLp (fun ω => 2 / (E.m : ℝ) * (E.sample ω).K r t) ∞ (P.restrict Γ) :=
      (memLp_coef h hΓ (h.K_meas r t) fun ω => abs_K_le_coefBd E κ bbar ω r t).const_mul _
    have k0 : MemLp (fun ω => (E.sample ω).yIS t * (2 / (E.m : ℝ) * (E.sample ω).K r t)) 4
        (P.restrict Γ) := (memLp_yIS h hΓ t).fun_mul kc
    have k : MemLp (fun ω => (E.sample ω).yIS t * (2 / (E.m : ℝ) * (E.sample ω).K r t)
        * E.eps (E.T + r + 1) ω) 2 (P.restrict Γ) := k0.fun_mul (memLp_eps h hΓ (E.T + r))
    exact (hξL.integrable_mul k).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have zR : ∀ r : Fin E.m, ∫ ω in Γ, E.garchXi κ bbar t ω * (E.sample ω).yIS t
      * (2 / (E.m : ℝ) * (E.sample ω).K r t) * E.eps (E.T + r + 1) ω ∂P = 0 := by
    intro r
    have hle : (t : ℕ) + 1 ≤ E.T + r := by omega
    exact CondMeanZeroLoc.setIntegral_mul_eq_zero (h.G_le _) (h.mds (E.T + r)) (hΓG _)
      hΓ.C_le (((hξm.mul hym).mono (E.G_mono hle) le_rfl).mul
        (measurable_const.mul ((h.K_meas r t).mono (E.H_le_G _) le_rfl))) (iR r)
  have iS : ∀ s ∈ Finset.Ioi t, Integrable (fun ω => E.garchXi κ bbar t ω * (E.sample ω).yIS t
      * (2 * (E.sample ω).Bmat t s) * E.eps ((s : ℕ) + 1) ω) (P.restrict Γ) := by
    intro s _
    have kc : MemLp (fun ω => 2 * (E.sample ω).Bmat t s) ∞ (P.restrict Γ) :=
      (memLp_coef h hΓ (meas_Bmat h t s) fun ω => abs_Bmat_le_coefBd E κ bbar ω t s).const_mul _
    have k0 : MemLp (fun ω => (E.sample ω).yIS t * (2 * (E.sample ω).Bmat t s)) 4
        (P.restrict Γ) := (memLp_yIS h hΓ t).fun_mul kc
    have k : MemLp (fun ω => (E.sample ω).yIS t * (2 * (E.sample ω).Bmat t s)
        * E.eps ((s : ℕ) + 1) ω) 2 (P.restrict Γ) := k0.fun_mul (memLp_eps h hΓ s)
    exact (hξL.integrable_mul k).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have zS : ∀ s ∈ Finset.Ioi t, ∫ ω in Γ, E.garchXi κ bbar t ω * (E.sample ω).yIS t
      * (2 * (E.sample ω).Bmat t s) * E.eps ((s : ℕ) + 1) ω ∂P = 0 := by
    intro s hs
    have hle : (t : ℕ) + 1 ≤ s := Fin.lt_def.1 (Finset.mem_Ioi.1 hs)
    exact CondMeanZeroLoc.setIntegral_mul_eq_zero (h.G_le _) (h.mds s) (hΓG _)
      hΓ.C_le (((hξm.mul hym).mono (E.G_mono hle) le_rfl).mul
        (measurable_const.mul ((meas_Bmat h t s).mono (E.H_le_G _) le_rfl))) (iS s hs)
  have i0 : Integrable (fun ω => (E.sample ω).fIS t * (E.sample ω).garchPiBar t
      * E.garchXi κ bbar t ω) (P.restrict Γ) := hwL.integrable_mul hξL
  have h0 : ∫ ω in Γ, E.garchXi κ bbar t ω * ((E.sample ω).yIS t * (E.sample ω).garchPi t
      - E.garchXi κ bbar t ω) ∂P = 0 := by
    have iRs : Integrable (fun ω => ∑ r : Fin E.m, E.garchXi κ bbar t ω * (E.sample ω).yIS t
        * (2 / (E.m : ℝ) * (E.sample ω).K r t) * E.eps (E.T + r + 1) ω) (P.restrict Γ) :=
      integrable_finsetSum _ fun r _ => iR r
    have iSs : Integrable (fun ω => ∑ s ∈ Finset.Ioi t, E.garchXi κ bbar t ω * (E.sample ω).yIS t
        * (2 * (E.sample ω).Bmat t s) * E.eps ((s : ℕ) + 1) ω) (P.restrict Γ) :=
      integrable_finsetSum _ iS
    have iD : Integrable (fun ω => (∑ r : Fin E.m, E.garchXi κ bbar t ω * (E.sample ω).yIS t
        * (2 / (E.m : ℝ) * (E.sample ω).K r t) * E.eps (E.T + r + 1) ω)
        - ∑ s ∈ Finset.Ioi t, E.garchXi κ bbar t ω * (E.sample ω).yIS t
          * (2 * (E.sample ω).Bmat t s) * E.eps ((s : ℕ) + 1) ω) (P.restrict Γ) := iRs.sub iSs
    simp_rw [hsplit]
    rw [integral_add i0 iD, integral_sub iRs iSs, integral_finsetSum _ fun r _ => iR r,
      integral_finsetSum _ iS, z0, Finset.sum_eq_zero fun r _ => zR r,
      Finset.sum_eq_zero zS]
    simp
  calc ∫⁻ ω in Γ, ENNReal.ofReal (E.garchXi κ bbar t ω ^ 2) ∂P
      ≤ ∫⁻ ω in Γ, ENNReal.ofReal ((E.garchXi κ bbar t ω + ((E.sample ω).yIS t
          * (E.sample ω).garchPi t - E.garchXi κ bbar t ω)) ^ 2) ∂P :=
        lintegral_sq_le_of_orth hξL hRL h0
    _ = _ := lintegral_congr fun ω => by rw [add_sub_cancel]

/-- Evaluation rows of Step 4: `∫_Γ ξ_{T+r}² ≤ ∫_Γ x_r²`. -/
theorem setLIntegral_xi_eval_le (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar)
    (hΓ : GLoc E C κ bbar Γ K L) (r : Fin E.m) :
    ∫⁻ ω in Γ, ENNReal.ofReal (E.garchXi κ bbar (E.T + r) ω ^ 2) ∂P
      ≤ ∫⁻ ω in Γ, ENNReal.ofReal ((1 / (E.m : ℝ) * (2 * (E.sample ω).yO r * (E.sample ω).fhat r
        - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).yO r ^ 2)) ^ 2) ∂P := by
  have hξL : MemLp (E.garchXi κ bbar (E.T + r)) 2 (P.restrict Γ) :=
    memLp_garchXi h hb hΓ (E.T + r)
  have hHG := E.H_le_G (E.T + r)
  have hρ := memLp_coef h hΓ (meas_rhoBar h hb κ) fun ω => abs_rhoBar_le_coefBd E κ bbar ω
  have hfO := memLp_coef h hΓ (h.f_meas (E.T + r)) fun ω => abs_fO_le_coefBd E κ bbar ω r
  have hμm : Measurable[E.G (E.T + r)] fun ω => 1 / (E.m : ℝ) * (2 * (E.sample ω).fO r
      * (E.sample ω).fhat r - (E.sample ω).rhoBar κ (bbar ω)
        * ((E.sample ω).fO r * (E.sample ω).fO r + E.sig2 (E.T + r + 1) ω)) := by
    have h1 := (h.f_meas (E.T + r)).mono hHG le_rfl
    have h2 := (meas_fhat h r).mono (E.G_mono (t' := E.T + r) (by omega)) le_rfl
    have h3 := (meas_rhoBar h hb κ).mono hHG le_rfl
    have h4 := h.sig2_meas (E.T + r)
    have h5 : Measurable[E.G (E.T + r)] fun ω => (E.sample ω).fO r * (E.sample ω).fO r
        + E.sig2 (E.T + r + 1) ω := (h1.mul h1).add h4
    have h6 : Measurable[E.G (E.T + r)] fun ω => 2 * (E.sample ω).fO r
        * (E.sample ω).fhat r := (measurable_const.mul h1).mul h2
    exact measurable_const.mul (h6.sub (h3.mul h5))
  have hμL : MemLp (fun ω => 1 / (E.m : ℝ) * (2 * (E.sample ω).fO r * (E.sample ω).fhat r
      - (E.sample ω).rhoBar κ (bbar ω) * ((E.sample ω).fO r * (E.sample ω).fO r + E.sig2 (E.T + r + 1) ω)))
      2 (P.restrict Γ) := by
    have k1 : MemLp (fun ω => 2 * (E.sample ω).fO r * (E.sample ω).fhat r) 2 (P.restrict Γ) :=
      ((hfO.mono_exponent (p := 4) le_top).const_mul 2).fun_mul (memLp_fhat h hΓ r)
    have k2 : MemLp (fun ω => (E.sample ω).fO r * (E.sample ω).fO r + E.sig2 (E.T + r + 1) ω) 2
        (P.restrict Γ) :=
      memLp_add' ((hfO.fun_mul hfO).mono_exponent le_top) (memLp_sig2 h hΓ (E.T + r))
    exact (memLp_sub' k1 (hρ.fun_mul k2)).const_mul _
  have z := garchXi_setIntegral_eq_zero h hb hΓ (E.T + r) MeasurableSet.univ hμm hμL
  rw [Set.univ_inter] at z
  have h0 : ∫ ω in Γ, E.garchXi κ bbar (E.T + r) ω * (1 / (E.m : ℝ) * (2 * (E.sample ω).fO r
      * (E.sample ω).fhat r - (E.sample ω).rhoBar κ (bbar ω)
        * ((E.sample ω).fO r * (E.sample ω).fO r + E.sig2 (E.T + r + 1) ω))) ∂P = 0 := by
    rw [← z]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  calc ∫⁻ ω in Γ, ENNReal.ofReal (E.garchXi κ bbar (E.T + r) ω ^ 2) ∂P
      ≤ ∫⁻ ω in Γ, ENNReal.ofReal ((E.garchXi κ bbar (E.T + r) ω + 1 / (E.m : ℝ)
          * (2 * (E.sample ω).fO r * (E.sample ω).fhat r - (E.sample ω).rhoBar κ (bbar ω)
            * ((E.sample ω).fO r * (E.sample ω).fO r + E.sig2 (E.T + r + 1) ω))) ^ 2) ∂P :=
        lintegral_sq_le_of_orth hξL hμL h0
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        rw [garchXi_eval E κ bbar r ω]
        congr 2
        simp only [Sample.yO, Pi.add_apply]
        ring

/-- `E[∑ ξ_t² | 𝓗] ≤ E[V̂(c̄) | 𝓗]` (Step 4). -/
theorem condLE_sum_xi_sq (h : AssHet P E C sigLow) (hb : Measurable[E.H] bbar) :
    CondLE P E.H (fun ω => ∑ i ∈ Finset.range (E.T + E.m), E.garchXi κ bbar i ω ^ 2)
      (fun ω => (E.sample ω).garchVc κ ((E.sample ω).cbar (bbar ω))) := by
  have hF : Measurable[E.H] fun ω => max (C ω) (coefBd E κ bbar ω) :=
    h.C_meas.max (meas_coefBd h hb κ)
  have gl : ∀ (K : ℕ) (A : Set Ω), MeasurableSet[E.H] A →
      (∀ ω ∈ A, max (C ω) (coefBd E κ bbar ω) ≤ K) → GLoc E C κ bbar A K K :=
    fun K A hA hAK => ⟨hA, fun ω hω => (le_max_left _ _).trans (hAK ω hω),
      fun ω hω => (le_max_right _ _).trans (hAK ω hω)⟩
  have htr : ∀ t : Fin E.T, CondLE P E.H (fun ω => E.garchXi κ bbar t ω ^ 2)
      (fun ω => ((E.sample ω).yIS t * (E.sample ω).garchPi t) ^ 2) := fun t =>
    CondLE.of_localize (P := P) (m := E.H) hF fun K A hA hAK =>
      setLIntegral_xi_train_le h hb (gl K A hA hAK) t
  have hev : ∀ r : Fin E.m, CondLE P E.H (fun ω => E.garchXi κ bbar (E.T + r) ω ^ 2)
      (fun ω => (1 / (E.m : ℝ) * (2 * (E.sample ω).yO r * (E.sample ω).fhat r
        - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).yO r ^ 2)) ^ 2) := fun r =>
    CondLE.of_localize (P := P) (m := E.H) hF fun K A hA hAK =>
      setLIntegral_xi_eval_le h hb (gl K A hA hAK) r
  have hξ : ∀ i, Measurable (E.garchXi κ bbar i) := fun i => h.meas_G (garchXi_meas h hb i)
  have hyπ : ∀ t : Fin E.T, Measurable fun ω => ((E.sample ω).yIS t * (E.sample ω).garchPi t)
      ^ 2 := by
    intro t
    have e : (fun ω => (E.sample ω).garchPi t) = fun ω => (E.sample ω).garchPiBar t
        + (2 / (E.m : ℝ) * ∑ r, (E.sample ω).K r t * (E.sample ω).eO r
          - 2 * ∑ s ∈ Finset.Ioi t, (E.sample ω).Bmat t s * (E.sample ω).eIS s) :=
      funext fun ω => (E.sample ω).garchPi_eq t
    have hπ : Measurable fun ω => (E.sample ω).garchPi t := by
      rw [e]
      refine (h.meas_G (meas_piBar h t)).add ?_
      refine (measurable_const.mul (Finset.measurable_sum _ fun r _ =>
        (h.meas_H (h.K_meas r t)).mul (h.eps_meas _))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
          (h.meas_H (meas_Bmat h t s)).mul (h.eps_meas _)))
    exact ((h.meas_H (h.f_meas t)).add (h.eps_meas _) |>.mul hπ).pow_const 2
  have hx : ∀ r : Fin E.m, Measurable fun ω => (1 / (E.m : ℝ) * (2 * (E.sample ω).yO r
      * (E.sample ω).fhat r - (E.sample ω).rhoBar κ (bbar ω) * (E.sample ω).yO r ^ 2)) ^ 2 := by
    intro r
    have hy : Measurable fun ω => (E.sample ω).yO r :=
      (h.meas_H (h.f_meas _)).add (h.eps_meas _)
    exact (measurable_const.mul (((measurable_const.mul hy).mul
      (h.meas_G (meas_fhat h r))).sub ((h.meas_H (meas_rhoBar h hb κ)).mul
        (hy.pow_const 2)))).pow_const 2
  have h1 := CondLE.finset_sum (P := P) (m := E.H) Finset.univ (fun t _ => htr t)
    (fun t _ => (hξ t).pow_const 2) (fun t _ => hyπ t) (fun t _ ω => sq_nonneg _)
    (fun t _ ω => sq_nonneg _)
  have h2 := CondLE.finset_sum (P := P) (m := E.H) Finset.univ (fun r _ => hev r)
    (fun r _ => (hξ _).pow_const 2) (fun r _ => hx r) (fun r _ ω => sq_nonneg _)
    (fun r _ ω => sq_nonneg _)
  have h3 := CondLE.add (P := P) (m := E.H) h1 h2
    (Finset.measurable_sum _ fun t _ => (hξ t).pow_const 2)
    (Finset.measurable_sum _ fun t _ => hyπ t)
    (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine CondLE.mono (P := P) (m := E.H) h3 (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_)
  · rw [Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  · simp only [Sample.garchVc, Sample.rhoBar]
    rw [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring

end Step4

/-! ### Rates: `√m ζ = O_p(1)`, `ρ − ρ̄ = o_p(1)`, the derivative bound -/

section Rates

lemma Sample.M_le {T m : ℕ} (x : Sample T m) (ρ1 ρ2 k : ℝ) (h1 : |ρ1| ≤ 1 + k)
    (h2 : |ρ2| ≤ 1 + k) (hk : 0 ≤ k) :
    1 / (m : ℝ) * ∑ r, (4 * (x.yO r ^ 4 + x.fhat r ^ 4) + (|ρ1| + |ρ2|) * x.yO r ^ 4)
      ≤ (8 * (4 + 2 * (1 + k)) + 4)
        * (1 / (m : ℝ) * ∑ r, (x.fO r ^ 4 + x.fhat r ^ 4 + x.eO r ^ 4)) := by
  have hm : 0 ≤ 1 / (m : ℝ) := by positivity
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hy : x.yO r ^ 4 ≤ 8 * (x.fO r ^ 4 + x.eO r ^ 4) := add_pow_four_le_eight _ _
  have p0 : 0 ≤ x.yO r ^ 4 := by positivity
  have p1 : 0 ≤ x.fO r ^ 4 := by positivity
  have p2 : 0 ≤ x.fhat r ^ 4 := by positivity
  have p3 : 0 ≤ x.eO r ^ 4 := by positivity
  have hρ : (|ρ1| + |ρ2|) * x.yO r ^ 4 ≤ 2 * (1 + k) * x.yO r ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith) p0
  have hy' : (4 + 2 * (1 + k)) * x.yO r ^ 4 ≤ (4 + 2 * (1 + k)) * (8 * (x.fO r ^ 4 + x.eO r ^ 4)) :=
    mul_le_mul_of_nonneg_left hy (by linarith)
  have key : 4 * (x.yO r ^ 4 + x.fhat r ^ 4) + (|ρ1| + |ρ2|) * x.yO r ^ 4
      ≤ (8 * (4 + 2 * (1 + k)) + 4) * (x.fO r ^ 4 + x.fhat r ^ 4 + x.eO r ^ 4) := by
    nlinarith [mul_nonneg hk p1, mul_nonneg hk p2, mul_nonneg hk p3]
  calc 1 / (m : ℝ) * (4 * (x.yO r ^ 4 + x.fhat r ^ 4) + (|ρ1| + |ρ2|) * x.yO r ^ 4)
      ≤ 1 / (m : ℝ) * ((8 * (4 + 2 * (1 + k)) + 4)
        * (x.fO r ^ 4 + x.fhat r ^ 4 + x.eO r ^ 4)) := mul_le_mul_of_nonneg_left key hm
    _ = _ := by ring

variable {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (C : ℕ → Ω → ℝ)
  (sigLow : ℝ) (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
include hA hC

/-- `m⁻¹ ∑_r η_r⁴ = O_p(1)` (from `E[ε⁴ | 𝓗] ≤ C_𝓗`). -/
theorem bigOP_avg_eO4 :
    BigOP P (fun n ω => 1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m, ((E n).sample ω).eO r ^ 4) := by
  have hc : ∀ n, CondLE P (E n).H
      (fun ω => 1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m, ((E n).sample ω).eO r ^ 4)
      (fun ω => 1 / ((E n).m : ℝ) * ∑ _r : Fin (E n).m, max (C n ω) 0) := by
    intro n
    have c0 : ∀ r : Fin (E n).m, CondLE P (E n).H
        (fun ω => (E n).eps ((E n).T + r + 1) ω ^ 4) (fun ω => max (C n ω) 0) := fun r =>
      CondLE.mono (P := P) (m := (E n).H) ((hA n).fourth ((E n).T + r)) (fun ω => le_rfl)
        (fun ω => le_max_left _ _)
    have c1 := CondLE.finset_sum (P := P) (m := (E n).H) Finset.univ (fun r _ => c0 r)
      (fun r _ => ((hA n).eps_meas _).pow_const 4)
      (fun r _ => ((hA n).meas_C).max measurable_const)
      (fun r _ ω => by positivity) (fun r _ ω => le_max_right _ _)
    have hm1 : Measurable fun ω => ∑ r : Fin (E n).m, (E n).eps ((E n).T + r + 1) ω ^ 4 :=
      Finset.measurable_sum _ fun r _ => ((hA n).eps_meas _).pow_const 4
    have hm2 : Measurable fun ω => ∑ _r : Fin (E n).m, max (C n ω) 0 :=
      Finset.measurable_sum _ fun r _ => ((hA n).meas_C).max measurable_const
    exact CondLE.mul_left (hA n).H_le c1 hm1 hm2 measurable_const (fun ω => by positivity)
  have hXm : ∀ n, Measurable fun ω =>
      1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m, ((E n).sample ω).eO r ^ 4 := by
    intro n
    have h1 : ∀ r : Fin (E n).m, Measurable fun ω => (E n).eps ((E n).T + r + 1) ω ^ 4 :=
      fun r => ((hA n).eps_meas ((E n).T + r + 1)).pow_const 4
    have h2 : Measurable fun ω => ∑ r : Fin (E n).m, (E n).eps ((E n).T + r + 1) ω ^ 4 :=
      Finset.measurable_sum _ fun r _ => h1 r
    exact measurable_const.mul h2
  have hUm : ∀ n, Measurable[(E n).H] fun ω =>
      1 / ((E n).m : ℝ) * ∑ _r : Fin (E n).m, max (C n ω) 0 := by
    intro n
    have h1 : Measurable[(E n).H] fun ω => max (C n ω) 0 :=
      (hA n).C_meas.max (measurable_const : Measurable[(E n).H] fun _ : Ω => (0 : ℝ))
    have h2 : Measurable[(E n).H] fun ω => ∑ _r : Fin (E n).m, max (C n ω) 0 :=
      Finset.measurable_sum _ fun _ _ => h1
    exact measurable_const.mul h2
  refine BigOP.of_condLE (m := fun n => (E n).H) (fun n => (hA n).H_le)
    (X := fun n ω => 1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m, ((E n).sample ω).eO r ^ 4)
    (U := fun n ω => 1 / ((E n).m : ℝ) * ∑ _r : Fin (E n).m, max (C n ω) 0)
    hXm (fun n ω => by positivity) hUm hc (BigOP.of_abs_le' hC fun n ω => ?_)
  show |1 / ((E n).m : ℝ) * ∑ _r : Fin (E n).m, max (C n ω) 0| ≤ |C n ω|
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmx : 0 ≤ max (C n ω) 0 := le_max_right _ _
  rcases (Nat.cast_nonneg (E n).m : (0 : ℝ) ≤ (E n).m).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul, abs_of_nonneg hmx]
    exact max_le (le_abs_self _) (abs_nonneg _)

/-- `√m ζ = O_p(1)` (Step 1: `E[ζ² | 𝓗] ≤ (8C^{1/2}a + 2C)/m`). -/
theorem bigOP_sqrt_m_zeta (ha : BigOP P (fun n ω => ((E n).sample ω).a)) :
    BigOP P (fun n ω => Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω) := by
  set Y : (n : ℕ) → Fin (E n).m → Ω → ℝ := fun n r ω =>
    2 / Real.sqrt (E n).m * (E n).f ((E n).T + r) ω with hY
  have hid : ∀ n ω, Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω
      = (∑ r : Fin (E n).m, (E n).eps ((E n).T + r + 1) ω * Y n r ω)
        + ∑ r : Fin (E n).m, 1 / Real.sqrt (E n).m * ((E n).eps ((E n).T + r + 1) ω ^ 2
          - (E n).sig2 ((E n).T + r + 1) ω) := by
    intro n ω
    rw [garchZeta, ← mul_assoc, sqrt_mul_one_div _ (Nat.cast_nonneg _), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hY, Experiment.sample]
    ring
  set U : ℕ → Ω → ℝ := fun n ω => 2 * (Real.sqrt (C n ω) * ∑ r : Fin (E n).m,
    Real.sqrt (Y n r ω ^ 4)) + 2 * max (C n ω * ∑ _r : Fin (E n).m,
      (1 / Real.sqrt (E n).m) ^ 2) 0 with hU
  have hYm : ∀ n r, Measurable[(E n).H] (Y n r) := fun n r =>
    measurable_const.mul ((hA n).f_meas _)
  have hc : ∀ n, CondLE P (E n).H
      (fun ω => (Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω) ^ 2) (U n) := by
    intro n
    have c1 := (hA n).garch_cs_fin (E n).T Finset.univ (Y n) (fun r ω => Y n r ω ^ 4)
      (fun r _ => (hYm n r).mono ((E n).H_le_G _) le_rfl) (fun r _ => (hYm n r).pow_const 4)
      (fun r _ => fun A _ => le_rfl)
    have c2 : CondLE P (E n).H (fun ω => (∑ r : Fin (E n).m, 1 / Real.sqrt (E n).m
        * ((E n).eps ((E n).T + r + 1) ω ^ 2 - (E n).sig2 ((E n).T + r + 1) ω)) ^ 2)
        (fun ω => max (C n ω * ∑ _r : Fin (E n).m, (1 / Real.sqrt (E n).m) ^ 2) 0) :=
      CondLE.mono (P := P) (m := (E n).H) ((hA n).garch_mds_sum_fin (E n).T Finset.univ
        (fun _ _ => 1 / Real.sqrt (E n).m) (fun _ _ => measurable_const))
        (fun ω => le_rfl) (fun ω => le_max_left _ _)
    have hX1 : Measurable fun ω => ∑ r : Fin (E n).m, (E n).eps ((E n).T + r + 1) ω * Y n r ω :=
      Finset.measurable_sum _ fun r _ => ((hA n).eps_meas _).mul ((hA n).meas_H (hYm n r))
    have hd : ∀ r : Fin (E n).m, Measurable fun ω =>
        (E n).eps ((E n).T + r + 1) ω ^ 2 - (E n).sig2 ((E n).T + r + 1) ω := fun r =>
      (((hA n).eps_meas ((E n).T + r + 1)).pow_const 2).sub ((hA n).meas_sig2 ((E n).T + r))
    have hX2 : Measurable fun ω => ∑ r : Fin (E n).m, 1 / Real.sqrt (E n).m
        * ((E n).eps ((E n).T + r + 1) ω ^ 2 - (E n).sig2 ((E n).T + r + 1) ω) :=
      Finset.measurable_sum _ fun r _ => measurable_const.mul (hd r)
    have hU1 : Measurable fun ω => Real.sqrt (C n ω) * ∑ r : Fin (E n).m,
        Real.sqrt (Y n r ω ^ 4) :=
      ((hA n).meas_C).sqrt.mul (Finset.measurable_sum _ fun r _ =>
        (((hA n).meas_H (hYm n r)).pow_const 4).sqrt)
    have hU2 : Measurable fun ω => max (C n ω * ∑ _r : Fin (E n).m,
        (1 / Real.sqrt (E n).m) ^ 2) 0 :=
      ((hA n).meas_C.mul measurable_const).max measurable_const
    have c := CondLE.sq_add (hA n).H_le c1 c2 hX1 hX2 hU1 hU2
      (fun ω => mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
      (fun ω => le_max_right _ _)
    exact CondLE.mono (P := P) (m := (E n).H) c (fun ω => le_of_eq (by rw [hid])) (fun ω => le_rfl)
  have hUm : ∀ n, Measurable[(E n).H] (U n) := fun n =>
    (measurable_const.mul (((hA n).C_meas).sqrt.mul (Finset.measurable_sum _ fun r _ =>
      ((hYm n r).pow_const 4).sqrt))).add (measurable_const.mul
        (((hA n).C_meas.mul measurable_const).max measurable_const))
  have hUb : BigOP P U := by
    have hB : BigOP P (fun n ω => 8 * (Real.sqrt (C n ω) * ((E n).sample ω).a) + 2 * |C n ω|) := by
      have := ((BigOP.const' (P := P) 8).mul (hC.sqrt.mul ha)).add
        ((BigOP.const' (P := P) 2).mul hC.abs)
      exact this
    refine BigOP.of_abs_le' hB fun n ω => ?_
    have hsum1 : ∑ r : Fin (E n).m, Real.sqrt (Y n r ω ^ 4) = 4 * ((E n).sample ω).a := by
      simp only [sqrt_pow_four, hY, Sample.a, avgO, Experiment.sample]
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hsum2 : C n ω * ∑ _r : Fin (E n).m, (1 / Real.sqrt (E n).m) ^ 2 ≤ |C n ω| := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      rcases (Nat.cast_nonneg (E n).m : (0 : ℝ) ≤ (E n).m).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [mul_one_div_cancel hpos.ne', mul_one]; exact le_abs_self _
    have ha0 := a_nonneg' (E n) ω
    have hU0 : 0 ≤ U n ω := by
      simp only [hU]
      have : 0 ≤ Real.sqrt (C n ω) * ∑ r : Fin (E n).m, Real.sqrt (Y n r ω ^ 4) :=
        mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      have := le_max_right (C n ω * ∑ _r : Fin (E n).m, (1 / Real.sqrt (E n).m) ^ 2) 0
      linarith
    rw [abs_of_nonneg hU0, abs_of_nonneg (by positivity)]
    simp only [hU, hsum1]
    have hm : max (C n ω * ∑ _r : Fin (E n).m, (1 / Real.sqrt (E n).m) ^ 2) 0 ≤ |C n ω| :=
      max_le hsum2 (abs_nonneg _)
    nlinarith [Real.sqrt_nonneg (C n ω)]
  have hZm : ∀ n, Measurable fun ω => (Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω) ^ 2 := by
    intro n
    have hd : ∀ r : Fin (E n).m, Measurable fun ω => 2 * (E n).f ((E n).T + r) ω
        * (E n).eps ((E n).T + r + 1) ω + (E n).eps ((E n).T + r + 1) ω ^ 2
          - (E n).sig2 ((E n).T + r + 1) ω := fun r =>
      (((measurable_const.mul ((hA n).meas_H ((hA n).f_meas ((E n).T + r)))).mul
        ((hA n).eps_meas ((E n).T + r + 1))).add
          (((hA n).eps_meas ((E n).T + r + 1)).pow_const 2)).sub
          ((hA n).meas_sig2 ((E n).T + r))
    have hs : Measurable fun ω => ∑ r : Fin (E n).m, (2 * (E n).f ((E n).T + r) ω
        * (E n).eps ((E n).T + r + 1) ω + (E n).eps ((E n).T + r + 1) ω ^ 2
          - (E n).sig2 ((E n).T + r + 1) ω) := Finset.measurable_sum _ fun r _ => hd r
    have hz : Measurable (garchZeta (E n)) := by
      unfold garchZeta
      exact measurable_const.mul hs
    exact (measurable_const.mul hz).pow_const 2
  have hsq := BigOP.of_condLE (m := fun n => (E n).H) (fun n => (hA n).H_le)
    (X := fun n ω => (Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω) ^ 2) hZm
    (fun n ω => sq_nonneg _) hUm hc hUb
  refine BigOP.of_abs_le' ((hsq.add (BigOP.const' (P := P) 1))) fun n ω => ?_
  have := abs_le_sq_add_one (Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω)
  refine this.trans (le_trans (le_of_eq ?_) (le_abs_self _))
  rfl

end Rates

/-! ### Step 5 and part (ii) -/

lemma Sample.lt_garchLB_imp {T m : ℕ} (x : Sample T m) (κ z c : ℝ)
    (h : (c : EReal) < x.garchLB κ z) : z * Real.sqrt (x.garchVc κ c) < x.garchLam κ c := by
  by_contra hle
  push_neg at hle
  have hmem : (c : EReal) ∈ (fun c : ℝ => (c : EReal)) ''
      {c : ℝ | x.garchLam κ c ≤ z * Real.sqrt (x.garchVc κ c)} := ⟨c, hle, rfl⟩
  exact absurd (sInf_le hmem) (not_le.2 h)

lemma gaussian_Ici_eq (x : ℝ) :
    gaussianReal 0 1 (Set.Ici x) = ENNReal.ofReal (cdf (gaussianReal 0 1) (-x)) := by
  have hmap : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    simp only [gaussianReal_map_neg, neg_zero]
  rw [ofReal_cdf]
  conv_rhs => rw [← hmap]
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  congr 1
  ext y
  simp [neg_le_neg_iff]

/-- **Portmanteau** for closed upper half-lines: `X_n ⇒ N(0, 1)` gives
`limsup P(X_n ≥ x) ≤ Φ(−x)`. -/
theorem limsup_measure_le_Ici {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h : TendstoInDistribution X atTop id (fun _ => P) (gaussianReal 0 1)) (x : ℝ) :
    limsup (fun n => P {ω | x ≤ X n ω}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (-x)) := by
  have key := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_Ici (a := x))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at key
  rw [← gaussian_Ici_eq]
  refine le_of_eq_of_le ?_ key
  congr 1
  funext n
  rw [Measure.map_apply₀ (h.forall_aemeasurable n) measurableSet_Ici.nullMeasurableSet]
  rfl

/-- Theorem J.1(ii): under Assumption 2 and Assumption 12 (`AssGarchClt`), if the `κ` in (J.3)
satisfies `q ≤ κ𝓛̂a + o_p(m^{−1/2})`, then for `0 < γ ≤ 1/2`,
`limsup P(R̃²_* < R̂²_{LB,γ}) ≤ γ`, with `R̃²_* = a/(a + b)` (`Experiment.Rstar2`) and
`R̂²_{LB,γ}` of (J.4) computed with `z_{1−γ}`. The paper's `T, m → ∞` and `κ ≥ 0` are not
assumed; the proof does not use them (for `c ∈ [0,1]`, `|ρ_c|` is bounded by `1 + |κ𝓛̂|`, which
needs no sign condition). Named input `Assumed.HallHeydeCor31`. -/
theorem paper_thm_garch_inference_ii (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (κ : ℕ → ℝ)
    (bbar vbar2 EVc : ℕ → Ω → ℝ) (s : ℕ → ℕ → Ω → ℝ) (Lind : ℕ → ℝ → ℕ → Ω → ℝ)
    (hG : AssGarchClt P E κ bbar s vbar2 EVc Lind)
    (hq : LiminfGeInProb P
      (fun n ω => Real.sqrt ((E n).m : ℝ) * (κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a))
      (fun n ω => Real.sqrt ((E n).m : ℝ) * ((E n).sample ω).q)) :
    ∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      limsup (fun n => P {ω |
          (((E n).Rstar2 ω : ℝ) : EReal) < ((E n).sample ω).garchLB (κ n) zq}) atTop
        ≤ ENNReal.ofReal γ := by
  intro γ zq hγ hγ2 hzq
  have hz0 : 0 ≤ zq := by
    by_contra hneg
    have := gaussian_cdf_lt_half (not_le.1 hneg)
    linarith
  have hsig : 0 < sigLow := (hA 0).sigLow_pos
  have hclt := garch_clt hHH E C sigLow hA hC κ bbar vbar2 EVc s Lind hG
  have hv0 := hG.vbar2_nonneg
  -- `ρ − ρ̄ = o_p(1)`
  have hρ : LittleOP P (fun n ω => ((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
      - ((E n).sample ω).rhoBar (κ n) (bbar n ω)) := by
    have h1 : LittleOP P (fun n ω => |(E n).b ω - bbar n ω| / sigLow) := by
      refine LittleOP.of_abs_le (hG.cond_a.const_mul (1 / sigLow)) fun n ω => ?_
      rw [abs_div, abs_abs, abs_of_pos hsig, abs_mul, abs_of_pos (one_div_pos.2 hsig),
        one_div_mul_eq_div]
    have h2 : BigOP P (fun n ω => 1 + |κ n * ((E n).sample ω).Lhat|) :=
      (BigOP.const' (P := P) 1).add hG.kappaL.abs
    refine LittleOP.of_abs_le (h1.mul_bigOP h2) fun n ω => ?_
    show _ ≤ |(|(E n).b ω - bbar n ω| / sigLow) * (1 + |κ n * ((E n).sample ω).Lhat|)|
    exact (abs_rho_sub_le (E n) (κ n) (bbar n) (hA n) (hG.bbar_nonneg n) ω).trans
      ((mul_comm _ _).trans_le (le_abs_self _))
  -- Step 1: `Λ(R̃²_*) ≤ ∑ ξ + o_p(v̄)`
  have hζ := bigOP_sqrt_m_zeta E C sigLow hA hC hG.a_bdd
  have hstep1 : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ * Real.sqrt (vbar2 n ω)
      < ((E n).sample ω).garchLam (κ n) ((E n).Rstar2 ω)
        - ∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω})
      atTop (𝓝 0) := by
    intro δ hδ
    have s1 := tendsto_scale_sqrt (m := fun n => (E n).m) hv0 hG.cond_b
      (X := fun n ω => ((E n).sample ω).q - κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a)
      (fun η hη => by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hq η hη)
          (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
        have : η < Real.sqrt ((E n).m : ℝ) * (((E n).sample ω).q
          - κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a) := hω
        show Real.sqrt ((E n).m : ℝ) * (κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a)
          < Real.sqrt ((E n).m : ℝ) * ((E n).sample ω).q - η
        nlinarith) (δ / 2) (half_pos hδ)
    have hprod := hρ.mul_bigOP hζ
    have s2 := tendsto_scale_sqrt (m := fun n => (E n).m) hv0 hG.cond_b
      (X := fun n ω => |((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
        - ((E n).sample ω).rhoBar (κ n) (bbar n ω)| * |garchZeta (E n) ω|)
      (fun η hη => by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprod η hη)
          (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
        have : η < Real.sqrt ((E n).m : ℝ) * (|((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
          - ((E n).sample ω).rhoBar (κ n) (bbar n ω)| * |garchZeta (E n) ω|) := hω
        show η ≤ |(((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
          - ((E n).sample ω).rhoBar (κ n) (bbar n ω))
            * (Real.sqrt ((E n).m : ℝ) * garchZeta (E n) ω)|
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith) (δ / 2) (half_pos hδ)
    have hsum : Tendsto (fun n => P {ω | δ / 2 * Real.sqrt (vbar2 n ω)
        < ((E n).sample ω).q - κ n * ((E n).sample ω).Lhat * ((E n).sample ω).a}
        + P {ω | δ / 2 * Real.sqrt (vbar2 n ω)
          < |((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
            - ((E n).sample ω).rhoBar (κ n) (bbar n ω)| * |garchZeta (E n) ω|}) atTop (𝓝 0) := by
      simpa using s1.add s2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    have hω' : δ * Real.sqrt (vbar2 n ω) < ((E n).sample ω).garchLam (κ n) ((E n).Rstar2 ω)
        - ∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω := hω
    have hle := garchLam_sub_sum_le (E n) (κ n) (bbar n) (hA n) ω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    linarith [hc.1, hc.2]
  -- Step 4: `V̂(R̃²_*) ≥ v̄²(1 − o_p(1))`
  have hEV : ∀ n, ∀ᵐ ω ∂P, vbar2 n ω ≤ EVc n ω := by
    intro n
    have hξ : ∀ i, Measurable ((E n).garchXi (κ n) (bbar n) i) := fun i =>
      (hA n).meas_G (garchXi_meas (hA n) (hG.bbar_meas n) i)
    have c1 : CondLE P (E n).H (vbar2 n) (fun ω => ∑ i ∈ Finset.range ((E n).T + (E n).m),
        s n i ω) := CondEq.condLE_symm (hG.vbar2_def n)
    have c2 : CondLE P (E n).H (fun ω => ∑ i ∈ Finset.range ((E n).T + (E n).m), s n i ω)
        (fun ω => ∑ i ∈ Finset.range ((E n).T + (E n).m),
          (E n).garchXi (κ n) (bbar n) i ω ^ 2) :=
      CondLE.finset_sum (P := P) (m := (E n).H) _
        (fun i _ => CondLE.of_le ((E n).H_le_G i) (CondEq.condLE_symm (hG.s_def n i)))
        (fun i _ => (hA n).meas_G (hG.s_meas n i)) (fun i _ => (hξ i).pow_const 2)
        (fun i _ ω => hG.s_nonneg n i ω) (fun i _ ω => sq_nonneg _)
    have c3 := condLE_sum_xi_sq (hA n) (hG.bbar_meas n) (κ := κ n)
    have c4 : CondLE P (E n).H
        (fun ω => ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω)))
        (EVc n) := CondEq.condLE (hG.EVc_def n)
    exact ae_le_of_condLE (hA n).H_le (hG.vbar2_meas n) (hG.EVc_meas n) (hG.EVc_nonneg n)
      (CondLE.trans c1 (CondLE.trans c2 (CondLE.trans c3 c4)))
  have hW := bigOP_avg_eO4 E C sigLow hA hC
  have hS1 : BigOP P (fun n ω => 1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m,
      (((E n).sample ω).fO r ^ 4 + ((E n).sample ω).fhat r ^ 4 + ((E n).sample ω).eO r ^ 4)) := by
    refine BigOP.of_abs_le' (hG.moment4.add hW) fun n ω => le_of_eq ?_
    congr 1
    simp only [Pi.add_apply, avgO]
    rw [Finset.sum_add_distrib, mul_add, one_div_mul_eq_div]
  have hstep4 : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω |
      ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω}) atTop (𝓝 0) := by
    intro δ hδ
    have hc : BigOP P (fun n ω => (8 * (4 + 2 * (1 + |κ n * ((E n).sample ω).Lhat|)) + 4)) := by
      have := ((BigOP.const' (P := P) 8).mul ((BigOP.const' (P := P) 4).add
        ((BigOP.const' (P := P) 2).mul ((BigOP.const' (P := P) 1).add hG.kappaL.abs)))).add
          (BigOP.const' (P := P) 4)
      exact this
    have hprod := hρ.mul_bigOP (hc.mul hS1)
    have t1 := tendsto_scale_lin (m := fun n => (E n).m) hv0 hG.cond_b
      (X := fun n ω => |((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω)
        - ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω))|)
      (fun η hη => by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprod η hη)
          (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
        have h1 : η < ((E n).m : ℝ) * |((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω)
          - ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω))| := hω
        have h2 := ((E n).sample ω).garchVc_sub_le (κ n) ((E n).Rstar2 ω)
          (((E n).sample ω).cbar (bbar n ω))
        have h3 := ((E n).sample ω).M_le (((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω))
          (((E n).sample ω).rhoBar (κ n) (bbar n ω)) |κ n * ((E n).sample ω).Lhat|
          (abs_rhoC_Rstar2_le (E n) (κ n) (hA n) ω)
          (abs_rhoBar_le (E n) (κ n) (bbar n) (hG.bbar_nonneg n) ω) (abs_nonneg _)
        have hS0 : 0 ≤ 1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m, (((E n).sample ω).fO r ^ 4
            + ((E n).sample ω).fhat r ^ 4 + ((E n).sample ω).eO r ^ 4) := by positivity
        have hc0 : 0 ≤ 8 * (4 + 2 * (1 + |κ n * ((E n).sample ω).Lhat|)) + 4 := by positivity
        show η ≤ |(((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
          - ((E n).sample ω).rhoBar (κ n) (bbar n ω))
            * ((8 * (4 + 2 * (1 + |κ n * ((E n).sample ω).Lhat|)) + 4)
              * (1 / ((E n).m : ℝ) * ∑ r : Fin (E n).m, (((E n).sample ω).fO r ^ 4
                + ((E n).sample ω).fhat r ^ 4 + ((E n).sample ω).eO r ^ 4)))|
        rw [abs_mul, abs_of_nonneg (mul_nonneg hc0 hS0)]
        have h4 := mul_le_mul_of_nonneg_left h3
          (abs_nonneg (((E n).sample ω).rhoC (κ n) ((E n).Rstar2 ω)
            - ((E n).sample ω).rhoBar (κ n) (bbar n ω)))
        simp only [Sample.rhoBar] at h4 ⊢
        linarith) (δ / 2) (half_pos hδ)
    have t2 : Tendsto (fun n => P {ω | vbar2 n ω ≤ 0} + P {ω | δ / 2 ≤
        |(((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω)) - EVc n ω)
          / vbar2 n ω|}) atTop (𝓝 0) := by
      simpa using (tendsto_vbar2_nonpos (m := fun n => (E n).m) hv0 hG.cond_b).add
        (hG.cond_e (δ / 2) (half_pos hδ))
    have hsum := t1.add t2
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => ?_
    have hnull : P {ω | EVc n ω < vbar2 n ω} = 0 := by
      have := ae_iff.1 (hEV n)
      simpa [not_le] using this
    calc P {ω | ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω}
        ≤ P ({ω | δ / 2 * vbar2 n ω < |((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω)
            - ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω))|}
          ∪ ({ω | vbar2 n ω ≤ 0} ∪ {ω | δ / 2 ≤
            |(((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω)) - EVc n ω)
              / vbar2 n ω|}) ∪ {ω | EVc n ω < vbar2 n ω}) := by
          refine measure_mono fun ω hω => ?_
          have hω' : ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω := hω
          by_contra hc
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hc
          obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc
          rw [abs_div, abs_of_pos h2, div_lt_iff₀ h2] at h3
          have := neg_abs_le (((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω)
            - ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω)))
          have := neg_abs_le (((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω))
            - EVc n ω)
          nlinarith
      _ ≤ P {ω | δ / 2 * vbar2 n ω < |((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω)
            - ((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω))|}
          + (P {ω | vbar2 n ω ≤ 0} + P {ω | δ / 2 ≤
            |(((E n).sample ω).garchVc (κ n) (((E n).sample ω).cbar (bbar n ω)) - EVc n ω)
              / vbar2 n ω|}) := by
          refine (measure_union_le _ _).trans ?_
          rw [hnull, add_zero]
          exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
  -- Step 5
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 →
      limsup (fun n => P {ω |
          (((E n).Rstar2 ω : ℝ) : EReal) < ((E n).sample ω).garchLB (κ n) zq}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (-(zq * Real.sqrt (1 - δ) - δ))) := by
    intro δ hδ hδ1
    have hsub : ∀ n, P {ω | (((E n).Rstar2 ω : ℝ) : EReal) < ((E n).sample ω).garchLB (κ n) zq}
        ≤ P {ω | zq * Real.sqrt (1 - δ) - δ ≤ (∑ i ∈ Finset.range ((E n).T + (E n).m),
            (E n).garchXi (κ n) (bbar n) i ω) / Real.sqrt (vbar2 n ω)}
          + (P {ω | δ * Real.sqrt (vbar2 n ω)
              < ((E n).sample ω).garchLam (κ n) ((E n).Rstar2 ω)
                - ∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω}
            + P {ω | ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω}
            + P {ω | vbar2 n ω ≤ 0}) := by
      intro n
      refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))))
      have hlt := ((E n).sample ω).lt_garchLB_imp (κ n) zq ((E n).Rstar2 ω) hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hc
      obtain ⟨hmain, ⟨h1, h2⟩, h3⟩ := hc
      have hsv := Real.sqrt_pos.2 h3
      have hV : Real.sqrt (1 - δ) * Real.sqrt (vbar2 n ω)
          ≤ Real.sqrt (((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω)) := by
        rw [← Real.sqrt_mul (by linarith)]
        exact Real.sqrt_le_sqrt h2
      have hz := mul_le_mul_of_nonneg_left hV hz0
      rw [div_lt_iff₀ hsv] at hmain
      have e : (zq * Real.sqrt (1 - δ) - δ) * Real.sqrt (vbar2 n ω)
          = zq * (Real.sqrt (1 - δ) * Real.sqrt (vbar2 n ω)) - δ * Real.sqrt (vbar2 n ω) := by
        ring
      linarith
    have hz : Tendsto (fun n => P {ω | δ * Real.sqrt (vbar2 n ω)
              < ((E n).sample ω).garchLam (κ n) ((E n).Rstar2 ω)
                - ∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω}
            + P {ω | ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω}
            + P {ω | vbar2 n ω ≤ 0}) atTop (𝓝 0) := by
      simpa using ((hstep1 δ hδ).add (hstep4 δ hδ)).add
        (tendsto_vbar2_nonpos (m := fun n => (E n).m) hv0 hG.cond_b)
    calc limsup (fun n => P {ω |
            (((E n).Rstar2 ω : ℝ) : EReal) < ((E n).sample ω).garchLB (κ n) zq}) atTop
        ≤ limsup (fun n => P {ω | zq * Real.sqrt (1 - δ) - δ ≤
            (∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω)
              / Real.sqrt (vbar2 n ω)}
          + (P {ω | δ * Real.sqrt (vbar2 n ω)
              < ((E n).sample ω).garchLam (κ n) ((E n).Rstar2 ω)
                - ∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω}
            + P {ω | ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω}
            + P {ω | vbar2 n ω ≤ 0})) atTop :=
          limsup_le_limsup (Eventually.of_forall hsub)
      _ ≤ limsup (fun n => P {ω | zq * Real.sqrt (1 - δ) - δ ≤
            (∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω)
              / Real.sqrt (vbar2 n ω)}) atTop
          + limsup (fun n => P {ω | δ * Real.sqrt (vbar2 n ω)
              < ((E n).sample ω).garchLam (κ n) ((E n).Rstar2 ω)
                - ∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω}
            + P {ω | ((E n).sample ω).garchVc (κ n) ((E n).Rstar2 ω) < (1 - δ) * vbar2 n ω}
            + P {ω | vbar2 n ω ≤ 0}) atTop := ENNReal.limsup_add_le _ _
      _ = limsup (fun n => P {ω | zq * Real.sqrt (1 - δ) - δ ≤
            (∑ i ∈ Finset.range ((E n).T + (E n).m), (E n).garchXi (κ n) (bbar n) i ω)
              / Real.sqrt (vbar2 n ω)}) atTop := by rw [hz.limsup_eq, add_zero]
      _ ≤ _ := limsup_measure_le_Ici hclt _
  -- `δ ↓ 0`: right-continuity of `Φ` at `−z`
  have hg : Tendsto (fun δ : ℝ => -(zq * Real.sqrt (1 - δ) - δ)) (𝓝[>] 0)
      (𝓝[Set.Ici (-zq)] (-zq)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun δ : ℝ => -(zq * Real.sqrt (1 - δ) - δ)) := by fun_prop
      have h : Tendsto (fun δ : ℝ => -(zq * Real.sqrt (1 - δ) - δ)) (𝓝[>] (0 : ℝ))
          (𝓝 (-(zq * Real.sqrt (1 - 0) - 0))) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
      simp only [Set.mem_Ici]
      have hs : Real.sqrt (1 - δ) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith [hδ.1] : 1 - δ ≤ 1)).trans_eq Real.sqrt_one
      nlinarith [hδ.1, mul_le_mul_of_nonneg_left hs hz0]
  have hcdf := ((cdf (gaussianReal 0 1)).right_continuous (-zq)).tendsto.comp hg
  have hlim' := ENNReal.tendsto_ofReal hcdf
  have hγeq : cdf (gaussianReal 0 1) (-zq) = γ := by rw [gaussian_cdf_neg, hzq]; ring
  rw [hγeq] at hlim'
  refine ge_of_tendsto hlim' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
  exact key δ hδ.1 hδ.2

end LimitsToLearning
