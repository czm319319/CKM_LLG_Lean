import LimitsToLearning.Stability

/-!
# Proposition G.1 with the extended-valued `Γ₁`

Proposition G.1 (Appendix G) states the mean bound with `Γ₁` extended-valued: "Then
`|E[X]| ≤ Γ₁(X)` (trivially when `Γ₁(X) = ∞`)". This module defines
`Γ₁(X) = ∑_{s≥1} E|ε_s (H_s − H_s^{[s]})| ∈ [0, ∞]` (`gamma1E`, a sum of lower Lebesgue integrals)
and proves the public statements of Proposition G.1:
* `paper_prop_stability_mean`: the mean bound;
* `paper_prop_stability`: the mean bound and the variance bound `Var(X) ≤ Γ₂(X)/2`;
* `paper_prop_stability_littleOP`: `X_n = o_p(1)` when `Γ₁(X_n) → 0` and `Γ₂(X_n) → 0`;
* `paper_prop_stability_feedback`: the last sentence of Proposition G.1.
The model (`ShockModel`), the conditions on the statistic (`ShockStatHyp`), `Γ₂` (`gamma2`) and
the named input `Assumed.EfronStein` (for the variance bound) are those of Stability.lean. The
real-valued `gamma1` of Stability.lean is a Bochner integral, which drops non-integrable terms; it
agrees with `gamma1E` under `Gamma1Int` (`Γ₁(X) < ∞`; `gamma1E_eq_ofReal_gamma1`).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

section ShockModelExt

variable {β : Type} [MeasurableSpace β] {N : ℕ}

/-- The paper's extended-valued `Γ₁(X) = ∑_{s≥1} E|ε_s (H_s − H_s^{[s]})| ∈ [0, ∞]`, with
`ε_s = σ_s ν_s` and `H_s^{[s]}` computed with `ν'_s` in place of `ν_s`. Each
expectation is the lower Lebesgue integral of a nonnegative function, so `gamma1E = ∞` exactly when
some term is not integrable; under `Gamma1Int` it equals `ENNReal.ofReal (gamma1 …)`
(`gamma1E_eq_ofReal_gamma1`). -/
noncomputable def gamma1E (P : Measure Ω) (u u' : Fin N → Ω → ℝ × β)
    (σ H : Fin N → (Fin N → ℝ × β) → ℝ) : ℝ≥0∞ :=
  ∑ s ∈ shockPeriods N, ∫⁻ ω, ENNReal.ofReal |σ s (shockVec u ω) * (u s ω).1
    * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))| ∂P

omit [MeasurableSpace β] in
/-- Under `Gamma1Int` (`Γ₁ < ∞`) the extended-valued `Γ₁` is the real-valued `gamma1` of
Stability.lean. -/
lemma gamma1E_eq_ofReal_gamma1 {u u' : Fin N → Ω → ℝ × β} {σ H : Fin N → (Fin N → ℝ × β) → ℝ}
    (hΓ1 : Gamma1Int P u u' σ H) :
    gamma1E P u u' σ H = ENNReal.ofReal (gamma1 P u u' σ H) := by
  unfold gamma1E gamma1
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => integral_nonneg fun ω => abs_nonneg _)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hΓ1 s hs).abs
    (Eventually.of_forall fun ω => abs_nonneg _)]

/-- Each term `ε_s (H_s − H_s^{[s]})` of `Γ₁` is measurable. -/
lemma measurable_gamma1_term {u u' : Fin N → Ω → ℝ × β} {σ H : Fin N → (Fin N → ℝ × β) → ℝ}
    (hM : ShockModel P u u') (hX : ShockStatHyp P u u' σ H) (s : Fin N) :
    Measurable (fun ω => σ s (shockVec u ω) * (u s ω).1
      * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))) := by
  classical
  have hu : Measurable (shockVec u) := measurable_pi_iff.2 hM.meas
  have hW : Measurable (fun ω => replaceNu (shockVec u ω) s (u' s ω)) := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases h : k = s
    · subst h
      simp only [replaceNu, Function.update_self]
      exact (measurable_fst.comp (hM.meas' k)).prodMk (measurable_snd.comp (hM.meas k))
    · simp only [replaceNu, Function.update_of_ne h, shockVec]
      exact hM.meas k
  exact (((hX.σ_meas s).comp hu).mul (measurable_fst.comp (hM.meas s))).mul
    (((hX.H_meas s).comp hu).sub ((hX.H_meas s).comp hW))

/-- Proposition G.1, mean bound: `|E[X]| ≤ Γ₁(X)` with the paper's extended-valued `Γ₁`
(`gamma1E`), trivially when `Γ₁(X) = ∞`. The bound is stated in `[0, ∞]`; the intermediate form
`prop_stability_mean_of_integrable_Gamma1` assumes `Γ₁(X) < ∞` (`Gamma1Int`). -/
theorem paper_prop_stability_mean [IsProbabilityMeasure P] {u u' : Fin N → Ω → ℝ × β}
    {σ H : Fin N → (Fin N → ℝ × β) → ℝ} (hM : ShockModel P u u')
    (hX : ShockStatHyp P u u' σ H) :
    ENNReal.ofReal |∫ ω, shockStat σ H (shockVec u ω) ∂P| ≤ gamma1E P u u' σ H := by
  classical
  by_cases hΓ1 : Gamma1Int P u u' σ H
  · rw [gamma1E_eq_ofReal_gamma1 hΓ1]
    exact ENNReal.ofReal_le_ofReal (prop_stability_mean_of_integrable_Gamma1 hM hX hΓ1)
  · -- `Γ₁(X) = ∞`: some term is not integrable, so its lower integral is `∞`
    unfold Gamma1Int at hΓ1
    push Not at hΓ1
    obtain ⟨s, hs, hni⟩ := hΓ1
    have htop : ∫⁻ ω, ENNReal.ofReal |σ s (shockVec u ω) * (u s ω).1
        * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))| ∂P = ∞ := by
      by_contra h
      refine hni ⟨(measurable_gamma1_term hM hX s).aestronglyMeasurable, ?_⟩
      show ∫⁻ ω, ‖σ s (shockVec u ω) * (u s ω).1
        * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))‖ₑ ∂P < ∞
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact lt_top_iff_ne_top.2 h
    have : gamma1E P u u' σ H = ∞ := ENNReal.sum_eq_top.2 ⟨s, hs, htop⟩
    rw [this]
    exact le_top

/-- Proposition G.1, the two bounds: `|E[X]| ≤ Γ₁(X)` (extended-valued `Γ₁`, `gamma1E`; trivially
when `Γ₁(X) = ∞`) and `Var(X) ≤ Γ₂(X)/2`. The mean bound is `paper_prop_stability_mean`; the
variance bound is `paper_prop_stability_var` (Efron–Stein inequality, named input
`Assumed.EfronStein`). -/
theorem paper_prop_stability (hES : Assumed.EfronStein) [IsProbabilityMeasure P]
    {u u' : Fin N → Ω → ℝ × β} {σ H : Fin N → (Fin N → ℝ × β) → ℝ}
    (hM : ShockModel P u u') (hX : ShockStatHyp P u u' σ H) :
    ENNReal.ofReal |∫ ω, shockStat σ H (shockVec u ω) ∂P| ≤ gamma1E P u u' σ H ∧
    variance (fun ω => shockStat σ H (shockVec u ω)) P
      ≤ (1 / 2) * gamma2 P u u' (shockStat σ H) :=
  ⟨paper_prop_stability_mean hM hX, paper_prop_stability_var hES hM hX⟩

end ShockModelExt

/-- Proposition G.1, the `o_p(1)` consequence of the two bounds (Chebyshev's inequality): for a
sequence of shock models and statistics `X_n = ∑_s ε_s H_s`, if `Γ₁(X_n) → 0` in `[0, ∞]`
(extended-valued `gamma1E`) and `Γ₂(X_n) → 0`, then `X_n = o_p(1)`. No finiteness of `Γ₁(X_n)` is
assumed. Named input `Assumed.EfronStein`. -/
theorem paper_prop_stability_littleOP (hES : Assumed.EfronStein) [IsProbabilityMeasure P]
    {N : ℕ → ℕ} {β : ℕ → Type} [∀ n, MeasurableSpace (β n)]
    (u u' : ∀ n, Fin (N n) → Ω → ℝ × β n)
    (σ H : ∀ n, Fin (N n) → (Fin (N n) → ℝ × β n) → ℝ)
    (hM : ∀ n, ShockModel P (u n) (u' n)) (hX : ∀ n, ShockStatHyp P (u n) (u' n) (σ n) (H n))
    (h1 : Tendsto (fun n => gamma1E P (u n) (u' n) (σ n) (H n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => gamma2 P (u n) (u' n) (shockStat (σ n) (H n))) atTop (𝓝 0)) :
    LittleOP P (fun n ω => shockStat (σ n) (H n) (shockVec (u n) ω)) := by
  have hmean : ∀ n, ENNReal.ofReal |∫ ω, shockStat (σ n) (H n) (shockVec (u n) ω) ∂P|
      ≤ gamma1E P (u n) (u' n) (σ n) (H n) := fun n =>
    paper_prop_stability_mean (hM n) (hX n)
  have hvar : ∀ n, variance (fun ω => shockStat (σ n) (H n) (shockVec (u n) ω)) P
      ≤ (1 / 2) * gamma2 P (u n) (u' n) (shockStat (σ n) (H n)) := fun n =>
    paper_prop_stability_var hES (hM n) (hX n)
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hev : ∀ᶠ n in atTop, gamma1E P (u n) (u' n) (σ n) (H n) < ENNReal.ofReal (δ / 2) :=
    h1 (Iio_mem_nhds (ENNReal.ofReal_pos.2 hδ2))
  have hlim : Tendsto (fun n => ENNReal.ofReal
      ((1 / 2) * gamma2 P (u n) (u' n) (shockStat (σ n) (H n)) / (δ / 2) ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((h2.const_mul (1 / 2)).div_const ((δ / 2) ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with n hn
  have h3 : |∫ ω, shockStat (σ n) (H n) (shockVec (u n) ω) ∂P| < δ / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff hδ2).1 ((hmean n).trans_lt hn)
  calc P {ω | δ ≤ |shockStat (σ n) (H n) (shockVec (u n) ω)|}
      ≤ P {ω | δ / 2 ≤ |shockStat (σ n) (H n) (shockVec (u n) ω)
          - ∫ ω', shockStat (σ n) (H n) (shockVec (u n) ω') ∂P|} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have h4 := abs_sub_abs_le_abs_sub (shockStat (σ n) (H n) (shockVec (u n) ω))
          (∫ ω', shockStat (σ n) (H n) (shockVec (u n) ω') ∂P)
        linarith
    _ ≤ ENNReal.ofReal (variance (fun ω => shockStat (σ n) (H n) (shockVec (u n) ω)) P
          / (δ / 2) ^ 2) := meas_ge_le_variance_div_sq (hX n).memLp hδ2
    _ ≤ ENNReal.ofReal ((1 / 2) * gamma2 P (u n) (u' n) (shockStat (σ n) (H n))
          / (δ / 2) ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar n) (by positivity))

/-- Proposition G.1, last sentence: in the product-shock model, if `X₁`, `X₂`, `X₃` of (G.1) are
shock statistics `∑_s ε_s H_s` for the representations `H1`, `H2`, `H3`, and `Γ₁`
(extended-valued, `gamma1E`) and `Γ₂` vanish for all three, then `X₁, X₂, X₃, Ξ = o_p(1)`, and
the conclusions of Theorem G.1 hold under its remaining hypotheses: the identity (G.2) with `Ξ`
absorbed into the `o_p(1)` term, part (i) and part (ii). No finiteness of `Γ₁` is assumed. Named
input `Assumed.EfronStein`. -/
theorem paper_prop_stability_feedback (hES : Assumed.EfronStein) [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    {N : ℕ → ℕ} {β : ℕ → Type} [∀ n, MeasurableSpace (β n)]
    (u u' : ∀ n, Fin (N n) → Ω → ℝ × β n)
    (σ H1 H2 H3 : ∀ n, Fin (N n) → (Fin (N n) → ℝ × β n) → ℝ)
    (hM : ∀ n, ShockModel P (u n) (u' n))
    (hX1 : ∀ n ω, feedbackX1 (E n) (K n) ω = shockStat (σ n) (H1 n) (shockVec (u n) ω))
    (hX2 : ∀ n ω, feedbackX2 (E n) (K n) ω = shockStat (σ n) (H2 n) (shockVec (u n) ω))
    (hX3 : ∀ n ω, feedbackX3 (E n) (K n) ω = shockStat (σ n) (H3 n) (shockVec (u n) ω))
    (hS1 : ∀ n, ShockStatHyp P (u n) (u' n) (σ n) (H1 n))
    (hS2 : ∀ n, ShockStatHyp P (u n) (u' n) (σ n) (H2 n))
    (hS3 : ∀ n, ShockStatHyp P (u n) (u' n) (σ n) (H3 n))
    (hΓ1₁ : Tendsto (fun n => gamma1E P (u n) (u' n) (σ n) (H1 n)) atTop (𝓝 0))
    (hΓ2₁ : Tendsto (fun n => gamma2 P (u n) (u' n) (shockStat (σ n) (H1 n))) atTop (𝓝 0))
    (hΓ1₂ : Tendsto (fun n => gamma1E P (u n) (u' n) (σ n) (H2 n)) atTop (𝓝 0))
    (hΓ2₂ : Tendsto (fun n => gamma2 P (u n) (u' n) (shockStat (σ n) (H2 n))) atTop (𝓝 0))
    (hΓ1₃ : Tendsto (fun n => gamma1E P (u n) (u' n) (σ n) (H3 n)) atTop (𝓝 0))
    (hΓ2₃ : Tendsto (fun n => gamma2 P (u n) (u' n) (shockStat (σ n) (H3 n))) atTop (𝓝 0))
    -- the remaining hypotheses of Theorem G.1
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0)
    (ha : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a))
    (hB : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Bhat))
    (heAe : BigOP P (fun n ω =>
      quadForm ((E n).sampleK (K n) ω).A ((E n).sampleK (K n) ω).eIS)) :
    LittleOP P (fun n ω => feedbackX1 (E n) (K n) ω) ∧
    LittleOP P (fun n ω => feedbackX2 (E n) (K n) ω) ∧
    LittleOP P (fun n ω => feedbackX3 (E n) (K n) ω) ∧
    LittleOP P (fun n ω => feedbackXi (E n) (K n) ω) ∧
    LittleOP P (fun n ω => ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).mse
      + ((E n).sampleK (K n) ω).Nhat
      - (((E n).sampleK (K n) ω).a + ((E n).sampleK (K n) ω).q
        - ((E n).sampleK (K n) ω).Bhat)) ∧
    ((∀ n t ω, (E n).f t ω = 0) →
      LittleOP P (fun n ω => ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob)) ∧
    (∀ κ : ℕ → ℝ, (∀ n, 0 ≤ κ n) →
      LiminfGeInProb P
        (fun n ω => κ n * ((E n).sampleK (K n) ω).Lhat * ((E n).sampleK (K n) ω).a)
        (fun n ω => ((E n).sampleK (K n) ω).q) →
      LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
        (fun n ω => (((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob)
          / (1 + κ n * ((E n).sampleK (K n) ω).Lhat))) := by
  have o1 : LittleOP P (fun n ω => feedbackX1 (E n) (K n) ω) :=
    LittleOP.of_abs_le (paper_prop_stability_littleOP hES u u' σ H1 hM hS1 hΓ1₁ hΓ2₁)
      fun n ω => by rw [hX1]
  have o2 : LittleOP P (fun n ω => feedbackX2 (E n) (K n) ω) :=
    LittleOP.of_abs_le (paper_prop_stability_littleOP hES u u' σ H2 hM hS2 hΓ1₂ hΓ2₂)
      fun n ω => by rw [hX2]
  have o3 : LittleOP P (fun n ω => feedbackX3 (E n) (K n) ω) :=
    LittleOP.of_abs_le (paper_prop_stability_littleOP hES u u' σ H3 hM hS3 hΓ1₃ hΓ2₃)
      fun n ω => by rw [hX3]
  have oXi : LittleOP P (fun n ω => feedbackXi (E n) (K n) ω) :=
    LittleOP.of_abs_le (((o1.const_mul 2).sub o2).add (o3.const_mul 2)) fun n ω => by
      rw [feedbackXi_eq]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact le_rfl
  have hid := paper_thm_feedback_identity E K F C0 sigLow hm hA hC ha hB heAe
  refine ⟨o1, o2, o3, oXi, ?_, ?_, ?_⟩
  · refine LittleOP.of_abs_le (hid.add oXi) fun n ω => le_of_eq (congrArg abs ?_)
    simp only [Pi.add_apply]
    ring
  · intro hf
    exact paper_thm_feedback_i E K F C0 sigLow hm hA hC ha hB heAe hf o2
  · intro κ hκ hkappa
    refine paper_thm_feedback_ii E K F C0 sigLow hm hA hC ha hB heAe ?_ κ hκ hkappa
    exact LiminfGeInProb.of_littleOP_sub (LittleOP.of_abs_le oXi fun n ω => by simp)

end LimitsToLearning
