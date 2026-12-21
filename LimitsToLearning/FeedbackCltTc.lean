import LimitsToLearning.FeedbackClt
import LimitsToLearning.Merged

/-!
# Proposition G.3: the comparison of `f̂` with `f̂_⊥` for trace-class feedback

Proposition G.3 states the conclusions of Proposition G.2 under Assumption 9, for the
trace-class model (G.6) with `J = J_T` leading feedback directions. This file proves the
comparison of `f̂` with `f̂_⊥` (the display of Proposition G.2 and the `o_p(1)` differences
listed there, `FeedbackCltConclusion`): `paper_prop_feedback_clt_tc`. The conclusion of
Lemma I.1 for `f̂` is `paper_prop_feedback_clt_tc_mse` (FeedbackCltMse.lean).

`J : ℕ → ℕ` is the number `J_T` of leading feedback directions, with `J/√T → 0` and
`√T τ_J → 0` (fields of `AssFeedbackCltTc`). `UJ n` is any orthonormal `P × J_n` frame and
`τ_J` is computed from it as `(∑_j ‖(I − U_JU_J')φ_j‖²)^{1/2}`; for orthonormal eigenvectors of
`Ω` for `λ_1, …, λ_J`, as in the paper, this is `(∑_{i>J} λ_i)^{1/2}`.

Notation. At grid point `u`, `f̂_⊥` is `(E n).withK K_⊥` with
`K_⊥ ω = ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω` (ridge on `(I − U_JU_J')Z_t`),
and `f̂` is `(E n).withK K` with `K ω = ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω`
(ridge on the actual signals `S_t`; `Kfb` does not depend on the frame).

The clause of Assumption 9 that the conditions of case (a) of Theorem I.1 hold for `f̂_⊥` is not
a field of `AssFeedbackCltTc`; the theorems take it as the separate hypothesis `hperp`.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## Proof structure

As in the proof of Proposition G.3, write `𝖯(f̂) = MSE_OOS(f̂) − 𝓑̂ − σ_ε²(1 + 𝓛̂)`. The proof
splits `𝖯(f̂) − 𝖯(f̂_⊥)` at the forecast `f̂^J` of ridge regression on `S^J = Z + FΠ_J`
(weights `KJ = ((D n).frameJ (E n) (UJ n)).Kfb`):
* `feedbackCltTc_leading` (Steps 1–3, the leading directions): the comparison between `f̂_⊥`
  and `f̂^J`, from the exact identities of the proof of Proposition G.2 (FeedbackCltIdent.lean)
  applied to the frame of `S^J`, with the `J`-uniform bounds;
* `feedbackCltTc_discarded` (Steps 1 and 4, the discarded directions): the comparison between
  `f̂^J` and `f̂`, from Lemma G.2 with `ϖ = O_p(τ_J)`;
* `FeedbackCltConclusion.trans` chains the two. -/


/-- **Transitivity of the comparison.** As in the proof of Proposition G.3, where
`𝖯(f̂) − 𝖯(f̂^J)` and `𝖯(f̂^J) − 𝖯(f̂_⊥)` are `o_p(T^{−1/2})` and the differences listed in
Proposition G.2 are `o_p(1)` between `f̂` and `f̂^J` and between `f̂^J` and `f̂_⊥`: if the
conclusions hold between `E` and the weights `K₁`, and between `E.withK K₁` and `K₂`, they hold
between `E` and `K₂`. -/
theorem FeedbackCltConclusion.trans {P : Measure Ω} {E : ℕ → Experiment Ω}
    {K₁ K₂ : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {sigEps : ℝ}
    (h₁ : FeedbackCltConclusion P E K₁ sigEps)
    (h₂ : FeedbackCltConclusion P (fun n => (E n).withK (K₁ n)) K₂ sigEps) :
    FeedbackCltConclusion P E K₂ sigEps := by
  have e : ∀ {X Y : ℕ → Ω → ℝ}, LittleOP P X → X = Y → LittleOP P Y := fun h e => e ▸ h
  refine
    { pivot := e (h₁.pivot.add h₂.pivot) ?_
      Lhat := e (h₁.Lhat.add h₂.Lhat) ?_
      Bhat := e (h₁.Bhat.add h₂.Bhat) ?_
      sigV2 := e (h₁.sigV2.add h₂.sigV2) ?_
      sigI2 := e (h₁.sigI2.add h₂.sigI2) ?_
      Qhat := e (h₁.Qhat.add h₂.Qhat) ?_
      fGap := e (h₁.fGap.add h₂.fGap) ?_
      yfhat := e (h₁.yfhat.add h₂.yfhat) ?_ } <;>
  (funext n ω; simp only [Pi.add_apply, FeedbackCltTc.withK_withK, FeedbackCltTc.withK_T,
    FeedbackCltTc.withK_sample_fO, FeedbackCltTc.withK_sample_yO];
    (try dsimp only [Experiment.withK]);
    (try simp only [FeedbackCltTc.sample_fO', FeedbackCltTc.sample_yO']);
    (try dsimp only); ring)

/-- **Leading directions** (Steps 1–3 of the proof of Proposition G.3): the comparison between
`f̂_⊥` (ridge on `(I − U_JU_J')Z_t`) and `f̂^J` (ridge on `S^J = Z + FΠ_J`), from the exact
identities of the proof of Proposition G.2 for the frame `(D n).frameJ (E n) (UJ n)` (which
satisfies the lowrank structure, `general_frameJ_hyp_of_bounded_ratio`) and the `J`-uniform
bounds of Step 1. -/
theorem feedbackCltTc_leading {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι)
    (hperp : MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω) u) :
    FeedbackCltConclusion P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      (fun n ω => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) sigEps := by
  -- the core is stated with the `K_⊥` of `frameJ`, definitionally that of `frame`
  have hr := hperp.hratio
  have h := FeedbackCltLead.leading_core
    (FeedbackCltLead.leadRates_feedbackCltTc E D zg C sigLow sigEps J UJ hA u hr)
  exact h

set_option maxHeartbeats 1000000 in
/-- **Discarded directions** (Steps 1 and 4 of the proof of Proposition G.3): the comparison
between `f̂^J` and `f̂`, from Lemma G.2 with `(S♮, S♮_O) = (S^J, S^J_O)`,
`δ = K − K^J` and `ϖ = O_p(τ_J)`, so that every difference is `O_p(τ_J)` and the pivot
difference is `O_p(√T τ_J) = o_p(1)`. -/
theorem feedbackCltTc_discarded {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι)
    (_hperp : MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω) u) :
    FeedbackCltConclusion P
      (fun n => ((E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).withK
        (fun ω => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω))
      (fun n ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) sigEps := by
  have hpiv : LittleOP P (fun n ω => Real.sqrt ((E n).T : ℝ) *
      (((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
            (zg u n ω') ω') ω).Lhat)
        - (((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
            ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n)
            (zg u n ω') ω') ω).Lhat)))) := by
    refine LittleOP.congr_eventually ((FeedbackCltTc.disc_pivot_rest E D zg C sigLow sigEps J UJ
      hA u).add (FeedbackCltTc.disc_mart E D zg C sigLow sigEps J UJ hA u))
      (Eventually.of_forall fun n ω => ?_)
    simp only [Pi.add_apply]
    rw [← mul_add, sub_add_cancel]
  have hyf := FeedbackCltTc.disc_yfhat E D zg C sigLow sigEps J UJ hA u
  refine
    { pivot := ?_
      Lhat := ?_
      Bhat := ?_
      sigV2 := ?_
      sigI2 := ?_
      Qhat := ?_
      fGap := ?_
      yfhat := ?_ } <;>
  simp only [FeedbackCltTc.withK_withK, FeedbackCltTc.withK_T, FeedbackCltTc.sample_withK,
    Experiment.gvec]
  · exact hpiv
  · exact FeedbackCltTc.disc_Lhat E D zg C sigLow sigEps J UJ hA u
  · exact FeedbackCltTc.disc_Bhat E D zg C sigLow sigEps J UJ hA u
  · exact FeedbackCltTc.disc_sigV2 E D zg C sigLow sigEps J UJ hA u
  · exact FeedbackCltTc.disc_sigI2 E D zg C sigLow sigEps J UJ hA u
  · exact FeedbackCltTc.disc_Qhat E D zg C sigLow sigEps J UJ hA u
  · exact FeedbackCltTc.disc_fGap E D zg C sigLow sigEps J UJ hA u
  · simp only [FeedbackCltTc.sampleK_yO] at hyf ⊢
    exact hyf

/-- Proposition G.3, the conclusions of Proposition G.2 other than its last sentence (the display
and the `o_p(1)` differences): under Assumption 9 (`AssFeedbackCltTc`: the trace-class model
(G.6) with `φ̄ = sup_T ∑_j (1 + j)‖φ_j‖ < ∞`, `J_n/√T → 0`, `√T τ_{J_n} → 0`, the hypotheses
of Theorem G.3 and `P/T = O(1)` with `σ²_{t+1} = σ_ε²` and the third and fourth conditional
moments, and the rate conditions with the factor `√J`) and the conditions of case (a) of
Theorem I.1 for `f̂_⊥` at this penalty (`hperp`), at the grid penalty `zg u`, with `f̂_⊥`
computed for `J = J_n`: `FeedbackCltConclusion` for `f̂_⊥ = (E n).withK K_⊥` and `f̂`. As in
`paper_prop_feedback_clt`, the proof uses `hperp` only through `hperp.hratio`, for the upper
bound on `m/T` of Step 1 of the proof (used in `feedbackCltTc_leading`). -/
theorem paper_prop_feedback_clt_tc {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι)
    (hperp : MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω) u) :
    FeedbackCltConclusion P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      (fun n ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) sigEps :=
  @FeedbackCltConclusion.trans Ω mΩ P
    (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
    (fun n ω => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)
    (fun n ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) sigEps
    (feedbackCltTc_leading E D zg C sigLow sigEps δ Cmom J UJ hA u hperp)
    (feedbackCltTc_discarded E D zg C sigLow sigEps δ Cmom J UJ hA u hperp)

end LimitsToLearning
