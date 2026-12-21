import LimitsToLearning.ConfidenceBound

/-!
# Interfaces between Propositions G.2–G.3 and case (b) of Theorem I.1

Definitions only.

* `FeedbackCltConclusion P E Kf sigEps`: the conclusions of Proposition G.2 and
  Proposition G.3 that compare `f̂` with `f̂_⊥`, at one penalty, for a sequence of experiments
  `E n` whose weights `(E n).K` are the comparison weights `K_⊥` (`f̂_⊥`), and actual weights
  `Kf n` (`f̂`, the experiment `(E n).withK (Kf n)`). Concluded by `paper_prop_feedback_clt`
  (FeedbackClt.lean) and `paper_prop_feedback_clt_tc` (FeedbackCltTc.lean); used in
  MainCaseB.lean.
* `CaseBPivotalFacts P E sigEps Kg`: the three facts established inside the proof of
  Theorem I.1(b) that Lemma G.3(ii) uses: the limsup bound of Theorem I.2 with `σ_{R²}`,
  Assumption 11 (`σ_{R²}` bounded away from zero), and `σ̂_{R²} ≥ σ_{R²} − o_p(1)`.
  Established by `main_th_case_b_facts` (MainCaseB.lean); used by
  `lem_penalty_feedback_ii_of_facts` (PenaltyFeedback.lean).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The conclusions of Proposition G.2 that compare `f̂` with `f̂_⊥`, at one penalty, with `E n`
the experiment of `f̂_⊥` (`(E n).K = K_⊥`) and `(E n).withK (Kf n)` that of `f̂` (same
`T, T_OOS, 𝓗_Z, f, ε, σ²`).
With `𝖯(f̂) = MSE_OOS(f̂) − B̂(f̂) − σ_ε²(1 + L̂(f̂))` (`sigEps = σ_ε²`):
* `pivot`: `𝖯(f̂) − 𝖯(f̂_⊥) = o_p(T^{−1/2})`, as `√T(𝖯(f̂) − 𝖯(f̂_⊥)) = o_p(1)`;
* the other fields: the differences of `L̂`, `B̂`, `σ_V²`, `σ_I²`, `T T_OOS⁻²‖q̂_OOS‖²` (`Qhat`),
  `E_OOS[f(f − f̂^s)]` and `E_OOS[y f̂]` between `f̂` and `f̂_⊥` are `o_p(1)`. -/
structure FeedbackCltConclusion (P : Measure Ω) (E : ℕ → Experiment Ω)
    (Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps : ℝ) : Prop where
  pivot : LittleOP P (fun n ω => Real.sqrt ((E n).T : ℝ)
    * ((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat
        - sigEps * (1 + (((E n).withK (Kf n)).sample ω).Lhat)
      - (((E n).sample ω).mse - ((E n).sample ω).Bhat - sigEps * (1 + ((E n).sample ω).Lhat))))
  Lhat : LittleOP P (fun n ω =>
    (((E n).withK (Kf n)).sample ω).Lhat - ((E n).sample ω).Lhat)
  Bhat : LittleOP P (fun n ω =>
    (((E n).withK (Kf n)).sample ω).Bhat - ((E n).sample ω).Bhat)
  sigV2 : LittleOP P (fun n ω => ((E n).withK (Kf n)).sigV2 ω - (E n).sigV2 ω)
  sigI2 : LittleOP P (fun n ω => ((E n).withK (Kf n)).sigI2 ω - (E n).sigI2 ω)
  Qhat : LittleOP P (fun n ω => ((E n).withK (Kf n)).Qhat ω - (E n).Qhat ω)
  fGap : LittleOP P (fun n ω =>
    avgO (fun t => ((E n).sample ω).fO t * ((E n).withK (Kf n)).gvec ω t)
      - avgO (fun t => ((E n).sample ω).fO t * (E n).gvec ω t))
  yfhat : LittleOP P (fun n ω =>
    avgO (fun t => ((E n).sample ω).yO t * (((E n).withK (Kf n)).sample ω).fhat t)
      - avgO (fun t => ((E n).sample ω).yO t * ((E n).sample ω).fhat t))

/-- Facts established in the proof of case (b) of Theorem I.1 and used by Lemma G.3(ii),
for a sequence of experiments `E n` whose weights
`(E n).K` are the actual case-(b) forecast weights at the reporting penalty (`(E n).H = 𝓗_Z`),
with the penalty grid `Kg n u` (`u : ι`) of the pivotal estimator:
* `limsup_sig`: for every `α ≤ 0`, `limsup P(√T_OOS (R̃²_* − R̂²_LB)/σ_{R²} < α) ≤ Φ(α)`;
* `nondeg`: `σ_{R²}` is bounded away from zero in probability (Assumption 11 for `f̂`);
* `close`: `σ̂_{R²} ≥ σ_{R²} − o_p(1)` (`LiminfGeInProb`).
These are exactly the inputs of `limsup_hat_le` (Pivotal.lean). -/
structure CaseBPivotalFacts (P : Measure Ω) (E : ℕ → Experiment Ω) (sigEps : ℝ) {ι : Type}
    (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) : Prop where
  limsup_sig : ∀ α : ℝ, α ≤ 0 →
    limsup (fun n => P {ω | Real.sqrt ((E n).m : ℝ)
        * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB) / (E n).sigR2 sigEps ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)
  nondeg : AwayFromZeroInProb P (fun n ω => (E n).sigR2 sigEps ω)
  close : LiminfGeInProb P (fun n ω => (E n).sigHat (Kg n) ω) (fun n ω => (E n).sigR2 sigEps ω)

end LimitsToLearning
