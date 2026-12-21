import LimitsToLearning.FeedbackCltTc
import LimitsToLearning.MseCltVarying

/-!
# Propositions G.2 and G.3: the conclusion of Lemma I.1 for `f̂`

Assumptions 8 and 9 impose, for the last sentence of Proposition G.2 and its transfer by
Proposition G.3, the conditions of Lemma I.1 on `f̂_⊥`, with `𝓗_Z` in place of the signal path.
Lemma I.1 assumes that each coefficient array of (I.9) is, for every sample size, either
identically zero or nonzero almost surely, so the set of retained (nonzero) arrays may change with
the sample size. In Lean these conditions are `MseCltVarying.MseCltConditionsVar … SL SQ`, with
retained index sets `SL n`, `SQ n` depending on `n`.

* `paper_prop_feedback_clt_mse`: the last sentence of Proposition G.2 (the conclusion of
  Lemma I.1 for `f̂`), under Assumption 8;
* `paper_prop_feedback_clt_tc_mse`: the same conclusion under Assumption 9 (Proposition G.3).

Both proofs apply `paper_lem_MSE_CLT` to `f̂_⊥` and transfer its conclusion to `f̂` with the
comparisons of `paper_prop_feedback_clt` and `paper_prop_feedback_clt_tc`; they use the
conditions for `f̂_⊥` only through that lemma and the field `nondeg` (`σ_{MSE,⊥}` bounded away
from zero in probability).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Proposition G.2, last sentence: under Assumption 8 (the hypotheses of
`paper_prop_feedback_clt`) and the conditions of Lemma I.1 for `f̂_⊥`
(`hmse : MseCltVarying.MseCltConditionsVar`; the retained arrays `SL n`, `SQ n` may vary with
`n`), the conclusion of Lemma I.1 holds for `f̂`:
`(√T/σ_MSE){(MSE_OOS(f̂) − 𝓑̂)/(1 + 𝓛̂) − σ_ε²} ⇒ N(0, 1)`, all quantities computed from `f̂`.

Takes the martingale central limit theorem as the named input `Assumed.HallHeydeCor31`, with the
standing assumption `[StandardBorelSpace Ω]` under which conditional laws exist. The proof
applies `paper_lem_MSE_CLT` to `f̂_⊥` and transfers the conclusion with
`FeedbackCltAux.mse_clt_transfer`. -/
theorem paper_prop_feedback_clt_mse [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} {J : ℕ} (D : (n : ℕ) → LowRankDesign Ω (Pd n) J)
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (hA : AssFeedbackClt P E D zg C sigLow sigEps) (u : ι)
    (hperp : MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n)).Kperp (E n) (zg v n ω) ω) u)
    (SL : ℕ → Finset (Fin 2)) (SQ : ℕ → Finset (Fin 3))
    (hmse : MseCltVarying.MseCltConditionsVar P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom SL SQ) :
    TendstoInDistribution
      (fun n ω => Real.sqrt ((E n).T : ℝ)
          / ((E n).withK (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sigMSE sigEps ω
        * (((((E n).withK (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sample ω).mse
            - (((E n).withK (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sample ω).Bhat)
          / (1 + (((E n).withK (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sample ω).Lhat)
          - sigEps))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  classical
  have hfb := paper_prop_feedback_clt E D zg C sigLow sigEps δ Cmom hA u hperp
  have hclt := paper_lem_MSE_CLT hHH _ sigEps δ Cmom SL SQ hmse
  have hLh := hA.lowrank u
  -- `O_p(1)` of the `f̂_⊥` quantities (`T‖A_⊥‖_op = O_p(1)`, `𝓛̂_⊥`, `𝓑̂_⊥`, `T/m`)
  have hLp : BigOP P (fun n ω => (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sample ω).Lhat) :=
    BigOP.of_abs_le' hLh.Lperp fun _ _ => le_rfl
  have hBp : BigOP P (fun n ω => (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sample ω).Bhat) :=
    BigOP.of_abs_le' hLh.Bperp fun _ _ => le_rfl
  have hTA : BigOP P (fun n ω => (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).T : ℝ)
      * opNorm ((((E n).withK (fun ω' =>
        ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sample ω).A)) :=
    BigOP.of_abs_le' (hA.opAperp u) fun _ _ => le_rfl
  have hVp : BigOP P (fun n ω => ((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigV2 ω) :=
    BigOP.of_abs_le' (((BigOP.const' 2).mul hTA).mul hLp) fun n ω => by
      rw [abs_of_nonneg (FeedbackCltAux.sigV2_nonneg _ ω)]
      exact (FeedbackCltAux.sigV2_le _ ω).trans (le_abs_self _)
  have hIp : BigOP P (fun n ω => ((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigI2 ω) :=
    BigOP.of_abs_le' (((BigOP.const' 4).mul hTA).mul hBp) fun n ω => by
      rw [abs_of_nonneg (FeedbackCltAux.sigI2_nonneg _ ω)]
      exact (FeedbackCltAux.sigI2_le _ ω).trans (le_abs_self _)
  have hTm : BigOP P (fun n (_ : Ω) => (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).T : ℝ)
      / ((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).m) := by
    obtain ⟨c, hc, hev⟩ := hLh.ratio
    refine BigOP.of_bigO1 ⟨1 / c, hev.mono fun n hn => ?_⟩
    show |((E n).T : ℝ) / (E n).m| ≤ 1 / c
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    rcases Nat.eq_zero_or_pos (E n).T with h0 | h0
    · simp only [h0, Nat.cast_zero, zero_div]
      positivity
    · have hT : (0 : ℝ) < (E n).T := by exact_mod_cast h0
      have hm : 0 < ((E n).m : ℝ) / (E n).T := lt_of_lt_of_le hc hn
      have hm' : (0 : ℝ) < (E n).m := by
        rcases (Nat.cast_nonneg (E n).m : (0 : ℝ) ≤ (E n).m).eq_or_lt with h | h
        · rw [← h, zero_div] at hm; exact absurd hm (lt_irrefl 0)
        · exact h
      rw [div_le_div_iff₀ hm' hc, one_mul]
      rw [le_div_iff₀ hT] at hn
      linarith
  -- `𝒩_⊥ = σ²_{MSE,⊥}(1 + 𝓛̂_⊥)² = O_p(1)`
  have hNp : BigOP P (fun n ω =>
      2 * ((((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).T : ℝ)
        / ((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).m) * sigEps ^ 2
      + sigEps ^ 2 * ((E n).withK (fun ω' =>
          ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigV2 ω
      + sigEps * ((E n).withK (fun ω' =>
          ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigI2 ω
      + sigEps * ((E n).withK (fun ω' =>
          ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigIO2 sigEps ω) := by
    have h := ((((BigOP.const' (2 * sigEps ^ 2)).mul hTm).add
      ((BigOP.const' (sigEps ^ 2)).mul hVp)).add
      ((BigOP.const' sigEps).mul hIp)).add
      ((BigOP.const' (4 * sigEps)).mul (hTm.mul
        (hBp.add ((BigOP.const' sigEps).mul hLp))))
    refine BigOP.of_abs_le' h fun n ω => le_of_eq (congrArg abs ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Experiment.sigIO2]
    ring
  -- `σ_MSE − σ_{MSE,⊥} = o_p(1)` and `σ_{MSE,⊥} = O_p(1)`
  have hsig2 : LittleOP P (fun n ω =>
      (((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).withK
        (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sigMSE2 sigEps ω
      - ((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigMSE2
        sigEps ω) := by
    have hX := (((hfb.sigV2.const_mul (sigEps ^ 2)).add (hfb.sigI2.const_mul sigEps)).add
      (((hfb.Bhat.add (hfb.Lhat.const_mul sigEps)).mul_bigOP hTm).const_mul (4 * sigEps)))
    have hY := ((LittleOP.abs' hfb.Lhat).mul_bigOP hNp.abs).const_mul 2
    refine LittleOP.of_abs_le ((LittleOP.abs' hX).add hY) fun n ω =>
      (FeedbackCltAux.sigMSE2_sub_le _ _ sigEps ω).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    simp only [Pi.add_apply, Pi.mul_apply]
    ring_nf
  have hsig : LittleOP P (fun n ω =>
      (((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).withK
        (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sigMSE sigEps ω
      - ((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigMSE
        sigEps ω) :=
    LittleOP.sqrt_sub (X := fun n ω =>
      (((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).withK
        (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')).sigMSE2 sigEps ω)
      (Y := fun n ω =>
        ((E n).withK (fun ω' => ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigMSE2
          sigEps ω) hsig2
  have hspB : BigOP P (fun n ω => ((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sigMSE sigEps ω) := by
    refine BigOP.of_abs_le' hNp.abs.sqrt fun n ω => ?_
    simp only [Experiment.sigMSE]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hL0 := (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sample ω).Lhat_nonneg
    show _ / _ ≤ _
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (1 + (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).sample ω).Lhat) ^ 2 := by nlinarith
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  -- measurability
  have hKfm : ∀ n i j, Measurable (fun ω => ((D n).frame (E n)).Kfb (E n) (zg u n ω) ω i j) :=
    fun n i j => CaseBAux.measurable_ridgeKernel (fun t ω => (D n).sig (E n) t ω)
      (fun t k => FeedbackCltAux.measurable_lowrank_sig (D n) (hLh.innov n) (hLh.Z_meas n)
        (hLh.c_meas n) t k) (((hLh.z_meas n)).mono (hLh.innov n).H_le le_rfl) _ _ i j
  have hKpm : ∀ n i j, Measurable (fun ω => ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω i j) :=
    fun n i j => CaseBAux.measurable_ridgeKernel (fun t ω => ((D n).frame (E n)).Zperp t ω)
      (fun t k => by
        simp only [FeedbackFrame.Zperp, LowRankDesign.frame, Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun l _ =>
          (((hLh.Z_meas n t l).mono (hLh.innov n).H_le le_rfl)).const_mul _)
      (((hLh.z_meas n)).mono (hLh.innov n).H_le le_rfl) _ _ i j
  have hfm : ∀ n t, Measurable ((E n).f t) := fun n t =>
    ((hLh.innov n).f_meas t).mono (hLh.innov n).H_le le_rfl
  have hem : ∀ n t, Measurable ((E n).eps t) := fun n t => (hLh.innov n).eps_meas t
  have hSf := fun n => FeedbackCltAux.measurable_stats (((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')).withK
      (fun ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω')) (hKfm n) (hfm n) (hem n) sigEps
  have hSp := fun n => FeedbackCltAux.measurable_stats ((E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω')) (hKpm n) (hfm n) (hem n) sigEps
  refine FeedbackCltAux.mse_clt_transfer (fun n => (E n).withK (fun ω' =>
      ((D n).frame (E n)).Kperp (E n) (zg u n ω') ω'))
    (fun n ω => ((D n).frame (E n)).Kfb (E n) (zg u n ω) ω) sigEps hclt hmse.nondeg hspB hsig hLp
    hfb (fun n => ?_) (fun n => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hSf n
    exact ((measurable_const.div h1).mul (((h2.sub h3).div (measurable_const.add h4)).sub
      measurable_const)).aemeasurable
  · obtain ⟨h1, -, -, h4⟩ := hSf n
    obtain ⟨g1, -, -, g4⟩ := hSp n
    exact ((g1.mul (measurable_const.add g4)).div (h1.mul (measurable_const.add h4))).aemeasurable

set_option maxHeartbeats 1000000 in
/-- Proposition G.3, the last sentence of Proposition G.2 carried over: under Assumption 9 (the
hypotheses of `paper_prop_feedback_clt_tc`) and the conditions of Lemma I.1 for `f̂_⊥`
(`hmse : MseCltVarying.MseCltConditionsVar`; the retained arrays may vary with `n`),
`(√T/σ_MSE){(MSE_OOS(f̂) − 𝓑̂)/(1 + 𝓛̂) − σ_ε²} ⇒ N(0, 1)` for `f̂`, with `f̂_⊥` computed
for `J = J_n`.

Same named input (`Assumed.HallHeydeCor31`) and standing `[StandardBorelSpace Ω]` as
`paper_prop_feedback_clt_mse`. The proof applies `paper_lem_MSE_CLT` to `f̂_⊥` and transfers the
conclusion with `FeedbackCltTc.mseClt_of_feedbackCltConclusion`. -/
theorem paper_prop_feedback_clt_tc_mse [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι)
    (hperp : MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω) u)
    (SL : ℕ → Finset (Fin 2)) (SQ : ℕ → Finset (Fin 3))
    (hmse : MseCltVarying.MseCltConditionsVar P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom SL SQ) :
    TendstoInDistribution
      (fun n ω => Real.sqrt ((E n).T : ℝ)
          / ((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sigMSE
            sigEps ω
        * (((((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sample
              ω).mse
            - (((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sample
              ω).Bhat)
          / (1 + (((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sample
              ω).Lhat)
          - sigEps))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hG := hA.general u
  have hTm : BigO1 (fun n => ((E n).T : ℝ) / (E n).m) := by
    obtain ⟨c, C', -, hev⟩ := hperp.hratio
    exact ⟨C', hev.mono fun n hn => by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]; exact hn.2⟩
  have hYm : ∀ n, AEMeasurable (fun ω => Real.sqrt (((E n).withK (fun ω =>
      ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).T : ℝ)
      / (((E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).withK
        (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)).sigMSE sigEps ω
      * ((((((E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).withK
        (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)).sample ω).mse
        - ((((E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).withK
        (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)).sample ω).Bhat)
        / (1 + ((((E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).withK
        (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)).sample ω).Lhat) - sigEps)) P := by
    intro n
    have hHle : (E n).H ≤ mΩ := (hG.innov n).H_le
    have hsig : ∀ t i, Measurable fun ω => (D n).sig (E n) t ω i := by
      intro t i
      simp only [GeneralDesign.sig, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact ((hG.Z_meas n t i).mono hHle le_rfl).add
        (Finset.measurable_sum _ fun j _ => ((hG.innov n).eps_meas _).mul_const _)
    have hK : FeedbackCltTc.MeasMat mΩ
        (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) :=
      FeedbackCltTc.MeasMat.ridgeKernel (Sg := fun ω t => (D n).sig (E n) t ω) (E n).T (E n).m
        hsig ((hG.z_meas n).mono hHle le_rfl)
    exact (FeedbackCltTc.measurable_mseStat (((E n).withK (fun ω =>
      ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω)).withK
        (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)) hK
      (fun t => ((hG.innov n).f_meas t).mono hHle le_rfl) (hG.innov n).eps_meas
      sigEps).aemeasurable
  have key := FeedbackCltTc.mseClt_of_feedbackCltConclusion
    (E := fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
    (Kf := fun n ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)
    (paper_lem_MSE_CLT hHH _ sigEps δ Cmom SL SQ hmse) hmse.nondeg hTm
    (paper_prop_feedback_clt_tc E D zg C sigLow sigEps δ Cmom J UJ hA u hperp) hYm
  simp only [FeedbackCltTc.withK_withK, FeedbackCltTc.withK_T] at key
  exact key

end LimitsToLearning
