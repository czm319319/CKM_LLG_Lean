import LimitsToLearning.FeedbackCltLead
import LimitsToLearning.CaseB
import LimitsToLearning.Merged

/-!
# Proposition G.2: the comparison of `f̂` with `f̂_⊥` for low-rank feedback

This file proves, at one penalty `zg u` of the grid, the conclusions of Proposition G.2 other
than its last sentence (the display and the `o_p(1)` differences, `FeedbackCltConclusion`):
`paper_prop_feedback_clt`. They follow from the `J`-uniform leading-direction core
`FeedbackCltLead.leading_core` with the rates `FeedbackCltLead.leadRates_feedbackClt`; the exact
identities of the proof are in FeedbackCltIdent.lean. The file also proves the generic transfer
`FeedbackCltAux.mse_clt_transfer` of the conclusion of Lemma I.1 from `f̂_⊥` to `f̂`, used for
the last sentence of Proposition G.2 (`paper_prop_feedback_clt_mse`, FeedbackCltMse.lean).

Notation. For the lowrank design `D n` at grid point `u`, `f̂_⊥` is the experiment
`(E n).withK K_⊥` with `K_⊥ ω = ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω` (ridge on
`(I − UU')Z_t`, which equals ridge on `(I − UU')S_t` since `U'U = I`), and `f̂` is
`(E n).withK K` with `K ω = ((D n).frame (E n)).Kfb (E n) (zg u n ω) ω` (ridge on `S_t`). As in
the paper, `f̂_⊥` uses the same penalty as `f̂`.

The clause of Assumption 8 that the conditions of case (a) of Theorem I.1 hold for `f̂_⊥`, with
`𝓗_Z` in place of the signal path, is not a field of `AssFeedbackClt`; the theorems take it as
the separate hypothesis `hperp : MainCaseAConditions …` for `f̂_⊥` at the penalty considered
(with the grid of `K_⊥` weights and `(E n).H = 𝓗_Z`).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ### Transfer of the conclusion of Lemma I.1 from `f̂_⊥` to `f̂` -/

namespace FeedbackCltAux

section MseClaim

variable {P : Measure Ω}

/-- `X = o_p(1)` if `|X| ≤ |Y|` on events `G_n` with `P(G_nᶜ) → 0` and `Y = o_p(1)`. -/
theorem littleOP_of_le_on {X Y : ℕ → Ω → ℝ} (G : ℕ → Set Ω)
    (hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0)) (hY : LittleOP P Y)
    (h : ∀ n, ∀ ω ∈ G n, |X n ω| ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  have h2 := (hY ε hε).add hG
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hω' : ω ∈ G n
  · left
    exact le_trans (show ε ≤ |X n ω| from hω) (h n ω hω')
  · right
    exact hω'

/-- `o_p(1)` gives convergence in measure to `0`. -/
theorem tendstoInMeasure_of_littleOP {X : ℕ → Ω → ℝ} {c : ℝ} (h : LittleOP P (fun n ω => X n ω - c)) :
    TendstoInMeasure P X atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  congr 1

/-- `|1/(1+a)² − 1/(1+b)²| ≤ 2|a − b|` for `a, b ≥ 0`. -/
theorem abs_inv_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |1 / (1 + a) ^ 2 - 1 / (1 + b) ^ 2| ≤ 2 * |a - b| := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  have hd : 0 < (1 + a) ^ 2 * (1 + b) ^ 2 := mul_pos (pow_pos h1 2) (pow_pos h2 2)
  have key : 1 / (1 + a) ^ 2 - 1 / (1 + b) ^ 2
      = (b - a) * (2 + a + b) / ((1 + a) ^ 2 * (1 + b) ^ 2) := by
    field_simp
    ring
  rw [key, abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by linarith : (0 : ℝ) < 2 + a + b),
    abs_sub_comm, div_le_iff₀ hd]
  have hab : 0 ≤ |a - b| := abs_nonneg _
  have k : 2 + a + b ≤ 2 * ((1 + a) ^ 2 * (1 + b) ^ 2) := by nlinarith [mul_nonneg ha hb]
  nlinarith

/-- **Generic transfer of the conclusion of Lemma I.1** (last sentence of the proof of
Proposition G.2): if the Lemma I.1 statistic `Z_⊥` of `E_⊥`
tends to `N(0, 1)`, `σ_{MSE,⊥}` is bounded away from zero, `σ_MSE − σ_{MSE,⊥}` and the fields
of `FeedbackCltConclusion` are `o_p(1)`, `σ_{MSE,⊥}` and `𝓛̂_⊥` are `O_p(1)`, then the
statistic `Z` of `E_⊥.withK K` tends to `N(0, 1)` (Slutsky). The statistic `Z` and the ratio
`σ_{MSE,⊥}(1 + 𝓛̂_⊥)/(σ_MSE(1 + 𝓛̂))` are assumed a.e.-measurable. -/
theorem mse_clt_transfer [IsProbabilityMeasure P] (Ep : ℕ → Experiment Ω)
    (Kf : (n : ℕ) → Ω → Matrix (Fin (Ep n).m) (Fin (Ep n).T) ℝ) (sigEps : ℝ)
    (hclt : TendstoInDistribution
      (fun n ω => Real.sqrt ((Ep n).T : ℝ) / (Ep n).sigMSE sigEps ω
        * ((((Ep n).sample ω).mse - ((Ep n).sample ω).Bhat) / (1 + ((Ep n).sample ω).Lhat)
          - sigEps))
      atTop id (fun _ => P) (gaussianReal 0 1))
    (hnd : AwayFromZeroInProb P (fun n ω => (Ep n).sigMSE sigEps ω))
    (hspB : BigOP P (fun n ω => (Ep n).sigMSE sigEps ω))
    (hsig : LittleOP P (fun n ω =>
      ((Ep n).withK (Kf n)).sigMSE sigEps ω - (Ep n).sigMSE sigEps ω))
    (hLp : BigOP P (fun n ω => ((Ep n).sample ω).Lhat))
    (hfb : FeedbackCltConclusion P Ep Kf sigEps)
    (hmZ : ∀ n, AEMeasurable (fun ω => Real.sqrt ((Ep n).T : ℝ)
        / ((Ep n).withK (Kf n)).sigMSE sigEps ω
        * (((((Ep n).withK (Kf n)).sample ω).mse - (((Ep n).withK (Kf n)).sample ω).Bhat)
          / (1 + (((Ep n).withK (Kf n)).sample ω).Lhat) - sigEps)) P)
    (hmr : ∀ n, AEMeasurable (fun ω => (Ep n).sigMSE sigEps ω * (1 + ((Ep n).sample ω).Lhat)
        / (((Ep n).withK (Kf n)).sigMSE sigEps ω * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat)))
        P) :
    TendstoInDistribution
      (fun n ω => Real.sqrt ((Ep n).T : ℝ) / ((Ep n).withK (Kf n)).sigMSE sigEps ω
        * (((((Ep n).withK (Kf n)).sample ω).mse - (((Ep n).withK (Kf n)).sample ω).Bhat)
          / (1 + (((Ep n).withK (Kf n)).sample ω).Lhat) - sigEps))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  obtain ⟨c, hc, hlim⟩ := hnd
  -- the good events `{σ_⊥ ≥ c, |σ − σ_⊥| < c/2}`
  have hGc : Tendsto (fun n => P ({ω | c ≤ (Ep n).sigMSE sigEps ω}
      ∩ {ω | |((Ep n).withK (Kf n)).sigMSE sigEps ω - (Ep n).sigMSE sigEps ω| < c / 2})ᶜ)
      atTop (𝓝 0) := by
    have h2 := hlim.add (hsig (c / 2) (half_pos hc))
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_le,
      not_lt] at hω
    simpa only [Set.mem_union, Set.mem_ofPred_eq] using hω
  have hpos : ∀ n ω, c ≤ (Ep n).sigMSE sigEps ω →
      |((Ep n).withK (Kf n)).sigMSE sigEps ω - (Ep n).sigMSE sigEps ω| < c / 2 →
      c / 2 < ((Ep n).withK (Kf n)).sigMSE sigEps ω := by
    intro n ω h1 h2
    have := (abs_lt.mp h2).1
    linarith
  have hsfB : BigOP P (fun n ω => ((Ep n).withK (Kf n)).sigMSE sigEps ω) :=
    BigOP.of_abs_le' (hsig.bigOP.add hspB) fun n ω => by
      simp only [Pi.add_apply, sub_add_cancel, le_refl]
  -- `r → 1`
  have hr : LittleOP P (fun n ω => (Ep n).sigMSE sigEps ω * (1 + ((Ep n).sample ω).Lhat)
      / (((Ep n).withK (Kf n)).sigMSE sigEps ω * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat))
      - 1) := by
    have hY : LittleOP P (fun n ω => 2 / c * (((Ep n).sigMSE sigEps ω
        - ((Ep n).withK (Kf n)).sigMSE sigEps ω) * (1 + ((Ep n).sample ω).Lhat)
        + ((Ep n).withK (Kf n)).sigMSE sigEps ω
          * (((Ep n).sample ω).Lhat - (((Ep n).withK (Kf n)).sample ω).Lhat))) := by
      refine LittleOP.const_mul _ ?_
      refine LittleOP.of_abs_le ((hsig.neg.mul_bigOP ((BigOP.const' 1).add hLp)).add
        (hfb.Lhat.neg.mul_bigOP hsfB)) fun n ω => le_of_eq (congrArg abs ?_)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
      ring
    refine littleOP_of_le_on _ hGc hY fun n ω hω => ?_
    obtain ⟨h1, h2⟩ := hω
    have hsf := hpos n ω h1 h2
    have hLf : 1 ≤ 1 + (((Ep n).withK (Kf n)).sample ω).Lhat := by
      linarith [(((Ep n).withK (Kf n)).sample ω).Lhat_nonneg]
    have hden : c / 2 ≤ ((Ep n).withK (Kf n)).sigMSE sigEps ω
        * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat) := by nlinarith
    have hden0 : 0 < ((Ep n).withK (Kf n)).sigMSE sigEps ω
        * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat) := by linarith
    rw [div_sub_one hden0.ne', abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
    have e : (Ep n).sigMSE sigEps ω * (1 + ((Ep n).sample ω).Lhat)
        - ((Ep n).withK (Kf n)).sigMSE sigEps ω * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat)
        = ((Ep n).sigMSE sigEps ω - ((Ep n).withK (Kf n)).sigMSE sigEps ω)
            * (1 + ((Ep n).sample ω).Lhat)
          + ((Ep n).withK (Kf n)).sigMSE sigEps ω
            * (((Ep n).sample ω).Lhat - (((Ep n).withK (Kf n)).sample ω).Lhat) := by ring
    rw [e, abs_mul (2 / c), abs_of_pos (by positivity : (0 : ℝ) < 2 / c)]
    have hc2 : 2 / c * (c / 2) = 1 := by field_simp
    have ha := abs_nonneg (((Ep n).sigMSE sigEps ω - ((Ep n).withK (Kf n)).sigMSE sigEps ω)
            * (1 + ((Ep n).sample ω).Lhat)
          + ((Ep n).withK (Kf n)).sigMSE sigEps ω
            * (((Ep n).sample ω).Lhat - (((Ep n).withK (Kf n)).sample ω).Lhat))
    calc _ = 2 / c * |((Ep n).sigMSE sigEps ω - ((Ep n).withK (Kf n)).sigMSE sigEps ω)
            * (1 + ((Ep n).sample ω).Lhat)
          + ((Ep n).withK (Kf n)).sigMSE sigEps ω
            * (((Ep n).sample ω).Lhat - (((Ep n).withK (Kf n)).sample ω).Lhat)| * (c / 2) := by
          rw [mul_right_comm, hc2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  -- the remainder `Z − r Z_⊥ = √T(𝖯 − 𝖯_⊥)/(σ(1 + 𝓛̂))` on the good events
  have hR : LittleOP P (fun n ω =>
      Real.sqrt ((Ep n).T : ℝ) / ((Ep n).withK (Kf n)).sigMSE sigEps ω
        * (((((Ep n).withK (Kf n)).sample ω).mse - (((Ep n).withK (Kf n)).sample ω).Bhat)
          / (1 + (((Ep n).withK (Kf n)).sample ω).Lhat) - sigEps)
      - (Ep n).sigMSE sigEps ω * (1 + ((Ep n).sample ω).Lhat)
        / (((Ep n).withK (Kf n)).sigMSE sigEps ω * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat))
        * (Real.sqrt ((Ep n).T : ℝ) / (Ep n).sigMSE sigEps ω
          * ((((Ep n).sample ω).mse - ((Ep n).sample ω).Bhat) / (1 + ((Ep n).sample ω).Lhat)
            - sigEps))) := by
    refine littleOP_of_le_on _ hGc (hfb.pivot.const_mul (2 / c)) fun n ω hω => ?_
    obtain ⟨h1, h2⟩ := hω
    have hsf := hpos n ω h1 h2
    have hsp : 0 < (Ep n).sigMSE sigEps ω := lt_of_lt_of_le hc h1
    have hLf : 1 ≤ 1 + (((Ep n).withK (Kf n)).sample ω).Lhat := by
      linarith [(((Ep n).withK (Kf n)).sample ω).Lhat_nonneg]
    have hLp1 : 1 ≤ 1 + ((Ep n).sample ω).Lhat := by
      linarith [((Ep n).sample ω).Lhat_nonneg]
    set s1 := ((Ep n).withK (Kf n)).sigMSE sigEps ω
    set s0 := (Ep n).sigMSE sigEps ω
    set L1 := (((Ep n).withK (Kf n)).sample ω).Lhat
    set L0 := ((Ep n).sample ω).Lhat
    set M1 := (((Ep n).withK (Kf n)).sample ω).mse
    set M0 := ((Ep n).sample ω).mse
    set B1 := (((Ep n).withK (Kf n)).sample ω).Bhat
    set B0 := ((Ep n).sample ω).Bhat
    set a := Real.sqrt ((Ep n).T : ℝ)
    have hs1 : 0 < s1 := by linarith
    have e : a / s1 * ((M1 - B1) / (1 + L1) - sigEps)
        - s0 * (1 + L0) / (s1 * (1 + L1)) * (a / s0 * ((M0 - B0) / (1 + L0) - sigEps))
        = a * (M1 - B1 - sigEps * (1 + L1) - (M0 - B0 - sigEps * (1 + L0))) / (s1 * (1 + L1)) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < s1 * (1 + L1)), abs_mul (2 / c),
      abs_of_pos (by positivity : (0 : ℝ) < 2 / c), div_le_iff₀ (by positivity)]
    have hden : c / 2 ≤ s1 * (1 + L1) := by nlinarith
    have hc2 : 2 / c * (c / 2) = 1 := by field_simp
    have ha := abs_nonneg (a * (M1 - B1 - sigEps * (1 + L1) - (M0 - B0 - sigEps * (1 + L0))))
    calc _ = 2 / c * |a * (M1 - B1 - sigEps * (1 + L1) - (M0 - B0 - sigEps * (1 + L0)))|
          * (c / 2) := by rw [mul_right_comm, hc2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  -- Slutsky
  have h1 := TendstoInDistribution.mul_of_tendstoInMeasure_one hclt
    (tendstoInMeasure_of_littleOP hr) hmr
  have hRm : TendstoInMeasure P (fun n ω =>
      Real.sqrt ((Ep n).T : ℝ) / ((Ep n).withK (Kf n)).sigMSE sigEps ω
        * (((((Ep n).withK (Kf n)).sample ω).mse - (((Ep n).withK (Kf n)).sample ω).Bhat)
          / (1 + (((Ep n).withK (Kf n)).sample ω).Lhat) - sigEps)
      - (Ep n).sigMSE sigEps ω * (1 + ((Ep n).sample ω).Lhat)
        / (((Ep n).withK (Kf n)).sigMSE sigEps ω * (1 + (((Ep n).withK (Kf n)).sample ω).Lhat))
        * (Real.sqrt ((Ep n).T : ℝ) / (Ep n).sigMSE sigEps ω
          * ((((Ep n).sample ω).mse - ((Ep n).sample ω).Bhat) / (1 + ((Ep n).sample ω).Lhat)
            - sigEps))) atTop (fun _ => 0) :=
    tendstoInMeasure_of_littleOP (by simpa only [sub_zero] using hR)
  have h2 := h1.add_of_tendstoInMeasure_const hRm fun n => by
    exact (hmZ n).sub ((hmr n).mul (hclt.forall_aemeasurable n))
  refine h2.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · simp

/-- The experiment `E` with `𝓗` replaced by the ambient σ-field (to apply the measurability
lemmas `Experiment.measurable_Lhat`, `Experiment.measurable_Bhat`, `Experiment.measurable_gvec`
to weights that are measurable but not `𝓗`-measurable). -/
def topH (E : Experiment Ω) : Experiment Ω := { E with H := mΩ }

/-- Measurability of `σ_MSE`, `MSE_OOS`, `𝓑̂`, `𝓛̂` for measurable weights. -/
theorem measurable_stats (E : Experiment Ω) (hK : ∀ i j, Measurable (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable (E.f t)) (he : ∀ t, Measurable (E.eps t)) (σ : ℝ) :
    Measurable (fun ω => E.sigMSE σ ω) ∧ Measurable (fun ω => (E.sample ω).mse)
      ∧ Measurable (fun ω => (E.sample ω).Bhat) ∧ Measurable (fun ω => (E.sample ω).Lhat) := by
  have hL : Measurable (fun ω => (E.sample ω).Lhat) := (topH E).measurable_Lhat hK
  have hB : Measurable (fun ω => (E.sample ω).Bhat) := (topH E).measurable_Bhat hK hf
  have hg : ∀ t, Measurable (fun ω => E.gvec ω t) := (topH E).measurable_gvec hK hf
  refine ⟨?_, ?_, hB, hL⟩
  · unfold Experiment.sigMSE Experiment.sigMSE2 Experiment.sigV2 Experiment.sigI2
      Experiment.sigIO2
    refine Measurable.sqrt (Measurable.div ?_ ((measurable_const.add hL).pow_const 2))
    refine ((measurable_const.add (measurable_const.mul (measurable_const.mul
      (measurable_trace_mul_self (fun i j => Experiment.measurable_KtK (E := topH E) hK i j)))))
      |>.add (measurable_const.mul (measurable_const.mul (measurable_eucSq fun s => ?_)))).add
      (measurable_const.mul (measurable_const.mul (hB.add (measurable_const.mul hL))))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun t _ => (hK t s).mul (hg t)
  · simp only [Sample.mse, avgO, Sample.yO, Sample.fhat, Sample.yIS, Matrix.mulVec, dotProduct,
      Experiment.sample, Pi.add_apply]
    exact (Finset.measurable_sum _ fun t _ => (((hf _).add (he _)).sub
      (Finset.measurable_sum _ fun s _ => (hK t s).mul ((hf _).add (he _)))).pow_const 2).div_const _

/-- The signals of a lowrank design are measurable. -/
theorem measurable_lowrank_sig {Q : Measure Ω} {E : Experiment Ω} {Pd J : ℕ}
    (D : LowRankDesign Ω Pd J) {C : Ω → ℝ} {sigLow : ℝ} (h : AssHetInnov Q E C sigLow)
    (hZ : ∀ t i, Measurable[E.H] (fun ω => D.Z t ω i))
    (hc : ∀ t i, Measurable[E.H] (fun ω => D.c t ω i)) (t : ℕ) (i : Fin Pd) :
    Measurable (fun ω => D.sig E t ω i) := by
  have hZ' : Measurable (fun ω => D.Z t ω) :=
    measurable_pi_iff.mpr fun k => (hZ t k).mono h.H_le le_rfl
  have hc' : Measurable (fun ω => D.c t ω) :=
    measurable_pi_iff.mpr fun k => (hc t k).mono h.H_le le_rfl
  have hv : Measurable (fun ω => D.c t ω
      + ∑ j ∈ Finset.range t, (E.f (t - j - 1) ω + E.eps (t - j) ω) • D.Θ j) :=
    hc'.add (Finset.measurable_sum _ fun j _ =>
      (((h.f_meas _).mono h.H_le le_rfl).add (h.eps_meas _)).smul_const _)
  have hS : Measurable (fun ω => D.sig E t ω) :=
    hZ'.add ((continuous_const.matrix_mulVec continuous_id).measurable.comp hv)
  exact hS.eval

/-- `|σ²_MSE − σ²_{MSE,⊥}| ≤ |𝒩 − 𝒩_⊥| + 2|𝒩_⊥||𝓛̂ − 𝓛̂_⊥|`, `𝒩 = σ²_MSE(1 + 𝓛̂)²`. -/
theorem sigMSE2_sub_le (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (σ : ℝ)
    (ω : Ω) :
    |(E.withK K).sigMSE2 σ ω - E.sigMSE2 σ ω|
      ≤ |σ ^ 2 * ((E.withK K).sigV2 ω - E.sigV2 ω) + σ * ((E.withK K).sigI2 ω - E.sigI2 ω)
          + 4 * σ * ((E.T : ℝ) / E.m) * ((((E.withK K).sample ω).Bhat - (E.sample ω).Bhat)
            + σ * (((E.withK K).sample ω).Lhat - (E.sample ω).Lhat))|
        + 2 * |2 * ((E.T : ℝ) / E.m) * σ ^ 2 + σ ^ 2 * E.sigV2 ω + σ * E.sigI2 ω
            + σ * E.sigIO2 σ ω| * |((E.withK K).sample ω).Lhat - (E.sample ω).Lhat| := by
  have hT : ((E.withK K).T : ℝ) = E.T := rfl
  have hm : ((E.withK K).m : ℝ) = E.m := rfl
  set L1 := ((E.withK K).sample ω).Lhat
  set L0 := (E.sample ω).Lhat
  have hL1 : 0 ≤ L1 := Sample.Lhat_nonneg _
  have hL0 : 0 ≤ L0 := Sample.Lhat_nonneg _
  set N1 := 2 * ((E.T : ℝ) / E.m) * σ ^ 2 + σ ^ 2 * (E.withK K).sigV2 ω
    + σ * (E.withK K).sigI2 ω + σ * (E.withK K).sigIO2 σ ω
  set N0 := 2 * ((E.T : ℝ) / E.m) * σ ^ 2 + σ ^ 2 * E.sigV2 ω + σ * E.sigI2 ω
    + σ * E.sigIO2 σ ω
  have e1 : (E.withK K).sigMSE2 σ ω = N1 / (1 + L1) ^ 2 := by
    simp only [Experiment.sigMSE2, hT, hm]
    rfl
  have e0 : E.sigMSE2 σ ω = N0 / (1 + L0) ^ 2 := rfl
  have eN : N1 - N0 = σ ^ 2 * ((E.withK K).sigV2 ω - E.sigV2 ω)
      + σ * ((E.withK K).sigI2 ω - E.sigI2 ω)
      + 4 * σ * ((E.T : ℝ) / E.m) * ((((E.withK K).sample ω).Bhat - (E.sample ω).Bhat)
        + σ * (L1 - L0)) := by
    simp only [N1, N0, Experiment.sigIO2, hT, hm]
    ring
  have hsplit : N1 / (1 + L1) ^ 2 - N0 / (1 + L0) ^ 2
      = (N1 - N0) * (1 / (1 + L1) ^ 2) + N0 * (1 / (1 + L1) ^ 2 - 1 / (1 + L0) ^ 2) := by ring
  rw [e1, e0, hsplit, ← eN]
  have hq : 1 / (1 + L1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hq0 : 0 ≤ 1 / (1 + L1) ^ 2 := by positivity
  calc |(N1 - N0) * (1 / (1 + L1) ^ 2) + N0 * (1 / (1 + L1) ^ 2 - 1 / (1 + L0) ^ 2)|
      ≤ |(N1 - N0) * (1 / (1 + L1) ^ 2)| + |N0 * (1 / (1 + L1) ^ 2 - 1 / (1 + L0) ^ 2)| :=
        abs_add_le _ _
    _ ≤ |N1 - N0| + |N0| * (2 * |L1 - L0|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq)
          (mul_le_mul_of_nonneg_left (abs_inv_sq_sub_le hL1 hL0) (abs_nonneg _))
    _ = _ := by ring

end MseClaim

end FeedbackCltAux


/-! ## Proposition G.2 -/

/-- Proposition G.2, the conclusions other than its last sentence: under Assumption 8
(`AssFeedbackClt`: the lowrank model (G.3), the hypotheses of Theorem G.2 with
`σ²_{t+1} = σ_ε²` and the third and fourth conditional moments, `T‖A_⊥‖_op = O_p(1)`, and the
rate conditions on the cross-leverages (G.4) and `ι`) and the conditions of case (a) of
Theorem I.1 for `f̂_⊥` at this penalty (`hperp`), at the grid penalty `zg u`:
* `MSE_OOS(f̂) − 𝓑̂ − σ_ε²(1 + 𝓛̂) = MSE_OOS(f̂_⊥) − 𝓑̂_⊥ − σ_ε²(1 + 𝓛̂_⊥) + o_p(T^{−1/2})`;
* the differences of `𝓛̂`, `𝓑̂`, `σ_V²`, `σ_I²`, `T T_OOS⁻²‖q̂_OOS‖²`, `E_OOS[f(f − f̂^s)]`,
  `E_OOS[y f̂]` are `o_p(1)`
(`FeedbackCltConclusion`, with `f̂_⊥ = (E n).withK K_⊥` and `f̂` its `withK` with the ridge
weights on `S`). The proof uses `hperp` only through `hperp.hratio`, for the upper bound on
`m/T` that Step 1 of the proof needs (`‖K_⊥‖²_op = m‖A_⊥‖_op = O_p(1)` and
`‖Δ‖_op = O_p(1)`): Theorem G.2 assumes only a lower bound. -/
theorem paper_prop_feedback_clt {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} {J : ℕ} (D : (n : ℕ) → LowRankDesign Ω (Pd n) J)
    {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (hA : AssFeedbackClt P E D zg C sigLow sigEps) (u : ι)
    (hperp : MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n)).Kperp (E n) (zg v n ω) ω) u) :
    FeedbackCltConclusion P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω))
      (fun n ω => ((D n).frame (E n)).Kfb (E n) (zg u n ω) ω) sigEps :=
  FeedbackCltLead.leading_core
    (FeedbackCltLead.leadRates_feedbackClt E D zg C sigLow sigEps hA u hperp.hratio)

end LimitsToLearning
