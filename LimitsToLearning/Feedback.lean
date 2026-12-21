import LimitsToLearning.FeedbackSetup
import LimitsToLearning.MartingaleTools

/-!
# Theorem G.1: the robust bound up to the feedback term

Theorem G.1 (Appendix G, "The Robust Bound Without Strict Exogeneity"; equations (G.1), (G.2),
(35), (36), (32)). The setting is a sequence of experiments `E n` with forecast
weights `K n` (`T' n` columns) and filtrations `F n` (`F n t` is the paper's `𝓕_t^+`),
under `AssFeedback` (FeedbackSetup.lean) for every `n`. `E.f`, `E.eps`, `E.sig2` are the
conditional mean, innovation and variance relative to `F n` (fields of `AssFeedback`), so `R̃²_*`
(`Experiment.Rstar2`) uses the `𝓕^+`-based `σ²`.

Conventions:
* The paper's `T → ∞` is not assumed: only `m → ∞` enters the proof (as in case (a) of
  Theorem 2).
* `ε'Aε = ‖Kε‖²/m` is `quadForm A ε`.
* "`Ξ ≤ o_p(1)`" is `LiminfGeInProb P 0 Ξ` (`0 ≥ Ξ − o_p(1)`).
* (ii) takes the κ hypotheses of `robust_llg_case_a_ii_causal`: (35) with a sequence
  `κ_n ≥ 0`, which may depend on `n`.
* The last sentence (`paper_thm_feedback_strict`) is stated for `E.K` under Assumptions 2
  and 5 and `B̂ = O_p(1)`; `feedback_strict_causal` is its form for any causal
  `𝓗`-measurable kernel (applied to `K_⊥` in the proof of Theorem G.2).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Helpers -/

section FeedbackHelpers

/-- Pull-out for a localized mean-zero variable: if `E[η | m] = 0` localized
on `{L ≤ M}` (`L` `m`-measurable) and `E[(cη)² | m] ≤ V` with `c`, `V` `m`-measurable, then
`E[cη | m] = 0` localized on `{V ≤ M}`. -/
lemma CondMeanZeroLoc.mul_of_condLE {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {η c L V : Ω → ℝ} (h : CondMeanZeroLoc (mΩ := mΩ) P m η L)
    (hL : Measurable[m] L) (hc : Measurable[m] c) (hη : Measurable[mΩ] η)
    (hV : Measurable[m] V) (hcV : CondLE (mΩ := mΩ) P m (fun ω => (c ω * η ω) ^ 2) V) :
    CondMeanZeroLoc (mΩ := mΩ) P m (fun ω => c ω * η ω) V := by
  let _ : MeasurableSpace Ω := mΩ
  intro M A hA
  have hB : MeasurableSet[m] (A ∩ {ω | V ω ≤ M}) := hA.inter (hV measurableSet_Iic)
  have hf : Measurable fun ω => c ω * η ω := (hc.mono hm le_rfl).mul hη
  have hsq : Integrable (fun ω => (c ω * η ω) ^ 2) (P.restrict (A ∩ {ω | V ω ≤ M})) :=
    CondLE.integrable_restrict (mΩ := mΩ) hcV (hf.pow_const 2) (fun ω => sq_nonneg _) hB
      (fun ω hω => hω.2)
  have hint : IntegrableOn (fun ω => c ω * η ω) (A ∩ {ω | V ω ≤ M}) P :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hsq).integrable one_le_two
  refine ⟨hint, ?_⟩
  set B := A ∩ {ω | V ω ≤ M} with hBdef
  have hBk : ∀ k : ℕ, MeasurableSet[m] (B ∩ {ω | L ω ≤ k}) := fun k =>
    hB.inter (hL measurableSet_Iic)
  have hk : ∀ k : ℕ, ∫ ω in B ∩ {ω | L ω ≤ k}, c ω * η ω ∂P = 0 := fun k =>
    CondMeanZeroLoc.setIntegral_mul_eq_zero (mΩ := mΩ) hm h (hBk k) (fun ω hω => hω.2) hc
      (hint.mono_set Set.inter_subset_left)
  have hmono : Monotone fun k : ℕ => B ∩ {ω | L ω ≤ k} := fun i j hij =>
    Set.inter_subset_inter_right _ fun ω (hω : L ω ≤ i) =>
      (show L ω ≤ j from le_trans hω (by exact_mod_cast hij))
  have hU : (⋃ k : ℕ, B ∩ {ω | L ω ≤ k}) = B := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, h1, -⟩
      exact h1
    · intro h1
      obtain ⟨k, hk⟩ := exists_nat_ge (L ω)
      exact ⟨k, h1, hk⟩
  have ht := tendsto_setIntegral_of_monotone (μ := P) (f := fun ω => c ω * η ω)
    (fun k => hm _ (hBk k)) hmono (by rw [hU]; exact hint)
  rw [hU] at ht
  exact tendsto_nhds_unique ht (by simp only [hk]; exact tendsto_const_nhds)

/-- `O_p` at an eventually positive deterministic scale `c` gives `O_p(1)` after
division. -/
lemma BigOP.of_bigOPScale_const {P : Measure Ω} {X : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hc : ∀ᶠ n in atTop, 0 < c n) (h : BigOPScale P X (fun n _ => c n)) :
    BigOP P (fun n ω => X n ω / c n) := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, (hM.and hc).mono fun n hn => (measure_mono fun ω hω => ?_).trans hn.1⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_div, abs_of_pos hn.2, lt_div_iff₀ hn.2] at hω
  exact hω

/-- Domination for `O_p(1)`. -/
private lemma bigOP_of_abs_le {P : Measure Ω} {X Y : ℕ → Ω → ℝ} (hY : BigOP P Y)
    (h : ∀ n ω, |X n ω| ≤ |Y n ω|) : BigOP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY ε hε
  refine ⟨M, hM.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans_le (h n ω)

end FeedbackHelpers

/-- `ε'Aε = ‖Kε‖²/m = 𝓥̂` for a sample. -/
lemma Sample.quadForm_A_eIS {T m : ℕ} (x : Sample T m) : quadForm x.A x.eIS = x.Vhat := by
  have e2 : (x.K *ᵥ x.eIS) ⬝ᵥ (x.K *ᵥ x.eIS) = (m : ℝ) * (x.eIS ⬝ᵥ (x.A *ᵥ x.eIS)) := by
    calc (x.K *ᵥ x.eIS) ⬝ᵥ (x.K *ᵥ x.eIS) = x.eIS ⬝ᵥ (x.Kᵀ *ᵥ (x.K *ᵥ x.eIS)) := by
          rw [Matrix.dotProduct_mulVec x.eIS, Matrix.vecMul_transpose]
      _ = (m : ℝ) * (x.eIS ⬝ᵥ (x.A *ᵥ x.eIS)) := by
          rw [Matrix.mulVec_mulVec, x.KtK_eq, Matrix.smul_mulVec, dotProduct_smul,
            smul_eq_mul]
  have hV : x.Vhat = ((x.K *ᵥ x.eIS) ⬝ᵥ (x.K *ᵥ x.eIS)) / m := by
    simp only [Sample.Vhat, avgO, Sample.fe, dotProduct, sq]
  rw [hV, e2, quadForm]
  rcases eq_or_ne (m : ℝ) 0 with h0 | h0
  · simp [h0, Sample.A]
  · field_simp

/-- `E_OOS[(2f̂)²] ≤ 12(a + B̂ + ε'Aε)` (`f̂ = f − g + Kε`). -/
lemma Sample.sum_fhat_sq_le {T m : ℕ} (x : Sample T m) :
    (∑ t, (2 * x.fhat t) ^ 2) / (m : ℝ) ≤ 12 * (x.a + x.Bhat + quadForm x.A x.eIS) := by
  rw [x.quadForm_A_eIS]
  have hf : ∀ t, x.fhat t = x.fs t + x.fe t := by
    intro t
    simp only [Sample.fhat, Sample.fs, Sample.fe, Sample.yIS, Matrix.mulVec_add, Pi.add_apply]
  have key : ∀ t, (2 * x.fhat t) ^ 2
      ≤ 12 * (x.fO t ^ 2 + (x.fO t - x.fs t) ^ 2 + x.fe t ^ 2) := fun t => by
    rw [hf]
    nlinarith [sq_nonneg (x.fO t + (x.fO t - x.fs t)), sq_nonneg ((x.fO t - x.fs t) + x.fe t),
      sq_nonneg (x.fO t - x.fe t)]
  calc (∑ t, (2 * x.fhat t) ^ 2) / (m : ℝ)
      ≤ (∑ t, 12 * (x.fO t ^ 2 + (x.fO t - x.fs t) ^ 2 + x.fe t ^ 2)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => key t) (Nat.cast_nonneg _)
    _ = 12 * (x.a + x.Bhat + x.Vhat) := by
        simp only [Sample.a, Sample.Bhat, Sample.Vhat, avgO]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring

/-! ### Generic-filtration steps of the proof of Theorem G.1 -/

section FeedbackSteps

/-- `b = E_OOS[σ²] ≥ σ̲²` when the evaluation sample is nonempty (`AssFeedback` form of
`AssHet.sigLow_le_b`). -/
lemma AssFeedback.sigLow_le_b {P : Measure Ω} {E : Experiment Ω} {F : ℕ → MeasurableSpace Ω}
    {T' : ℕ} {K : Ω → Matrix (Fin E.m) (Fin T') ℝ} {C0 : Ω → ℝ} {sigLow : ℝ}
    (h : AssFeedback P E F K C0 sigLow) (hm : E.m ≠ 0) (ω : Ω) : sigLow ≤ E.b ω := by
  have hm0 : (0 : ℝ) < E.m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  rw [Experiment.b, avgO, le_div_iff₀ hm0]
  have := Finset.sum_le_sum (s := Finset.univ)
    fun (t : Fin E.m) _ => h.sig2_low (E.T + (t : ℕ)) ω
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this

/-- `E[σ⁴_{t+1} | F_0] ≤ C₀` (conditional Jensen and the tower property). -/
lemma AssFeedback.sig4_condLE [IsFiniteMeasure P] {E : Experiment Ω}
    {F : ℕ → MeasurableSpace Ω} {T' : ℕ} {K : Ω → Matrix (Fin E.m) (Fin T') ℝ} {C0 : Ω → ℝ}
    {sigLow : ℝ} (h : AssFeedback P E F K C0 sigLow) (t : ℕ) :
    CondLE P (F 0) (fun ω => E.sig2 (t + 1) ω ^ 2) C0 :=
  (((CondEq.condLE_sq (h.F_le t) (h.sig2_def t)
    (((h.eps_meas t).mono (h.F_le _) le_rfl).pow_const 2) (fun ω => sq_nonneg _)
    (h.sig2_meas t) (fun ω => h.sig2_nonneg _ ω)).mono (fun ω => le_rfl)
    (fun ω => le_of_eq (by ring))).of_le
    ((monotone_nat_of_le_succ h.F_mono) (Nat.zero_le t))).trans (h.fourth t)

/-- The martingale step of the proof of Theorem G.1, in generic form: for evaluation
weights `h_t` that are `F_{T+t}`-measurable with `E_OOS[h²] = O_p(1)`,
`E_OOS[η h] = m⁻¹ ∑_t ε_{T+t+1} h_t = o_p(1)`. The predictable quadratic variation is
`m⁻² ∑_t h_t² σ²_{T+t+1} ≤ m⁻¹ σ̄²_m E_OOS[h²]` with `σ̄²_m = max_t σ²_{T+t+1} = O_p(m^{1/2})`,
and the signed Lenglart inequality (`LittleOP.of_mds_qv`) applies. -/
theorem feedback_eval_mds [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0)
    (h : ∀ n, Fin (E n).m → Ω → ℝ)
    (hh : ∀ n (t : Fin (E n).m), Measurable[F n ((E n).T + (t : ℕ))] (h n t))
    (hb : BigOP P (fun n ω => (∑ t, h n t ω ^ 2) / (E n).m)) :
    LittleOP P (fun n ω =>
      (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω * h n t ω) / (E n).m) := by
  have hFmono : ∀ n, Monotone (F n) := fun n => monotone_nat_of_le_succ (hA n).F_mono
  -- `σ̄²_m = max_t σ²_{T+t+1} = O_p(m^{1/2})`
  set Y : ℕ → Ω → ℝ := fun n ω =>
    ⨆ t : Fin (E n).m, √((E n).sig2 ((E n).T + (t : ℕ) + 1) ω) ^ 2 with hYdef
  have hY : BigOPScale P Y (fun n _ => √((E n).m : ℝ)) :=
    max_sq_bigOPScale (fun n => (hA n).F_le 0) (fun n => (E n).m)
      (X := fun n t ω => √((E n).sig2 ((E n).T + t + 1) ω)) (C := C0)
      (fun n t => (((hA n).sig2_meas _).mono ((hA n).F_le _) le_rfl).sqrt)
      (fun n => (hA n).C0_meas)
      (fun n t _ => ((hA n).sig4_condLE ((E n).T + t)).mono (fun ω => le_of_eq (by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ((hA n).sig2_nonneg _ ω)]))
        (fun ω => le_rfl)) hC
  have hYm : BigOP P (fun n ω => Y n ω / √((E n).m : ℝ)) :=
    BigOP.of_bigOPScale_const ((hm.eventually_ge_atTop 1).mono fun n hn =>
      Real.sqrt_pos.2 (by exact_mod_cast hn)) hY
  have hsig_le : ∀ n ω (t : Fin (E n).m), (E n).sig2 ((E n).T + (t : ℕ) + 1) ω ≤ Y n ω := by
    intro n ω t
    have := le_ciSup (Set.finite_range fun t : Fin (E n).m =>
      √((E n).sig2 ((E n).T + (t : ℕ) + 1) ω) ^ 2).bddAbove t
    rwa [Real.sq_sqrt ((hA n).sig2_nonneg _ ω)] at this
  have hinvsqrt : LittleOP P (fun n (_ : Ω) => (√((E n).m : ℝ))⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)))
  -- the martingale-difference array on the shifted filtration `F_{T+i}`
  set F' : ℕ → ℕ → MeasurableSpace Ω := fun n i => F n ((E n).T + i) with hF'
  set ξ : ℕ → ℕ → Ω → ℝ := fun n i ω =>
    if hi : i < (E n).m then h n ⟨i, hi⟩ ω / (E n).m * (E n).eps ((E n).T + i + 1) ω else 0
    with hξd
  set V : ℕ → ℕ → Ω → ℝ := fun n i ω =>
    if hi : i < (E n).m then
      (h n ⟨i, hi⟩ ω / (E n).m) ^ 2 * (E n).sig2 ((E n).T + i + 1) ω else 0 with hVd
  have hmeasξ : ∀ n i, Measurable[F' n (i + 1)] (ξ n i) := by
    intro n i
    simp only [hξd]
    split_ifs with hi
    · exact (((hh n ⟨i, hi⟩).div_const _).mono ((hA n).F_mono _) le_rfl).mul
        ((hA n).eps_meas _)
    · exact measurable_const
  have hmeasV : ∀ n i, Measurable[F' n i] (V n i) := by
    intro n i
    simp only [hVd]
    split_ifs with hi
    · exact (((hh n ⟨i, hi⟩).div_const _).pow_const 2).mul ((hA n).sig2_meas _)
    · exact measurable_const
  have hV0 : ∀ n i ω, 0 ≤ V n i ω := by
    intro n i ω
    simp only [hVd]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) ((hA n).sig2_nonneg _ ω)
    · exact le_rfl
  have hξV : ∀ n i, CondLE P (F' n i) (fun ω => ξ n i ω ^ 2) (V n i) := by
    intro n i
    simp only [hξd, hVd, hF']
    split_ifs with hi
    · have hc := ((hh n ⟨i, hi⟩).div_const ((E n).m : ℝ)).pow_const 2
      refine ((CondEq.mul_left ((hA n).F_le _) ((hA n).sig2_def ((E n).T + i))
        ((((hA n).eps_meas _).mono ((hA n).F_le _) le_rfl).pow_const 2)
        (((hA n).sig2_meas _).mono ((hA n).F_le _) le_rfl) hc
        (fun ω => sq_nonneg _)).condLE).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl)
    · intro A hA'
      simp
  have hmds : ∀ n i, CondMeanZeroLoc P (F' n i) (ξ n i) (V n i) := by
    intro n i
    by_cases hi : i < (E n).m
    · have e1 : ξ n i = fun ω => h n ⟨i, hi⟩ ω / (E n).m * (E n).eps ((E n).T + i + 1) ω := by
        funext ω
        simp only [hξd, dif_pos hi]
      rw [e1]
      refine CondMeanZeroLoc.mul_of_condLE ((hA n).F_le _) ((hA n).mds ((E n).T + i))
        (((hA n).C0_meas).mono (hFmono n (Nat.zero_le _)) le_rfl)
        ((hh n ⟨i, hi⟩).div_const _)
        (((hA n).eps_meas _).mono ((hA n).F_le _) le_rfl) (hmeasV n i) ?_
      have := hξV n i
      rwa [e1] at this
    · have e1 : ξ n i = fun _ => 0 := by
        funext ω
        simp only [hξd, dif_neg hi]
      rw [e1]
      intro M A _
      exact ⟨integrableOn_zero, by simp⟩
  have hsum : LittleOP P (fun n ω => ∑ i ∈ Finset.range (E n).m, V n i ω) := by
    refine LittleOP.of_abs_le ((hinvsqrt.mul_bigOP hYm).mul_bigOP hb) fun n ω => ?_
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (E n).m, V n i ω :=
      Finset.sum_nonneg fun i _ => hV0 n i ω
    rw [abs_of_nonneg hS0]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.mul_apply]
    rw [Finset.sum_range]
    have hterm : ∀ t : Fin (E n).m, V n t ω ≤ (h n t ω / (E n).m) ^ 2 * Y n ω := by
      intro t
      simp only [hVd, dif_pos t.isLt, Fin.eta]
      exact mul_le_mul_of_nonneg_left (hsig_le n ω t) (sq_nonneg _)
    refine (Finset.sum_le_sum fun t _ => hterm t).trans (le_of_eq ?_)
    rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
    · simp [h0]
    · have hm0 : (0 : ℝ) < (E n).m := by exact_mod_cast hpos
      have hs : √((E n).m : ℝ) ^ 2 = (E n).m := Real.sq_sqrt hm0.le
      have hs0 : 0 < √((E n).m : ℝ) := Real.sqrt_pos.2 hm0
      rw [← Finset.sum_mul]
      simp only [div_pow, ← Finset.sum_div]
      generalize √((E n).m : ℝ) = r at hs hs0 ⊢
      rw [← hs]
      field_simp
  have hmain := LittleOP.of_mds_qv F' (fun n i => (hA n).F_le _)
    (fun n i => (hA n).F_mono _) (fun n => (E n).m) hmeasξ hmeasV hV0 hξV hmds hsum
  refine LittleOP.of_abs_le hmain fun n ω => le_of_eq (congrArg abs ?_)
  rw [Finset.sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hξd, dif_pos t.isLt, Fin.eta]
  ring

/-- `E_OOS[η²] − b = o_p(1)`: `m(E_OOS[η²] − b)` is a martingale whose increments have
conditional second moments given `F_0` at most `C₀` (`mds_sum_condLE`). -/
theorem feedback_noise [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0) :
    LittleOP P (fun n ω =>
      avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω) := by
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  refine LittleOP.of_condLE_sq (X := fun n ω =>
      avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) - (E n).b ω)
    (V := fun n ω => C0 n ω * ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2)
    (fun n => (hA n).F_le 0) (fun n => ?_)
    (fun n => (hA n).C0_meas.mul measurable_const) (fun n => ?_)
    (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
  · show Measurable fun ω => (∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω ^ 2) / ((E n).m : ℝ)
      - (∑ t : Fin (E n).m, (E n).sig2 ((E n).T + t + 1) ω) / ((E n).m : ℝ)
    exact ((Finset.measurable_sum _ fun t _ =>
      (((hA n).eps_meas _).mono ((hA n).F_le _) le_rfl).pow_const 2).div_const _).sub
      ((Finset.measurable_sum _ fun t _ =>
        ((hA n).sig2_meas _).mono ((hA n).F_le _) le_rfl).div_const _)
  · refine (mds_sum_condLE (hA n).F_le (hA n).F_mono (fun t => (hA n).eps_meas t)
      (fun t => (hA n).sig2_meas t) (fun t ω => (hA n).sig2_nonneg _ ω) (hA n).C0_meas
      (fun t => (hA n).sig2_def t) (fun t => (hA n).fourth t) (E n).T Finset.univ
      (fun _ _ => ((E n).m : ℝ)⁻¹) (fun _ _ => measurable_const)).mono
      (fun ω => le_of_eq ?_) (fun ω => le_rfl)
    congr 1
    simp only [avgO, Experiment.b, Experiment.sampleK, div_eq_inv_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, mul_sub]
  · simp only [Pi.mul_apply]
    have : ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this, mul_comm]

/-- `D = a + b + o_p(1)`: `D − a − E_OOS[η²] = 2E_OOS[fη]` is `o_p(1)` by
`feedback_eval_mds` (`a = O_p(1)`), and `E_OOS[η²] − b = o_p(1)`. -/
theorem feedback_D_sub [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0)
    (ha : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a)) :
    LittleOP P (fun n ω =>
      ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).a - (E n).b ω) := by
  have hfe := feedback_eval_mds E K F C0 sigLow hm hA hC
    (fun n t ω => 2 * (E n).f ((E n).T + (t : ℕ)) ω)
    (fun n t => ((hA n).f_meas _).const_mul 2)
    (bigOP_of_abs_le (ha.mul (BigOP.of_bigO1 (a := fun _ => (4 : ℝ)) ⟨4, Eventually.of_forall fun _ => by norm_num⟩))
      fun n ω => le_of_eq (congrArg abs ?_))
  · refine LittleOP.of_abs_le (hfe.add (feedback_noise E K F C0 sigLow hm hA hC))
      fun n ω => le_of_eq (congrArg abs ?_)
    simp only [Pi.add_apply, Sample.D, Sample.a, Sample.yO, Pi.add_apply, avgO,
      Experiment.sampleK]
    have key : ∀ i : Fin (E n).m,
        ((E n).f ((E n).T + (i : ℕ)) ω + (E n).eps ((E n).T + (i : ℕ) + 1) ω) ^ 2 / ((E n).m : ℝ)
          = (E n).f ((E n).T + (i : ℕ)) ω ^ 2 / ((E n).m : ℝ)
            + (E n).eps ((E n).T + (i : ℕ) + 1) ω * (2 * (E n).f ((E n).T + (i : ℕ)) ω)
              / ((E n).m : ℝ)
            + (E n).eps ((E n).T + (i : ℕ) + 1) ω ^ 2 / ((E n).m : ℝ) := fun i => by ring
    simp only [Finset.sum_div, key, Finset.sum_add_distrib]
    ring
  · simp only [Pi.mul_apply, Sample.a, avgO, Experiment.sampleK]
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring

omit mΩ in
/-- The identity behind (G.2): exactly,
`D − MSE_OOS + N̂ − (a + q − B̂ + Ξ) = 2E_OOS[η f̂] = (2/m) ∑_t ε_{T+t+1} f̂_t`
(with `e = f − f̂`, the paper's `2E_OOS[fη] − 2E_OOS[eη]`). -/
lemma feedback_identity_alg (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) :
    (E.sampleK K ω).D - (E.sampleK K ω).mse + (E.sampleK K ω).Nhat
      - ((E.sampleK K ω).a + (E.sampleK K ω).q - (E.sampleK K ω).Bhat + feedbackXi E K ω)
      = (∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * (2 * (E.sampleK K ω).fhat t)) / E.m := by
  have h1 := RobustPieces.mse_sub E K ω
  have h2 := RobustPieces.Nhat_sub E K ω
  have h3 : (E.sampleK K ω).D - (E.sampleK K ω).a - avgO (fun t => (E.sampleK K ω).eO t ^ 2)
      = (∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * (2 * E.f (E.T + (t : ℕ)) ω)) / E.m := by
    simp only [Sample.D, Sample.a, Sample.yO, Pi.add_apply, avgO, Experiment.sampleK]
    rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have h4 : RobustPieces.Rterm E K ω - RobustPieces.Z1 E K ω
      = (∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω
          * (2 * ((E.sampleK K ω).fhat t - E.f (E.T + (t : ℕ)) ω))) / E.m := by
    have hR : ∀ t, RobustPieces.Rcoef E K t ω = 2 / (E.m : ℝ) * (E.sampleK K ω).fe t := by
      intro t
      simp only [RobustPieces.Rcoef, Sample.fe, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Experiment.sampleK]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hfh : ∀ t, (E.sampleK K ω).fhat t = (E.sampleK K ω).fs t + (E.sampleK K ω).fe t := by
      intro t
      simp only [Sample.fhat, Sample.fs, Sample.fe, Sample.yIS, Matrix.mulVec_add, Pi.add_apply]
    simp only [RobustPieces.Rterm, RobustPieces.Z1, RobustPieces.g, hR, hfh]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Experiment.sampleK]
    ring
  have hXi : feedbackXi E K ω = RobustPieces.Ncross E K ω - RobustPieces.Ooff E K ω
      - RobustPieces.Z2 E K ω := rfl
  have h5 : (∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * (2 * E.f (E.T + (t : ℕ)) ω)) / E.m
      + (∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω
          * (2 * ((E.sampleK K ω).fhat t - E.f (E.T + (t : ℕ)) ω))) / E.m
      = (∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * (2 * (E.sampleK K ω).fhat t)) / E.m := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hXi, ← h5]
  linarith

end FeedbackSteps

/-- Theorem G.1, identity (G.2): if `m → ∞`, `AssFeedback` holds for every `n` with
`C₀ = O_p(1)`, and `a, B̂, ε'Aε = O_p(1)`, then `D − MSE_OOS(f̂) + N̂ = a + q − B̂ + Ξ + o_p(1)`,
with `Ξ` the feedback term (G.1). The paper's `T → ∞` is not assumed; the proof uses only
`m → ∞`. -/
theorem paper_thm_feedback_identity [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0)
    (ha : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a))
    (hB : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Bhat))
    (heAe : BigOP P (fun n ω =>
      quadForm ((E n).sampleK (K n) ω).A ((E n).sampleK (K n) ω).eIS)) :
    LittleOP P (fun n ω => ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).mse
      + ((E n).sampleK (K n) ω).Nhat
      - (((E n).sampleK (K n) ω).a + ((E n).sampleK (K n) ω).q - ((E n).sampleK (K n) ω).Bhat
        + feedbackXi (E n) (K n) ω)) := by
  refine LittleOP.of_abs_le (feedback_eval_mds E K F C0 sigLow hm hA hC
    (fun n t ω => 2 * ((E n).sampleK (K n) ω).fhat t)
    (fun n t => ((hA n).fhat_meas t).const_mul 2) ?_)
    fun n ω => le_of_eq (congrArg abs (feedback_identity_alg (E n) (K n) ω))
  refine bigOP_of_abs_le ((BigOP.of_bigO1 (P := P) (a := fun _ => (12 : ℝ))
    ⟨12, Eventually.of_forall fun _ => by norm_num⟩).mul ((ha.add hB).add heAe)) fun n ω => ?_
  have h0 : 0 ≤ (∑ t, (2 * ((E n).sampleK (K n) ω).fhat t) ^ 2) / ((E n).m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg h0]
  exact ((E n).sampleK (K n) ω).sum_fhat_sq_le.trans (le_abs_self _)

/-- Theorem G.1(i): under the hypotheses of
`paper_thm_feedback_identity`, if `f_t = 0` for all `t` and `X₂ = o_p(1)`, then
`R²_OOS(f̂) + 𝓛̂_rob = o_p(1)`. -/
theorem paper_thm_feedback_i [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0)
    (ha : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a))
    (hB : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Bhat))
    (heAe : BigOP P (fun n ω =>
      quadForm ((E n).sampleK (K n) ω).A ((E n).sampleK (K n) ω).eIS))
    (hf : ∀ n t ω, (E n).f t ω = 0)
    (hX2 : LittleOP P (fun n ω => feedbackX2 (E n) (K n) ω)) :
    LittleOP P (fun n ω => ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob) := by
  have hsig : 0 < sigLow := (hA 0).sigLow_pos
  have hid := paper_thm_feedback_identity E K F C0 sigLow hm hA hC ha hB heAe
  set X : ℕ → Ω → ℝ := fun n ω => ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).mse
      + ((E n).sampleK (K n) ω).Nhat
      - (((E n).sampleK (K n) ω).a + ((E n).sampleK (K n) ω).q - ((E n).sampleK (K n) ω).Bhat
        + feedbackXi (E n) (K n) ω) with hXd
  have hnoise := feedback_noise E K F C0 sigLow hm hA hC
  -- under `f ≡ 0`, `D = E_OOS[η²]`, so `P(D < σ̲²/2) → 0`
  have hDe : ∀ n ω, ((E n).sampleK (K n) ω).D
      = avgO (fun t => ((E n).sampleK (K n) ω).eO t ^ 2) :=
    fun n ω => by simp [Sample.D, Sample.yO, Experiment.sampleK, hf]
  have hDlow : Tendsto (fun n => P {ω | ((E n).sampleK (K n) ω).D < sigLow / 2}) atTop (𝓝 0) :=
    tendsto_measure_lt_half hsig (LittleOP.of_abs_le hnoise fun n ω => by rw [hDe])
      ((hm.eventually_ge_atTop 1).mono fun n hn ω => (hA n).sigLow_le_b (by omega) ω)
  -- `f ≡ 0` gives `a = q = B̂ = X₁ = X₃ = 0` and `Ξ = −X₂`
  have hQ : ∀ n ω, ((E n).sampleK (K n) ω).D - ((E n).sampleK (K n) ω).mse
      + ((E n).sampleK (K n) ω).Nhat = X n ω - feedbackX2 (E n) (K n) ω := fun n ω => by
    have ha0 : ((E n).sampleK (K n) ω).a = 0 := by
      simp [Sample.a, Experiment.sampleK, hf, avgO]
    have hq0 : ((E n).sampleK (K n) ω).q = 0 := by simp [Sample.q, Experiment.sampleK, hf]
    have hB0 := RobustPieces.Bhat_eq_zero (K := K n) (hf n) ω
    have hg : RobustPieces.g (E n) (K n) ω = 0 := funext (RobustPieces.g_eq_zero (hf n) ω)
    have hX1 : feedbackX1 (E n) (K n) ω = 0 := by simp [feedbackX1, hf]
    have hX3 : feedbackX3 (E n) (K n) ω = 0 := by simp [feedbackX3, hg]
    have hXi := feedbackXi_eq (E n) (K n) ω
    rw [hX1, hX3] at hXi
    simp only [hXd]
    rw [ha0, hq0, hB0, hXi]
    ring
  refine LittleOP.of_abs_le_off (B := fun n => {ω | ((E n).sampleK (K n) ω).D < sigLow / 2})
    ((hid.sub hX2).const_mul (2 / sigLow)) hDlow fun n ω hω => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  have hD0 : 0 < ((E n).sampleK (K n) ω).D := lt_of_lt_of_le (half_pos hsig) hω
  have e : ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob
      = (X n ω - feedbackX2 (E n) (K n) ω) / ((E n).sampleK (K n) ω).D := by
    rw [← hQ, Sample.R2, Sample.Lrob]
    field_simp
  rw [e, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  simp only [Pi.sub_apply, abs_mul, abs_of_pos (div_pos two_pos hsig)]
  have h2 : 2 / sigLow * (sigLow / 2) = 1 := by field_simp
  nlinarith [abs_nonneg (X n ω - feedbackX2 (E n) (K n) ω),
    mul_le_mul_of_nonneg_left hω (mul_nonneg (div_pos two_pos hsig).le
      (abs_nonneg (X n ω - feedbackX2 (E n) (K n) ω)))]

/-- Theorem G.1(ii): under the hypotheses of `paper_thm_feedback_identity`, if `Ξ ≤ o_p(1)`
and (35) holds for some `κ_n ≥ 0` (which may depend on `n`), then (36) holds for `R̃²_*` of
(32): `R̃²_* ≥ (R²_OOS(f̂) + 𝓛̂_rob)/(1 + κ_n 𝓛̂) − o_p(1)`. -/
theorem paper_thm_feedback_ii [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (C0 : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssFeedback P (E n) (F n) (K n) (C0 n) sigLow) (hC : BigOP P C0)
    (ha : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a))
    (hB : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Bhat))
    (heAe : BigOP P (fun n ω =>
      quadForm ((E n).sampleK (K n) ω).A ((E n).sampleK (K n) ω).eIS))
    (hXi : LiminfGeInProb P (fun _ _ => 0) (fun n ω => feedbackXi (E n) (K n) ω))
    (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (hkappa : LiminfGeInProb P
      (fun n ω => κ n * ((E n).sampleK (K n) ω).Lhat * ((E n).sampleK (K n) ω).a)
      (fun n ω => ((E n).sampleK (K n) ω).q)) :
    LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
      (fun n ω => (((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob)
        / (1 + κ n * ((E n).sampleK (K n) ω).Lhat)) := by
  have hsig : 0 < sigLow := (hA 0).sigLow_pos
  have hid := paper_thm_feedback_identity E K F C0 sigLow hm hA hC ha hB heAe
  have he1 := feedback_D_sub E K F C0 sigLow hm hA hC ha
  intro δ hδ
  set η := min (sigLow / 6) (δ * sigLow / 60) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηs : 3 * η ≤ sigLow / 2 := by
    have := min_le_left (sigLow / 6) (δ * sigLow / 60)
    linarith
  have hηδ : 10 * (3 * η) / sigLow ≤ δ / 2 := by
    rw [div_le_iff₀ hsig]
    have := min_le_right (sigLow / 6) (δ * sigLow / 60)
    linarith
  have hsum := (((he1 η hη).add (hid η hη)).add (hXi η hη)).add (hkappa η hη)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ((hm.eventually_ge_atTop 1).mono fun n hn => ?_)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  intro ω hω
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hc hω
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have ha0 : 0 ≤ ((E n).sampleK (K n) ω).a :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hk : 0 ≤ κ n * ((E n).sampleK (K n) ω).Lhat :=
    mul_nonneg (hκ n) ((E n).sampleK (K n) ω).Lhat_nonneg
  have hB0 : 0 ≤ ((E n).sampleK (K n) ω).Bhat := (paper_dec _).2.1
  have c1' := abs_lt.1 c1
  have c2' := abs_lt.1 c2
  -- (G.2), `B̂ ≥ 0` and `Ξ ≤ o_p(1)`: `D − MSE + N̂ ≤ a + q + 2η`
  have h2 : (E n).b ω + (((E n).sampleK (K n) ω).Nhat - ((E n).sampleK (K n) ω).q) - 3 * η
      ≤ ((E n).sampleK (K n) ω).mse := by linarith
  have h3 : |((E n).sampleK (K n) ω).Nhat
      - (((E n).sampleK (K n) ω).Nhat - ((E n).sampleK (K n) ω).q)
      - ((E n).sampleK (K n) ω).q| < 3 * η := by
    rw [show ((E n).sampleK (K n) ω).Nhat
      - (((E n).sampleK (K n) ω).Nhat - ((E n).sampleK (K n) ω).q)
      - ((E n).sampleK (K n) ω).q = 0 by ring, abs_zero]
    positivity
  have key := robust_bound_det ha0 ((hA n).sigLow_le_b (by omega) ω) hsig hk (by positivity) hηs
    (lt_of_lt_of_le c1 (by linarith)) h2 h3 (by linarith)
  have e : (E n).Rstar2 ω
      = ((E n).sampleK (K n) ω).a / (((E n).sampleK (K n) ω).a + (E n).b ω) := rfl
  have e' : ((E n).sampleK (K n) ω).R2 + ((E n).sampleK (K n) ω).Lrob
      = 1 - ((E n).sampleK (K n) ω).mse / ((E n).sampleK (K n) ω).D
        + ((E n).sampleK (K n) ω).Nhat / ((E n).sampleK (K n) ω).D := rfl
  rw [e, e'] at hω
  linarith

/-- The last sentence of Theorem G.1 for a causal `𝓗`-measurable kernel `K` (applied to
`K_⊥` in the proof of Theorem G.2): under Assumption 2 for every `n` with `C = O_p(1)`, and
`𝓛̂ = O_p(1)`, `‖A‖_op = o_p(1)`, `q = O_p(1)` (the parts of Assumption 5 that are used) and
`B̂ = O_p(1)`, `Ξ = o_p(1)`. -/
theorem feedback_strict_causal [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {T' : ℕ → ℕ} (K : ∀ n, Ω → Matrix (Fin (E n).m) (Fin (T' n)) ℝ)
    (hK : ∀ n, CausalKernel (E n) (K n)) (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C)
    (hL : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Lhat))
    (hopA : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A))
    (hq : BigOP P (fun n ω => ((E n).sampleK (K n) ω).q))
    (hB : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Bhat)) :
    LittleOP P (fun n ω => feedbackXi (E n) (K n) ω) := by
  have hsqC : BigOP P (fun n ω => √(C n ω)) := hC.sqrt
  have hAC : LittleOP P (fun n ω => opNorm ((E n).sampleK (K n) ω).A * |C n ω|
      * ((E n).sampleK (K n) ω).Lhat) :=
    (hopA.mul_bigOP hC.abs).mul_bigOP hL
  -- `X₂ = o_p(1)`: conditional second moment `≤ 16 C ‖A‖_op 𝓛̂`
  have hO : LittleOP P (fun n ω => RobustPieces.Ooff (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_Ooff (hA n) (hK n))
      (fun n => RobustPieces.meas_UO (hA n) (hK n))
      (fun n => RobustPieces.condLE_Ooff (hA n) (hK n))
      (LittleOP.of_abs_le (hAC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E n).sampleK (K n) ω).bound_O (C n ω)).trans
      (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  -- `2X₁ = o_p(1)`: conditional second moment `≤ 4 C^{1/2} ‖A‖_op q`
  have hN : LittleOP P (fun n ω => RobustPieces.Ncross (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_Ncross (hA n) (hK n))
      (fun n => (hA n).C_meas.sqrt.mul (Finset.measurable_sum _ fun s _ =>
        ((((RobustPieces.meas_w (hK n) s).const_mul 2).mul ((hA n).f_meas _)).pow_const 4).sqrt))
      (fun n => (hA n).garch_cs_fin0 Finset.univ
        (fun s ω => 2 * ((E n).sampleK (K n) ω).w s * (E n).f s ω)
        (fun s ω => (2 * ((E n).sampleK (K n) ω).w s * (E n).f s ω) ^ 4)
        (fun s _ => (((RobustPieces.meas_w (hK n) s).const_mul 2).mul
          ((hA n).f_meas _)).mono ((E n).H_le_G _) le_rfl)
        (fun s _ => (((RobustPieces.meas_w (hK n) s).const_mul 2).mul
          ((hA n).f_meas _)).pow_const 4)
        (fun _ _ _ _ => le_rfl))
      (LittleOP.of_abs_le (((hopA.mul_bigOP hsqC).mul_bigOP hq).const_mul 4) fun n ω => ?_)
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_abs_self _)
    simp only [sqrt_pow_four]
    set x := (E n).sampleK (K n) ω with hx
    have h1 : ∑ s, (2 * x.w s * (E n).f s ω) ^ 2 = 4 * ∑ s, x.w s ^ 2 * x.fIS s ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by simp only [hx, Experiment.sampleK]; ring
    have h2 := x.sum_w_sq_mul_le x.fIS
    have hq' : x.q = ∑ s, x.w s * x.fIS s ^ 2 := rfl
    rw [h1, hq']
    have hc0 := Real.sqrt_nonneg (C n ω)
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0]
  -- `2X₃ = o_p(1)`: conditional second moment `≤ 4 C^{1/2} ‖A‖_op 𝓑̂`
  have hZ : LittleOP P (fun n ω => RobustPieces.Z2 (E n) (K n) ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_Z2 (hA n) (hK n))
      (fun n => (hA n).C_meas.sqrt.mul (Finset.measurable_sum _ fun s _ =>
        (((RobustPieces.meas_Ktg (hA n) (hK n) s).const_mul _).pow_const 4).sqrt))
      (fun n => (hA n).garch_cs_fin0 Finset.univ
        (fun s ω => -(2 / ((E n).m : ℝ)) * ((K n ω)ᵀ *ᵥ RobustPieces.g (E n) (K n) ω) s)
        (fun s ω => (-(2 / ((E n).m : ℝ)) * ((K n ω)ᵀ *ᵥ RobustPieces.g (E n) (K n) ω) s) ^ 4)
        (fun s _ => ((RobustPieces.meas_Ktg (hA n) (hK n) s).const_mul _).mono
          ((E n).H_le_G _) le_rfl)
        (fun s _ => ((RobustPieces.meas_Ktg (hA n) (hK n) s).const_mul _).pow_const 4)
        (fun _ _ _ _ => le_rfl))
      (LittleOP.of_abs_le (((hopA.mul_bigOP hsqC).mul_bigOP hB).const_mul 4) fun n ω => ?_)
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_abs_self _)
    simp only [sqrt_pow_four]
    set x := (E n).sampleK (K n) ω with hx
    set gv := RobustPieces.g (E n) (K n) ω with hgv
    have h2 : ∑ s, (-(2 / ((E n).m : ℝ)) * ((K n ω)ᵀ *ᵥ gv) s) ^ 2
        = 4 * (((E n).m : ℝ)⁻¹) ^ 2 * ((x.Kᵀ *ᵥ gv) ⬝ᵥ (x.Kᵀ *ᵥ gv)) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [hx, Experiment.sampleK]; ring
    have h3 := x.Kt_mulVec_le gv
    have hgg : x.Bhat = ((E n).m : ℝ)⁻¹ * (gv ⬝ᵥ gv) := by
      rw [Sample.Bhat, avgO, dotProduct, div_eq_inv_mul]
      simp only [sq, hgv, RobustPieces.g]
      rfl
    have hmm : ((E n).m : ℝ)⁻¹ * (E n).m ≤ 1 := by
      rcases eq_or_ne ((E n).m : ℝ) 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h]
    have hg0 : 0 ≤ gv ⬝ᵥ gv := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hA0 := opNorm_nonneg x.A
    have hc0 := Real.sqrt_nonneg (C n ω)
    have hm0 : (0 : ℝ) ≤ ((E n).m : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    rw [h2, hgg]
    calc √(C n ω) * (4 * (((E n).m : ℝ)⁻¹) ^ 2 * ((x.Kᵀ *ᵥ gv) ⬝ᵥ (x.Kᵀ *ᵥ gv)))
        ≤ √(C n ω) * (4 * (((E n).m : ℝ)⁻¹) ^ 2
            * (((E n).m : ℝ) * opNorm x.A * (gv ⬝ᵥ gv))) := by
          gcongr
      _ = 4 * (opNorm x.A * √(C n ω) * (((E n).m : ℝ)⁻¹ * (gv ⬝ᵥ gv)))
            * (((E n).m : ℝ)⁻¹ * (E n).m) := by ring
      _ ≤ 4 * (opNorm x.A * √(C n ω) * (((E n).m : ℝ)⁻¹ * (gv ⬝ᵥ gv))) * 1 := by
          gcongr
      _ = 4 * (opNorm x.A * √(C n ω) * (((E n).m : ℝ)⁻¹ * (gv ⬝ᵥ gv))) := mul_one _
  exact LittleOP.of_abs_le ((hN.sub hO).sub hZ) fun n ω => le_rfl

/-- Theorem G.1, last sentence: under Assumptions 2 (with `C = O_p(1)`) and 5, and
`B̂ = O_p(1)` (a hypothesis of the theorem), the feedback term (G.1) satisfies
`Ξ = o_p(1)`. -/
theorem paper_thm_feedback_strict [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hA : ∀ n, AssHet P (E n) (C n) sigLow) (hC : BigOP P C) (hreg : HetReg P E)
    (hB : BigOP P (fun n ω => ((E n).sample ω).Bhat)) :
    LittleOP P (fun n ω => feedbackXi (E n) (E n).K ω) := by
  exact feedback_strict_causal E (fun n => (E n).K) (fun n => (hA n).causalKernel) C sigLow hA
    hC hreg.Lhat hreg.opA hreg.q hB

end LimitsToLearning
