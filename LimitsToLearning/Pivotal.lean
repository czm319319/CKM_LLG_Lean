import LimitsToLearning.ConfidenceBound

/-!
# Theorem I.1, case (a): the pivotal variance estimator

Proves Theorem I.1(a) (`paper_main_th_main_text_case_a`), with the pivotal variance estimator
(I.41) of Appendix I.4.

Route:
1. The unconditional CLT for `Λ_T` straight from `HallHeydeCor31`
   (`tendstoInDistribution_of_martCond`; no `StandardBorelSpace`), then
   `limsup_stat_le_of_lambdaT` for the statistic normalized by the true `σ_{R²}`.
2. `σ²_{R²} ≤ σ̂²_{R²} + o_p(1)` (Appendix I.4): the exact polynomial identity
   `D²Σ̃₁₁ + M²Σ̃₂₂ − 2MDΣ̃₁₂ = A₂x² + A₁x` (`x = σ_ε²`), with the observable approximations
   `Σ̃` of `Σ`, and the error `(1 + 𝓛̂)²σ²_{R²} − (A₂x² + A₁x)/D⁴ = o_p(1)`, written relative to
   `b_T = MSE(0)` and `D`, so that no `O_p(1)` bound on `D` itself is needed.
3. Slutsky-type comparison: on `{σ_{R²} ≥ c, σ̂_{R²} ≥ σ_{R²} − η}` the statistic with `σ̂`
   is below `α` only if the one with `σ_{R²}` is below `α + |α|η/c`; right-continuity of `Φ`.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## 1. The unconditional martingale CLT for a scalar array -/

/-- **Unconditional CLT for a scalar array** `Δ_t = lqDelta ℓ M u t`, straight from
`HallHeydeCor31` (no regular conditional probabilities, so no `StandardBorelSpace`): under the
moment conditions `SrinivMoments`, bounded `𝓗`-measurable coefficients and the martingale
conditions with limit `1`, `∑_t Δ_t ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_of_martCond (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℕ → ℕ) (e : (n : ℕ) → Fin (T n) → Ω → ℝ) (H : ℕ → MeasurableSpace Ω)
    (σ2 δ Cmom : ℝ) (hmom : ∀ n, SrinivMoments P (e n) (H n) σ2 δ Cmom)
    (ℓ : (n : ℕ) → Ω → Fin (T n) → ℝ) (M : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (T n)) ℝ)
    (hℓm : ∀ n t, Measurable[H n] (fun ω => ℓ n ω t))
    (hMm : ∀ n s t, Measurable[H n] (fun ω => M n ω s t))
    (hbdd : ∀ n, ∃ C, ∀ ω s t, |ℓ n ω t| ≤ C ∧ |M n ω s t| ≤ C)
    (hmart : MartCond P T H e σ2 ℓ M 1) :
    TendstoInDistribution (fun n ω => ∑ t, lqDelta (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  classical
  have step := lqDelta_step hmom hℓm hMm hbdd
  have he : ∀ n t, Measurable (e n t) := fun n t => (hmom n).e_meas t
  have hHle : ∀ n, H n ≤ mΩ := fun n => (hmom n).H_le
  set F : ℕ → ℕ → MeasurableSpace Ω := fun n i => H n ⊔ eFil (e n) i with hF
  have hF_le : ∀ n i, F n i ≤ mΩ := fun n i => sup_le (hHle n) (eFil_le (he n) i)
  have hF_mono : ∀ n i, F n i ≤ F n (i + 1) := fun n i =>
    sup_le_sup le_rfl (eFil_mono (e n) (Nat.le_succ i))
  -- the array and its conditional variances, extended by `0`
  set Δ : (n : ℕ) → Fin (T n) → Ω → ℝ := fun n t ω =>
    lqDelta (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t with hΔ
  set W : (n : ℕ) → Fin (T n) → Ω → ℝ := fun n t ω =>
    lqB (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t ^ 2 + 2 * M n ω t t ^ 2 with hW
  set X : ℕ → ℕ → Ω → ℝ := fun n i => if h : i < T n then Δ n ⟨i, h⟩ else 0 with hX
  set V : ℕ → ℕ → Ω → ℝ := fun n i => if h : i < T n then W n ⟨i, h⟩ else 0 with hV
  -- measurability
  have hΔm : ∀ n (t : Fin (T n)), Measurable[F n ((t : ℕ) + 1)] (Δ n t) := by
    intro n t
    have hle : H n ≤ F n ((t : ℕ) + 1) := le_sup_left
    have hes : ∀ s : Fin (T n), (s : ℕ) ≤ t → Measurable[F n ((t : ℕ) + 1)] (e n s) :=
      fun s hs => (measurable_iff_comap_le.2 (le_iSup₂_of_le
        (f := fun (j : Fin (T n)) (_ : (j : ℕ) < t + 1) =>
          MeasurableSpace.comap (e n j) inferInstance) s (by omega) le_rfl)).mono
        le_sup_right le_rfl
    simp only [hΔ, lqDelta, lqB, normU]
    exact (((hℓm n t).mono hle le_rfl).add (measurable_const.mul (Finset.measurable_sum _
      fun s hs => ((hMm n s t).mono hle le_rfl).mul
        ((hes s (Finset.mem_Iio.1 hs).le).div_const _)))).mul ((hes t le_rfl).div_const _) |>.add
      (((hMm n t t).mono hle le_rfl).mul
        ((((hes t le_rfl).div_const _).pow_const 2).sub_const 1))
  have hWm : ∀ n (t : Fin (T n)), Measurable[F n t] (W n t) := by
    intro n t
    have hHG : H n ≤ arrayFiltration (H n) (e n) t := le_arrayFiltration _ _ _
    have : Measurable[arrayFiltration (H n) (e n) t] (W n t) := by
      simp only [hW, lqB, normU]
      exact (((hℓm n t).mono hHG le_rfl).add (measurable_const.mul (Finset.measurable_sum _
        fun s hs => ((hMm n s t).mono hHG le_rfl).mul
          ((measurable_arrayFiltration (H n) (e n) (Finset.mem_Iio.1 hs)).div_const _)))).pow_const
          2 |>.add (measurable_const.mul (((hMm n t t).mono hHG le_rfl).pow_const 2))
    exact this
  have hW0 : ∀ n t ω, 0 ≤ W n t ω := fun n t ω => by simp only [hW]; positivity
  have hWP := fun n (t : Fin (T n)) => (step n t).2.2.setIntegral_eq (hF_le n t)
    (step n t).1 (fun ω => sq_nonneg _) (hW0 n t) (hWm n t)
  have hXm : ∀ n i, Measurable[F n (i + 1)] (X n i) := by
    intro n i
    simp only [hX]
    split_ifs with h
    · exact hΔm n ⟨i, h⟩
    · exact measurable_const
  have hX2 : ∀ n i, Integrable (fun ω => X n i ω ^ 2) P := by
    intro n i
    simp only [hX]
    split_ifs with h
    · exact (step n ⟨i, h⟩).1
    · simp
  have hmds : ∀ n i C, MeasurableSet[F n i] C → ∫ ω in C, X n i ω ∂P = 0 := by
    intro n i C hC
    simp only [hX]
    split_ifs with h
    · exact (step n ⟨i, h⟩).2.1 C hC
    · simp
  have hVm : ∀ n i, Measurable[F n i] (V n i) := by
    intro n i
    simp only [hV]
    split_ifs with h
    · exact hWm n ⟨i, h⟩
    · exact measurable_const
  have hVi : ∀ n i, Integrable (V n i) P := by
    intro n i
    simp only [hV]
    split_ifs with h
    · exact (hWP n ⟨i, h⟩).1
    · exact integrable_const _
  have hVC : ∀ n i C, MeasurableSet[F n i] C →
      ∫ ω in C, X n i ω ^ 2 ∂P = ∫ ω in C, V n i ω ∂P := by
    intro n i C hC
    simp only [hX, hV]
    split_ifs with h
    · exact (hWP n ⟨i, h⟩).2 C hC
    · simp
  have hsumX : ∀ n ω, ∑ i ∈ Finset.range (T n), X n i ω = ∑ t, Δ n t ω :=
    fun n ω => sum_range_dite_fun (Δ n) ω
  have hsumV : ∀ n ω, ∑ i ∈ Finset.range (T n), V n i ω = ∑ t, W n t ω :=
    fun n ω => sum_range_dite_fun (W n) ω
  have hpqv : ∀ c : ℝ, 0 < c → Tendsto (fun n => P {ω | c ≤
      |∑ i ∈ Finset.range (T n), V n i ω - 1|}) atTop (𝓝 0) := by
    intro c hc
    simp only [hsumV]
    exact hmart.pqv c hc
  have hlind : ∀ j : ℕ, ∃ L : ℕ → ℕ → Ω → ℝ,
      (∀ n i, Measurable[F n i] (L n i)) ∧ (∀ n i, Integrable (L n i) P) ∧
      (∀ n i C, MeasurableSet[F n i] C →
        ∫ ω in C, Set.indicator {x : ℝ | 1 / ((j : ℝ) + 1) < |x|} (fun x => x ^ 2) (X n i ω)
          ∂P = ∫ ω in C, L n i ω ∂P) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun n => P {ω | c ≤
        ∑ i ∈ Finset.range (T n), L n i ω}) atTop (𝓝 0) := by
    intro j
    set η : ℝ := 1 / ((j : ℝ) + 1)
    have hη : 0 < η := Nat.one_div_pos_of_nat
    obtain ⟨L, hL0, hLm, hLC, hLs⟩ := hmart.lindeberg η hη
    have hg : Measurable (Set.indicator {x : ℝ | η < |x|} (fun x : ℝ => x ^ 2)) :=
      (measurable_id.pow_const 2).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    have hZi : ∀ n (t : Fin (T n)), Integrable (fun ω =>
        Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2) (Δ n t ω)) P := fun n t =>
      (step n t).1.mono' (hg.comp ((hΔm n t).mono (hF_le n _) le_rfl)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.norm_eq_abs]
          split_ifs
          · rw [abs_of_nonneg (sq_nonneg _)]
          · simp only [abs_zero]; positivity)
    have hLP := fun n (t : Fin (T n)) => (hLC n t).setIntegral_eq (hF_le n t) (hZi n t)
      (fun ω => by simp only [Set.indicator_apply]; split_ifs <;> positivity) (hL0 n t) (hLm n t)
    refine ⟨fun n i => if h : i < T n then L n ⟨i, h⟩ else 0, fun n i => ?_, fun n i => ?_,
      fun n i C hC => ?_, fun c hc => ?_⟩
    · simp only
      split_ifs with h
      · exact hLm n ⟨i, h⟩
      · exact measurable_const
    · simp only
      split_ifs with h
      · exact (hLP n ⟨i, h⟩).1
      · exact integrable_const _
    · simp only [hX]
      split_ifs with h
      · exact (hLP n ⟨i, h⟩).2 C hC
      · simp [(not_lt.2 hη.le : ¬ η < 0)]
    · have := hLs c hc
      refine this.congr fun n => ?_
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [sum_range_dite_fun (L n) ω, abs_of_nonneg (Finset.sum_nonneg fun t _ => hL0 n t ω)]
  have hcf := fun s => tendsto_charFun_sum_of_setIntegral hHH (fun _ => P) T F hF_le hF_mono
    X V hXm hX2 hmds hVm hVi hVC one_pos hpqv hlind s
  have hSm : ∀ n, Measurable (fun ω => ∑ t, Δ n t ω) := fun n =>
    Finset.measurable_sum _ fun t _ => (hΔm n t).mono (hF_le n _) le_rfl
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hSm n).aemeasurable)
    measurable_id.aemeasurable fun s => ?_
  have hlim : charFun ((gaussianReal 0 1).map id) s =
      Complex.exp (-(((1 : ℝ) : ℂ) * (s : ℂ) ^ 2 / 2)) := by
    rw [Measure.map_id, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hlim]
  refine (hcf s).congr fun n => ?_
  rw [charFun_apply_real, integral_map (hSm n).aemeasurable (by fun_prop)]
  congr 1
  funext ω
  rw [hsumX]

/-! ## 2. Second-moment bounds for linear and quadratic forms in `e = (ε_IS', ε_OOS')'` -/

namespace Experiment
variable (E : Experiment Ω)

/-- `E[(v'e)²] ≤ 2(1 + max(C,0))^{1/2} E‖v‖²` for an `𝓗`-measurable coefficient vector `v`
(the bound of `lintegral_vsVec_dot_sq_le`, for a general `v`). -/
lemma lintegral_dot_evec_sq_le {P : Measure Ω} [IsProbabilityMeasure P] {σ2 δ Cmom : ℝ}
    (h : AssHomosk P E σ2 δ Cmom) (v : Ω → Fin (E.T + E.m) → ℝ)
    (hvm : ∀ i, Measurable[E.H] (fun ω => v ω i)) :
    ∫⁻ ω, ENNReal.ofReal ((v ω ⬝ᵥ (fun i => E.evec i ω)) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * √(1 + max Cmom 0)) * ∫⁻ ω, ENNReal.ofReal (eucSq (v ω)) ∂P := by
  have hH := h.assHet_mom
  have k1 := hH.garch_cs_fin0 Finset.univ (fun s ω => v ω (Fin.castAdd E.m s))
    (fun s ω => v ω (Fin.castAdd E.m s) ^ 4)
    (fun s _ => (hvm _).mono (E.H_le_G _) le_rfl) (fun s _ => (hvm _).pow_const 4)
    (fun _ _ _ _ => le_rfl)
  have k2 := hH.garch_cs_fin E.T Finset.univ (fun t ω => v ω (Fin.natAdd E.T t))
    (fun t ω => v ω (Fin.natAdd E.T t) ^ 4)
    (fun t _ => (hvm _).mono (E.H_le_G _) le_rfl) (fun t _ => (hvm _).pow_const 4)
    (fun _ _ _ _ => le_rfl)
  have hvm' : ∀ i, Measurable (fun ω => v ω i) := fun i => (hvm i).mono h.H_le le_rfl
  have key := CondLE.sq_add h.H_le k1 k2
    (Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul (hvm' _))
    (Finset.measurable_sum _ fun t _ => (h.eps_meas _).mul (hvm' _))
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ =>
      ((hvm' (Fin.castAdd E.m s)).pow_const 4).sqrt))
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ =>
      ((hvm' (Fin.natAdd E.T t)).pow_const 4).sqrt))
    (fun ω => by positivity) (fun ω => by positivity) Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at key
  have hsplit : ∀ ω, v ω ⬝ᵥ (fun i => E.evec i ω)
      = (∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω * v ω (Fin.castAdd E.m s))
        + ∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * v ω (Fin.natAdd E.T t) := by
    intro ω
    rw [dotProduct, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [evec, mul_comm]
  have hU : ∀ ω, 2 * (√(1 + max Cmom 0) * ∑ s : Fin E.T, √(v ω (Fin.castAdd E.m s) ^ 4))
      + 2 * (√(1 + max Cmom 0) * ∑ t : Fin E.m, √(v ω (Fin.natAdd E.T t) ^ 4))
      = 2 * √(1 + max Cmom 0) * eucSq (v ω) := by
    intro ω
    rw [eucSq, Fin.sum_univ_add]
    simp only [sqrt_pow_four]
    ring
  calc ∫⁻ ω, ENNReal.ofReal ((v ω ⬝ᵥ (fun i => E.evec i ω)) ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal (((∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω
          * v ω (Fin.castAdd E.m s))
        + ∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * v ω (Fin.natAdd E.T t)) ^ 2) ∂P := by
        simp only [hsplit]
    _ ≤ ∫⁻ ω, ENNReal.ofReal
          (2 * (√(1 + max Cmom 0) * ∑ s : Fin E.T, √(v ω (Fin.castAdd E.m s) ^ 4))
          + 2 * (√(1 + max Cmom 0) * ∑ t : Fin E.m, √(v ω (Fin.natAdd E.T t) ^ 4))) ∂P :=
        key
    _ = ∫⁻ ω, ENNReal.ofReal (2 * √(1 + max Cmom 0)) * ENNReal.ofReal (eucSq (v ω)) ∂P :=
        lintegral_congr fun ω => by rw [hU, ENNReal.ofReal_mul (by positivity)]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Experiment

/-- A linear form `v_n'e_n` with `𝓗`-measurable coefficients and `E‖v_n‖² → 0` is `o_p(1)`. -/
theorem littleOP_dot_evec {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 δ Cmom : ℝ} (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom)
    (v : (n : ℕ) → Ω → Fin ((E n).T + (E n).m) → ℝ)
    (hvm : ∀ n i, Measurable[(E n).H] (fun ω => v n ω i))
    (hv : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (eucSq (v n ω)) ∂P) atTop (𝓝 0)) :
    LittleOP P (fun n ω => v n ω ⬝ᵥ (fun i => (E n).evec i ω)) := by
  refine LittleOP.of_lintegral_sq (fun n => ?_) ?_
  · exact (measurable_dotProduct' (fun i => (hvm n i).mono (hA n).H_le le_rfl)
      (fun i => (hA n).eps_meas _)).aemeasurable
  · have hlim := ENNReal.Tendsto.const_mul hv
      (Or.inr (ENNReal.ofReal_ne_top (r := 2 * √(1 + max Cmom 0))))
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => (E n).lintegral_dot_evec_sq_le (hA n) (v n) (hvm n)

/-- A centred quadratic form `e_n'A_ne_n − σ_ε² tr A_n` with `𝓗`-measurable symmetric `A_n` and
`E tr(A_n²) → 0` is `o_p(1)` (Lemma E.1). -/
theorem littleOP_quad_evec {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 δ Cmom : ℝ} (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom)
    (A : (n : ℕ) → Ω → Matrix (Fin ((E n).T + (E n).m)) (Fin ((E n).T + (E n).m)) ℝ)
    (hAm : ∀ n i j, Measurable[(E n).H] (fun ω => A n ω i j)) (hS : ∀ n ω, (A n ω).IsSymm)
    (hv : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((A n ω * A n ω).trace) ∂P) atTop (𝓝 0)) :
    LittleOP P (fun n ω => quadForm (A n ω) (fun i => (E n).evec i ω)
      - σ2 * (A n ω).trace) := by
  set N : ℕ → ℝ := fun n => (((E n).T + (E n).m : ℕ) : ℝ) with hN
  have hQ := fun n => (hA n).quadHyp_evec (A := fun ω => N n • A n ω)
    (fun i j => (hAm n i j).const_mul _) (fun ω => (hS n ω).smul _)
  refine (paper_lem_quad_conv (fun n => (E n).T + (E n).m) (fun n => (E n).evec)
    (fun n => (E n).H) _ σ2 (1 + max Cmom 0) hQ ?_).2.congr_eventually
    (Eventually.of_forall fun n ω => ?_)
  · refine hv.congr' (Eventually.of_forall fun n => ?_)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    by_cases h0 : N n = 0
    · have : (E n).T + (E n).m = 0 := Nat.cast_eq_zero.1 h0
      have hc : IsEmpty (Fin ((E n).T + (E n).m)) := by rw [this]; infer_instance
      simp [Matrix.trace, Finset.univ_eq_empty]
    · simp_rw [ENNReal.ofReal_mul (mul_self_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      have : 1 / N n ^ 2 * (N n * N n) = 1 := by field_simp
      rw [this, ENNReal.ofReal_one, one_mul]
  · simp only [quadForm_smul, Matrix.trace_smul, smul_eq_mul]
    by_cases h0 : N n = 0
    · have : (E n).T + (E n).m = 0 := Nat.cast_eq_zero.1 h0
      have hc : IsEmpty (Fin ((E n).T + (E n).m)) := by rw [this]; infer_instance
      simp [quadForm, Matrix.trace, Finset.univ_eq_empty, dotProduct]
    · rw [show (((E n).T + (E n).m : ℕ) : ℝ) = N n from rfl]
      field_simp

/-! ## 3. `MSE_OOS − \widehat{MSE} = o_p(1)` and (I.37) -/

omit mΩ in
/-- `tr(𝒦̂'𝒦̂)² ≤ T_OOS tr{(𝒦̂'𝒦̂)²}` (rank bound, via `S = 𝒦̂𝒦̂'` of size `T_OOS`). -/
lemma trace_KtK_sq_le {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) :
    (Kᵀ * K).trace ^ 2 ≤ (m : ℝ) * (Kᵀ * K * (Kᵀ * K)).trace := by
  set S := K * Kᵀ with hS
  have hSs : S.IsSymm := by simp [hS, Matrix.IsSymm, Matrix.transpose_mul]
  have h1 : (Kᵀ * K).trace = ∑ i, S i i := by
    rw [Matrix.trace_mul_comm]; rfl
  have h2 : (Kᵀ * K * (Kᵀ * K)).trace = (S * S).trace := by
    rw [hS, show Kᵀ * K * (Kᵀ * K) = Kᵀ * (K * Kᵀ * K) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, trace_mul_self_eq_sum_sq S hSs]
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => S i i)
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (Nat.cast_nonneg _))
  exact Finset.single_le_sum (f := fun j => S i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

omit mΩ in
/-- `2 T_OOS⁻² tr(𝒦̂'𝒦̂) ≤ T_OOS⁻¹ + T_OOS⁻² tr{(𝒦̂'𝒦̂)²}`. -/
lemma two_trace_KtK_le {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) :
    (1 / (m : ℝ)) ^ 2 * (2 * (Kᵀ * K).trace)
      ≤ 1 / (m : ℝ) + (1 / (m : ℝ)) ^ 2 * (Kᵀ * K * (Kᵀ * K)).trace := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hpos
  have h1 := trace_KtK_sq_le K
  have ht1 : 0 ≤ (Kᵀ * K).trace := by
    rw [Matrix.trace]; exact Finset.sum_nonneg fun i _ => by
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht2 : 0 ≤ (Kᵀ * K * (Kᵀ * K)).trace :=
    trace_mul_self_nonneg (by simp [Matrix.IsSymm, Matrix.transpose_mul])
  have key : 2 * (Kᵀ * K).trace ≤ (m : ℝ) + (Kᵀ * K * (Kᵀ * K)).trace := by
    nlinarith [sq_nonneg ((m : ℝ) - (Kᵀ * K * (Kᵀ * K)).trace)]
  calc (1 / (m : ℝ)) ^ 2 * (2 * (Kᵀ * K).trace)
      ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) + (Kᵀ * K * (Kᵀ * K)).trace) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

namespace Experiment
variable (E : Experiment Ω)
omit mΩ

/-- `∑_j (∑_t g_t 𝒦̂_{tj})² = ‖𝒦̂'g‖²` (the integrand of the interaction condition). -/
lemma interaction_eq (ω : Ω) :
    ∑ j, (∑ t, ((E.sample ω).fO t - (E.sample ω).fs t) * E.K ω t j) ^ 2
      = eucSq ((E.K ω)ᵀ *ᵥ E.gvec ω) := by
  simp only [eucSq, Matrix.mulVec, dotProduct, Matrix.transpose_apply, gvec]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun t _ => by simp [sample, mul_comm]

lemma bias_eq (ω : Ω) :
    ∑ t, ((E.sample ω).fO t - (E.sample ω).fs t) ^ 2 = eucSq (E.gvec ω) := rfl

/-- The coefficient vector of the linear part of `E_OOS[y f̂] − E_OOS[f f̂^s]` (I.37):
`T_OOS⁻¹ (𝒦̂'f_OOS; 𝒦̂f_IS)`. -/
noncomputable def betaVec (ω : Ω) : Fin (E.T + E.m) → ℝ :=
  catV ((1 / (E.m : ℝ)) • ((E.K ω)ᵀ *ᵥ (E.sample ω).fO)) ((1 / (E.m : ℝ)) • (E.K ω *ᵥ (E.sample ω).fIS))

/-- `E_OOS[y f̂] − E_OOS[f f̂^s] = T_OOS⁻¹(f_OOS'𝒦̂ε_IS + ε_OOS'𝒦̂f_IS + ε_OOS'𝒦̂ε_IS)`
(as in the proof of (I.37)), as a linear form plus `−½` times the centred quadratic form of
`A₃`. -/
lemma beta_eq (hm : 0 < E.m) (σ2 : ℝ) (ω : Ω) :
    avgO (fun t => (E.sample ω).yO t * (E.sample ω).fhat t)
        - avgO (fun t => (E.sample ω).fO t * (E.sample ω).fs t)
      = E.betaVec ω ⬝ᵥ (fun i => E.evec i ω)
        - (1 / 2) * (quadForm (E.quad3 ω) (fun i => E.evec i ω) - σ2 * (E.quad3 ω).trace) := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hav : ∀ a b : Fin E.m → ℝ, avgO (fun t => a t * b t) = (a ⬝ᵥ b) / E.m := fun a b => by
    simp [avgO, dotProduct]
  have hfhat : (E.sample ω).fhat = (E.sample ω).fs + E.K ω *ᵥ (E.sample ω).eIS := by
    simp only [Sample.fhat, Sample.fs, Sample.yIS, Matrix.mulVec_add]; rfl
  have hfs : (E.sample ω).fs = E.K ω *ᵥ (E.sample ω).fIS := rfl
  have hyO : (E.sample ω).yO = (E.sample ω).fO + (E.sample ω).eO := rfl
  rw [hav, hav, hfhat, hyO, evec_eq]
  simp only [betaVec, quad3, dotProduct_catV, quadForm_smul, quadForm_catM, Matrix.trace_smul,
    trace_catM, smul_dotProduct, Matrix.zero_mulVec, dotProduct_zero, Matrix.trace_zero,
    smul_eq_mul, transpose_mulVec_dotProduct, dotProduct_transpose_mulVec, add_dotProduct,
    dotProduct_add, hfs]
  rw [dotProduct_comm (E.sample ω).eO (E.K ω *ᵥ (E.sample ω).fIS),
    dotProduct_comm (E.sample ω).eO (E.K ω *ᵥ (E.sample ω).eIS)]
  field_simp
  ring

end Experiment

/-- `E tr(A₃²) = 2 T_OOS⁻² E tr(𝒦̂'𝒦̂) → 0`, from the first condition of
(A.4) and `T_OOS → ∞` (rank bound `two_trace_KtK_le`). -/
lemma tendsto_lintegral_trace_quad3 {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {σ2 : ℝ} (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hllg : LlgConditions P E σ2) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (((E n).quad3 ω * (E n).quad3 ω).trace) ∂P)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => 1 / ((E n).m : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hT2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
      ((1 / ((E n).m : ℝ)) ^ 2 * (((E n).K ω)ᵀ * (E n).K ω * (((E n).K ω)ᵀ * (E n).K ω)).trace)
        ∂P) atTop (𝓝 0) := by
    refine hllg.trace.congr fun n => ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / ((E n).m : ℝ)) ^ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, _root_.one_div_pow]
  have hsum := (ENNReal.tendsto_ofReal hinv).add hT2
  rw [ENNReal.ofReal_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  simp only [Experiment.trace_quad3_sq]
  calc ∫⁻ ω, ENNReal.ofReal ((1 / ((E n).m : ℝ)) ^ 2 * (2 * (((E n).K ω)ᵀ * (E n).K ω).trace))
        ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (1 / ((E n).m : ℝ)) + ENNReal.ofReal ((1 / ((E n).m : ℝ)) ^ 2
          * (((E n).K ω)ᵀ * (E n).K ω * (((E n).K ω)ᵀ * (E n).K ω)).trace)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
          (trace_mul_self_nonneg (by simp [Matrix.IsSymm, Matrix.transpose_mul])))]
        exact ENNReal.ofReal_le_ofReal (two_trace_KtK_le _)
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- `MSE_OOS − \widehat{MSE} = o_p(1)` (in the paper, from the concentration argument in the
proof of Theorem 1): the five forms of (I.9) have second moments `→ 0` under (A.4) and
`T_OOS → ∞`. -/
theorem littleOP_mse_sub_mseHat {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 δ Cmom : ℝ} (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom) (hllg : LlgConditions P E σ2) :
    LittleOP P (fun n ω => ((E n).sample ω).mse - (E n).mseHat σ2 ω) := by
  have hσ : 0 < σ2 := (hA 0).sigEps_pos
  have hinv : Tendsto (fun n => 1 / ((E n).m : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hK := fun n => (hA n).K_meas
  have hf := fun n => (hA n).f_meas
  -- the two linear forms
  have hc : ∀ n, ENNReal.ofReal ((2 / ((E n).m : ℝ)) ^ 2)
      = ENNReal.ofReal (4 / σ2) * ENNReal.ofReal (σ2 / ((E n).m : ℝ) ^ 2) := fun n => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    norm_num
  have hL1 : LittleOP P (fun n ω => (E n).lin1 ω ⬝ᵥ (fun i => (E n).evec i ω)) := by
    refine littleOP_dot_evec E hA (fun n ω => (E n).lin1 ω)
      (fun n i => (E n).measurable_mseLin (hK n) (hf n) 0 i) ?_
    have := ENNReal.Tendsto.const_mul hllg.interaction
      (Or.inr (ENNReal.ofReal_ne_top (r := 4 / σ2)))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Experiment.eucSq_lin1, Experiment.interaction_eq]
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 / ((E n).m : ℝ)) ^ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hc, mul_assoc]
  have hL2 : LittleOP P (fun n ω => (E n).lin2 ω ⬝ᵥ (fun i => (E n).evec i ω)) := by
    refine littleOP_dot_evec E hA (fun n ω => (E n).lin2 ω)
      (fun n i => (E n).measurable_mseLin (hK n) (hf n) 1 i) ?_
    have := ENNReal.Tendsto.const_mul hllg.bias
      (Or.inr (ENNReal.ofReal_ne_top (r := 4 / σ2)))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Experiment.eucSq_lin2, Experiment.bias_eq]
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 / ((E n).m : ℝ)) ^ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hc, mul_assoc]
  -- the three quadratic forms
  have hQk : ∀ k : Fin 3, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
      (((E n).mseQuad ω k * (E n).mseQuad ω k).trace) ∂P) atTop (𝓝 0) →
      LittleOP P (fun n ω => quadForm ((E n).mseQuad ω k) (fun i => (E n).evec i ω)
        - σ2 * ((E n).mseQuad ω k).trace) := fun k h =>
    littleOP_quad_evec E hA (fun n ω => (E n).mseQuad ω k)
      (fun n i j => (E n).measurable_mseQuad (hK n) k i j)
      (fun n ω => (E n).mseQuad_isSymm ω k) h
  have hT2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
      ((1 / ((E n).m : ℝ)) ^ 2 * (((E n).K ω)ᵀ * (E n).K ω * (((E n).K ω)ᵀ * (E n).K ω)).trace)
        ∂P) atTop (𝓝 0) := by
    refine hllg.trace.congr fun n => ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / ((E n).m : ℝ)) ^ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, _root_.one_div_pow]
  have hQ1 := hQk 0 (by
    have : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hinv
    refine this.congr' ((hm.eventually_gt_atTop 0).mono fun n hn => ?_)
    have : ∀ ω, ((E n).mseQuad ω 0 * (E n).mseQuad ω 0).trace = 1 / ((E n).m : ℝ) := fun ω => by
      have hm' : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [show (E n).mseQuad ω 0 = (E n).quad1 ω from rfl, Experiment.trace_quad1_sq]
      field_simp
    simp only [this, lintegral_const, measure_univ, mul_one])
  have hQ2 := hQk 1 (hT2.congr fun n => by
    simp only [show ∀ ω, (E n).mseQuad ω 1 = (E n).quad2 ω from fun _ => rfl,
      Experiment.trace_quad2_sq])
  have hQ3 := hQk 2 ((tendsto_lintegral_trace_quad3 E hm hllg).congr fun n => by
    simp only [show ∀ ω, (E n).mseQuad ω 2 = (E n).quad3 ω from fun _ => rfl])
  refine ((((hL1.add hL2).add hQ1).add hQ2).add hQ3).congr_eventually ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn ω
  have h := (E n).mse_forms hn σ2 ω
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Experiment.mseLin, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  simp only [Pi.add_apply, Experiment.mseHat]
  rw [show (E n).mseQuad ω 0 = (E n).quad1 ω from rfl, show (E n).mseQuad ω 1 = (E n).quad2 ω
    from rfl, show (E n).mseQuad ω 2 = (E n).quad3 ω from rfl]
  simp only [Experiment.mseQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  linarith

/-- (I.37): `E_OOS[y f̂] − E_OOS[f f̂^s] = o_p(1)`, from
`T_OOS⁻² E[‖𝒦̂'f_OOS‖² + ‖𝒦̂f_IS‖²] → 0` and the first condition of (A.4). -/
theorem littleOP_beta {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 δ Cmom : ℝ} (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom) (hllg : LlgConditions P E σ2)
    (hfK : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal (eucSq (((E n).K ω)ᵀ *ᵥ ((E n).sample ω).fO)
        + eucSq ((E n).K ω *ᵥ ((E n).sample ω).fIS)) ∂P) atTop (𝓝 0)) :
    LittleOP P (fun n ω => avgO (fun t => ((E n).sample ω).yO t * ((E n).sample ω).fhat t)
        - avgO (fun t => ((E n).sample ω).fO t * ((E n).sample ω).fs t)) := by
  have hK := fun n => (hA n).K_meas
  have hf := fun n => (hA n).f_meas
  have hv : LittleOP P (fun n ω => (E n).betaVec ω ⬝ᵥ (fun i => (E n).evec i ω)) := by
    refine littleOP_dot_evec E hA (fun n ω => (E n).betaVec ω) (fun n i => ?_) ?_
    · exact measurable_catV_apply
        (x := fun ω => (1 / ((E n).m : ℝ)) • (((E n).K ω)ᵀ *ᵥ ((E n).sample ω).fO))
        (y := fun ω => (1 / ((E n).m : ℝ)) • ((E n).K ω *ᵥ ((E n).sample ω).fIS))
        (fun s => (measurable_mulVec_apply' (fun i j => hK n j i) (fun t => hf n _) s).const_mul _)
        (fun t => (measurable_mulVec_apply' (hK n) (fun s => hf n _) t).const_mul _) i
    · refine hfK.congr fun n => ?_
      simp only [Experiment.betaVec, eucSq_catV, eucSq_smul, ← mul_add]
      simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / ((E n).m : ℝ)) ^ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, _root_.one_div_pow]
  have hq := littleOP_quad_evec E hA (fun n ω => (E n).quad3 ω)
    (fun n i j => (E n).measurable_mseQuad (hK n) 2 i j)
    (fun n ω => (E n).mseQuad_isSymm ω 2) (tendsto_lintegral_trace_quad3 E hm hllg)
  refine (hv.sub (hq.const_mul (1 / 2))).congr_eventually ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn ω
  exact ((E n).beta_eq hn σ2 ω).symm

/-! ## 4. The algebra of (I.39)

With `x = σ_ε²`, `s = T_OOS/T`, `b = MSE(0)`, `â = \widehat{MSE}`, the observable
approximations of the delta-method covariances are
`Σ̃₁₁ = −2x² − s x²σ_V² − 4x²𝓛̂ + 4x s Q̂ + 4xM`, `Σ̃₂₂ = −2x² + 4xD`, `Σ̃₁₂ = −2x² + 4xC`, and
`A₂x² + A₁x = D²Σ̃₁₁ + M²Σ̃₂₂ − 2MDΣ̃₁₂` exactly. The errors `Σ − Σ̃` are
`4x(â − M) + 4xsζ`, `−4x(D − b)` and `−4x(D − b) + 4xY`, where `ζ` is the error of
Proposition I.1 and `Y = E_OOS[yf̂] − E_OOS[ff̂^s]` (I.37). -/

namespace Experiment
variable (E : Experiment Ω)
omit mΩ

/-- `s = T_OOS / T`. -/
noncomputable def pivS : ℝ := (E.m : ℝ) / E.T

/-- `Σ̃₁₁`. -/
noncomputable def St11 (σ2 : ℝ) (ω : Ω) : ℝ :=
  -2 * σ2 ^ 2 - E.pivS * σ2 ^ 2 * E.sigV2 ω - 4 * σ2 ^ 2 * (E.sample ω).Lhat
    + 4 * σ2 * (E.pivS * E.Qhat ω) + 4 * σ2 * (E.sample ω).mse

/-- `Σ̃₂₂`. -/
noncomputable def St22 (σ2 : ℝ) (ω : Ω) : ℝ := -2 * σ2 ^ 2 + 4 * σ2 * (E.sample ω).D

/-- `Σ̃₁₂`. -/
noncomputable def St12 (σ2 : ℝ) (ω : Ω) : ℝ := -2 * σ2 ^ 2 + 4 * σ2 * E.pivC ω

/-- `p(x) = A₂x² + A₁x`. -/
noncomputable def pivQ (x : ℝ) (ω : Ω) : ℝ := E.pivA2 ω * x ^ 2 + E.pivA1 ω * x

/-- The error `ζ` of Proposition I.1 (second display). -/
noncomputable def zetaS (σ2 : ℝ) (ω : Ω) : ℝ :=
  E.sigI2 ω / 4 - (E.Qhat ω - σ2 * (E.sigV2 ω / 2 + (E.T : ℝ) / E.m * (E.sample ω).Lhat))

/-- `Y = E_OOS[y f̂] − E_OOS[f f̂^s]` (I.37). -/
noncomputable def betaY (ω : Ω) : ℝ :=
  avgO (fun t => (E.sample ω).yO t * (E.sample ω).fhat t)
    - avgO (fun t => (E.sample ω).fO t * (E.sample ω).fs t)

lemma avgO_add' {m : ℕ} (a b : Fin m → ℝ) :
    avgO (fun t => a t + b t) = avgO a + avgO b := by
  simp [avgO, Finset.sum_add_distrib, add_div]

lemma avgO_sub_sq {m : ℕ} (a b : Fin m → ℝ) :
    avgO (fun t => (a t - b t) ^ 2)
      = avgO (fun t => a t ^ 2) - 2 * avgO (fun t => a t * b t) + avgO (fun t => b t ^ 2) := by
  have h : ∑ t, (a t - b t) ^ 2 = ∑ t, a t ^ 2 - 2 * ∑ t, a t * b t + ∑ t, b t ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [avgO, h]
  ring

lemma avgO_add_sq {m : ℕ} (a b : Fin m → ℝ) :
    avgO (fun t => (a t + b t) ^ 2)
      = avgO (fun t => a t ^ 2) + 2 * avgO (fun t => a t * b t) + avgO (fun t => b t ^ 2) := by
  have := avgO_sub_sq a (fun t => -b t)
  simp only [sub_neg_eq_add, neg_sq, mul_neg] at this
  rw [this]
  simp only [avgO, Finset.sum_neg_distrib]
  ring

lemma avgO_sq_nonneg {m : ℕ} (a : Fin m → ℝ) : 0 ≤ avgO (fun t => a t ^ 2) :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma D_nonneg (ω : Ω) : 0 ≤ (E.sample ω).D := avgO_sq_nonneg _

lemma mse_nonneg (ω : Ω) : 0 ≤ (E.sample ω).mse := avgO_sq_nonneg _

lemma sigV2_nonneg (ω : Ω) : 0 ≤ E.sigV2 ω := by
  unfold sigV2
  exact mul_nonneg (by positivity)
    (trace_mul_self_nonneg (by simp [Matrix.IsSymm, Matrix.transpose_mul]))

lemma Qhat_nonneg (ω : Ω) : 0 ≤ E.Qhat ω := mul_nonneg (by positivity) (eucSq_nonneg _)

lemma sigI2_nonneg (ω : Ω) : 0 ≤ E.sigI2 ω := mul_nonneg (by positivity) (eucSq_nonneg _)

lemma pivS_nonneg : 0 ≤ E.pivS := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `p(x) = D²Σ̃₁₁ + M²Σ̃₂₂ − 2MDΣ̃₁₂` ((I.39), exactly). -/
lemma pivQ_eq (σ2 : ℝ) (ω : Ω) :
    E.pivQ σ2 ω = (E.sample ω).D ^ 2 * E.St11 σ2 ω + (E.sample ω).mse ^ 2 * E.St22 σ2 ω
      - 2 * (E.sample ω).mse * (E.sample ω).D * E.St12 σ2 ω := by
  simp only [pivQ, pivA1, pivA2, St11, St22, St12, pivS]
  ring

/-- `A₂ = −D²(sσ_V² + 4𝓛̂) − 2(M − D)²` (one-signed). -/
lemma pivA2_eq (ω : Ω) :
    E.pivA2 ω = -((E.sample ω).D ^ 2 * (E.pivS * E.sigV2 ω + 4 * (E.sample ω).Lhat))
      - 2 * ((E.sample ω).mse - (E.sample ω).D) ^ 2 := by
  simp only [pivA2, pivS]
  ring

/-- `A₁ = 4D²(s Q̂) + 4DM E_OOS[f̂²]` (one-signed). -/
lemma pivA1_eq (ω : Ω) :
    E.pivA1 ω = 4 * (E.sample ω).D ^ 2 * (E.pivS * E.Qhat ω)
      + 4 * (E.sample ω).D * (E.sample ω).mse * avgO (fun t => (E.sample ω).fhat t ^ 2) := by
  have hM : (E.sample ω).mse = (E.sample ω).D
      - 2 * avgO (fun t => (E.sample ω).yO t * (E.sample ω).fhat t)
      + avgO (fun t => (E.sample ω).fhat t ^ 2) := avgO_sub_sq _ _
  simp only [pivA1, pivC, pivS]
  rw [hM]
  ring

/-- `Σ₁₁ = 2x² + s x²σ_V² + s xσ_I² + 4x(𝓑̂ + x𝓛̂)` once `T, T_OOS > 0`. -/
lemma Sig11_eq (hT : 0 < E.T) (hm : 0 < E.m) (σ2 : ℝ) (ω : Ω) :
    E.Sig11 σ2 ω = 2 * σ2 ^ 2 + E.pivS * σ2 ^ 2 * E.sigV2 ω + E.pivS * σ2 * E.sigI2 ω
      + 4 * σ2 * ((E.sample ω).Bhat + σ2 * (E.sample ω).Lhat) := by
  have hL : (1 + (E.sample ω).Lhat) ≠ 0 := by
    have := (E.sample ω).Lhat_nonneg; positivity
  have hT' : (E.T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [Sig11, sigMSE2, sigIO2, pivS]
  field_simp

/-- `s σ_I² = 4sQ̂ − 2xsσ_V² − 4x𝓛̂ + 4sζ` once `T, T_OOS > 0`. -/
lemma pivS_sigI2 (hT : 0 < E.T) (hm : 0 < E.m) (σ2 : ℝ) (ω : Ω) :
    E.pivS * E.sigI2 ω = 4 * (E.pivS * E.Qhat ω) - 2 * σ2 * (E.pivS * E.sigV2 ω)
      - 4 * σ2 * (E.sample ω).Lhat + 4 * (E.pivS * E.zetaS σ2 ω) := by
  have hT' : (E.T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [zetaS, pivS]
  field_simp
  ring

lemma Sig11_sub_St11 (hT : 0 < E.T) (hm : 0 < E.m) (σ2 : ℝ) (ω : Ω) :
    E.Sig11 σ2 ω - E.St11 σ2 ω = -4 * σ2 * ((E.sample ω).mse - E.mseHat σ2 ω)
      + 4 * σ2 * (E.pivS * E.zetaS σ2 ω) := by
  rw [E.Sig11_eq hT hm, St11, mseHat]
  have h := E.pivS_sigI2 hT hm σ2 ω
  have e : E.pivS * σ2 * E.sigI2 ω = σ2 * (E.pivS * E.sigI2 ω) := by ring
  rw [e, h]
  ring

lemma St22_eq (σ2 : ℝ) (ω : Ω) :
    E.St22 σ2 ω = E.Sig22 σ2 ω + 4 * σ2 * ((E.sample ω).D - E.mse0 σ2 ω) := by
  simp only [St22, Sig22, mse0]
  ring

lemma St12_eq (σ2 : ℝ) (ω : Ω) :
    E.St12 σ2 ω = E.Sig12 σ2 ω + 4 * σ2 * ((E.sample ω).D - E.mse0 σ2 ω)
      - 4 * σ2 * E.betaY ω := by
  have hF : avgO (fun t => (E.sample ω).fO t * E.gvec ω t)
      = (E.sample ω).a - avgO (fun t => (E.sample ω).fO t * (E.sample ω).fs t) := by
    have := avgO_add' (fun t => (E.sample ω).fO t ^ 2)
      (fun t => -((E.sample ω).fO t * (E.sample ω).fs t))
    simp only [← sub_eq_add_neg] at this
    simp only [gvec, mul_sub, Sample.a, ← sq]
    rw [this]
    simp only [avgO, Finset.sum_neg_distrib, neg_div]
    ring
  simp only [St12, Sig12, mse0, pivC, betaY, hF]
  ring

/-- `(1 + 𝓛̂)²σ²_{R²} = Σ₁₁/b² + (â/b)²Σ₂₂/b² − 2(â/b)Σ₁₂/b²`. -/
lemma sigR22_mul {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) :
    (1 + (E.sample ω).Lhat) ^ 2 * E.sigR22 σ2 ω
      = E.Sig11 σ2 ω / E.mse0 σ2 ω ^ 2
        + (E.mseHat σ2 ω / E.mse0 σ2 ω) ^ 2 * (E.Sig22 σ2 ω / E.mse0 σ2 ω ^ 2)
        - 2 * (E.mseHat σ2 ω / E.mse0 σ2 ω) * (E.Sig12 σ2 ω / E.mse0 σ2 ω ^ 2) := by
  have hb := (E.mse0_pos hσ ω).ne'
  have hL : (1 + (E.sample ω).Lhat) ≠ 0 := by
    have := (E.sample ω).Lhat_nonneg; positivity
  simp only [sigR22]
  field_simp

lemma Sig22_nonneg {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) : 0 ≤ E.Sig22 σ2 ω := by
  have := E.a_nonneg ω
  simp only [Sig22]; positivity

lemma Sig22_le {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) : E.Sig22 σ2 ω ≤ 4 * E.mse0 σ2 ω ^ 2 := by
  have := E.a_nonneg ω
  simp only [Sig22, mse0]
  nlinarith

lemma abs_Sig12_le {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) :
    |E.Sig12 σ2 ω| ≤ 2 * σ2 * E.mse0 σ2 ω + 2 * σ2 * (E.sample ω).Bhat := by
  set F := avgO (fun t => (E.sample ω).fO t * E.gvec ω t)
  have h1 := avgO_add_sq (E.sample ω).fO (E.gvec ω)
  have h2 := avgO_sub_sq (E.sample ω).fO (E.gvec ω)
  have h3 := avgO_sq_nonneg (fun t => (E.sample ω).fO t + E.gvec ω t)
  have h4 := avgO_sq_nonneg (fun t => (E.sample ω).fO t - E.gvec ω t)
  have hB : (E.sample ω).Bhat = avgO (fun t => E.gvec ω t ^ 2) := rfl
  have ha : (E.sample ω).a = avgO (fun t => (E.sample ω).fO t ^ 2) := rfl
  have hF : |F| ≤ ((E.sample ω).a + (E.sample ω).Bhat) / 2 := by
    rw [abs_le]; constructor <;> linarith
  simp only [Sig12, mse0]
  rw [← ha] at h1
  calc |2 * σ2 ^ 2 + 4 * σ2 * F| ≤ 2 * σ2 ^ 2 + 4 * σ2 * |F| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * σ2 ^ 2 + 4 * σ2 * (((E.sample ω).a + (E.sample ω).Bhat) / 2) := by gcongr
    _ = _ := by ring

lemma Bhat_le_mseHat {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) : (E.sample ω).Bhat ≤ E.mseHat σ2 ω := by
  have := (E.sample ω).Lhat_nonneg
  simp only [mseHat]; nlinarith

lemma mseHat_nonneg {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) : 0 ≤ E.mseHat σ2 ω :=
  (E.Bhat_nonneg' ω).trans (E.Bhat_le_mseHat hσ ω)

end Experiment

/-! ## 5. `o_p`/`O_p` calculus off a negligible event -/

section Calculus
variable {P : Measure Ω}

lemma BigOP.of_abs_le_off {X Y : ℕ → Ω → ℝ} {B : ℕ → Set Ω} (hY : BigOP P Y)
    (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ n ω, ω ∉ B n → |X n ω| ≤ |Y n ω|) : BigOP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M, ?_⟩
  filter_upwards [hM, eventually_le_ofReal_of_tendsto_zero hB (half_pos hε)] with n h1 h2
  calc P {ω | M < |X n ω|} ≤ P {ω | M < |Y n ω|} + P (B n) := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        by_cases hb : ω ∈ B n
        · exact Or.inr hb
        · exact Or.inl (lt_of_lt_of_le hω (h n ω hb))
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

lemma BigOP.of_abs_le' {X Y : ℕ → Ω → ℝ} (hY : BigOP P Y) (h : ∀ n ω, |X n ω| ≤ |Y n ω|) :
    BigOP P X :=
  BigOP.of_abs_le_off (B := fun _ => ∅) hY (by simp) fun n ω _ => h n ω

lemma BigOP.const' (c : ℝ) : BigOP P (fun _ _ => c) :=
  BigOP.of_bigO1 (a := fun _ => c) ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

lemma LittleOP.of_eq_off {X Y : ℕ → Ω → ℝ} {B : ℕ → Set Ω} (hY : LittleOP P Y)
    (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ n ω, ω ∉ B n → X n ω = Y n ω) : LittleOP P X :=
  LittleOP.of_abs_le_off hY hB fun n ω hω => le_of_eq (by rw [h n ω hω])

variable [IsFiniteMeasure P]

lemma LittleOP.mulB {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X) (hY : BigOP P Y) :
    LittleOP P (fun n ω => X n ω * Y n ω) := hX.mul_bigOP hY

lemma LittleOP.Bmul {X Y : ℕ → Ω → ℝ} (hX : BigOP P X) (hY : LittleOP P Y) :
    LittleOP P (fun n ω => X n ω * Y n ω) :=
  (hY.mul_bigOP hX).of_abs_le fun n ω => le_of_eq (by simp only [Pi.mul_apply, mul_comm])

lemma LittleOP.add' {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X) (hY : LittleOP P Y) :
    LittleOP P (fun n ω => X n ω + Y n ω) := hX.add hY

lemma BigOP.add' {X Y : ℕ → Ω → ℝ} (hX : BigOP P X) (hY : BigOP P Y) :
    BigOP P (fun n ω => X n ω + Y n ω) := hX.add hY

lemma BigOP.mul' {X Y : ℕ → Ω → ℝ} (hX : BigOP P X) (hY : BigOP P Y) :
    BigOP P (fun n ω => X n ω * Y n ω) := hX.mul hY

omit [IsFiniteMeasure P] in
lemma LittleOP.sub' {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X) (hY : LittleOP P Y) :
    LittleOP P (fun n ω => X n ω - Y n ω) := hX.sub hY

end Calculus

omit mΩ in
/-- The last regrouping of (I.39): with `ũ = Σ̃₁₁/D²` etc.,
`(u + r²v − 2rw) − p/D⁴ = (u − ũ) + (r − r̃)(r + r̃)v + r̃²(v − ṽ) − 2{(r − r̃)w + r̃(w − w̃)}`. -/
lemma piv_regroup {u v w r S1 S2 S3 M D : ℝ} (hD : D ≠ 0) :
    (u + r ^ 2 * v - 2 * r * w) - (D ^ 2 * S1 + M ^ 2 * S2 - 2 * M * D * S3) / D ^ 4
      = (u - S1 / D ^ 2) + ((r - M / D) * ((r + M / D) * v) + (M / D * (M / D))
          * (v - S2 / D ^ 2)) - 2 * ((r - M / D) * w + M / D * (w - S3 / D ^ 2)) := by
  field_simp
  ring

/-! ## 6. The error of (I.39) is `o_p(1)` -/

/-- **(I.39), made precise.** `(1 + 𝓛̂)²σ²_{R²} − p(σ_ε²)/D⁴ = o_p(1)`, from the
four `o_p(1)` relations of Appendix I.4 (`D/b − 1`, `MSE_OOS − \widehat{MSE}`, the error `ζ`
of Proposition I.1, (I.37)), `T_OOS/T = O(1)`, `D` bounded away from zero, and
`A₁, A₂ = O_p(1)`. All error terms are taken relative to `b = MSE(0) ≥ σ_ε²` and `D`; the
one-signed forms of `A₁, A₂` give `sQ̂, sσ_V², 𝓛̂, M − D = O_p(1)`. No `O_p(1)` bound on `D` itself
is used. -/
theorem littleOP_pivotal_err {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 : ℝ} (hσ : 0 < σ2) (hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m)
    (hs : BigO1 (fun n => (E n).pivS))
    (hρ : LittleOP P (fun n ω => ((E n).sample ω).D / (E n).mse0 σ2 ω - 1))
    (hdU : LittleOP P (fun n ω => ((E n).sample ω).mse - (E n).mseHat σ2 ω))
    (hζ : LittleOP P (fun n ω => (E n).zetaS σ2 ω))
    (hY : LittleOP P (fun n ω => (E n).betaY ω))
    (hD : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D))
    (hA1 : BigOP P (fun n ω => (E n).pivA1 ω)) (hA2 : BigOP P (fun n ω => (E n).pivA2 ω)) :
    LittleOP P (fun n ω => (1 + ((E n).sample ω).Lhat) ^ 2 * (E n).sigR22 σ2 ω
      - (E n).pivQ σ2 ω / ((E n).sample ω).D ^ 4) := by
  obtain ⟨c, hc, hDc⟩ := hD
  -- the negligible event
  set B : ℕ → Set Ω := fun n => {ω | ((E n).sample ω).D < c}
    ∪ {ω | 1 / 2 ≤ |((E n).sample ω).D / (E n).mse0 σ2 ω - 1|}
    ∪ {ω | ¬ (0 < (E n).T ∧ 0 < (E n).m)} with hB_def
  have hB : Tendsto (fun n => P (B n)) atTop (𝓝 0) := by
    have h2 := hDc.add (hρ (1 / 2) one_half_pos)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hTm] with n hn
    have h3 : {ω : Ω | ¬ (0 < (E n).T ∧ 0 < (E n).m)} = ∅ := by
      ext ω; simp [hn.1, hn.2]
    simp only [hB_def, h3, Set.union_empty]
    exact measure_union_le _ _
  have hoff : ∀ n ω, ω ∉ B n → c ≤ ((E n).sample ω).D
      ∧ |((E n).sample ω).D / (E n).mse0 σ2 ω - 1| < 1 / 2 ∧ 0 < (E n).T ∧ 0 < (E n).m := by
    intro n ω hω
    simp only [hB_def, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_not] at hω
    exact ⟨hω.1.1, hω.1.2, hω.2⟩
  -- names
  obtain ⟨b, hb⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω, f n ω = (E n).mse0 σ2 ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω, f n ω = ((E n).sample ω).D :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Mv, hMv⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω, f n ω = ((E n).sample ω).mse :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ah, hah⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω, f n ω = (E n).mseHat σ2 ω := ⟨_, fun _ _ => rfl⟩
  have hb_pos : ∀ n ω, 0 < b n ω := fun n ω => by rw [hb]; exact (E n).mse0_pos hσ ω
  have hσb : ∀ n ω, σ2 ≤ b n ω := fun n ω => by
    rw [hb]; have := (E n).a_nonneg ω; simp only [Experiment.mse0]; linarith
  have hD_off : ∀ n ω, ω ∉ B n → c ≤ Dv n ω := fun n ω hω => by
    rw [hDv]; exact (hoff n ω hω).1
  have hDpos : ∀ n ω, ω ∉ B n → 0 < Dv n ω := fun n ω hω => lt_of_lt_of_le hc (hD_off n ω hω)
  -- `1/D`, `b/D`, `1/b`
  have hiD : BigOP P (fun n ω => 1 / Dv n ω) := by
    refine BigOP.of_abs_le_off (BigOP.const' (1 / c)) hB fun n ω hω => ?_
    rw [abs_of_pos (one_div_pos.2 (hDpos n ω hω)), abs_of_pos (one_div_pos.2 hc)]
    exact one_div_le_one_div_of_le hc (hD_off n ω hω)
  have hbD : BigOP P (fun n ω => b n ω / Dv n ω) := by
    refine BigOP.of_abs_le_off (BigOP.const' 2) hB fun n ω hω => ?_
    have h1 := (hoff n ω hω).2.1
    have hbp := hb_pos n ω
    have hD0 := hDpos n ω hω
    rw [← hDv, ← hb] at h1
    rw [abs_of_pos (div_pos hbp hD0), abs_of_pos two_pos, div_le_iff₀ hD0]
    have : Dv n ω / b n ω - 1 > -(1 / 2) := by linarith [neg_abs_le (Dv n ω / b n ω - 1)]
    have : Dv n ω > b n ω / 2 := by
      have h' : Dv n ω / b n ω > 1 / 2 := by linarith
      rw [gt_iff_lt, lt_div_iff₀ hbp] at h'
      linarith
    linarith
  have hib : BigOP P (fun n ω => 1 / b n ω) := by
    refine BigOP.of_abs_le' (BigOP.const' (1 / σ2)) fun n ω => ?_
    rw [abs_of_pos (one_div_pos.2 (hb_pos n ω)), abs_of_pos (one_div_pos.2 hσ)]
    exact one_div_le_one_div_of_le hσ (hσb n ω)
  have hBne : ∀ n ω, ω ∉ B n → Dv n ω ≠ 0 := fun n ω hω => (hDpos n ω hω).ne'
  have hbne : ∀ n ω, b n ω ≠ 0 := fun n ω => (hb_pos n ω).ne'
  have hTm' : ∀ n ω, ω ∉ B n → 0 < (E n).T ∧ 0 < (E n).m := fun n ω hω => (hoff n ω hω).2.2
  -- `M − D`, `M/D`, `sσ_V²`, `𝓛̂`, `sQ̂` are `O_p(1)` (one-signed `A₁`, `A₂`)
  have hA2b : ∀ n ω, (Dv n ω) ^ 2 * ((E n).pivS * (E n).sigV2 ω + 4 * ((E n).sample ω).Lhat)
      + 2 * (Mv n ω - Dv n ω) ^ 2 ≤ |(E n).pivA2 ω| := fun n ω => by
    rw [hDv, hMv, (E n).pivA2_eq ω]
    rw [abs_of_nonpos]
    · linarith
    · have := (E n).pivS_nonneg
      have := (E n).sigV2_nonneg ω
      have := ((E n).sample ω).Lhat_nonneg
      have : 0 ≤ ((E n).sample ω).D ^ 2 * ((E n).pivS * (E n).sigV2 ω
          + 4 * ((E n).sample ω).Lhat) := by positivity
      nlinarith [sq_nonneg (((E n).sample ω).mse - ((E n).sample ω).D)]
  have hpos1 : ∀ n ω, 0 ≤ (E n).pivS * (E n).sigV2 ω + 4 * ((E n).sample ω).Lhat := fun n ω => by
    have := (E n).pivS_nonneg
    have := (E n).sigV2_nonneg ω
    have := ((E n).sample ω).Lhat_nonneg
    positivity
  have hMD : BigOP P (fun n ω => Mv n ω - Dv n ω) := by
    refine BigOP.of_abs_le' ((BigOP.const' 1).add' hA2.abs) fun n ω => ?_
    have h1 := hA2b n ω
    have h2 : 0 ≤ (Dv n ω) ^ 2 * ((E n).pivS * (E n).sigV2 ω + 4 * ((E n).sample ω).Lhat) :=
      mul_nonneg (sq_nonneg _) (hpos1 n ω)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |(E n).pivA2 ω|)]
    nlinarith [abs_nonneg (Mv n ω - Dv n ω), sq_abs (Mv n ω - Dv n ω),
      sq_nonneg (|Mv n ω - Dv n ω| - 1 / 2)]
  have hrt : BigOP P (fun n ω => Mv n ω / Dv n ω) := by
    refine BigOP.of_abs_le_off ((BigOP.const' 1).add' (hMD.abs.mul' (BigOP.const' (1 / c)))) hB
      fun n ω hω => ?_
    have hD0 := hDpos n ω hω
    have e : Mv n ω / Dv n ω = 1 + (Mv n ω - Dv n ω) / Dv n ω := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos hD0, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 + |Mv n ω - Dv n ω| * (1 / c))]
    have : |Mv n ω - Dv n ω| / Dv n ω ≤ |Mv n ω - Dv n ω| * (1 / c) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hc (hD_off n ω hω))
        (abs_nonneg _)
    linarith
  have hc2 : ∀ n ω, ω ∉ B n → c ^ 2 ≤ Dv n ω ^ 2 := fun n ω hω =>
    pow_le_pow_left₀ hc.le (hD_off n ω hω) 2
  have hsV : BigOP P (fun n ω => (E n).pivS * (E n).sigV2 ω) := by
    refine BigOP.of_abs_le_off (hA2.abs.mul' (BigOP.const' (1 / c ^ 2))) hB fun n ω hω => ?_
    have h1 := hA2b n ω
    have h0 : 0 ≤ (E n).pivS * (E n).sigV2 ω :=
      mul_nonneg (E n).pivS_nonneg ((E n).sigV2_nonneg ω)
    have hL := ((E n).sample ω).Lhat_nonneg
    rw [abs_of_nonneg h0, abs_of_nonneg (by positivity), ← div_eq_mul_one_div,
      le_div_iff₀ (by positivity)]
    have := hc2 n ω hω
    nlinarith [sq_nonneg (Mv n ω - Dv n ω), sq_nonneg (Dv n ω)]
  have hLb : BigOP P (fun n ω => ((E n).sample ω).Lhat) := by
    refine BigOP.of_abs_le_off (hA2.abs.mul' (BigOP.const' (1 / c ^ 2))) hB fun n ω hω => ?_
    have h1 := hA2b n ω
    have h0 : 0 ≤ (E n).pivS * (E n).sigV2 ω :=
      mul_nonneg (E n).pivS_nonneg ((E n).sigV2_nonneg ω)
    have hL := ((E n).sample ω).Lhat_nonneg
    rw [abs_of_nonneg hL, abs_of_nonneg (by positivity), ← div_eq_mul_one_div,
      le_div_iff₀ (by positivity)]
    have := hc2 n ω hω
    nlinarith [sq_nonneg (Mv n ω - Dv n ω), sq_nonneg (Dv n ω)]
  have hsQ : BigOP P (fun n ω => (E n).pivS * (E n).Qhat ω) := by
    refine BigOP.of_abs_le_off (hA1.abs.mul' (BigOP.const' (1 / c ^ 2))) hB fun n ω hω => ?_
    have h0 : 0 ≤ (E n).pivS * (E n).Qhat ω := mul_nonneg (E n).pivS_nonneg ((E n).Qhat_nonneg ω)
    have hA := (E n).pivA1_eq ω
    have hX : 0 ≤ 4 * ((E n).sample ω).D * ((E n).sample ω).mse
        * avgO (fun t => ((E n).sample ω).fhat t ^ 2) := by
      have := (E n).D_nonneg ω
      have := (E n).mse_nonneg ω
      have := Experiment.avgO_sq_nonneg (fun t => ((E n).sample ω).fhat t)
      positivity
    have hc2' := hc2 n ω hω
    rw [hDv] at hc2'
    rw [abs_of_nonneg h0, abs_of_nonneg (by positivity), ← div_eq_mul_one_div,
      le_div_iff₀ (by positivity)]
    have key : (E n).pivS * (E n).Qhat ω * c ^ 2 ≤ (E n).pivA1 ω := by
      rw [hA]
      nlinarith [mul_le_mul_of_nonneg_left hc2' h0, sq_nonneg ((E n).sample ω).D]
    exact key.trans (le_abs_self _)
  have hsb := BigOP.of_bigO1 (P := P) hs
  have hsζ : LittleOP P (fun n ω => (E n).pivS * (E n).zetaS σ2 ω) := LittleOP.Bmul hsb hζ
  -- `â/b − M/D = −(M − â)/b + (M/D)(D/b − 1)`
  have hdr : LittleOP P (fun n ω => ah n ω / b n ω - Mv n ω / Dv n ω) := by
    have h := (hdU.mulB hib).neg.add (LittleOP.Bmul hrt hρ)
    refine LittleOP.of_eq_off h hB fun n ω hω => ?_
    have hD0 := hBne n ω hω
    simp only [Pi.add_apply, Pi.neg_apply]
    simp only [hMv, hah, hb, hDv] at hD0 ⊢
    have hb0 := (E n).mse0_pos hσ ω
    field_simp
    ring
  have hr : BigOP P (fun n ω => ah n ω / b n ω) :=
    BigOP.of_abs_le' (hrt.add' hdr.bigOP) fun n ω => le_of_eq (by ring_nf)
  have hr0 : ∀ n ω, 0 ≤ ah n ω / b n ω := fun n ω => by
    rw [hah]; exact div_nonneg ((E n).mseHat_nonneg hσ ω) (hb_pos n ω).le
  have hBr : ∀ n ω, ((E n).sample ω).Bhat / b n ω ≤ ah n ω / b n ω := fun n ω => by
    rw [hah]; exact div_le_div_of_nonneg_right ((E n).Bhat_le_mseHat hσ ω) (hb_pos n ω).le
  -- `v = Σ₂₂/b²`, `w = Σ₁₂/b²`, `u = Σ₁₁/b²` are `O_p(1)`
  have hv : BigOP P (fun n ω => (E n).Sig22 σ2 ω / b n ω ^ 2) := by
    refine BigOP.of_abs_le' (BigOP.const' 4) fun n ω => ?_
    have hb2 : 0 < b n ω ^ 2 := pow_pos (hb_pos n ω) 2
    rw [abs_of_nonneg (div_nonneg ((E n).Sig22_nonneg hσ ω) hb2.le), abs_of_pos four_pos,
      div_le_iff₀ hb2, hb]
    exact (E n).Sig22_le hσ ω
  have hw : BigOP P (fun n ω => (E n).Sig12 σ2 ω / b n ω ^ 2) := by
    refine BigOP.of_abs_le' ((BigOP.const' 2).add' ((BigOP.const' 2).mul' hr)) fun n ω => ?_
    have hbp := hb_pos n ω
    have hb2 : 0 < b n ω ^ 2 := pow_pos hbp 2
    have h1 := (E n).abs_Sig12_le hσ ω
    have hB0 := (E n).Bhat_nonneg' ω
    have hBa := (E n).Bhat_le_mseHat hσ ω
    rw [← hb] at h1
    rw [← hah] at hBa
    have hr0' : (0 : ℝ) ≤ 2 + 2 * (ah n ω / b n ω) := by have := hr0 n ω; positivity
    rw [abs_div, abs_of_pos hb2, abs_of_nonneg hr0', div_le_iff₀ hb2]
    have e : (2 + 2 * (ah n ω / b n ω)) * b n ω ^ 2 = 2 * b n ω ^ 2 + 2 * ah n ω * b n ω := by
      field_simp
    rw [e]
    nlinarith [hσb n ω]
  have hu : BigOP P (fun n ω => (E n).Sig11 σ2 ω / b n ω ^ 2) := by
    refine BigOP.of_abs_le_off (((((BigOP.const' 2).add' hsV).add' ((hsQ.add' hsζ.bigOP.abs).mul'
      (BigOP.const' (4 / σ2)))).add' ((BigOP.const' 4).mul' hr)).add'
      ((BigOP.const' 4).mul' hLb)) hB fun n ω hω => ?_
    obtain ⟨hT, hm⟩ := hTm' n ω hω
    have hbp := hb_pos n ω
    set x := σ2
    set sV := (E n).pivS * (E n).sigV2 ω
    set sQ := (E n).pivS * (E n).Qhat ω
    set sz := (E n).pivS * (E n).zetaS σ2 ω
    set L := ((E n).sample ω).Lhat
    set Bh := ((E n).sample ω).Bhat
    have hsV0 : 0 ≤ sV := mul_nonneg (E n).pivS_nonneg ((E n).sigV2_nonneg ω)
    have hsQ0 : 0 ≤ sQ := mul_nonneg (E n).pivS_nonneg ((E n).Qhat_nonneg ω)
    have hL0 : 0 ≤ L := ((E n).sample ω).Lhat_nonneg
    have hB0 : 0 ≤ Bh := (E n).Bhat_nonneg' ω
    have hsI0 : 0 ≤ (E n).pivS * (E n).sigI2 ω :=
      mul_nonneg (E n).pivS_nonneg ((E n).sigI2_nonneg ω)
    have hsI : (E n).pivS * (E n).sigI2 ω ≤ 4 * sQ + 4 * |sz| := by
      rw [(E n).pivS_sigI2 hT hm σ2 ω]
      nlinarith [le_abs_self sz]
    have e : (E n).Sig11 σ2 ω / b n ω ^ 2 = 2 * (x / b n ω) ^ 2 + sV * (x / b n ω) ^ 2
        + ((E n).pivS * (E n).sigI2 ω) * (x / b n ω ^ 2) + 4 * (Bh / b n ω) * (x / b n ω)
        + 4 * L * (x / b n ω) ^ 2 := by
      rw [(E n).Sig11_eq hT hm σ2 ω]
      field_simp
      ring
    have hxb : x / b n ω ≤ 1 := (div_le_one hbp).2 (hσb n ω)
    have hxb0 : 0 ≤ x / b n ω := div_nonneg hσ.le hbp.le
    have hxb2 : (x / b n ω) ^ 2 ≤ 1 := pow_le_one₀ hxb0 hxb
    have hxbb : x / b n ω ^ 2 ≤ 1 / x := by
      rw [div_le_div_iff₀ (pow_pos hbp 2) hσ]
      nlinarith [hσb n ω]
    have hxbb0 : 0 ≤ x / b n ω ^ 2 := div_nonneg hσ.le (pow_pos hbp 2).le
    have t3 : ((E n).pivS * (E n).sigI2 ω) * (x / b n ω ^ 2) ≤ (4 * sQ + 4 * |sz|) * (1 / x) :=
      mul_le_mul hsI hxbb hxbb0 (by positivity)
    have hBb : Bh / b n ω ≤ ah n ω / b n ω := hBr n ω
    have hBb0 : 0 ≤ Bh / b n ω := div_nonneg hB0 hbp.le
    have t4 : (Bh / b n ω) * (x / b n ω) ≤ ah n ω / b n ω := by
      calc (Bh / b n ω) * (x / b n ω) ≤ (Bh / b n ω) * 1 := mul_le_mul_of_nonneg_left hxb hBb0
        _ ≤ ah n ω / b n ω := by rw [mul_one]; exact hBb
    have hu0 : 0 ≤ (E n).Sig11 σ2 ω / b n ω ^ 2 := by
      rw [e]; positivity
    rw [abs_of_nonneg hu0, e]
    refine le_trans ?_ (le_abs_self _)
    have h4x : (4 * sQ + 4 * |sz|) * (1 / x) = (sQ + |sz|) * (4 / x) := by ring
    rw [← h4x]
    nlinarith [mul_le_mul_of_nonneg_left hxb2 hsV0, mul_le_mul_of_nonneg_left hxb2 hL0]
  -- the three differences
  have hone := (BigOP.const' (P := P) 1).add' hbD
  have hdu : LittleOP P (fun n ω => (E n).Sig11 σ2 ω / b n ω ^ 2
      - (E n).St11 σ2 ω / Dv n ω ^ 2) := by
    have h := (LittleOP.Bmul hu (hρ.mulB (hbD.mul' hone))).add'
      (((hdU.const_mul (-4 * σ2)).add' (hsζ.const_mul (4 * σ2))).mulB (hiD.mul' hiD))
    refine LittleOP.of_eq_off h hB fun n ω hω => ?_
    obtain ⟨hT, hm⟩ := hTm' n ω hω
    have hD0 := hBne n ω hω
    have hS := (E n).Sig11_sub_St11 hT hm σ2 ω
    have hSt : (E n).St11 σ2 ω = (E n).Sig11 σ2 ω + 4 * σ2 * (((E n).sample ω).mse
        - (E n).mseHat σ2 ω) - 4 * σ2 * ((E n).pivS * (E n).zetaS σ2 ω) := by linarith
    simp only [hb, hDv] at hD0 ⊢
    rw [hSt]
    have hb0 := ((E n).mse0_pos hσ ω).ne'
    field_simp
    ring
  have hdv : LittleOP P (fun n ω => (E n).Sig22 σ2 ω / b n ω ^ 2
      - (E n).St22 σ2 ω / Dv n ω ^ 2) := by
    have h := (LittleOP.Bmul hv (hρ.mulB (hbD.mul' hone))).sub'
      ((hρ.mulB (hbD.mul' hiD)).const_mul (4 * σ2))
    refine LittleOP.of_eq_off h hB fun n ω hω => ?_
    have hD0 := hBne n ω hω
    simp only [hb, hDv] at hD0 ⊢
    rw [(E n).St22_eq σ2 ω]
    have hb0 := ((E n).mse0_pos hσ ω).ne'
    field_simp
    ring
  have hdw : LittleOP P (fun n ω => (E n).Sig12 σ2 ω / b n ω ^ 2
      - (E n).St12 σ2 ω / Dv n ω ^ 2) := by
    have h := ((LittleOP.Bmul hw (hρ.mulB (hbD.mul' hone))).sub'
      ((hρ.mulB (hbD.mul' hiD)).const_mul (4 * σ2))).add'
      ((hY.mulB (hiD.mul' hiD)).const_mul (4 * σ2))
    refine LittleOP.of_eq_off h hB fun n ω hω => ?_
    have hD0 := hBne n ω hω
    simp only [hb, hDv] at hD0 ⊢
    rw [(E n).St12_eq σ2 ω]
    have hb0 := ((E n).mse0_pos hσ ω).ne'
    field_simp
    ring
  -- assembly
  have h := (hdu.add' (((hdr.mulB ((hr.add' hrt).mul' hv)).add'
    (LittleOP.Bmul (hrt.mul' hrt) hdv)))).sub'
    (((hdr.mulB hw).add' (LittleOP.Bmul hrt hdw)).const_mul 2)
  refine LittleOP.of_eq_off h hB fun n ω hω => ?_
  have hD0 := hBne n ω hω
  simp only [hb, hDv, hMv, hah] at hD0 ⊢
  rw [(E n).sigR22_mul hσ ω, (E n).pivQ_eq σ2 ω]
  have := piv_regroup (u := (E n).Sig11 σ2 ω / (E n).mse0 σ2 ω ^ 2)
    (v := (E n).Sig22 σ2 ω / (E n).mse0 σ2 ω ^ 2) (w := (E n).Sig12 σ2 ω / (E n).mse0 σ2 ω ^ 2)
    (r := (E n).mseHat σ2 ω / (E n).mse0 σ2 ω) (S1 := (E n).St11 σ2 ω) (S2 := (E n).St22 σ2 ω)
    (S3 := (E n).St12 σ2 ω) (M := ((E n).sample ω).mse) hD0
  rw [← this]

/-! ## 7. The grid minimum `x̄` and `σ²_{R²} ≤ σ̂²_{R²} + o_p(1)` -/

namespace Experiment
variable (E : Experiment Ω)
omit mΩ

lemma withK_K : E.withK E.K = E := rfl

lemma ratio_withK_of_eq {K' : Ω → Matrix (Fin E.m) (Fin E.T) ℝ} (hK : K' = E.K) (ω : Ω) :
    ((E.withK K').sample ω).mse / (1 + ((E.withK K').sample ω).Lhat)
      = (E.sample ω).mse / (1 + (E.sample ω).Lhat) := by
  subst hK; rfl

lemma ratio_nonneg (K' : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    0 ≤ ((E.withK K').sample ω).mse / (1 + ((E.withK K').sample ω).Lhat) :=
  div_nonneg ((E.withK K').mse_nonneg ω) (by have := ((E.withK K').sample ω).Lhat_nonneg; positivity)

lemma xbar_nonneg {ι : Type} [Nonempty ι] (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    0 ≤ E.xbar Kg ω :=
  le_ciInf fun u => E.ratio_nonneg (Kg u) ω

lemma sigHat2_nonneg {ι : Type} (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    0 ≤ E.sigHat2 Kg ω :=
  div_nonneg (Real.iSup_nonneg fun _ => le_max_left _ _) (by positivity)

end Experiment

omit mΩ in
/-- The maximum step after (I.41): with `p(y) = A₂y² + A₁y`, `0 ≤ x` and `0 ≤ x̄`,
`p(x) ≤ max_{0 ≤ y ≤ x̄} max{0, p(y)} + (x − x̄)⁺(2x|A₂| + |A₁|)`. -/
lemma poly_le_iSup_add {A1 A2 x xb : ℝ} (hx : 0 ≤ x) (hxb : 0 ≤ xb) :
    A2 * x ^ 2 + A1 * x ≤ (⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y))
      + max 0 (x - xb) * (2 * x * |A2| + |A1|) := by
  have hbdd : BddAbove (Set.range fun y : Set.Icc (0 : ℝ) xb =>
      max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)) := by
    refine ⟨|A2| * xb ^ 2 + |A1| * xb, ?_⟩
    rintro _ ⟨⟨y, hy0, hy1⟩, rfl⟩
    refine max_le (by positivity) ?_
    have h1 : A2 * y ^ 2 ≤ |A2| * xb ^ 2 :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2)
                                  (abs_nonneg _))
    have h2 : A1 * y ≤ |A1| * xb :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                                exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
    linarith
  have hmem : ∀ y, 0 ≤ y → y ≤ xb →
      A2 * y ^ 2 + A1 * y ≤ ⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y) :=
    fun y hy0 hy1 => (le_max_right _ _).trans
      (le_ciSup hbdd (⟨y, hy0, hy1⟩ : Set.Icc (0 : ℝ) xb))
  have hE : 0 ≤ max 0 (x - xb) * (2 * x * |A2| + |A1|) := by positivity
  rcases le_or_gt x xb with h | h
  · linarith [hmem x hx h]
  · have h1 := hmem xb hxb le_rfl
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ x - xb)]
    have e : A2 * x ^ 2 + A1 * x - (A2 * xb ^ 2 + A1 * xb)
        = (x - xb) * (A2 * (x + xb) + A1) := by ring
    have h2 : (x - xb) * (A2 * (x + xb) + A1) ≤ (x - xb) * (2 * x * |A2| + |A1|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hxx : (0 : ℝ) ≤ x + xb := by linarith
      have : A2 * (x + xb) ≤ |A2| * (x + xb) :=
        (le_abs_self _).trans (le_of_eq (by rw [abs_mul, abs_of_nonneg hxx]))
      have : |A2| * (x + xb) ≤ 2 * x * |A2| := by nlinarith [abs_nonneg A2]
      linarith [le_abs_self A1]
    linarith

/-- `σ_ε² ≤ x̄ + o_p(1)` (Appendix I.4): the LLG bound at every grid point (`hgrid` off `z`;
at `z` from `MSE_OOS − \widehat{MSE} = o_p(1)` and `𝓑̂ ≥ 0`) and a finite union bound. -/
theorem liminfGe_xbar {P : Measure Ω} (E : ℕ → Experiment Ω) {σ2 : ℝ} (_hσ : 0 < σ2)
    {ι : Type} [Fintype ι] (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : ι) (hKz : ∀ n, Kg n z = (E n).K)
    (hdU : LittleOP P (fun n ω => ((E n).sample ω).mse - (E n).mseHat σ2 ω))
    (hgrid : ∀ u, u ≠ z → LiminfGeInProb P
      (fun n ω => (((E n).withK (Kg n u)).sample ω).mse
        / (1 + (((E n).withK (Kg n u)).sample ω).Lhat))
      (fun _ _ => σ2)) :
    LiminfGeInProb P (fun n ω => (E n).xbar (Kg n) ω) (fun _ _ => σ2) := by
  classical
  have : Nonempty ι := ⟨z⟩
  intro δ hδ
  have hu : ∀ u, Tendsto (fun n => P {ω | (((E n).withK (Kg n u)).sample ω).mse
      / (1 + (((E n).withK (Kg n u)).sample ω).Lhat) < σ2 - δ}) atTop (𝓝 0) := by
    intro u
    by_cases huz : u = z
    · subst huz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdU δ hδ)
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [Experiment.ratio_withK_of_eq _ (hKz n)] at hω
      have hL := ((E n).sample ω).Lhat_nonneg
      have hL1 : 0 < 1 + ((E n).sample ω).Lhat := by linarith
      have hB := (E n).Bhat_nonneg' ω
      rw [div_lt_iff₀ hL1] at hω
      simp only [Experiment.mseHat] at hω ⊢
      rw [abs_sub_comm, le_abs]
      left
      nlinarith
    · exact hgrid u huz δ hδ
  have hsum := tendsto_finsetSum Finset.univ fun u _ => hu u
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  exact exists_lt_of_ciInf_lt hω

/-- **`σ²_{R²} ≤ σ̂²_{R²} + o_p(1)`** (Appendix I.4, after (I.41)). -/
theorem liminfGe_sigHat2 {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 : ℝ} (hσ : 0 < σ2) {ι : Type} [Nonempty ι]
    (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hR : LittleOP P (fun n ω => (1 + ((E n).sample ω).Lhat) ^ 2 * (E n).sigR22 σ2 ω
      - (E n).pivQ σ2 ω / ((E n).sample ω).D ^ 4))
    (hxbar : LiminfGeInProb P (fun n ω => (E n).xbar (Kg n) ω) (fun _ _ => σ2))
    (hD : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D))
    (hA1 : BigOP P (fun n ω => (E n).pivA1 ω)) (hA2 : BigOP P (fun n ω => (E n).pivA2 ω)) :
    LiminfGeInProb P (fun n ω => (E n).sigHat2 (Kg n) ω) (fun n ω => (E n).sigR22 σ2 ω) := by
  obtain ⟨c, hc, hDc⟩ := hD
  -- `(σ_ε² − x̄)⁺ = o_p(1)`
  have hpos : LittleOP P (fun n ω => max 0 (σ2 - (E n).xbar (Kg n) ω)) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hxbar (ε / 2)
      (half_pos hε)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_of_nonneg (le_max_left _ _)] at hω
    rcases le_total (σ2 - (E n).xbar (Kg n) ω) 0 with h | h
    · rw [max_eq_left h] at hω; linarith
    · rw [max_eq_right h] at hω; linarith
  have hE1 := hpos.mulB (((BigOP.const' (2 * σ2)).mul' hA2.abs).add' hA1.abs)
  have hRa : LittleOP P (fun n ω => |(1 + ((E n).sample ω).Lhat) ^ 2 * (E n).sigR22 σ2 ω
      - (E n).pivQ σ2 ω / ((E n).sample ω).D ^ 4|) :=
    LittleOP.of_abs_le hR fun n ω => le_of_eq (abs_abs _)
  have hErr := (hE1.const_mul (1 / c ^ 4)).add' hRa
  intro δ hδ
  have h2 := (hErr δ hδ).add hDc
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set L := ((E n).sample ω).Lhat
  set D := ((E n).sample ω).D
  have hL1 : 1 ≤ (1 + L) ^ 2 := by have := ((E n).sample ω).Lhat_nonneg; nlinarith
  have hD4 : c ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ hc.le h2 4
  have hDp : 0 < D := lt_of_lt_of_le hc h2
  have hden : c ^ 4 ≤ (1 + L) ^ 2 * D ^ 4 := by nlinarith [pow_pos hDp 4]
  have hden0 : 0 < (1 + L) ^ 2 * D ^ 4 := by positivity
  set S := ⨆ y : Set.Icc (0 : ℝ) ((E n).xbar (Kg n) ω),
    max 0 ((E n).pivA2 ω * (y : ℝ) ^ 2 + (E n).pivA1 ω * y)
  set E1 := max 0 (σ2 - (E n).xbar (Kg n) ω) * (2 * σ2 * |(E n).pivA2 ω| + |(E n).pivA1 ω|)
  have hE10 : 0 ≤ E1 := by positivity
  have hpoly : (E n).pivQ σ2 ω ≤ S + E1 :=
    poly_le_iSup_add hσ.le ((E n).xbar_nonneg (Kg n) ω)
  set R := (1 + L) ^ 2 * (E n).sigR22 σ2 ω - (E n).pivQ σ2 ω / D ^ 4
  have hsig : (E n).sigR22 σ2 ω = ((E n).pivQ σ2 ω / D ^ 4 + R) / (1 + L) ^ 2 := by
    have e : (E n).pivQ σ2 ω / D ^ 4 + R = (1 + L) ^ 2 * (E n).sigR22 σ2 ω := by
      simp only [R]; ring
    have hLne : (1 + L) ≠ 0 := by
      have := ((E n).sample ω).Lhat_nonneg; positivity
    rw [e]; field_simp
  have hhat : (E n).sigHat2 (Kg n) ω = S / ((1 + L) ^ 2 * D ^ 4) := rfl
  have hk1 : (E n).pivQ σ2 ω / D ^ 4 / (1 + L) ^ 2 ≤ S / ((1 + L) ^ 2 * D ^ 4)
      + E1 / ((1 + L) ^ 2 * D ^ 4) := by
    rw [div_div, mul_comm (D ^ 4), ← add_div]
    exact div_le_div_of_nonneg_right hpoly hden0.le
  have hk2 : E1 / ((1 + L) ^ 2 * D ^ 4) ≤ 1 / c ^ 4 * E1 := by
    calc E1 / ((1 + L) ^ 2 * D ^ 4) ≤ E1 / c ^ 4 :=
          div_le_div_of_nonneg_left hE10 (by positivity) hden
      _ = 1 / c ^ 4 * E1 := by ring
  have hk3 : R / (1 + L) ^ 2 ≤ |R| := by
    refine (div_le_div_of_nonneg_right (le_abs_self R) (by positivity)).trans ?_
    exact div_le_self (abs_nonneg _) hL1
  have hfin : (E n).sigR22 σ2 ω ≤ (E n).sigHat2 (Kg n) ω + (1 / c ^ 4 * E1 + |R|) := by
    rw [hsig, hhat, add_div]
    linarith
  have h3 : abs (1 / c ^ 4 * E1 + |R|) < δ := h1
  rw [abs_of_nonneg (by positivity)] at h3
  linarith

/-! ## 8. Standard normal facts, Slutsky with a conservative scale, and the confidence bound -/

section Gauss

lemma gaussian_singleton (z : ℝ) : gaussianReal 0 1 {z} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)

/-- `Φ(−z) = 1 − Φ(z)`. -/
lemma gaussian_cdf_neg (z : ℝ) :
    cdf (gaussianReal 0 1) (-z) = 1 - cdf (gaussianReal 0 1) z := by
  set μ := gaussianReal 0 1
  have h1 : μ (Set.Iic (-z)) = μ (Set.Ici z) := by
    have hmap : μ.map (fun x => -x) = μ := by
      simp only [μ, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x; simp [neg_le_neg_iff]
  have h2 : μ (Set.Ici z) = μ (Set.Ioi z) := measure_congr (Ioi_ae_eq_Ici' (gaussian_singleton z)).symm
  have h3 : μ (Set.Ioi z) = 1 - μ (Set.Iic z) := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
  have key : ENNReal.ofReal (cdf μ (-z)) = ENNReal.ofReal (1 - cdf μ z) := by
    rw [ofReal_cdf, h1, h2, h3, ENNReal.ofReal_sub _ (cdf_nonneg _ _), ENNReal.ofReal_one,
      ofReal_cdf]
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _)
    (by linarith [cdf_le_one μ z])).1 key

lemma gaussian_cdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have := gaussian_cdf_neg 0
  rw [neg_zero] at this
  linarith

/-- `Φ(x) < 1/2` for `x < 0` (the Gaussian density is positive). -/
lemma gaussian_cdf_lt_half {x : ℝ} (hx : x < 0) : cdf (gaussianReal 0 1) x < 1 / 2 := by
  have hI : 0 < gaussianReal 0 1 (Set.Ioc x 0) := by
    rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
    have hs : Function.support (gaussianPDF 0 1) = Set.univ :=
      Set.eq_univ_of_forall fun y => (gaussianPDF_pos 0 one_ne_zero y).ne'
    rw [hs, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.2 (by linarith)
  rw [← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc,
    ENNReal.ofReal_pos] at hI
  rw [← gaussian_cdf_zero]
  linarith

end Gauss

/-- **Conservative Slutsky step** (proof of Theorem I.1(a)): if
`limsup P(N/σ < α) ≤ Φ(α)` for every `α ≤ 0`, `σ ≥ c > 0` with probability `→ 1`, and
`P(σ̂ < σ − η) → 0` for every `η > 0` (with `σ̂ ≥ 0`), then for every `α ≤ 0`,
`limsup P(σ̂ = 0 or N/σ̂ < α) ≤ Φ(α)`. On `{σ ≥ c, σ̂ ≥ σ − η}` with `η ≤ c/2`, `σ̂ > 0` and
`N/σ̂ < α` forces `N/σ < α(1 − η/c)`; then `η ↓ 0` by right-continuity of `Φ`. -/
theorem limsup_hat_le {P : Measure Ω} [IsProbabilityMeasure P] (N σ σh : ℕ → Ω → ℝ)
    (_hσh0 : ∀ n ω, 0 ≤ σh n ω) {c : ℝ} (hc : 0 < c)
    (hσc : Tendsto (fun n => P {ω | σ n ω < c}) atTop (𝓝 0))
    (hclose : ∀ η : ℝ, 0 < η → Tendsto (fun n => P {ω | σh n ω < σ n ω - η}) atTop (𝓝 0))
    (hlim : ∀ α : ℝ, α ≤ 0 → limsup (fun n => P {ω | N n ω / σ n ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) :
    ∀ α : ℝ, α ≤ 0 → limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
  intro α hα
  have key : ∀ η : ℝ, 0 < η → η ≤ c / 2 →
      limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α * (1 - η / c))) := by
    intro η hη hηc
    have hηc' : η / c ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
    have hα' : α * (1 - η / c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα (by linarith)
    have hsub : ∀ n, P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α}
        ≤ P {ω | N n ω / σ n ω < α * (1 - η / c)}
          + (P {ω | σ n ω < c} + P {ω | σh n ω < σ n ω - η}) := by
      intro n
      refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_union_le _ _)))
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have hσp : 0 < σ n ω := lt_of_lt_of_le hc h2
      have hσh : c / 2 ≤ σh n ω := by linarith
      have hσhp : 0 < σh n ω := lt_of_lt_of_le (half_pos hc) hσh
      rcases hω with h0 | hlt
      · exact hσhp.ne' h0
      · rw [div_lt_iff₀ hσhp] at hlt
        rw [le_div_iff₀ hσp] at h1
        have e1 : α * σh n ω ≤ α * (σ n ω - η) := mul_le_mul_of_nonpos_left h3 hα
        have e2 : α * (σ n ω - η) ≤ α * (1 - η / c) * σ n ω := by
          have : α * (1 - η / c) * σ n ω = α * σ n ω - α * η * (σ n ω / c) := by
            field_simp
          rw [this]
          have hσc1 : 1 ≤ σ n ω / c := by rw [le_div_iff₀ hc]; linarith
          nlinarith [mul_nonneg (neg_nonneg.2 hα) hη.le]
        linarith
    have hz : Tendsto (fun n => P {ω | σ n ω < c} + P {ω | σh n ω < σ n ω - η}) atTop (𝓝 0) := by
      simpa using hσc.add (hclose η hη)
    calc limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α}) atTop
        ≤ limsup (fun n => P {ω | N n ω / σ n ω < α * (1 - η / c)}
          + (P {ω | σ n ω < c} + P {ω | σh n ω < σ n ω - η})) atTop :=
          limsup_le_limsup (Eventually.of_forall hsub)
      _ ≤ limsup (fun n => P {ω | N n ω / σ n ω < α * (1 - η / c)}) atTop
          + limsup (fun n => P {ω | σ n ω < c} + P {ω | σh n ω < σ n ω - η}) atTop :=
          ENNReal.limsup_add_le _ _
      _ = limsup (fun n => P {ω | N n ω / σ n ω < α * (1 - η / c)}) atTop := by
          rw [hz.limsup_eq, add_zero]
      _ ≤ _ := hlim _ hα'
  -- `η ↓ 0`: right-continuity of `Φ` at `α`
  have hg : Tendsto (fun η : ℝ => α * (1 - η / c)) (𝓝[>] 0) (𝓝[Set.Ici α] α) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous (fun η : ℝ => α * (1 - η / c)) := by fun_prop
      have h : Tendsto (fun η : ℝ => α * (1 - η / c)) (𝓝[>] (0 : ℝ))
          (𝓝 (α * (1 - 0 / c))) := (this.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [Set.mem_Ici]
      have : 0 ≤ -α * (η / c) := mul_nonneg (neg_nonneg.2 hα) (div_nonneg (le_of_lt hη) hc.le)
      nlinarith
  have hcdf := ((cdf (gaussianReal 0 1)).right_continuous α).tendsto.comp hg
  have hlim' := ENNReal.tendsto_ofReal hcdf
  refine ge_of_tendsto hlim' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hc)] with η hη
  exact key η hη.1 hη.2.le

/-- **From the limsup bound to the confidence bound** (I.3): for
`0 < γ ≤ 1/2` and `Φ(z_{1−γ}) = 1 − γ` (so `z_{1−γ} ≥ 0` and `Φ(−z_{1−γ}) = γ`),
`liminf P(R̂²_LB − z_{1−γ}σ̂/√T_OOS ≤ R̃²_*) ≥ 1 − γ`. -/
theorem liminf_conf_of_limsup {P : Measure Ω} [IsProbabilityMeasure P]
    (Rt RLB σh : ℕ → Ω → ℝ) (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 0 < m n)
    (hσh0 : ∀ n ω, 0 ≤ σh n ω)
    (hlim : ∀ α : ℝ, α ≤ 0 → limsup (fun n => P {ω | σh n ω = 0 ∨
        Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) :
    ∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          RLB n ω - zq * σh n ω / Real.sqrt (m n : ℝ) ≤ Rt n ω}) atTop := by
  intro γ zq hγ hγ2 hzq
  have hz0 : 0 ≤ zq := by
    by_contra h
    have := gaussian_cdf_lt_half (not_le.1 h)
    linarith
  have hneg : cdf (gaussianReal 0 1) (-zq) = γ := by rw [gaussian_cdf_neg, hzq]; ring
  have hbad := hlim (-zq) (neg_nonpos.2 hz0)
  rw [hneg] at hbad
  have hle : ∀ᶠ n in atTop, 1 - P {ω | σh n ω = 0 ∨
      Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < -zq}
      ≤ P {ω | RLB n ω - zq * σh n ω / Real.sqrt (m n : ℝ) ≤ Rt n ω} := by
    filter_upwards [hm] with n hn
    rw [tsub_le_iff_right]
    set G := {ω | RLB n ω - zq * σh n ω / Real.sqrt (m n : ℝ) ≤ Rt n ω}
    calc (1 : ENNReal) = P (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P G + P Gᶜ := measure_union_le _ _
      _ ≤ _ := by
        refine add_le_add le_rfl (measure_mono fun ω hω => ?_)
        simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hsq : 0 < Real.sqrt (m n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
        rcases (hσh0 n ω).eq_or_lt with h0 | hpos
        · exact Or.inl h0.symm
        · right
          rw [div_lt_iff₀ hpos]
          have : Rt n ω - RLB n ω < -(zq * σh n ω / Real.sqrt (m n : ℝ)) := by linarith
          have h2 := mul_lt_mul_of_pos_left this hsq
          have h3 : Real.sqrt (m n : ℝ) * -(zq * σh n ω / Real.sqrt (m n : ℝ))
              = -zq * σh n ω := by field_simp
          rw [h3] at h2
          exact h2
  calc ENNReal.ofReal (1 - γ) = 1 - ENNReal.ofReal γ := by
        rw [ENNReal.ofReal_sub _ hγ.le, ENNReal.ofReal_one]
    _ ≤ 1 - limsup (fun n => P {ω | σh n ω = 0 ∨
        Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < -zq}) atTop := tsub_le_tsub_left hbad 1
    _ = liminf (fun n => 1 - P {ω | σh n ω = 0 ∨
        Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < -zq}) atTop :=
        (ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top).symm
    _ ≤ _ := liminf_le_liminf hle

/-! ## 8a. Steps of the case-(a) proof as separate lemmas

`σ²_{R²} ≤ σ̂²_{R²} + o_p(1)` and `σ̂_{R²} ≥ σ_{R²} − o_p(1)` from the hypotheses of
`paper_main_th_main_text_case_a` that they use (also used for Lemma K.1). -/

/-- **Case-(a) conditions ⇒ `σ²_{R²} ≤ σ̂²_{R²} + o_p(1)`** (Appendix I.4): the premises of
`liminfGe_sigHat2` (`littleOP_pivotal_err`, `liminfGe_xbar`), derived from the hypotheses of
`paper_main_th_main_text_case_a` that they need (same binder names). -/
theorem liminfGe_sigHat2_of_caseA {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    {ι : Type} [Fintype ι] (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : ι) (hKz : ∀ n, Kg n z = (E n).K)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hllg : LlgConditions P E sigEps)
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (hv : SuperShortConditions P E)
    (hratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((E n).T : ℝ) / (E n).m ∧ ((E n).T : ℝ) / (E n).m ≤ C)
    (hD : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D))
    (hA1 : BigOP P (fun n ω => (E n).pivA1 ω))
    (hA2 : BigOP P (fun n ω => (E n).pivA2 ω))
    (hfK : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal (eucSq (((E n).K ω)ᵀ *ᵥ ((E n).sample ω).fO)
        + eucSq ((E n).K ω *ᵥ ((E n).sample ω).fIS)) ∂P) atTop (𝓝 0))
    (hgrid : ∀ u, u ≠ z → LiminfGeInProb P
      (fun n ω => (((E n).withK (Kg n u)).sample ω).mse
        / (1 + (((E n).withK (Kg n u)).sample ω).Lhat))
      (fun _ _ => sigEps)) :
    LiminfGeInProb P (fun n ω => (E n).sigHat2 (Kg n) ω) (fun n ω => (E n).sigR22 sigEps ω) := by
  have hσ : 0 < sigEps := (hA 0).sigEps_pos
  obtain ⟨c0, C0, hc0, hrat⟩ := hratio
  -- `T, T_OOS > 0` eventually and `s = T_OOS/T ≤ 1/c₀`
  have hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hrat, hm.eventually_gt_atTop 0] with n h1 hn
    refine ⟨Nat.pos_of_ne_zero fun hT0 => ?_, hn⟩
    have := h1.1
    rw [hT0, Nat.cast_zero, zero_div] at this
    linarith
  have hs : BigO1 (fun n => (E n).pivS) := by
    refine ⟨1 / c0, ?_⟩
    filter_upwards [hrat, hTm] with n h1 h2
    have hT : (0 : ℝ) < (E n).T := Nat.cast_pos.2 h2.1
    have hmR : (0 : ℝ) < (E n).m := Nat.cast_pos.2 h2.2
    rw [abs_of_nonneg (E n).pivS_nonneg, Experiment.pivS,
      show ((E n).m : ℝ) / (E n).T = 1 / (((E n).T : ℝ) / (E n).m) by field_simp]
    exact one_div_le_one_div_of_le hc0 h1.1
  have hρ := littleOP_D_div_mse0 E hm hA hfourth
  have hdU := littleOP_mse_sub_mseHat E hm hA hllg
  have hζ : LittleOP P (fun n ω => (E n).zetaS sigEps ω) :=
    (paper_super_short_estim E sigEps δ Cmom hA hv).2.1
  have hY : LittleOP P (fun n ω => (E n).betaY ω) := littleOP_beta E hm hA hllg hfK
  have hR := littleOP_pivotal_err E hσ hTm hs hρ hdU hζ hY hD hA1 hA2
  have hxbar := liminfGe_xbar E hσ Kg z hKz hdU hgrid
  have : Nonempty ι := ⟨z⟩
  exact liminfGe_sigHat2 E hσ Kg hR hxbar hD hA1 hA2

/-- **`σ̂_{R²} ≥ σ_{R²} − o_p(1)`** (with Assumption 11): from `σ²_{R²} ≤ σ̂²_{R²} + o_p(1)`
and `σ_{R²}` bounded away from zero in probability. -/
theorem liminfGe_sigHat_of_sq {P : Measure Ω} (E : ℕ → Experiment Ω) {σ2 : ℝ}
    {ι : Type} (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hhat : LiminfGeInProb P (fun n ω => (E n).sigHat2 (Kg n) ω)
      (fun n ω => (E n).sigR22 σ2 ω))
    (hnondeg : AwayFromZeroInProb P (fun n ω => (E n).sigR2 σ2 ω)) :
    LiminfGeInProb P (fun n ω => (E n).sigHat (Kg n) ω) (fun n ω => (E n).sigR2 σ2 ω) := by
  obtain ⟨c, hc, hσc⟩ := hnondeg
  intro η hη
  have h2 := (hhat (η * c) (mul_pos hη hc)).add hσc
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hσp : 0 < (E n).sigR2 σ2 ω := lt_of_lt_of_le hc h2
  have hh0 := Real.sqrt_nonneg ((E n).sigHat2 (Kg n) ω)
  have hσ2 : (E n).sigR2 σ2 ω ^ 2 = (E n).sigR22 σ2 ω := by
    rw [Experiment.sigR2, Real.sq_sqrt]
    by_contra hneg
    have : (E n).sigR2 σ2 ω = 0 := Real.sqrt_eq_zero'.2 (not_le.1 hneg).le
    linarith
  have hh2 : (E n).sigHat (Kg n) ω ^ 2 = (E n).sigHat2 (Kg n) ω :=
    Real.sq_sqrt ((E n).sigHat2_nonneg (Kg n) ω)
  have hlt : (E n).sigHat (Kg n) ω < (E n).sigR2 σ2 ω - η := hω
  have hη' : η ≤ (E n).sigR2 σ2 ω := by
    have : 0 ≤ (E n).sigHat (Kg n) ω := hh0
    linarith
  have : (E n).sigHat (Kg n) ω ^ 2 < ((E n).sigR2 σ2 ω - η) ^ 2 :=
    pow_lt_pow_left₀ hlt hh0 two_ne_zero
  nlinarith

/-- **Case-(a) conditions ⇒ `σ̂_{R²} ≥ σ_{R²} − o_p(1)`**: `liminfGe_sigHat2_of_caseA` and
`liminfGe_sigHat_of_sq`, with Assumption 11 (`hnondeg`). -/
theorem liminfGe_sigHat_of_caseA {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    {ι : Type} [Fintype ι] (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : ι) (hKz : ∀ n, Kg n z = (E n).K)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hllg : LlgConditions P E sigEps)
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (hnondeg : AwayFromZeroInProb P (fun n ω => (E n).sigR2 sigEps ω))
    (hv : SuperShortConditions P E)
    (hratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((E n).T : ℝ) / (E n).m ∧ ((E n).T : ℝ) / (E n).m ≤ C)
    (hD : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D))
    (hA1 : BigOP P (fun n ω => (E n).pivA1 ω))
    (hA2 : BigOP P (fun n ω => (E n).pivA2 ω))
    (hfK : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal (eucSq (((E n).K ω)ᵀ *ᵥ ((E n).sample ω).fO)
        + eucSq ((E n).K ω *ᵥ ((E n).sample ω).fIS)) ∂P) atTop (𝓝 0))
    (hgrid : ∀ u, u ≠ z → LiminfGeInProb P
      (fun n ω => (((E n).withK (Kg n u)).sample ω).mse
        / (1 + (((E n).withK (Kg n u)).sample ω).Lhat))
      (fun _ _ => sigEps)) :
    LiminfGeInProb P (fun n ω => (E n).sigHat (Kg n) ω) (fun n ω => (E n).sigR2 sigEps ω) :=
  liminfGe_sigHat_of_sq E Kg (liminfGe_sigHat2_of_caseA E sigEps δ Cmom Kg z hKz hm hA hllg
    hfourth hv hratio hD hA1 hA2 hfK hgrid) hnondeg

/-! ## 9. Theorem I.1, case (a) -/

/-- The unconditional CLT for `Λ_T` (I.14) under the case-(a) moment
conditions and the martingale conditions of Theorem I.2 with limit `1`: `Λ_T ⇒ N(0, 1)`.
Only `T, T_OOS > 0` eventually is needed (in `paper_main_th_main_text_case_a` this comes from
`hratio` and `T_OOS → ∞`). Also used in the proof of Theorem I.1(b) (the `Λ_T` CLT for
`f̂_⊥`). -/
theorem lambdaT_tendsto_of_caseA (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hthird : ∀ n t,
      CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0))
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (hLam : MartCond P (fun n => (E n).T + (E n).m) (fun n => (E n).H) (fun n => (E n).evec)
      sigEps (fun n ω => (E n).lamLin sigEps ω) (fun n ω => (E n).lamMat sigEps ω) 1) :
    TendstoInDistribution (fun n ω => (E n).LambdaT sigEps ω) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  classical
  have hσ : 0 < sigEps := (hA 0).sigEps_pos
  have hHle : ∀ n, (E n).H ≤ mΩ := fun n => (hA n).H_le
  obtain ⟨p, hpd⟩ : ∃ p : ℕ → Prop, ∀ n, p n ↔ 0 < (E n).T ∧ 0 < (E n).m := ⟨_, fun _ => Iff.rfl⟩
  have hp : ∀ᶠ n in atTop, p n := hTm.mono fun n hn => (hpd n).2 hn
  have hmart := hLam.smul_ite p hp 1
  rw [one_pow] at hmart
  have hmom : ∀ n, SrinivMoments P (E n).evec (E n).H sigEps δ Cmom := fun n =>
    (E n).srinivMoments_evec (hA n) (hthird n) (hfourth n)
  have hLm : ∀ n t, Measurable[(E n).H] (fun ω => (E n).lamLin sigEps ω t) := fun n =>
    (E n).measurable_lamLin (hA n).K_meas (hA n).f_meas sigEps
  have hMm : ∀ n s t, Measurable[(E n).H] (fun ω => (E n).lamMat sigEps ω s t) := fun n =>
    (E n).measurable_lamMat (hA n).K_meas (hA n).f_meas sigEps
  have hΛD := tendstoInDistribution_of_martCond hHH (fun n => (E n).T + (E n).m)
    (fun n => (E n).evec) (fun n => (E n).H) sigEps δ Cmom hmom
    (fun n ω => if p n then (1 : ℝ) • (E n).lamLin sigEps ω else 0)
    (fun n ω => if p n then (1 : ℝ) • (E n).lamMat sigEps ω else 0)
    (fun n t => by
      by_cases hn : p n
      · simp only [hn, ↓reduceIte, one_smul]; exact hLm n t
      · simp only [hn, ↓reduceIte, Pi.zero_apply]; exact measurable_const)
    (fun n s t => by
      by_cases hn : p n
      · simp only [hn, ↓reduceIte, one_smul]; exact hMm n s t
      · simp only [hn, ↓reduceIte, Matrix.zero_apply]; exact measurable_const)
    (fun n => ⟨1, fun ω s t => by
      by_cases hn : p n
      · obtain ⟨hTn, hmn⟩ := (hpd n).1 hn
        simp only [hn, ↓reduceIte, one_smul]
        exact ⟨(E n).abs_lamLin_le hσ hTn hmn ω t, (E n).abs_lamMat_le hσ hTn hmn ω s t⟩
      · simp [hn]⟩)
    hmart
  have hΛeq : ∀ᶠ n in atTop, ∀ ω, (∑ t, lqDelta (if p n then (1 : ℝ) • (E n).lamLin sigEps ω
      else 0) (if p n then (1 : ℝ) • (E n).lamMat sigEps ω else 0)
        (normU sigEps (E n).evec ω) t) = (E n).LambdaT sigEps ω := by
    filter_upwards [hp] with n hn ω
    simp only [hn, ↓reduceIte, one_smul]
    exact (E n).sum_lqDelta_lam hσ ((hpd n).1 hn).2 ω
  -- `Λ_T` is measurable for every `n` (`= ∑ lqDelta` when `T_OOS > 0`, `= 0` otherwise)
  have hΛm : ∀ n, Measurable (fun ω => (E n).LambdaT sigEps ω) := by
    intro n
    rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
    · have e : (fun ω => (E n).LambdaT sigEps ω) = fun _ => 0 := funext fun ω => by
        simp [Experiment.LambdaT, h0]
      rw [e]
      exact measurable_const
    · have e : (fun ω => (E n).LambdaT sigEps ω) = fun ω => ∑ t, lqDelta ((E n).lamLin sigEps ω)
          ((E n).lamMat sigEps ω) (normU sigEps (E n).evec ω) t :=
        funext fun ω => ((E n).sum_lqDelta_lam hσ hpos ω).symm
      rw [e]
      exact measurable_sum_lqDelta (fun t => (hLm n t).mono (hHle n) le_rfl)
        (fun s t => (hMm n s t).mono (hHle n) le_rfl)
        (fun t => ((hA n).eps_meas _).div_const _)
  refine ⟨fun n => (hΛm n).aemeasurable, hΛD.aemeasurable_limit, hΛD.tendsto.congr' ?_⟩
  filter_upwards [hΛeq] with n hn
  have e : (fun ω => ∑ t, lqDelta (if p n then (1 : ℝ) • (E n).lamLin sigEps ω
      else 0) (if p n then (1 : ℝ) • (E n).lamMat sigEps ω else 0)
        (normU sigEps (E n).evec ω) t) = fun ω => (E n).LambdaT sigEps ω := funext hn
  simp only [e]

/-- Theorem I.1, case (a), with the pivotal estimator of Appendix I.4. The hypotheses are those
of case (a), with `T_OOS → ∞` (`hm`); `T → ∞` follows from `hratio` and `T_OOS → ∞`, and no
measurability of the grid weights is assumed (the proof does not use it):
* Assumption 4 (`hA`), (A.4) (`hllg`), `E[ε_t³ | 𝒢_{t−1}] = 0` and
  `E[ε_t⁴ | 𝒢_{t−1}] = 3σ_ε⁴` (`hthird`, `hfourth`);
* the martingale conditions of Theorem I.2: PQV and conditional Lindeberg with limit `1`
  for the array summing to `Λ_T` (`hLam`, as in `paper_main_th_r`); Assumption 11 (`hnondeg`);
* (I.16)–(I.17) of Proposition I.1 (`hv`);
* the conditions of Appendix I.4: a finite grid `𝒵` (index type
  `ι`, fixed across `n`, so of bounded cardinality) of forecasts `f̂(u)` with weights `Kg n u`
  sharing `T, T_OOS, 𝓗, f, ε, σ²`, containing the reporting penalty `z` (`hKz`); `T/T_OOS`
  bounded away from `0` and `∞` (`hratio`); `D` bounded away from zero in probability (`hD`);
  `A₁, A₂ = O_p(1)` (`hA1`, `hA2`); `T_OOS⁻² E[‖𝒦̂'f_OOS‖² + ‖𝒦̂f_IS‖²] → 0` (`hfK`); and the
  approximations uniformly on the grid: at every grid point `u ≠ z` the bound of Theorem 1
  `σ_ε² ≤ MSE_OOS(f̂(u))/(1 + 𝓛̂(u)) + o_p(1)` (`hgrid`), the only approximation of Appendix I.4
  that involves a grid point other than `z`. With a fixed finite index set, uniform and
  pointwise `o_p(1)` coincide.
Conclusions, as `T, T_OOS → ∞`:
* (I.2) for every `α ≤ 0`,
  `limsup P(σ̂_{R²} = 0 or √T_OOS (R̃²_* − R̂²_LB)/σ̂_{R²} < α) ≤ Φ(α)`; the event
  `σ̂_{R²} = 0` is counted as a failure, so the value of `x/0` plays no role;
* (I.3) for `0 < γ ≤ 1/2` and `z_{1−γ}` with `Φ(z_{1−γ}) = 1 − γ`,
  `liminf P(R̃²_* ≥ R̂²_LB − z_{1−γ} σ̂_{R²}/√T_OOS) ≥ 1 − γ`.
Probabilities are `ℝ≥0∞`-valued (`≤ 1`), so `limsup`/`liminf` are those of the real
probabilities.

Proof: the unconditional CLT for `Λ_T` (`tendstoInDistribution_of_martCond`) and
`limsup_stat_le_of_lambdaT` give the bound with `σ_{R²}`; `σ²_{R²} ≤ σ̂²_{R²} + o_p(1)`
(`liminfGe_sigHat2`, from `littleOP_pivotal_err` and `liminfGe_xbar`) and Assumption 11 give
`σ̂_{R²} ≥ σ_{R²} − η` with probability `→ 1`; `limsup_hat_le` and `liminf_conf_of_limsup`
finish. -/
theorem paper_main_th_main_text_case_a (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    {ι : Type} [Fintype ι] (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : ι) (hKz : ∀ n, Kg n z = (E n).K)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hllg : LlgConditions P E sigEps)
    (hthird : ∀ n t,
      CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0))
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (hLam : MartCond P (fun n => (E n).T + (E n).m) (fun n => (E n).H) (fun n => (E n).evec)
      sigEps (fun n ω => (E n).lamLin sigEps ω) (fun n ω => (E n).lamMat sigEps ω) 1)
    (hnondeg : AwayFromZeroInProb P (fun n ω => (E n).sigR2 sigEps ω))
    (hv : SuperShortConditions P E)
    (hratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((E n).T : ℝ) / (E n).m ∧ ((E n).T : ℝ) / (E n).m ≤ C)
    (hD : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D))
    (hA1 : BigOP P (fun n ω => (E n).pivA1 ω))
    (hA2 : BigOP P (fun n ω => (E n).pivA2 ω))
    (hfK : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal (eucSq (((E n).K ω)ᵀ *ᵥ ((E n).sample ω).fO)
        + eucSq ((E n).K ω *ᵥ ((E n).sample ω).fIS)) ∂P) atTop (𝓝 0))
    (hgrid : ∀ u, u ≠ z → LiminfGeInProb P
      (fun n ω => (((E n).withK (Kg n u)).sample ω).mse
        / (1 + (((E n).withK (Kg n u)).sample ω).Lhat))
      (fun _ _ => sigEps)) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | (E n).sigHat (Kg n) ω = 0 ∨
          Real.sqrt ((E n).m : ℝ) * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB)
            / (E n).sigHat (Kg n) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          ((E n).sample ω).RLB - zq * (E n).sigHat (Kg n) ω / Real.sqrt ((E n).m : ℝ)
            ≤ (E n).Rtilde2 sigEps ω}) atTop) := by
  -- `σ̂_{R²} ≥ σ_{R²} − o_p(1)` (`liminfGe_sigHat_of_caseA`)
  have hclose := liminfGe_sigHat_of_caseA E sigEps δ Cmom Kg z hKz hm hA hllg hfourth hnondeg
    hv hratio hD hA1 hA2 hfK hgrid
  obtain ⟨c0, C0, hc0, hrat⟩ := hratio
  -- `T, T_OOS > 0` eventually
  have hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hrat, hm.eventually_gt_atTop 0] with n h1 hn
    refine ⟨Nat.pos_of_ne_zero fun hT0 => ?_, hn⟩
    have := h1.1
    rw [hT0, Nat.cast_zero, zero_div] at this
    linarith
  -- the unconditional CLT for `Λ_T` (`lambdaT_tendsto_of_caseA`)
  have hΛD := lambdaT_tendsto_of_caseA hHH E sigEps δ Cmom hTm hA hthird hfourth hLam
  have hstat := limsup_stat_le_of_lambdaT E sigEps δ Cmom hm hA hfourth _
    (Eventually.of_forall fun n ω => rfl) hΛD
  obtain ⟨c, hc, hσc⟩ := hnondeg
  have hfirst := limsup_hat_le (fun n ω => Real.sqrt ((E n).m : ℝ)
      * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB)) (fun n ω => (E n).sigR2 sigEps ω)
    (fun n ω => (E n).sigHat (Kg n) ω) (fun n ω => Real.sqrt_nonneg _) hc hσc hclose hstat
  exact ⟨hfirst, liminf_conf_of_limsup (fun n ω => (E n).Rtilde2 sigEps ω)
    (fun n ω => ((E n).sample ω).RLB) (fun n ω => (E n).sigHat (Kg n) ω) (fun n => (E n).m)
    (hm.eventually_gt_atTop 0) (fun n ω => Real.sqrt_nonneg _) hfirst⟩

/-! ## 10. An additive `o_p` shift of the conservative limsup bound

`limsup_hat_le_shift` perturbs the statistic and the scale of `limsup_hat_le` by `o_p(1)`
terms. -/

/-- **Additive `o_p` shift** of the conservative limsup bound:
if `limsup P(σ̂ = 0 or N/σ̂ < α) ≤ Φ(α)` for every `α ≤ 0`, `σ̂ ≥ c > 0` with probability
`→ 1`, `N' − N = o_p(1)` and `σ̂' − σ̂ = o_p(1)`, then
`limsup P(σ̂' = 0 or N'/σ̂' < ϑ) ≤ Φ(ϑ)` for every `ϑ < 0` (on the good event
`N'/σ̂' < ϑ` forces `N/σ̂ < ϑ + (|ϑ| + 1)η/c`; then `η ↓ 0`).
Used for Lemma G.3(ii), to pass from the `ž`-grid to the `ẑ`-grid. -/
theorem limsup_hat_le_shift {P : Measure Ω} [IsProbabilityMeasure P] (N N' σh σh' : ℕ → Ω → ℝ)
    {c : ℝ} (hc : 0 < c) (hσc : Tendsto (fun n => P {ω | σh n ω < c}) atTop (𝓝 0))
    (hN : LittleOP P (N' - N)) (hσ : LittleOP P (σh' - σh))
    (hlim : ∀ α : ℝ, α ≤ 0 → limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) :
    ∀ α : ℝ, α < 0 → limsup (fun n => P {ω | σh' n ω = 0 ∨ N' n ω / σh' n ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
  intro α hα
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = (|α| + 1) / c := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hkd]; positivity
  have habs : |α| = -α := abs_of_neg hα
  have key : ∀ η : ℝ, 0 < η → η ≤ c / 2 → k * η ≤ -α / 2 →
      limsup (fun n => P {ω | σh' n ω = 0 ∨ N' n ω / σh' n ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + k * η)) := by
    intro η hη hηc hηk
    have hβ : α + k * η ≤ 0 := by linarith
    have hsub : ∀ n, P {ω | σh' n ω = 0 ∨ N' n ω / σh' n ω < α}
        ≤ P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α + k * η}
          + (P {ω | σh n ω < c} + (P {ω | η ≤ |(σh' - σh) n ω|}
            + P {ω | η ≤ |(N' - N) n ω|})) := by
      intro n
      refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))))
      simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.sub_apply] at hω ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨_, h1⟩, h2, h3, h4⟩ := hcon
      obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
      obtain ⟨h4a, h4b⟩ := abs_lt.1 h4
      have hσp : 0 < σh n ω := lt_of_lt_of_le hc h2
      have hσ'p : 0 < σh' n ω := by linarith
      rcases hω with h0 | hlt
      · exact hσ'p.ne' h0
      · have e1 : N' n ω < α * σh' n ω := (div_lt_iff₀ hσ'p).1 hlt
        have e2 : (α + k * η) * σh n ω ≤ N n ω := (le_div_iff₀ hσp).1 h1
        have e3 : α * σh' n ω ≤ α * (σh n ω - η) :=
          mul_le_mul_of_nonpos_left (by linarith) hα.le
        have e4 : k * η * c ≤ k * η * σh n ω :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have e5 : k * η * c = -α * η + η := by
          rw [hkd, habs]; field_simp
        nlinarith
    have hz : Tendsto (fun n => P {ω | σh n ω < c} + (P {ω | η ≤ |(σh' - σh) n ω|}
        + P {ω | η ≤ |(N' - N) n ω|})) atTop (𝓝 0) := by
      simpa using hσc.add ((hσ η hη).add (hN η hη))
    calc limsup (fun n => P {ω | σh' n ω = 0 ∨ N' n ω / σh' n ω < α}) atTop
        ≤ limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α + k * η}
          + (P {ω | σh n ω < c} + (P {ω | η ≤ |(σh' - σh) n ω|}
            + P {ω | η ≤ |(N' - N) n ω|}))) atTop :=
          limsup_le_limsup (Eventually.of_forall hsub)
      _ ≤ limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α + k * η}) atTop
          + limsup (fun n => P {ω | σh n ω < c} + (P {ω | η ≤ |(σh' - σh) n ω|}
            + P {ω | η ≤ |(N' - N) n ω|})) atTop := ENNReal.limsup_add_le _ _
      _ = limsup (fun n => P {ω | σh n ω = 0 ∨ N n ω / σh n ω < α + k * η}) atTop := by
          rw [hz.limsup_eq, add_zero]
      _ ≤ _ := hlim _ hβ
  -- `η ↓ 0`: right-continuity of `Φ` at `α`
  have hg : Tendsto (fun η : ℝ => α + k * η) (𝓝[>] 0) (𝓝[Set.Ici α] α) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous (fun η : ℝ => α + k * η) := by fun_prop
      have h : Tendsto (fun η : ℝ => α + k * η) (𝓝[>] (0 : ℝ)) (𝓝 (α + k * 0)) :=
        (this.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [Set.mem_Ici]
      have : 0 ≤ k * η := mul_nonneg hk0.le (le_of_lt hη)
      linarith
  have hcdf := ((cdf (gaussianReal 0 1)).right_continuous α).tendsto.comp hg
  have hlim' := ENNReal.tendsto_ofReal hcdf
  refine ge_of_tendsto hlim' ?_
  have hpos : 0 < min (c / 2) (-α / 2 / k) := lt_min (half_pos hc) (by
    have : 0 < -α / 2 := by linarith
    positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
  refine key η hη.1 (hη.2.le.trans (min_le_left _ _)) ?_
  have h1 : η ≤ -α / 2 / k := hη.2.le.trans (min_le_right _ _)
  rw [le_div_iff₀ hk0] at h1
  linarith

end LimitsToLearning
