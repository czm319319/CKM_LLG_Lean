import LimitsToLearning.Setup
import LimitsToLearning.LLG

/-!
# Appendix F: when does condition (35) hold with `κ = 1`?

Lemma F.1 (`paper_lem_kappa_identity`) and Proposition F.1(i)–(ii) (`paper_prop_kappa_i`,
`paper_prop_kappa_ii`), with the path shift used for part (iii) (`paper_prop_kappa_iii`, in
`KappaStationary.lean`).

Training row `s : Fin T` carries `f_s` (the paper's `f_{s-1}` for its 1-based `s`), so
`E_TR[f^k] = T⁻¹ ∑_s fIS_s^k`. All objects are deterministic functions of a `Sample`.

Zero denominators:
* `E_TR[f^k] = 0` if `T = 0` (Lean's `x/0 = 0`).
* `ω_s = T w_s/𝓛̂` gives `0` on `{𝓛̂ = 0}`; it is only used where `𝓛̂ > 0`.
* `δ_T` is set to `0` on `{𝓛̂ = 0}` by an explicit `if`, the convention of Proposition F.1.
  Without the `if`, Lean would give `ω ≡ 0` and `δ_T = 1` when `T > 0` (at `T = 0` the empty
  sum divided by `0` gives `0`).
* `κ*_T = q/(𝓛̂ E_OOS[f²])` is `0` on `{𝓛̂ E_OOS[f²] = 0}`, and the ratio `E_TR[f²]/E_OOS[f²]`
  is `0` on `{E_OOS[f²] = 0}`: the fixed values that Proposition F.1 allows there. Both are used
  only in Proposition F.1(ii), under `E_OOS[f²]` bounded away from zero in probability, so these
  events have vanishing probability.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

namespace Sample
variable {T m : ℕ} (x : Sample T m)

/-- `E_TR[f^k] = T⁻¹ ∑_{s=1}^T f_{s-1}^k` (F.1); `0` if `T = 0`. -/
noncomputable def trMoment (k : ℕ) : ℝ := (∑ s, x.fIS s ^ k) / T

/-- Normalized influence weight `ω_s = T w_s / 𝓛̂`; `0` on `{𝓛̂ = 0}`. -/
noncomputable def omega (s : Fin T) : ℝ := T * x.w s / x.Lhat

/-- Influence dispersion `δ_T = T⁻¹ ∑_s (ω_s − 1)²` (F.2), with the convention `δ_T = 0` on
`{𝓛̂ = 0}` of Proposition F.1. -/
noncomputable def delta : ℝ := if x.Lhat = 0 then 0 else (∑ s, (x.omega s - 1) ^ 2) / T

/-- `κ*_T = ∑_s w_s f_{s-1}² / (𝓛̂ E_OOS[f²])` (F.1); `0` when the denominator is `0` (see the
module docstring). -/
noncomputable def kappaStar : ℝ := x.q / (x.Lhat * x.a)

end Sample

/-- Lemma F.1: if `𝓛̂ > 0`, then
(F.3) `∑ w_s f_{s-1}² = 𝓛̂ E_TR[f²] + 𝓛̂ T⁻¹ ∑ (ω_s − 1) f_{s-1}²`,
(F.4) `|T⁻¹ ∑ (ω_s − 1) f_{s-1}²| ≤ δ_T^{1/2} E_TR[f⁴]^{1/2}`, and
(F.5) `∑ w_s f_{s-1}² ≤ 𝓛̂ (1 + δ_T)^{1/2} E_TR[f⁴]^{1/2}`. Deterministic. -/
theorem paper_lem_kappa_identity {T m : ℕ} (x : Sample T m) (hL : 0 < x.Lhat) :
    x.q = x.Lhat * x.trMoment 2 + x.Lhat * ((∑ s, (x.omega s - 1) * x.fIS s ^ 2) / (T : ℝ)) ∧
    |(∑ s, (x.omega s - 1) * x.fIS s ^ 2) / (T : ℝ)| ≤ Real.sqrt x.delta * Real.sqrt (x.trMoment 4) ∧
    x.q ≤ x.Lhat * Real.sqrt (1 + x.delta) * Real.sqrt (x.trMoment 4) := by
  have hT : (T : ℝ) ≠ 0 := by
    intro h
    have hT0 : T = 0 := by exact_mod_cast h
    subst hT0
    simp [Sample.Lhat_eq] at hL
  have hTpos : (0 : ℝ) < T := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hT)
  have hLne : x.Lhat ≠ 0 := hL.ne'
  have hdelta : x.delta = (∑ s, (x.omega s - 1) ^ 2) / T := by simp [Sample.delta, hLne]
  have hsumω : ∑ s, x.omega s = T := by
    simp only [Sample.omega]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Sample.Lhat_eq]
    field_simp
  have hω2 : ∑ s, x.omega s ^ 2 = T * (1 + x.delta) := by
    have h1 : ∑ s, (x.omega s - 1) ^ 2 = ∑ s, x.omega s ^ 2 - 2 * ∑ s, x.omega s + T := by
      simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdelta, h1, hsumω]
    field_simp
    ring
  have hf4 : ∑ s, (x.fIS s ^ 2) ^ 2 = T * x.trMoment 4 := by
    simp only [Sample.trMoment, ← pow_mul]
    field_simp
  -- `q = 𝓛̂ T⁻¹ ∑ ω_s f_s²`
  have hqω : x.q = x.Lhat * ((∑ s, x.omega s * x.fIS s ^ 2) / T) := by
    simp only [Sample.q, Sample.omega]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hqω, Sample.trMoment, ← mul_add, ← add_div, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · rw [← Real.sqrt_mul (by rw [hdelta]; positivity)]
    refine Real.abs_le_sqrt ?_
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => x.omega s - 1)
      (fun s => x.fIS s ^ 2)
    rw [hf4] at hCS
    rw [hdelta, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hTpos]
    calc (∑ s, (x.omega s - 1) * x.fIS s ^ 2) ^ 2 * (T : ℝ)
        ≤ ((∑ s, (x.omega s - 1) ^ 2) * (T * x.trMoment 4)) * T :=
          mul_le_mul_of_nonneg_right hCS hTpos.le
      _ = (∑ s, (x.omega s - 1) ^ 2) * x.trMoment 4 * T ^ 2 := by ring
  · have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x.omega (fun s => x.fIS s ^ 2)
    rw [hf4, hω2] at hCS
    have h1 : (∑ s, x.omega s * x.fIS s ^ 2) / T ≤ √(1 + x.delta) * √(x.trMoment 4) := by
      have hd0 : 0 ≤ 1 + x.delta := by rw [hdelta]; positivity
      rw [← Real.sqrt_mul hd0]
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc (∑ s, x.omega s * x.fIS s ^ 2) ^ 2 ≤ T * (1 + x.delta) * (T * x.trMoment 4) := hCS
        _ = (1 + x.delta) * x.trMoment 4 * T ^ 2 := by ring
    rw [hqω, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hL.le

namespace Sample
variable {T m : ℕ} (x : Sample T m)

lemma delta_nonneg : 0 ≤ x.delta := by
  unfold delta
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma trMoment4_nonneg : 0 ≤ x.trMoment 4 :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)

lemma a_nonneg : 0 ≤ x.a :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma q_nonneg : 0 ≤ x.q :=
  Finset.sum_nonneg fun s _ => mul_nonneg (x.w_nonneg s) (sq_nonneg _)

/-- On `{𝓛̂ = 0}` all `w_s = 0` (since `w_s ≥ 0`), so `∑ w_s f_{s-1}² = 0`. -/
lemma q_eq_zero_of_Lhat (h : x.Lhat = 0) : x.q = 0 := by
  have h' : ∑ s, x.w s = 0 := h
  have hw : ∀ s, x.w s = 0 := fun s =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => x.w_nonneg s)).1 h' s (Finset.mem_univ s)
  simp [q, hw]

/-- (F.5), squared; valid also on `{𝓛̂ = 0}`. -/
lemma q_sq_le : x.q ^ 2 ≤ x.Lhat ^ 2 * ((1 + x.delta) * x.trMoment 4) := by
  rcases x.Lhat_nonneg.eq_or_lt with h | h
  · rw [x.q_eq_zero_of_Lhat h.symm, ← h]
    simp
  · have h3 := (paper_lem_kappa_identity x h).2.2
    calc x.q ^ 2 ≤ (x.Lhat * √(1 + x.delta) * √(x.trMoment 4)) ^ 2 :=
          pow_le_pow_left₀ x.q_nonneg h3 2
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [x.delta_nonneg]),
            Real.sq_sqrt x.trMoment4_nonneg]
          ring

/-- (F.3) and (F.4), squared; valid also on `{𝓛̂ = 0}`. -/
lemma q_sub_sq_le :
    (x.q - x.Lhat * x.trMoment 2) ^ 2 ≤ x.Lhat ^ 2 * (x.delta * x.trMoment 4) := by
  rcases x.Lhat_nonneg.eq_or_lt with h | h
  · rw [x.q_eq_zero_of_Lhat h.symm, ← h]
    simp
  · obtain ⟨h1, h2, -⟩ := paper_lem_kappa_identity x h
    have hX : ((∑ s, (x.omega s - 1) * x.fIS s ^ 2) / (T : ℝ)) ^ 2
        ≤ x.delta * x.trMoment 4 := by
      rw [← sq_abs]
      calc _ ≤ (√x.delta * √(x.trMoment 4)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt x.delta_nonneg, Real.sq_sqrt x.trMoment4_nonneg]
    rw [h1, add_sub_cancel_left, mul_pow]
    exact mul_le_mul_of_nonneg_left hX (sq_nonneg _)

end Sample

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `P(S n) → 0` if `S n ⊆ A n ∪ B n` with `P(A n) → 0` and `P(B n) → 0`. -/
private lemma tendsto_measure_of_subset_union {A B S : ℕ → Set Ω}
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 0)) (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ n, S n ⊆ A n ∪ B n) : Tendsto (fun n => P (S n)) atTop (𝓝 0) := by
  have h' := hA.add hB
  rw [add_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
    fun n => (measure_mono (h n)).trans (measure_union_le _ _)

private lemma bigOP_one : BigOP P (fun _ _ => (1 : ℝ)) :=
  BigOP.of_bigO1 (a := fun _ => 1) ⟨1, Eventually.of_forall fun _ => by simp⟩

/-- Proposition F.1(i): if `E_TR[f⁴] = O_p(1)`, `𝓛̂ = o_p(1)` and `δ_T = O_p(1)`, then
`∑ w_s f_{s-1}² = o_p(1)`, and condition (35) `∑ w_s f_{s-1}² ≤ κ 𝓛̂ E_OOS[f²] + o_p(1)`
holds for every constant `κ ≥ 0`. Condition (35) is written in the form of the
hypothesis `hkappa` of `paper_thm_robust_llg_case_a_ii`. The paper's `T, T_OOS → ∞` is not
assumed: the proof is algebra in `o_p`/`O_p`. The paper's standing hypothesis
`𝓛̂ = O_p(1)` is omitted: it is implied by `𝓛̂ = o_p(1)`. The paper's `w_s = A_ss ≥ 0`
holds by definition (`A = K'K/T_OOS`), so it is not a hypothesis. -/
theorem paper_prop_kappa_i [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (hf4 : BigOP P (fun n ω => ((E n).sample ω).trMoment 4))
    (hL0 : LittleOP P (fun n ω => ((E n).sample ω).Lhat))
    (hδ : BigOP P (fun n ω => ((E n).sample ω).delta)) :
    LittleOP P (fun n ω => ((E n).sample ω).q) ∧
    ∀ κ : ℝ, 0 ≤ κ → LiminfGeInProb P
      (fun n ω => κ * ((E n).sample ω).Lhat * ((E n).sample ω).a)
      (fun n ω => ((E n).sample ω).q) := by
  have hq : LittleOP P (fun n ω => ((E n).sample ω).q) := by
    have hY := hL0.mul_bigOP (hL0.bigOP.mul ((bigOP_one.add hδ).mul hf4))
    refine LittleOP.of_sq_le hY fun n ω => ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    exact ((E n).sample ω).q_sq_le.trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  refine ⟨hq, fun κ hκ δ hδ => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hq δ hδ)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : 0 ≤ κ * ((E n).sample ω).Lhat * ((E n).sample ω).a :=
    mul_nonneg (mul_nonneg hκ ((E n).sample ω).Lhat_nonneg) ((E n).sample ω).a_nonneg
  linarith [le_abs_self ((E n).sample ω).q]

/-- Proposition F.1(ii): if `𝓛̂ = O_p(1)`, `E_TR[f⁴] = O_p(1)` and `δ_T = o_p(1)`, then
* (F.6) `∑ w_s f_{s-1}² = 𝓛̂ E_TR[f²] + o_p(1)`;
* condition (35) holds for every constant `κ ≥ 0` with
  `E_TR[f²] ≤ κ E_OOS[f²] + o_p(1)`;
* if also `E_OOS[f²] = O_p(1)` and `𝓛̂`, `E_OOS[f²]` are bounded away from zero in
  probability, then (F.7) `κ*_T = E_TR[f²]/E_OOS[f²] + o_p(1)`, and for every
  constant `κ ≥ 0`, (35) holds iff `(κ*_T − κ)⁺ = o_p(1)`.
Inequalities "`X ≤ Y + o_p(1)`" are `LiminfGeInProb P Y X`. The paper's `T, T_OOS → ∞` is not
assumed; the proof does not use it. `w_s ≥ 0` holds by definition. -/
theorem paper_prop_kappa_ii [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (hL : BigOP P (fun n ω => ((E n).sample ω).Lhat))
    (hf4 : BigOP P (fun n ω => ((E n).sample ω).trMoment 4))
    (hδ : LittleOP P (fun n ω => ((E n).sample ω).delta)) :
    LittleOP P (fun n ω => ((E n).sample ω).q
      - ((E n).sample ω).Lhat * ((E n).sample ω).trMoment 2) ∧
    (∀ κ : ℝ, 0 ≤ κ →
      LiminfGeInProb P (fun n ω => κ * ((E n).sample ω).a)
        (fun n ω => ((E n).sample ω).trMoment 2) →
      LiminfGeInProb P (fun n ω => κ * ((E n).sample ω).Lhat * ((E n).sample ω).a)
        (fun n ω => ((E n).sample ω).q)) ∧
    (BigOP P (fun n ω => ((E n).sample ω).a) →
      AwayFromZeroInProb P (fun n ω => ((E n).sample ω).Lhat) →
      AwayFromZeroInProb P (fun n ω => ((E n).sample ω).a) →
      LittleOP P (fun n ω => ((E n).sample ω).kappaStar
        - ((E n).sample ω).trMoment 2 / ((E n).sample ω).a) ∧
      ∀ κ : ℝ, 0 ≤ κ →
        (LiminfGeInProb P (fun n ω => κ * ((E n).sample ω).Lhat * ((E n).sample ω).a)
            (fun n ω => ((E n).sample ω).q) ↔
          LittleOP P (fun n ω => max (((E n).sample ω).kappaStar - κ) 0))) := by
  have hdiff : LittleOP P (fun n ω => ((E n).sample ω).q
      - ((E n).sample ω).Lhat * ((E n).sample ω).trMoment 2) := by
    have hY := ((hδ.mul_bigOP hf4).mul_bigOP hL).mul_bigOP hL
    refine LittleOP.of_sq_le hY fun n ω => ?_
    simp only [Pi.mul_apply]
    exact ((E n).sample ω).q_sub_sq_le.trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  refine ⟨hdiff, ?_, ?_⟩
  · -- multiply `E_TR[f²] ≤ κ E_OOS[f²] + o_p(1)` by `0 ≤ 𝓛̂ = O_p(1)`
    intro κ hκ hM δ hδ
    refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
    obtain ⟨M, hM'⟩ := hL (r / 2) (half_pos hr)
    have hC : 0 < |M| + 1 := by positivity
    have hAD := (hdiff (δ / 2) (half_pos hδ)).add (hM (δ / (2 * (|M| + 1))) (by positivity))
    rw [add_zero] at hAD
    filter_upwards [hM', eventually_le_ofReal_of_tendsto_zero hAD (half_pos hr)] with n h1 h2
    calc P {ω | κ * ((E n).sample ω).Lhat * ((E n).sample ω).a < ((E n).sample ω).q - δ}
        ≤ P {ω | δ / 2 ≤ |((E n).sample ω).q
              - ((E n).sample ω).Lhat * ((E n).sample ω).trMoment 2|}
          + P {ω | κ * ((E n).sample ω).a
              < ((E n).sample ω).trMoment 2 - δ / (2 * (|M| + 1))}
          + P {ω | M < |((E n).sample ω).Lhat|} := by
          refine (measure_mono ?_).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
          intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
          by_contra hc
          push Not at hc
          obtain ⟨⟨h3, h4⟩, h5⟩ := hc
          set x := (E n).sample ω
          have hL0 := x.Lhat_nonneg
          have hLC : x.Lhat ≤ |M| + 1 := by linarith [le_abs_self M, le_abs_self x.Lhat]
          have h6 : x.Lhat * (x.trMoment 2 - κ * x.a) ≤ x.Lhat * (δ / (2 * (|M| + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) hL0
          have h7 : x.Lhat * (δ / (2 * (|M| + 1))) ≤ δ / 2 := by
            have e : x.Lhat * (δ / (2 * (|M| + 1))) = x.Lhat / (|M| + 1) * (δ / 2) := by
              field_simp
            rw [e]
            exact mul_le_of_le_one_left (by positivity) ((div_le_one hC).2 hLC)
          have h8 := le_abs_self (x.q - x.Lhat * x.trMoment 2)
          nlinarith
      _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h2 h1
      _ = ENNReal.ofReal r := ofReal_half_add_half hr
  · intro ha hLa hAa
    obtain ⟨c1, hc1, h1⟩ := hLa
    obtain ⟨c2, hc2, h2⟩ := hAa
    obtain ⟨B, hB⟩ : ∃ B : ℕ → Set Ω, B = fun n =>
        {ω | ((E n).sample ω).Lhat < c1} ∪ {ω | ((E n).sample ω).a < c2} := ⟨_, rfl⟩
    have hBt : Tendsto (fun n => P (B n)) atTop (𝓝 0) :=
      tendsto_measure_of_subset_union h1 h2 fun n => by rw [hB]
    have hoff : ∀ n ω, ω ∉ B n → c1 ≤ ((E n).sample ω).Lhat ∧ c2 ≤ ((E n).sample ω).a := by
      intro n ω h
      simp only [hB, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
      exact h
    refine ⟨?_, fun κ hκ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · -- (F.7): divide by `𝓛̂ E_OOS[f²] ≥ c₁ c₂` off `B`
      refine LittleOP.of_abs_le_off (hdiff.const_mul (1 / (c1 * c2))) hBt fun n ω hω => ?_
      obtain ⟨hl, ha'⟩ := hoff n ω hω
      set x := (E n).sample ω
      have hLp : 0 < x.Lhat := lt_of_lt_of_le hc1 hl
      have hap : 0 < x.a := lt_of_lt_of_le hc2 ha'
      have hLne := hLp.ne'
      have hane := hap.ne'
      have he : x.kappaStar - x.trMoment 2 / x.a
          = (x.q - x.Lhat * x.trMoment 2) / (x.Lhat * x.a) := by
        unfold Sample.kappaStar
        field_simp
      rw [he, abs_div, abs_of_pos (mul_pos hLp hap), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (c1 * c2)), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul hl ha' hc2.le hLp.le)
    · -- (35) ⇒ `(κ* − κ)⁺ = o_p(1)`
      intro ε hε
      refine tendsto_measure_of_subset_union (h (c1 * c2 * ε / 2) (by positivity)) hBt
        fun n ω hω => ?_
      by_cases hb : ω ∈ B n
      · exact Or.inr hb
      · left
        obtain ⟨hl, ha'⟩ := hoff n ω hb
        simp only [Set.mem_ofPred_eq] at hω ⊢
        set x := (E n).sample ω
        have hLp : 0 < x.Lhat := lt_of_lt_of_le hc1 hl
        have hap : 0 < x.a := lt_of_lt_of_le hc2 ha'
        have hm : ε ≤ x.kappaStar - κ := by
          have h0 := le_trans hω (le_of_eq (abs_of_nonneg (le_max_right _ _)))
          rcases le_total (x.kappaStar - κ) 0 with h3 | h3
          · rw [max_eq_right h3] at h0
            linarith
          · rwa [max_eq_left h3] at h0
        have hk : x.kappaStar * (x.Lhat * x.a) = x.q := by
          unfold Sample.kappaStar
          exact div_mul_cancel₀ _ (mul_pos hLp hap).ne'
        have hLa : c1 * c2 ≤ x.Lhat * x.a := mul_le_mul hl ha' hc2.le hLp.le
        have h3 : (κ + ε) * (x.Lhat * x.a) ≤ x.q := by
          rw [← hk]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h4 := mul_le_mul_of_nonneg_left hLa hε.le
        have h5 : 0 < ε * (c1 * c2) := by positivity
        linarith
    · -- `(κ* − κ)⁺ = o_p(1)` ⇒ (35), since `𝓛̂ E_OOS[f²] = O_p(1)`
      intro δ hδ
      have hY := h.mul_bigOP (hL.mul ha)
      refine tendsto_measure_of_subset_union (hY δ hδ) hBt fun n ω hω => ?_
      by_cases hb : ω ∈ B n
      · exact Or.inr hb
      · left
        obtain ⟨hl, ha'⟩ := hoff n ω hb
        simp only [Set.mem_ofPred_eq, Pi.mul_apply] at hω ⊢
        set x := (E n).sample ω
        have hLp : 0 < x.Lhat := lt_of_lt_of_le hc1 hl
        have hap : 0 < x.a := lt_of_lt_of_le hc2 ha'
        have hk : x.q = x.kappaStar * (x.Lhat * x.a) := by
          unfold Sample.kappaStar
          exact (div_mul_cancel₀ _ (mul_pos hLp hap).ne').symm
        have h3 : (x.kappaStar - κ) * (x.Lhat * x.a) ≤ max (x.kappaStar - κ) 0 * (x.Lhat * x.a) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h4 : (x.kappaStar - κ) * (x.Lhat * x.a) = x.q - κ * x.Lhat * x.a := by
          rw [hk]
          ring
        exact le_trans (by linarith) (le_abs_self _)

/-- Shift on paths `ℕ → ℝ`: `(θx)_t = x_{t+1}`. -/
def pathShift (x : ℕ → ℝ) : ℕ → ℝ := fun t => x (t + 1)

/-- Iterated shift: `(θ^k x)_t = x_{k+t}`. -/
lemma pathShift_iterate (k : ℕ) (x : ℕ → ℝ) : pathShift^[k] x = fun t => x (k + t) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext t
    simp only [pathShift]
    congr 1
    omega

/-- Von Neumann mean ergodic theorem for `x ↦ x₀²` on the path space: if the shift is ergodic
for `μ` and `x₀² ∈ L²(μ)`, then `N⁻¹ ∑_{k<N} x_k²` converges in `μ`-measure to a constant.
Mathlib's `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` is applied to the
Koopman isometry `Lp.compMeasurePreservingₗᵢ`; the limit is shift-invariant, hence a.e.
constant by `Ergodic.ae_eq_const_of_ae_eq_comp_ae`. -/
private lemma meanErgodic_sq {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (herg : Ergodic pathShift μ) (hg : MemLp (fun x : ℕ → ℝ => x 0 ^ 2) 2 μ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      μ {x | ε ≤ |(∑ k ∈ Finset.range N, x k ^ 2) / N - c|}) atTop (𝓝 0) := by
  have hmp : MeasurePreserving pathShift μ μ := herg.toMeasurePreserving
  set U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ pathShift hmp).toContinuousLinearMap with hU
  have hUapp : ∀ h, U h = Lp.compMeasurePreserving pathShift hmp h := fun h => rfl
  have hUit : ∀ k h, (⇑U)^[k] h = Lp.compMeasurePreserving (pathShift^[k]) (hmp.iterate k) h := by
    intro k h
    have hUfun : (⇑U) = ⇑(Lp.compMeasurePreserving (E := ℝ) (p := 2) pathShift hmp) :=
      funext hUapp
    rw [hUfun, Lp.compMeasurePreserving_iterate hmp k]
  set G : Lp ℝ 2 μ := hg.toLp _ with hG
  have hlim := U.tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) G
  obtain ⟨z, hzmem, hlim⟩ : ∃ z ∈ U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      Tendsto (fun N => birkhoffAverage ℝ (⇑U) _root_.id N G) atTop (𝓝 z) :=
    ⟨_, Subtype.prop _, hlim⟩
  have hzfix : U z = z := by simpa using LinearMap.mem_eqLocus.1 hzmem
  have hzcomp : (⇑z) ∘ pathShift =ᵐ[μ] ⇑z := by
    have h := Lp.coeFn_compMeasurePreserving z hmp
    rw [← hUapp, hzfix] at h
    exact h.symm
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable z) hzcomp
  refine ⟨c, ?_⟩
  have hsum : ∀ N, ⇑(birkhoffSum (⇑U) _root_.id N G)
      =ᵐ[μ] fun x => ∑ k ∈ Finset.range N, x k ^ 2 := by
    intro N
    induction N with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simp [birkhoffSum_zero_apply]
    | succ N ih =>
      have h1 := Lp.coeFn_compMeasurePreserving G (hmp.iterate N)
      have h2 := (hmp.iterate N).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
      filter_upwards [Lp.coeFn_add (birkhoffSum (⇑U) _root_.id N G) ((⇑U)^[N] G), ih, h1, h2]
        with x hx1 hx2 hx3 hx4
      have hx4' : G (pathShift^[N] x) = x N ^ 2 := by simpa [hG, pathShift_iterate] using hx4
      rw [birkhoffSum_succ_apply, id_eq, hx1, Pi.add_apply, hx2, hUit, hx3, Function.comp_apply,
        hx4', Finset.sum_range_succ]
  have havg : ∀ N, ⇑(birkhoffAverage ℝ (⇑U) _root_.id N G)
      =ᵐ[μ] fun x => (∑ k ∈ Finset.range N, x k ^ 2) / N := by
    intro N
    filter_upwards [Lp.coeFn_smul ((N : ℝ)⁻¹) (birkhoffSum (⇑U) _root_.id N G), hsum N]
      with x hx1 hx2
    rw [birkhoffAverage, hx1, Pi.smul_apply, hx2, smul_eq_mul, inv_mul_eq_div]
  have hTM := (tendstoInMeasure_of_tendsto_Lp hlim).congr' (Eventually.of_forall havg) hc
  intro ε hε
  simpa [Real.dist_eq] using tendstoInMeasure_iff_dist.1 hTM ε hε

end LimitsToLearning
