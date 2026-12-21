import LimitsToLearning.CondMoments
import LimitsToLearning.Moments

/-!
# Martingale tools: Lenglart's inequality, the quadratic-variation lemma, the cos-product bound

Tools for Theorem J.1 (part (i): `V̂_0/v̄² →_p 1`), Proposition C.2 (realized Lindeberg,
`E_OOS[ψψ'] →_p Σ`, and the conditional characteristic function `∏_t cos(t'ψ_t/√m)`) and the
proofs of Appendix G. Theorem 2.23 of Hall and Heyde (1980) is proved here, not taken as a
named input.

Conventions (as in `HallHeydeCor31`, `AssGarchClt` and `paper_prop_flip_mds`): a triangular
array `X n i`, `i < N n`, with filtrations `F n 0 ≤ F n 1 ≤ …`; `X n i` is
`F n (i+1)`-measurable and its conditional moments are taken given `F n i`. Conditional
moments of nonnegative, possibly non-integrable variables enter through real versions
(`CondEq`, `CondLE` of `CondMoments.lean`); `condEq_max_condExp` turns a Mathlib `condExp` of an
integrable variable into such a version.

Contents:
* `lenglart`: for `X_i ≥ 0` with `E[X_i | F_i] ≤ A_i` (`A_i` `F_i`-measurable),
  `P(∑ X ≥ ε) ≤ δ/ε + P(∑ A > δ)` (the predictable event `{∑_{j ≤ i} A_j ≤ δ}`);
  `LittleOP.of_lenglart`: `∑ A →_p 0 ⇒ ∑ X →_p 0`.
* `qv_littleOP` (Hall and Heyde (1980), Theorem 2.23, in the form used for Proposition C.2 and
  Theorem J.1): if `∑ E[X² | F] = O_p(1)` and `∑ E[X² 1{|X| > ε} | F] →_p 0` for every `ε > 0`, then
  `∑ X² − ∑ E[X² | F] →_p 0`. No martingale property of `X` is needed (`X² − E[X² | F]` is a
  martingale difference whatever `X` is). Proof: truncate at `ε`; the bounded part is a
  martingale difference array with second moment `≤ 2ε² K`, localized on the predictable
  event `{∑_{j ≤ i} E[X_j² | F_j] ≤ K}`; the large part and its compensator by Lenglart.
* `qv_littleOPScale`, `qv_ratio_tendsto_one`: the same at a random `F n 0`-measurable scale
  `R n ≥ 0` (Lindeberg threshold `δ√R`), stated without division as in `AssGarchClt`:
  `(∑ V)/R − 1 →_p 0` and `(∑ L_δ)/R →_p 0` give `(∑ X²)/R − 1 →_p 0`.
* `abs_prod_cos_sub_exp_le`: `|∏ cos x_t − exp(−∑ x_t²/2)| ≤ 2 M ∑ x_t²` when every
  `x_t² ≤ M`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ### Conditional-moment bridges -/

section Bridges

/-- `∫⁻_A E[X | m] = ∫⁻_A X` on `m`-events, for integrable `X ≥ 0`. -/
lemma setLIntegral_ofReal_condExp {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X P) (hX0 : 0 ≤ᵐ[P] X) {A : Set Ω}
    (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (P[X | m] ω) ∂P = ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg hX0)),
    ← ofReal_integral_eq_lintegral_ofReal hX.integrableOn (ae_restrict_of_ae hX0),
    setIntegral_condExp hm hX hA]

/-- A Mathlib conditional expectation of an integrable `X ≥ 0`, made nonnegative everywhere,
is a `CondEq` version. -/
theorem condEq_max_condExp {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X P) (hX0 : 0 ≤ᵐ[P] X) :
    CondEq (mΩ := mΩ) P m X (fun ω => max (P[X | m] ω) 0) := by
  intro A hA
  rw [← setLIntegral_ofReal_condExp (mΩ := mΩ) hm hX hX0 hA]
  refine lintegral_congr fun ω => ?_
  rcases le_total (P[X | m] ω) 0 with h | h
  · simp [max_eq_right h, ENNReal.ofReal_eq_zero.2 h]
  · simp [max_eq_left h]

/-- An a.e. bound on a Mathlib conditional expectation of an integrable `X ≥ 0` gives `CondLE`. -/
theorem condLE_of_condExp_le {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hX : Integrable X P) (hX0 : 0 ≤ᵐ[P] X)
    (hXY : P[X | m] ≤ᵐ[P] Y) : CondLE (mΩ := mΩ) P m X Y := by
  intro A hA
  rw [← setLIntegral_ofReal_condExp (mΩ := mΩ) hm hX hX0 hA]
  exact lintegral_mono_ae (ae_restrict_of_ae (hXY.mono fun ω h => ENNReal.ofReal_le_ofReal h))

-- `CondEq.condLE` and `CondLE.mul_left` are in `Moments.lean`.

/-- Pull-out of an `m`-measurable factor `g ≥ 0` in `CondEq`. -/
theorem CondEq.mul_left {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Y g : Ω → ℝ}
    (h : CondEq (mΩ := mΩ) P m X Y) (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hg : Measurable[m] g) (hg0 : ∀ ω, 0 ≤ g ω) :
    CondEq (mΩ := mΩ) P m (fun ω => g ω * X ω) (fun ω => g ω * Y ω) := by
  have h' : CondLE (mΩ := mΩ) P m Y X := fun A hA => (h A hA).ge
  exact fun A hA => le_antisymm
    (CondLE.mul_left (mΩ := mΩ) hm (CondEq.condLE (mΩ := mΩ) h) hX hY hg hg0 A hA)
    (CondLE.mul_left (mΩ := mΩ) hm h' hY hX hg hg0 A hA)

end Bridges

/-! ### Lenglart's inequality -/

section Lenglart

-- `hA` is used (`linarith [ih.2, hA N]` below); the unusedVariables linter misreports it.
set_option linter.unusedVariables false in
/-- Pointwise core of Lenglart: `∑_{i<N} 1{∑_{j ≤ i} A_j ≤ δ} A_i ≤ δ` for `A ≥ 0`. -/
lemma sum_ite_partialSum_le {A : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    ∑ i ∈ Finset.range N,
      (if ∑ j ∈ Finset.range (i + 1), A j ≤ δ then A i else 0) ≤ δ := by
  have key : ∀ N, ∑ i ∈ Finset.range N,
      (if ∑ j ∈ Finset.range (i + 1), A j ≤ δ then A i else 0) ≤ δ ∧
      ∑ i ∈ Finset.range N, (if ∑ j ∈ Finset.range (i + 1), A j ≤ δ then A i else 0)
        ≤ ∑ i ∈ Finset.range N, A i := by
    intro N
    induction N with
    | zero => simp [hδ]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      split_ifs with h
      · exact ⟨by linarith [ih.2], by linarith [ih.2]⟩
      · exact ⟨by linarith [ih.1], by linarith [ih.2, hA N]⟩
  exact (key N).1

omit mΩ in
/-- The predictable events `{∑_{j ≤ i} A_j ≤ δ}` are `F_i`-measurable. -/
lemma measurableSet_partialSum_le {F : ℕ → MeasurableSpace Ω} (hF_mono : ∀ i, F i ≤ F (i + 1))
    {A : ℕ → Ω → ℝ} (hA : ∀ i, Measurable[F i] (A i)) (δ : ℝ) (i : ℕ) :
    MeasurableSet[F i] {ω | ∑ j ∈ Finset.range (i + 1), A j ω ≤ δ} := by
  have hmono : Monotone F := monotone_nat_of_le_succ hF_mono
  refine measurableSet_le (Finset.measurable_sum _ fun j hj => ?_) measurable_const
  exact (hA j).mono (hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) le_rfl

/-- **Lenglart's inequality** (simple discrete form). For
`X_i ≥ 0` with `E[X_i | F_i] ≤ A_i`, `A_i ≥ 0` `F_i`-measurable, and `ε, δ > 0`:
`P(∑_{i<N} X_i ≥ ε) ≤ δ/ε + P(∑_{i<N} A_i > δ)`. -/
theorem lenglart {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
    (hF_le : ∀ i, F i ≤ mΩ) (hF_mono : ∀ i, F i ≤ F (i + 1)) {X A : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX0 : ∀ i ω, 0 ≤ X i ω) (hA : ∀ i, Measurable[F i] (A i))
    (hA0 : ∀ i ω, 0 ≤ A i ω) (hXA : ∀ i, CondLE P (F i) (X i) (A i)) (N : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | ε ≤ ∑ i ∈ Finset.range N, X i ω}
      ≤ ENNReal.ofReal (δ / ε) + P {ω | δ < ∑ i ∈ Finset.range N, A i ω} := by
  set B : ℕ → Set Ω := fun i => {ω | ∑ j ∈ Finset.range (i + 1), A j ω ≤ δ} with hBdef
  have hBm : ∀ i, MeasurableSet[F i] (B i) := measurableSet_partialSum_le hF_mono hA δ
  set f : Ω → ENNReal := fun ω =>
    ∑ i ∈ Finset.range N, (B i).indicator (fun ω => ENNReal.ofReal (X i ω)) ω with hfdef
  have hAm : ∀ i, Measurable (A i) := fun i => (hA i).mono (hF_le i) le_rfl
  -- the stopped sum dominates `∑ X` off `{∑ A > δ}`
  have hsub : {ω | ε ≤ ∑ i ∈ Finset.range N, X i ω}
      ⊆ {ω | ENNReal.ofReal ε ≤ f ω} ∪ {ω | δ < ∑ i ∈ Finset.range N, A i ω} := by
    intro ω hω
    by_cases hc : δ < ∑ i ∈ Finset.range N, A i ω
    · exact Or.inr hc
    · left
      push Not at hc
      have hmem : ∀ i ∈ Finset.range N, ω ∈ B i := fun i hi =>
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Finset.mem_range.1 hi)) fun j _ _ => hA0 j ω) hc
      simp only [Set.mem_ofPred_eq, hfdef]
      rw [Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (hmem i hi) _,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => hX0 i ω]
      exact ENNReal.ofReal_le_ofReal hω
  -- Markov for the stopped sum
  have hfm : ∀ i, Measurable ((B i).indicator (fun ω => ENNReal.ofReal (X i ω))) := fun i =>
    (hX i).ennreal_ofReal.indicator (hF_le i _ (hBm i))
  have hint : ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal δ := by
    calc ∫⁻ ω, f ω ∂P
        = ∑ i ∈ Finset.range N, ∫⁻ ω in B i, ENNReal.ofReal (X i ω) ∂P := by
          rw [lintegral_finsetSum _ fun i _ => hfm i]
          exact Finset.sum_congr rfl fun i _ => lintegral_indicator (hF_le i _ (hBm i)) _
      _ ≤ ∑ i ∈ Finset.range N, ∫⁻ ω in B i, ENNReal.ofReal (A i ω) ∂P :=
          Finset.sum_le_sum fun i _ => hXA i _ (hBm i)
      _ = ∫⁻ ω, ∑ i ∈ Finset.range N,
            (B i).indicator (fun ω => ENNReal.ofReal (A i ω)) ω ∂P := by
          rw [lintegral_finsetSum _ fun i _ =>
            (hAm i).ennreal_ofReal.indicator (hF_le i _ (hBm i))]
          exact Finset.sum_congr rfl fun i _ => (lintegral_indicator (hF_le i _ (hBm i)) _).symm
      _ = ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range N,
            (if ∑ j ∈ Finset.range (i + 1), A j ω ≤ δ then A i ω else 0)) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp [hA0]]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hω : ∑ j ∈ Finset.range (i + 1), A j ω ≤ δ
          · simp [hBdef, hω]
          · simp [hBdef, hω]
      _ ≤ ∫⁻ _, ENNReal.ofReal δ ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
            (sum_ite_partialSum_le (fun i => hA0 i ω) hδ.le N)
      _ = ENNReal.ofReal δ := by simp
  calc P {ω | ε ≤ ∑ i ∈ Finset.range N, X i ω}
      ≤ P {ω | ENNReal.ofReal ε ≤ f ω} + P {ω | δ < ∑ i ∈ Finset.range N, A i ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (∫⁻ ω, f ω ∂P) / ENNReal.ofReal ε + P {ω | δ < ∑ i ∈ Finset.range N, A i ω} := by
        gcongr
        exact meas_ge_le_lintegral_div (Finset.measurable_sum _ fun i _ => hfm i).aemeasurable
          (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal δ / ENNReal.ofReal ε + P {ω | δ < ∑ i ∈ Finset.range N, A i ω} := by
        gcongr
    _ = ENNReal.ofReal (δ / ε) + P {ω | δ < ∑ i ∈ Finset.range N, A i ω} := by
        rw [ENNReal.ofReal_div_of_pos hε]

/-- Lenglart in `o_p` form: if `∑_{i<N n} A n i →_p 0` then `∑_{i<N n} X n i →_p 0`, for
`X n i ≥ 0` with `E[X n i | F n i] ≤ A n i`. -/
theorem LittleOP.of_lenglart {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℕ → ℕ → MeasurableSpace Ω} (hF_le : ∀ n i, F n i ≤ mΩ)
    (hF_mono : ∀ n i, F n i ≤ F n (i + 1)) (N : ℕ → ℕ) {X A : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ n i, Measurable (X n i)) (hX0 : ∀ n i ω, 0 ≤ X n i ω)
    (hA : ∀ n i, Measurable[F n i] (A n i)) (hA0 : ∀ n i ω, 0 ≤ A n i ω)
    (hXA : ∀ n i, CondLE P (F n i) (X n i) (A n i))
    (hsum : LittleOP P (fun n ω => ∑ i ∈ Finset.range (N n), A n i ω)) :
    LittleOP P (fun n ω => ∑ i ∈ Finset.range (N n), X n i ω) := by
  intro η hη
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  have hδ : 0 < r * η / 2 := by positivity
  filter_upwards [eventually_le_ofReal_of_tendsto_zero (hsum _ hδ) (half_pos hr)] with n hn
  calc P {ω | η ≤ |∑ i ∈ Finset.range (N n), X n i ω|}
      = P {ω | η ≤ ∑ i ∈ Finset.range (N n), X n i ω} := by
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hX0 n i ω)]
    _ ≤ ENNReal.ofReal (r * η / 2 / η) + P {ω | r * η / 2 < ∑ i ∈ Finset.range (N n), A n i ω} :=
        lenglart (hF_le n) (hF_mono n) (hX n) (hX0 n) (hA n) (hA0 n) (hXA n) (N n) hη hδ
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
        refine add_le_add (le_of_eq (congrArg ENNReal.ofReal
          (by rw [div_right_comm, mul_div_assoc, div_self hη.ne', mul_one]))) ?_
        · refine (measure_mono ?_).trans hn
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.le.trans (le_abs_self _)
    _ = ENNReal.ofReal r := ofReal_half_add_half hr

end Lenglart

/-! ### The quadratic-variation lemma (Hall and Heyde (1980), Theorem 2.23) -/

section QV

/-- Truncation bounds: if `E[Y + Z | m] = V` and `E[Z | m] ≤ L` (`Y` integrable, all `≥ 0`),
then `E[Y | m] ≤ V ≤ E[Y | m] + L` a.e. -/
lemma condExp_trunc_bounds {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {Y Z V L : Ω → ℝ} (hY : Integrable Y P) (hYm : Measurable[mΩ] Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hZ0 : ∀ ω, 0 ≤ Z ω) (hV : Measurable[m] V)
    (hV0 : ∀ ω, 0 ≤ V ω) (hL : Measurable[m] L) (hL0 : ∀ ω, 0 ≤ L ω)
    (hYZV : CondEq (mΩ := mΩ) P m (fun ω => Y ω + Z ω) V) (hZL : CondLE (mΩ := mΩ) P m Z L) :
    ∀ᵐ ω ∂P, P[Y | m] ω ≤ V ω ∧ V ω ≤ P[Y | m] ω + L ω := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ P[Y | m] ω := condExp_nonneg (ae_of_all _ hY0)
  have hWm : Measurable[m] (P[Y | m]) := stronglyMeasurable_condExp.measurable
  have hsplit : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, ENNReal.ofReal (V ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P + ∫⁻ ω in A, ENNReal.ofReal (Z ω) ∂P := by
    intro A hA
    rw [← hYZV A hA, ← lintegral_add_left hYm.ennreal_ofReal]
    exact lintegral_congr fun ω => ENNReal.ofReal_add (hY0 ω) (hZ0 ω)
  have hlo : (fun ω => ENNReal.ofReal (P[Y | m] ω)) ≤ᵐ[P.trim hm]
      fun ω => ENNReal.ofReal (V ω) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hWm.ennreal_ofReal fun A hA _ => ?_
    rw [setLIntegral_trim hm hWm.ennreal_ofReal hA, setLIntegral_trim hm hV.ennreal_ofReal hA,
      setLIntegral_ofReal_condExp (mΩ := mΩ) hm hY (ae_of_all _ hY0) hA, hsplit A hA]
    exact le_self_add
  have hhi : (fun ω => ENNReal.ofReal (V ω)) ≤ᵐ[P.trim hm]
      fun ω => ENNReal.ofReal (P[Y | m] ω) + ENNReal.ofReal (L ω) := by
    have hWL : Measurable[m] fun ω => ENNReal.ofReal (P[Y | m] ω) + ENNReal.ofReal (L ω) :=
      hWm.ennreal_ofReal.add hL.ennreal_ofReal
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hV.ennreal_ofReal fun A hA _ => ?_
    rw [setLIntegral_trim hm hV.ennreal_ofReal hA, setLIntegral_trim hm hWL hA,
      lintegral_add_left (hWm.mono hm le_rfl).ennreal_ofReal,
      setLIntegral_ofReal_condExp (mΩ := mΩ) hm hY (ae_of_all _ hY0) hA, hsplit A hA]
    exact add_le_add le_rfl (hZL A hA)
  filter_upwards [ae_le_of_ae_le_trim hlo, ae_le_of_ae_le_trim hhi, hW0] with ω h1 h2 h3
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (hV0 ω)).1 h1, ?_⟩
  rw [← ENNReal.ofReal_add h3 (hL0 ω)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h3 (hL0 ω))).1 h2

/-- The quadratic-variation inequality for one row: with `V_i` a version of `E[X_i² | F_i]`
and `L_i ≥ E[X_i² 1{|X_i| > ε} | F_i]`, for `K, η, δ > 0`,
`P(|∑ X² − ∑ V| ≥ η) ≤ P(∑ V > K) + 2ε²K/(η/3)² + (δ/(η/3) + P(∑ L > δ)) + P(∑ L ≥ η/3)`. -/
theorem qv_finite {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
    (hF_le : ∀ i, F i ≤ mΩ) (hF_mono : ∀ i, F i ≤ F (i + 1)) {X V L : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable[F (i + 1)] (X i)) (hV : ∀ i, Measurable[F i] (V i))
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hXV : ∀ i, CondEq P (F i) (fun ω => X i ω ^ 2) (V i))
    {ε : ℝ} (hL : ∀ i, Measurable[F i] (L i)) (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hXL : ∀ i, CondLE P (F i) (fun ω => if ε < |X i ω| then X i ω ^ 2 else 0) (L i))
    (N : ℕ) {K η δ : ℝ} (hK : 0 < K) (hη : 0 < η) (hδ : 0 < δ) :
    P {ω | η ≤ |∑ i ∈ Finset.range N, X i ω ^ 2 - ∑ i ∈ Finset.range N, V i ω|}
      ≤ P {ω | K < ∑ i ∈ Finset.range N, V i ω}
        + ENNReal.ofReal (2 * ε ^ 2 * K / (η / 3) ^ 2)
        + (ENNReal.ofReal (δ / (η / 3)) + P {ω | δ < ∑ i ∈ Finset.range N, L i ω})
        + P {ω | η / 3 ≤ ∑ i ∈ Finset.range N, L i ω} := by
  have hmono : Monotone F := monotone_nat_of_le_succ hF_mono
  have hXm : ∀ i, Measurable (X i) := fun i => (hX i).mono (hF_le _) le_rfl
  have hVm : ∀ i, Measurable (V i) := fun i => (hV i).mono (hF_le _) le_rfl
  have hη3 : 0 < η / 3 := by positivity
  -- truncation at `ε`: `X² = Y + Z`
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → Ω → ℝ,
      Y = fun i ω => if ε < |X i ω| then 0 else X i ω ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : ℕ → Ω → ℝ,
      Z = fun i ω => if ε < |X i ω| then X i ω ^ 2 else 0 := ⟨_, rfl⟩
  have hYm' : ∀ i, Measurable[F (i + 1)] (Y i) := fun i => by
    rw [hYd]
    exact Measurable.ite ((continuous_abs.measurable.comp (hX i)) measurableSet_Ioi) measurable_const
      ((hX i).pow_const 2)
  have hYm : ∀ i, Measurable (Y i) := fun i => (hYm' i).mono (hF_le _) le_rfl
  have hZm : ∀ i, Measurable (Z i) := fun i => by
    rw [hZd]
    exact Measurable.ite (measurableSet_lt measurable_const (hXm i).abs) ((hXm i).pow_const 2)
      measurable_const
  have hY0 : ∀ i ω, 0 ≤ Y i ω := fun i ω => by
    rw [hYd]; dsimp only; split_ifs <;> positivity
  have hYle : ∀ i ω, Y i ω ≤ ε ^ 2 := fun i ω => by
    rw [hYd]; dsimp only; split_ifs with h
    · positivity
    · push Not at h
      rw [← sq_abs (X i ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hZ0 : ∀ i ω, 0 ≤ Z i ω := fun i ω => by
    rw [hZd]; dsimp only; split_ifs <;> positivity
  have hYZ : ∀ i ω, Y i ω + Z i ω = X i ω ^ 2 := fun i ω => by
    rw [hYd, hZd]; dsimp only; split_ifs <;> ring
  have hYint : ∀ i, Integrable (Y i) P := fun i =>
    memLp_one_iff_integrable.1 (MemLp.of_bound (hYm i).aestronglyMeasurable (ε ^ 2)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hY0 i ω)]; exact hYle i ω))
  -- `W_i = E[Y_i | F_i]`
  obtain ⟨W, hWd⟩ : ∃ W : ℕ → Ω → ℝ, W = fun i => P[Y i | F i] := ⟨_, rfl⟩
  have hWm' : ∀ i, Measurable[F i] (W i) := fun i => by
    rw [hWd]; exact stronglyMeasurable_condExp.measurable
  have hWm : ∀ i, Measurable (W i) := fun i => (hWm' i).mono (hF_le _) le_rfl
  have hW0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω := fun i => by
    rw [hWd]; exact condExp_nonneg (ae_of_all _ (hY0 i))
  have hWle : ∀ i, ∀ᵐ ω ∂P, W i ω ≤ ε ^ 2 := fun i => by
    rw [hWd]; exact condExp_le_nonneg_const (sq_nonneg ε) (ae_of_all _ (hYle i))
  have hWint : ∀ i, Integrable (W i) P := fun i => by rw [hWd]; exact integrable_condExp
  have hWset : ∀ i s, MeasurableSet[F i] s → ∫ ω in s, W i ω ∂P = ∫ ω in s, Y i ω ∂P :=
    fun i s hs => by
      have : IsFiniteMeasure (P.trim (hF_le i)) := isFiniteMeasure_trim (hF_le i)
      rw [hWd]; exact setIntegral_condExp (hF_le i) (hYint i) hs
  have hbd : ∀ i, ∀ᵐ ω ∂P, W i ω ≤ V i ω ∧ V i ω ≤ W i ω + L i ω := fun i => by
    rw [hWd]
    refine condExp_trunc_bounds (hF_le i) (hYint i) (hYm i) (hY0 i) (hZ0 i) (hV i) (hV0 i)
      (hL i) (hL0 i) ?_ ?_
    · have e : (fun ω => Y i ω + Z i ω) = fun ω => X i ω ^ 2 := funext (hYZ i)
      rw [e]; exact hXV i
    · rw [hZd]; exact hXL i
  -- the predictable events `B_i = {∑_{j ≤ i} V_j ≤ K}` and the stopped increments `D_i`
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → Set Ω,
      B = fun i => {ω | ∑ j ∈ Finset.range (i + 1), V j ω ≤ K} := ⟨_, rfl⟩
  have hBm' : ∀ i, MeasurableSet[F i] (B i) := fun i => by
    rw [hBd]; exact measurableSet_partialSum_le hF_mono hV K i
  have hBm : ∀ i, MeasurableSet (B i) := fun i => hF_le i _ (hBm' i)
  obtain ⟨D, hDd⟩ : ∃ D : ℕ → Ω → ℝ,
      D = fun i => (B i).indicator (fun ω => Y i ω - W i ω) := ⟨_, rfl⟩
  have hDm' : ∀ i, Measurable[F (i + 1)] (D i) := fun i => by
    rw [hDd]
    exact ((hYm' i).sub ((hWm' i).mono (hF_mono i) le_rfl)).indicator (hF_mono i _ (hBm' i))
  have hDm : ∀ i, Measurable (D i) := fun i => (hDm' i).mono (hF_le _) le_rfl
  have hYWbd : ∀ i, ∀ᵐ ω ∂P, |Y i ω - W i ω| ≤ ε ^ 2 := fun i => by
    filter_upwards [hW0 i, hWle i] with ω h0 h1
    rw [abs_le]; constructor <;> linarith [hY0 i ω, hYle i ω]
  have hD2 : ∀ i, MemLp (D i) 2 P := fun i => by
    refine MemLp.of_bound (hDm i).aestronglyMeasurable (ε ^ 2) ?_
    filter_upwards [hYWbd i] with ω h
    rw [Real.norm_eq_abs, hDd]
    dsimp only
    by_cases hω : ω ∈ B i
    · rwa [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  have hYW2 : ∀ i, MemLp (fun ω => Y i ω - W i ω) 2 P := fun i =>
    MemLp.of_bound ((hYm i).sub (hWm i)).aestronglyMeasurable (ε ^ 2)
      ((hYWbd i).mono fun ω h => by rwa [Real.norm_eq_abs])
  -- orthogonality of the stopped increments
  have horth : ∀ i ∈ Finset.range N, ∀ k ∈ Finset.range N, i < k →
      ∫ ω, D i ω * D k ω ∂P = 0 := by
    intro i _ k _ hik
    have hik' : F (i + 1) ≤ F k := hmono hik
    have e : (fun ω => D i ω * D k ω) = fun ω =>
        (D i ω * (B k).indicator (fun _ => (1 : ℝ)) ω) * (Y k ω - W k ω) := by
      funext ω
      by_cases hω : ω ∈ B k
      · rw [Set.indicator_of_mem hω, hDd]; simp [Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω, hDd]; simp [Set.indicator_of_notMem hω]
    rw [e]
    refine integral_mul_eq_zero_of_setIntegral_eq_zero (hF_le k) ((hYint k).sub (hWint k))
      (fun s hs => ?_) ?_ ?_
    · rw [integral_sub (hYint k).integrableOn (hWint k).integrableOn, hWset k s hs, sub_self]
    · exact (((hDm' i).mono hik' le_rfl).mul
        (measurable_const.indicator (hBm' k))).stronglyMeasurable
    · rw [← e]; exact (hD2 i).integrable_mul (hD2 k)
  -- second moments
  have hVint : ∀ i, IntegrableOn (V i) (B i) P := fun i => by
    refine memLp_one_iff_integrable.1 (MemLp.of_bound (hVm i).aestronglyMeasurable K ?_)
    rw [ae_restrict_iff' (hBm i)]
    refine ae_of_all _ fun ω hω => ?_
    simp only [hBd, Set.mem_ofPred_eq] at hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hV0 i ω)]
    exact le_trans (Finset.single_le_sum (fun j _ => hV0 j ω) (Finset.self_mem_range_succ i)) hω
  have hsq : ∀ i, ∫ ω, D i ω ^ 2 ∂P ≤ 2 * ε ^ 2 * ∫ ω in B i, V i ω ∂P := by
    intro i
    calc ∫ ω, D i ω ^ 2 ∂P = ∫ ω in B i, (Y i ω - W i ω) ^ 2 ∂P := by
          rw [← integral_indicator (hBm i)]
          congr 1
          funext ω
          rw [hDd]
          by_cases hω : ω ∈ B i
          · simp [Set.indicator_of_mem hω]
          · simp [Set.indicator_of_notMem hω]
      _ ≤ ∫ ω in B i, ε ^ 2 * (Y i ω + W i ω) ∂P := by
          refine setIntegral_mono_ae_restrict (hYW2 i).integrable_sq.integrableOn
            (((hYint i).add (hWint i)).const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (hW0 i), ae_restrict_of_ae (hWle i)] with ω h0 h1
          nlinarith [hY0 i ω, hYle i ω]
      _ = ε ^ 2 * (∫ ω in B i, Y i ω ∂P + ∫ ω in B i, W i ω ∂P) := by
          rw [integral_const_mul, integral_add (hYint i).integrableOn (hWint i).integrableOn]
      _ = 2 * ε ^ 2 * ∫ ω in B i, W i ω ∂P := by
          rw [← hWset i _ (hBm' i)]; ring
      _ ≤ 2 * ε ^ 2 * ∫ ω in B i, V i ω ∂P := by
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict (hWint i).integrableOn
            (hVint i) (ae_restrict_of_ae ((hbd i).mono fun ω h => h.1))) (by positivity)
  have hsumV : ∑ i ∈ Finset.range N, ∫ ω in B i, V i ω ∂P ≤ K := by
    have hint_i : ∀ i, Integrable ((B i).indicator (V i)) P := fun i =>
      (hVint i).integrable_indicator (hBm i)
    calc ∑ i ∈ Finset.range N, ∫ ω in B i, V i ω ∂P
        = ∫ ω, ∑ i ∈ Finset.range N, (B i).indicator (V i) ω ∂P := by
          rw [integral_finsetSum _ fun i _ => hint_i i]
          exact Finset.sum_congr rfl fun i _ => (integral_indicator (hBm i)).symm
      _ ≤ ∫ _, K ∂P := by
          refine integral_mono (integrable_finsetSum _ fun i _ => hint_i i) (integrable_const K)
            fun ω => ?_
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
            (sum_ite_partialSum_le (fun i => hV0 i ω) hK.le N)
          by_cases hω : ∑ j ∈ Finset.range (i + 1), V j ω ≤ K
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hω), Set.indicator_of_mem (by simpa [hBd] using hω)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hω), Set.indicator_of_notMem (by simpa [hBd] using hω)]
      _ = K := by simp
  have hDsum : ∫ ω, (∑ i ∈ Finset.range N, D i ω) ^ 2 ∂P ≤ 2 * ε ^ 2 * K := by
    rw [integral_sq_sum_of_orth _ D (fun i _ => hD2 i) horth]
    calc ∑ i ∈ Finset.range N, ∫ ω, D i ω ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range N, 2 * ε ^ 2 * ∫ ω in B i, V i ω ∂P :=
          Finset.sum_le_sum fun i _ => hsq i
      _ = 2 * ε ^ 2 * ∑ i ∈ Finset.range N, ∫ ω in B i, V i ω ∂P := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ε ^ 2 * K := by gcongr
  -- Chebyshev for the bounded part
  have hcheb : P {ω | η / 3 ≤ |∑ i ∈ Finset.range N, D i ω|}
      ≤ ENNReal.ofReal (2 * ε ^ 2 * K / (η / 3) ^ 2) := by
    have hSm : Measurable fun ω => ∑ i ∈ Finset.range N, D i ω :=
      Finset.measurable_sum _ fun i _ => hDm i
    have hS2 : MemLp (fun ω => ∑ i ∈ Finset.range N, D i ω) 2 P :=
      memLp_finsetSum _ fun i _ => hD2 i
    have hq : 0 < (η / 3) ^ 2 := by positivity
    calc P {ω | η / 3 ≤ |∑ i ∈ Finset.range N, D i ω|}
        ≤ P {ω | ENNReal.ofReal ((η / 3) ^ 2)
            ≤ ENNReal.ofReal ((∑ i ∈ Finset.range N, D i ω) ^ 2)} := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_ofPred_eq] at hω ⊢
          apply ENNReal.ofReal_le_ofReal
          rw [← sq_abs (∑ i ∈ Finset.range N, D i ω)]
          exact pow_le_pow_left₀ hη3.le hω 2
      _ ≤ (∫⁻ ω, ENNReal.ofReal ((∑ i ∈ Finset.range N, D i ω) ^ 2) ∂P)
            / ENNReal.ofReal ((η / 3) ^ 2) :=
          meas_ge_le_lintegral_div (hSm.pow_const 2).ennreal_ofReal.aemeasurable
            (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (∫ ω, (∑ i ∈ Finset.range N, D i ω) ^ 2 ∂P)
            / ENNReal.ofReal ((η / 3) ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hS2.integrable_sq
            (ae_of_all _ fun ω => sq_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * ε ^ 2 * K) / ENNReal.ofReal ((η / 3) ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (2 * ε ^ 2 * K / (η / 3) ^ 2) := (ENNReal.ofReal_div_of_pos hq).symm
  -- Lenglart for the large part
  have hlen := lenglart hF_le hF_mono hZm hZ0 hL hL0 (fun i => by rw [hZd]; exact hXL i) N hη3 hδ
  -- the decomposition `∑ X² − ∑ V = ∑ D + ∑ Z − ∑ (V − W)` on `{∑ V ≤ K}`, a.e.
  have hnull : P {ω | ¬ ∀ i, W i ω ≤ V i ω ∧ V i ω ≤ W i ω + L i ω} = 0 :=
    ae_iff.1 (ae_all_iff.2 hbd)
  have hsub : {ω | η ≤ |∑ i ∈ Finset.range N, X i ω ^ 2 - ∑ i ∈ Finset.range N, V i ω|}
      ⊆ ((({ω | K < ∑ i ∈ Finset.range N, V i ω}
          ∪ {ω | η / 3 ≤ |∑ i ∈ Finset.range N, D i ω|})
          ∪ {ω | η / 3 ≤ ∑ i ∈ Finset.range N, Z i ω})
          ∪ {ω | η / 3 ≤ ∑ i ∈ Finset.range N, L i ω})
        ∪ {ω | ¬ ∀ i, W i ω ≤ V i ω ∧ V i ω ≤ W i ω + L i ω} := by
    intro ω hmem
    by_cases hω : ∀ i, W i ω ≤ V i ω ∧ V i ω ≤ W i ω + L i ω
    swap
    · exact Or.inr hω
    left
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hmem ⊢
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨hV1, hD1⟩, hZ1⟩, hL1⟩ := hc
    have hmemB : ∀ i ∈ Finset.range N, ω ∈ B i := fun i hi => by
      simp only [hBd, Set.mem_ofPred_eq]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (Finset.mem_range.1 hi)) fun j _ _ => hV0 j ω) hV1
    have hDs : ∑ i ∈ Finset.range N, D i ω = ∑ i ∈ Finset.range N, (Y i ω - W i ω) :=
      Finset.sum_congr rfl fun i hi => by rw [hDd]; exact Set.indicator_of_mem (hmemB i hi) _
    have hXs : ∑ i ∈ Finset.range N, X i ω ^ 2
        = ∑ i ∈ Finset.range N, Y i ω + ∑ i ∈ Finset.range N, Z i ω := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hYZ i ω).symm
    have hc0 : 0 ≤ ∑ i ∈ Finset.range N, (V i ω - W i ω) :=
      Finset.sum_nonneg fun i _ => by linarith [(hω i).1]
    have hc1 : ∑ i ∈ Finset.range N, (V i ω - W i ω) ≤ ∑ i ∈ Finset.range N, L i ω :=
      Finset.sum_le_sum fun i _ => by linarith [(hω i).2]
    have hZn : 0 ≤ ∑ i ∈ Finset.range N, Z i ω := Finset.sum_nonneg fun i _ => hZ0 i ω
    have hid : ∑ i ∈ Finset.range N, X i ω ^ 2 - ∑ i ∈ Finset.range N, V i ω
        = ∑ i ∈ Finset.range N, D i ω + ∑ i ∈ Finset.range N, Z i ω
          - ∑ i ∈ Finset.range N, (V i ω - W i ω) := by
      rw [hDs, hXs, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    rw [hid] at hmem
    rw [abs_lt] at hD1
    have : |∑ i ∈ Finset.range N, D i ω + ∑ i ∈ Finset.range N, Z i ω
        - ∑ i ∈ Finset.range N, (V i ω - W i ω)| < η :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  calc P {ω | η ≤ |∑ i ∈ Finset.range N, X i ω ^ 2 - ∑ i ∈ Finset.range N, V i ω|}
      ≤ P ((({ω | K < ∑ i ∈ Finset.range N, V i ω}
          ∪ {ω | η / 3 ≤ |∑ i ∈ Finset.range N, D i ω|})
          ∪ {ω | η / 3 ≤ ∑ i ∈ Finset.range N, Z i ω})
          ∪ {ω | η / 3 ≤ ∑ i ∈ Finset.range N, L i ω})
        + P {ω | ¬ ∀ i, W i ω ≤ V i ω ∧ V i ω ≤ W i ω + L i ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ P {ω | K < ∑ i ∈ Finset.range N, V i ω}
          + P {ω | η / 3 ≤ |∑ i ∈ Finset.range N, D i ω|}
          + P {ω | η / 3 ≤ ∑ i ∈ Finset.range N, Z i ω}
          + P {ω | η / 3 ≤ ∑ i ∈ Finset.range N, L i ω} := by
        rw [hnull, add_zero]
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ _ := by
        gcongr

/-- **Quadratic-variation lemma** (Hall and Heyde (1980), Theorem 2.23). For
a triangular array `X n i` (`F n (i+1)`-measurable, `i < N n`) with versions
`V n i = E[X n i² | F n i]` and Lindeberg bounds `L n ε i ≥ E[X n i² 1{|X n i| > ε} | F n i]`:
if `∑_i V n i = O_p(1)` and `∑_i L n ε i →_p 0` for every `ε > 0`, then
`∑_i X n i² − ∑_i V n i →_p 0`. -/
theorem qv_littleOP {P : Measure Ω} [IsProbabilityMeasure P] (F : ℕ → ℕ → MeasurableSpace Ω)
    (hF_le : ∀ n i, F n i ≤ mΩ) (hF_mono : ∀ n i, F n i ≤ F n (i + 1)) (N : ℕ → ℕ)
    (X V : ℕ → ℕ → Ω → ℝ) (L : ℕ → ℝ → ℕ → Ω → ℝ)
    (hX : ∀ n i, Measurable[F n (i + 1)] (X n i)) (hV : ∀ n i, Measurable[F n i] (V n i))
    (hV0 : ∀ n i ω, 0 ≤ V n i ω)
    (hXV : ∀ n i, CondEq P (F n i) (fun ω => X n i ω ^ 2) (V n i))
    (hL : ∀ n ε i, 0 < ε → Measurable[F n i] (L n ε i))
    (hL0 : ∀ n ε i ω, 0 < ε → 0 ≤ L n ε i ω)
    (hXL : ∀ n ε i, 0 < ε → CondLE P (F n i)
      (fun ω => if ε < |X n i ω| then X n i ω ^ 2 else 0) (L n ε i))
    (htight : BigOP P (fun n ω => ∑ i ∈ Finset.range (N n), V n i ω))
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun n ω => ∑ i ∈ Finset.range (N n), L n ε i ω)) :
    LittleOP P (fun n ω => ∑ i ∈ Finset.range (N n), X n i ω ^ 2
      - ∑ i ∈ Finset.range (N n), V n i ω) := by
  intro η hη
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  obtain ⟨M, hM⟩ := htight (r / 4) (by positivity)
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max M 1 := ⟨_, rfl⟩
  have hK : 0 < K := hKd ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  have hMK : M ≤ K := hKd ▸ le_max_left _ _
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.sqrt (r * (η / 3) ^ 2 / (8 * K)) := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ Real.sqrt_pos.2 (by positivity)
  have hε2 : 2 * ε ^ 2 * K / (η / 3) ^ 2 = r / 4 := by
    rw [hεd, Real.sq_sqrt (by positivity)]; field_simp; ring
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = r * η / 12 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hδ2 : δ / (η / 3) = r / 4 := by rw [hδd]; field_simp; ring
  filter_upwards [hM, eventually_le_ofReal_of_tendsto_zero (hlind ε hε δ hδ)
      (by positivity : (0 : ℝ) < r / 8),
    eventually_le_ofReal_of_tendsto_zero (hlind ε hε (η / 3) hη3)
      (by positivity : (0 : ℝ) < r / 8)] with n h1 h2 h3
  have hfin := qv_finite (hF_le n) (hF_mono n) (hX n) (hV n) (hV0 n) (hXV n)
    (fun i => hL n ε i hε) (fun i ω => hL0 n ε i ω hε) (fun i => hXL n ε i hε) (N n) hK hη hδ
  rw [hε2, hδ2] at hfin
  refine hfin.trans ?_
  calc P {ω | K < ∑ i ∈ Finset.range (N n), V n i ω} + ENNReal.ofReal (r / 4)
        + (ENNReal.ofReal (r / 4) + P {ω | δ < ∑ i ∈ Finset.range (N n), L n ε i ω})
        + P {ω | η / 3 ≤ ∑ i ∈ Finset.range (N n), L n ε i ω}
      ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4)
        + (ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 8)) + ENNReal.ofReal (r / 8) := by
        gcongr
        · refine (measure_mono ?_).trans h1
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact lt_of_le_of_lt hMK (lt_of_lt_of_le hω (le_abs_self _))
        · refine (measure_mono ?_).trans h2
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.le.trans (le_abs_self _)
        · refine (measure_mono ?_).trans h3
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.trans (le_abs_self _)
    _ = ENNReal.ofReal (r / 4 + r / 4 + (r / 4 + r / 8) + r / 8) := by
        rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;>
          positivity
    _ = ENNReal.ofReal r := by congr 1; ring

/-- The quadratic-variation lemma at a random scale `R n ≥ 0` (`F n 0`-measurable), in the
division-based form of `AssGarchClt` (the Lindeberg threshold is `δ√R`): if
`(∑ V)/R = O_p(1)` and `(∑ L_δ)/R →_p 0` for every `δ > 0`, then `(∑ X² − ∑ V)/R →_p 0`.
(On `{R = 0}` every ratio is `0` in Lean.) -/
theorem qv_littleOPScale {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ n i, F n i ≤ mΩ)
    (hF_mono : ∀ n i, F n i ≤ F n (i + 1)) (N : ℕ → ℕ)
    (X V : ℕ → ℕ → Ω → ℝ) (L : ℕ → ℝ → ℕ → Ω → ℝ) (R : ℕ → Ω → ℝ)
    (hR : ∀ n, Measurable[F n 0] (R n)) (hR0 : ∀ n ω, 0 ≤ R n ω)
    (hX : ∀ n i, Measurable[F n (i + 1)] (X n i)) (hV : ∀ n i, Measurable[F n i] (V n i))
    (hV0 : ∀ n i ω, 0 ≤ V n i ω)
    (hXV : ∀ n i, CondEq P (F n i) (fun ω => X n i ω ^ 2) (V n i))
    (hL : ∀ n δ i, 0 < δ → Measurable[F n i] (L n δ i))
    (hL0 : ∀ n δ i ω, 0 < δ → 0 ≤ L n δ i ω)
    (hXL : ∀ n δ i, 0 < δ → CondLE P (F n i)
      (fun ω => if δ * Real.sqrt (R n ω) < |X n i ω| then X n i ω ^ 2 else 0) (L n δ i))
    (htight : BigOP P (fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω))
    (hlind : ∀ δ : ℝ, 0 < δ →
      LittleOP P (fun n ω => (∑ i ∈ Finset.range (N n), L n δ i ω) / R n ω)) :
    LittleOP P (fun n ω => (∑ i ∈ Finset.range (N n), X n i ω ^ 2
      - ∑ i ∈ Finset.range (N n), V n i ω) / R n ω) := by
  have hRi : ∀ n i, Measurable[F n i] (R n) := fun n i =>
    (hR n).mono (monotone_nat_of_le_succ (hF_mono n) (Nat.zero_le i)) le_rfl
  have hRm : ∀ n, Measurable (R n) := fun n => (hR n).mono (hF_le n 0) le_rfl
  have hRinv : ∀ n i, Measurable[F n i] fun ω => (R n ω)⁻¹ := fun n i => (hRi n i).inv
  have hRinv0 : ∀ n ω, 0 ≤ (R n ω)⁻¹ := fun n ω => inv_nonneg.2 (hR0 n ω)
  have hXm : ∀ n i, Measurable (X n i) := fun n i => (hX n i).mono (hF_le _ _) le_rfl
  have hVm : ∀ n i, Measurable (V n i) := fun n i => (hV n i).mono (hF_le _ _) le_rfl
  have hsq : ∀ n i ω, (X n i ω / Real.sqrt (R n ω)) ^ 2 = (R n ω)⁻¹ * X n i ω ^ 2 :=
    fun n i ω => by rw [div_pow, Real.sq_sqrt (hR0 n ω), div_eq_inv_mul]
  have key := qv_littleOP (P := P) F hF_le hF_mono N
    (fun n i ω => X n i ω / Real.sqrt (R n ω)) (fun n i ω => (R n ω)⁻¹ * V n i ω)
    (fun n δ i ω => (R n ω)⁻¹ * L n δ i ω)
    (fun n i => (hX n i).div (hRi n (i + 1)).sqrt)
    (fun n i => (hRinv n i).mul (hV n i))
    (fun n i ω => mul_nonneg (hRinv0 n ω) (hV0 n i ω))
    (fun n i => by
      have e : (fun ω => (X n i ω / Real.sqrt (R n ω)) ^ 2)
          = fun ω => (R n ω)⁻¹ * X n i ω ^ 2 := funext (hsq n i)
      simp only [e]
      exact (hXV n i).mul_left (hF_le n i) ((hXm n i).pow_const 2) (hVm n i) (hRinv n i)
        (hRinv0 n))
    (fun n δ i hδ => (hRinv n i).mul (hL n δ i hδ))
    (fun n δ i ω hδ => mul_nonneg (hRinv0 n ω) (hL0 n δ i ω hδ))
    (fun n δ i hδ => by
      have e : (fun ω => if δ < |X n i ω / Real.sqrt (R n ω)|
            then (X n i ω / Real.sqrt (R n ω)) ^ 2 else 0)
          = fun ω => (R n ω)⁻¹ * (if δ * Real.sqrt (R n ω) < |X n i ω|
            then X n i ω ^ 2 else 0) := by
        funext ω
        rcases (hR0 n ω).eq_or_lt with h0 | hpos
        · rw [← h0]; simp [not_lt.2 hδ.le]
        · have hs : 0 < Real.sqrt (R n ω) := Real.sqrt_pos.2 hpos
          simp only [abs_div, abs_of_pos hs, lt_div_iff₀ hs, hsq]
          split_ifs <;> simp
      simp only [e]
      refine (hXL n δ i hδ).mul_left (hF_le n i) ?_ ((hL n δ i hδ).mono (hF_le n i) le_rfl)
        (hRinv n i) (hRinv0 n)
      exact Measurable.ite (measurableSet_lt (measurable_const.mul (hRm n).sqrt) (hXm n i).abs)
        ((hXm n i).pow_const 2) measurable_const)
    (by
      have e : (fun n ω => ∑ i ∈ Finset.range (N n), (R n ω)⁻¹ * V n i ω)
          = fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω := by
        funext n ω; rw [Finset.sum_div]; simp only [inv_mul_eq_div]
      rw [e]; exact htight)
    (fun δ hδ => by
      have e : (fun n ω => ∑ i ∈ Finset.range (N n), (R n ω)⁻¹ * L n δ i ω)
          = fun n ω => (∑ i ∈ Finset.range (N n), L n δ i ω) / R n ω := by
        funext n ω; rw [Finset.sum_div]; simp only [inv_mul_eq_div]
      rw [e]; exact hlind δ hδ)
  have e : (fun n ω => (∑ i ∈ Finset.range (N n), X n i ω ^ 2
        - ∑ i ∈ Finset.range (N n), V n i ω) / R n ω)
      = fun n ω => ∑ i ∈ Finset.range (N n), (X n i ω / Real.sqrt (R n ω)) ^ 2
        - ∑ i ∈ Finset.range (N n), (R n ω)⁻¹ * V n i ω := by
    funext n ω
    simp only [hsq, inv_mul_eq_div, sub_div, Finset.sum_div]
  rw [e]
  exact key

/-- Ratio form of the quadratic-variation lemma (the `V̂_0/v̄² →_p 1` step in the proof of
Theorem J.1(i)): if `(∑ V)/R − 1 →_p 0` and `(∑ L_δ)/R →_p 0` for every
`δ > 0`, then `(∑ X²)/R − 1 →_p 0`. -/
theorem qv_ratio_tendsto_one {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ n i, F n i ≤ mΩ)
    (hF_mono : ∀ n i, F n i ≤ F n (i + 1)) (N : ℕ → ℕ)
    (X V : ℕ → ℕ → Ω → ℝ) (L : ℕ → ℝ → ℕ → Ω → ℝ) (R : ℕ → Ω → ℝ)
    (hR : ∀ n, Measurable[F n 0] (R n)) (hR0 : ∀ n ω, 0 ≤ R n ω)
    (hX : ∀ n i, Measurable[F n (i + 1)] (X n i)) (hV : ∀ n i, Measurable[F n i] (V n i))
    (hV0 : ∀ n i ω, 0 ≤ V n i ω)
    (hXV : ∀ n i, CondEq P (F n i) (fun ω => X n i ω ^ 2) (V n i))
    (hL : ∀ n δ i, 0 < δ → Measurable[F n i] (L n δ i))
    (hL0 : ∀ n δ i ω, 0 < δ → 0 ≤ L n δ i ω)
    (hXL : ∀ n δ i, 0 < δ → CondLE P (F n i)
      (fun ω => if δ * Real.sqrt (R n ω) < |X n i ω| then X n i ω ^ 2 else 0) (L n δ i))
    (hratio : LittleOP P (fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω - 1))
    (hlind : ∀ δ : ℝ, 0 < δ →
      LittleOP P (fun n ω => (∑ i ∈ Finset.range (N n), L n δ i ω) / R n ω)) :
    LittleOP P (fun n ω => (∑ i ∈ Finset.range (N n), X n i ω ^ 2) / R n ω - 1) := by
  have h1 : BigOP P (fun _ _ => (1 : ℝ)) := fun ε hε =>
    ⟨1, Eventually.of_forall fun n => by simp⟩
  have htight : BigOP P (fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω) := by
    have e : (fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω)
        = (fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω - 1) + fun _ _ => (1 : ℝ) := by
      funext n ω; simp
    rw [e]; exact hratio.bigOP.add h1
  have hq := qv_littleOPScale F hF_le hF_mono N X V L R hR hR0 hX hV hV0 hXV hL hL0 hXL
    htight hlind
  have e : (fun n ω => (∑ i ∈ Finset.range (N n), X n i ω ^ 2) / R n ω - 1)
      = (fun n ω => (∑ i ∈ Finset.range (N n), X n i ω ^ 2
          - ∑ i ∈ Finset.range (N n), V n i ω) / R n ω)
        + fun n ω => (∑ i ∈ Finset.range (N n), V n i ω) / R n ω - 1 := by
    funext n ω; simp only [Pi.add_apply]; rw [sub_div]; ring
  rw [e]
  exact hq.add hratio

end QV

/-! ### The cos-product bound (conditional characteristic function of a sign-flipped sum) -/

section CosProduct

/-- `|cos x − exp(−x²/2)| ≤ 2x⁴`. -/
lemma abs_cos_sub_exp_le (x : ℝ) : |Real.cos x - Real.exp (-(x ^ 2) / 2)| ≤ 2 * x ^ 4 := by
  have hx4 : 0 ≤ x ^ 4 := by positivity
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 := Real.cos_bound hx
    have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := -(x ^ 2) / 2)
      (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x])
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4] at h1
    have e : (-(x ^ 2) / 2) ^ 2 = x ^ 4 / 4 := by ring
    rw [e] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · have hc := Real.abs_cos_le_one x
    have he0 := Real.exp_pos (-(x ^ 2) / 2)
    have he1 : Real.exp (-(x ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have hx4' : 1 ≤ x ^ 4 := by nlinarith
    rw [abs_le] at hc ⊢
    constructor <;> nlinarith [hc.1, hc.2]

/-- Telescoping: `|∏ a − ∏ b| ≤ ∑ |a − b|` when every `|a_i|, |b_i| ≤ 1`. -/
lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ha' : ∀ i ∈ s, |a i| ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, |b i| ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hB : |∏ i ∈ s, b i| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) hb'
    have hj1 : |a j| ≤ 1 := ha j (Finset.mem_insert_self j s)
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    calc |a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i|
        ≤ |a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a j - b j) * ∏ i ∈ s, b i| :=
          abs_add_le _ _
      _ = |a j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a j - b j| * |∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * ∑ i ∈ s, |a i - b i| + |a j - b j| * 1 := by
          gcongr
          exact ih ha' hb'
      _ = |a j - b j| + ∑ i ∈ s, |a i - b i| := by ring

/-- **Cos-product bound** (used in the proof of Proposition C.2): if `x_t² ≤ M` for every `t`,
then `|∏_t cos x_t − exp(−∑_t x_t²/2)| ≤ 2 M ∑_t x_t²`. With `x_t = u'ψ_t/√m` the product is
the characteristic function of the sign-flipped `u'Z` given the data. -/
theorem abs_prod_cos_sub_exp_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {M : ℝ}
    (hM : ∀ i ∈ s, x i ^ 2 ≤ M) :
    |∏ i ∈ s, Real.cos (x i) - Real.exp (-(∑ i ∈ s, x i ^ 2) / 2)|
      ≤ 2 * M * ∑ i ∈ s, x i ^ 2 := by
  have e : Real.exp (-(∑ i ∈ s, x i ^ 2) / 2) = ∏ i ∈ s, Real.exp (-(x i ^ 2) / 2) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  rw [e]
  calc |∏ i ∈ s, Real.cos (x i) - ∏ i ∈ s, Real.exp (-(x i ^ 2) / 2)|
      ≤ ∑ i ∈ s, |Real.cos (x i) - Real.exp (-(x i ^ 2) / 2)| :=
        abs_prod_sub_prod_le s _ _ (fun i _ => Real.abs_cos_le_one _) fun i _ => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x i)])
    _ ≤ ∑ i ∈ s, 2 * M * x i ^ 2 := Finset.sum_le_sum fun i hi => by
        refine (abs_cos_sub_exp_le (x i)).trans ?_
        have h := mul_le_mul_of_nonneg_left (hM i hi) (sq_nonneg (x i))
        nlinarith [h]
    _ = 2 * M * ∑ i ∈ s, x i ^ 2 := (Finset.mul_sum _ _ _).symm

end CosProduct

/-! ### Signed martingale Lenglart and generic-filtration moment bounds

The applications of Lenglart's inequality in the proofs of Appendix G use the martingale form
"`∑ξ = O_p(r)` if `∑E[ξ²|F] = O_p(r²)`", which `lenglart` (nonnegative dominated sums) does not
give; `mds_lenglart` proves it with the stopping argument also used in `qv_finite`. Also:
generic-filtration versions of `garch_mds_sum_fin` and `garch_cs_fin` (given `F 0` in place of
`𝓗`), and `max_t ε_t² = O_p(√T)`.

Martingale-difference hypotheses are localized on the predictable events `{V_i ≤ M}`
(`CondMeanZeroLoc` with localizer `V_i`): `ξ_i` need not be integrable. -/

section MdsLenglart

/-- **Stopped martingale-difference sums** (core of `mds_lenglart`). With the predictable
events `B_i = {∑_{j ≤ i} V_j ≤ θ}` for an `F 0`-measurable `θ ≥ 0`:
`E[(∑_{i<N} 1_{B_i} ξ_i)² | F 0] ≤ θ` (orthogonality of the stopped increments, localized on
`{θ ≤ K}`, and `∑_i 1_{B_i} V_i ≤ θ`). -/
theorem mds_stopped_condLE {P : Measure Ω} [IsFiniteMeasure P] {F : ℕ → MeasurableSpace Ω}
    (hF_le : ∀ i, F i ≤ mΩ) (hF_mono : ∀ i, F i ≤ F (i + 1)) {ξ V : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable[F (i + 1)] (ξ i)) (hV : ∀ i, Measurable[F i] (V i))
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hξV : ∀ i, CondLE P (F i) (fun ω => ξ i ω ^ 2) (V i))
    (hmds : ∀ i, CondMeanZeroLoc P (F i) (ξ i) (V i)) {θ : Ω → ℝ} (hθ : Measurable[F 0] θ)
    (hθ0 : ∀ ω, 0 ≤ θ ω) (N : ℕ) :
    CondLE P (F 0) (fun ω => (∑ i ∈ Finset.range N,
      {ω | ∑ j ∈ Finset.range (i + 1), V j ω ≤ θ ω}.indicator (ξ i) ω) ^ 2) θ := by
  have hmono : Monotone F := monotone_nat_of_le_succ hF_mono
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → Set Ω,
      B = fun i => {ω | ∑ j ∈ Finset.range (i + 1), V j ω ≤ θ ω} := ⟨_, rfl⟩
  suffices hsuff : CondLE P (F 0)
      (fun ω => (∑ i ∈ Finset.range N, (B i).indicator (ξ i) ω) ^ 2) θ by
    rw [hBd] at hsuff; exact hsuff
  have hBm' : ∀ i, MeasurableSet[F i] (B i) := fun i => by
    rw [hBd]
    exact measurableSet_le (Finset.measurable_sum _ fun j hj =>
      (hV j).mono (hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) le_rfl)
      (hθ.mono (hmono (Nat.zero_le i)) le_rfl)
  have hBm : ∀ i, MeasurableSet (B i) := fun i => hF_le i _ (hBm' i)
  have hBV : ∀ i, ∀ ω ∈ B i, V i ω ≤ θ ω := fun i ω hω => by
    rw [hBd] at hω
    exact le_trans (Finset.single_le_sum (fun j _ => hV0 j ω) (Finset.self_mem_range_succ i)) hω
  have hξm : ∀ i, Measurable (ξ i) := fun i => (hξ i).mono (hF_le _) le_rfl
  have hVm : ∀ i, Measurable (V i) := fun i => (hV i).mono (hF_le _) le_rfl
  refine CondLE.of_localize hθ fun K A hA hAK => ?_
  have hA_i : ∀ i, MeasurableSet[F i] A := fun i => hmono (Nat.zero_le i) _ hA
  set D : ℕ → Ω → ℝ := fun i => (B i).indicator (ξ i) with hDd
  have hDm' : ∀ i, Measurable[F (i + 1)] (D i) := fun i =>
    (hξ i).indicator (hF_mono i _ (hBm' i))
  have hDm : ∀ i, Measurable (D i) := fun i => (hDm' i).mono (hF_le _) le_rfl
  -- the sets `B_i ∩ A` (in `F_i`), where `V_i ≤ K`
  have hBA : ∀ i, MeasurableSet[F i] (B i ∩ A) := fun i => (hBm' i).inter (hA_i i)
  have hBAK : ∀ i, ∀ ω ∈ B i ∩ A, V i ω ≤ K := fun i ω hω =>
    (hBV i ω hω.1).trans (hAK ω hω.2)
  have hD2 : ∀ i, MemLp (D i) 2 (P.restrict A) := fun i => by
    refine (memLp_two_iff_integrable_sq (hDm i).aestronglyMeasurable).2 ?_
    have e : (fun ω => D i ω ^ 2) = (B i).indicator (fun ω => ξ i ω ^ 2) := by
      funext ω
      by_cases hω : ω ∈ B i
      · simp [hDd, Set.indicator_of_mem hω]
      · simp [hDd, Set.indicator_of_notMem hω]
    rw [e, integrable_indicator_iff (hBm i), IntegrableOn, Measure.restrict_restrict (hBm i)]
    exact (hξV i).integrable_restrict ((hξm i).pow_const 2) (fun ω => sq_nonneg _) (hBA i)
      (hBAK i)
  have horth : ∀ i ∈ Finset.range N, ∀ k ∈ Finset.range N, i < k →
      ∫ ω, D i ω * D k ω ∂(P.restrict A) = 0 := by
    intro i _ k _ hik
    have e : (fun ω => D i ω * D k ω) = (B k).indicator (fun ω => D i ω * ξ k ω) := by
      funext ω
      by_cases hω : ω ∈ B k
      · simp [hDd, Set.indicator_of_mem hω]
      · simp [hDd, Set.indicator_of_notMem hω]
    have hint : Integrable (fun ω => D i ω * ξ k ω) (P.restrict (B k ∩ A)) := by
      have h1 : Integrable (fun ω => D i ω * D k ω) (P.restrict A) :=
        (hD2 i).integrable_mul (hD2 k)
      rw [e, integrable_indicator_iff (hBm k), IntegrableOn,
        Measure.restrict_restrict (hBm k)] at h1
      exact h1
    rw [e, integral_indicator (hBm k), Measure.restrict_restrict (hBm k)]
    exact CondMeanZeroLoc.setIntegral_mul_eq_zero (hF_le k) (hmds k) (hBA k) (hBAK k)
      ((hDm' i).mono (hmono (Nat.succ_le_of_lt hik)) le_rfl) hint
  have hsum := lintegral_sq_sum_of_orth (Finset.range N) D (fun i _ => hD2 i) horth
  rw [hsum]
  have hterm : ∀ i, ∫⁻ ω in A, ENNReal.ofReal (D i ω ^ 2) ∂P
      ≤ ∫⁻ ω in A, (B i).indicator (fun ω => ENNReal.ofReal (V i ω)) ω ∂P := by
    intro i
    have e : (fun ω => ENNReal.ofReal (D i ω ^ 2))
        = (B i).indicator (fun ω => ENNReal.ofReal (ξ i ω ^ 2)) := by
      funext ω
      by_cases hω : ω ∈ B i
      · simp [hDd, Set.indicator_of_mem hω]
      · simp [hDd, Set.indicator_of_notMem hω]
    rw [e, lintegral_indicator (hBm i), lintegral_indicator (hBm i),
      Measure.restrict_restrict (hBm i)]
    exact hξV i _ (hBA i)
  calc ∑ i ∈ Finset.range N, ∫⁻ ω in A, ENNReal.ofReal (D i ω ^ 2) ∂P
      ≤ ∑ i ∈ Finset.range N, ∫⁻ ω in A, (B i).indicator (fun ω => ENNReal.ofReal (V i ω)) ω ∂P :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∫⁻ ω in A, ∑ i ∈ Finset.range N,
          (B i).indicator (fun ω => ENNReal.ofReal (V i ω)) ω ∂P :=
        (lintegral_finsetSum _ fun i _ => (hVm i).ennreal_ofReal.indicator (hBm i)).symm
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (θ ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        have e : ∑ i ∈ Finset.range N, (B i).indicator (fun ω => ENNReal.ofReal (V i ω)) ω
            = ENNReal.ofReal (∑ i ∈ Finset.range N,
              (if ∑ j ∈ Finset.range (i + 1), V j ω ≤ θ ω then V i ω else 0)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp [hV0]]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hω : ∑ j ∈ Finset.range (i + 1), V j ω ≤ θ ω
          · simp [hBd, hω]
          · simp [hBd, hω]
        rw [e]
        exact ENNReal.ofReal_le_ofReal (sum_ite_partialSum_le (fun i => hV0 i ω) (hθ0 ω) N)

/-- **Signed Lenglart inequality** (martingale form). For `ξ_i` `F_{i+1}`-measurable with
`E[ξ_i | F_i] = 0` (localized on `{V_i ≤ M}`) and `E[ξ_i² | F_i] ≤ V_i`, `V_i ≥ 0`
`F_i`-measurable, and `ε, δ > 0`:
`P(|∑_{i<N} ξ_i| ≥ ε) ≤ δ/ε² + P(∑_{i<N} V_i > δ)` (stop at the predictable time where
`∑_{j≤i} V_j` first exceeds `δ`; Chebyshev on the stopped sum).
Corollaries: `LittleOP.of_mds_qv` and `BigOPScale.of_mds_qv` below. -/
theorem mds_lenglart {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
    (hF_le : ∀ i, F i ≤ mΩ) (hF_mono : ∀ i, F i ≤ F (i + 1)) {ξ V : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable[F (i + 1)] (ξ i)) (hV : ∀ i, Measurable[F i] (V i))
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hξV : ∀ i, CondLE P (F i) (fun ω => ξ i ω ^ 2) (V i))
    (hmds : ∀ i, CondMeanZeroLoc P (F i) (ξ i) (V i)) (N : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    P {ω | ε ≤ |∑ i ∈ Finset.range N, ξ i ω|}
      ≤ ENNReal.ofReal (δ / ε ^ 2) + P {ω | δ < ∑ i ∈ Finset.range N, V i ω} := by
  have hmono : Monotone F := monotone_nat_of_le_succ hF_mono
  have hξm : ∀ i, Measurable (ξ i) := fun i => (hξ i).mono (hF_le _) le_rfl
  have hVm : ∀ i, Measurable (V i) := fun i => (hV i).mono (hF_le _) le_rfl
  have hcore := mds_stopped_condLE hF_le hF_mono hξ hV hV0 hξV hmds (θ := fun _ => δ)
    measurable_const (fun _ => hδ.le) N
  obtain ⟨S, hSd⟩ : ∃ S : Ω → ℝ, S = fun ω => ∑ i ∈ Finset.range N,
      {ω | ∑ j ∈ Finset.range (i + 1), V j ω ≤ δ}.indicator (ξ i) ω := ⟨_, rfl⟩
  have hSm : Measurable S := by
    rw [hSd]
    exact Finset.measurable_sum _ fun i _ => (hξm i).indicator
      (measurableSet_le (Finset.measurable_sum _ fun j _ => hVm j) measurable_const)
  have hsub : {ω | ε ≤ |∑ i ∈ Finset.range N, ξ i ω|}
      ⊆ {ω | ε ≤ |S ω|} ∪ {ω | δ < ∑ i ∈ Finset.range N, V i ω} := by
    intro ω hω
    by_cases hc : δ < ∑ i ∈ Finset.range N, V i ω
    · exact Or.inr hc
    · left
      push Not at hc
      have e : S ω = ∑ i ∈ Finset.range N, ξ i ω := by
        rw [hSd]
        refine Finset.sum_congr rfl fun i hi => Set.indicator_of_mem ?_ _
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Finset.mem_range.1 hi)) fun j _ _ => hV0 j ω) hc
      simp only [Set.mem_ofPred_eq, e]
      exact hω
  have hε2 : 0 < ε ^ 2 := by positivity
  have hcheb : P {ω | ε ≤ |S ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) := by
    calc P {ω | ε ≤ |S ω|}
        ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (S ω ^ 2)} := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_ofPred_eq] at hω ⊢
          apply ENNReal.ofReal_le_ofReal
          rw [← sq_abs (S ω)]
          exact pow_le_pow_left₀ hε.le hω 2
      _ ≤ (∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂P) / ENNReal.ofReal (ε ^ 2) :=
          meas_ge_le_lintegral_div (hSm.pow_const 2).ennreal_ofReal.aemeasurable
            (ENNReal.ofReal_pos.2 hε2).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal δ / ENNReal.ofReal (ε ^ 2) := by
          gcongr
          have h1 := hcore Set.univ MeasurableSet.univ
          simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at h1
          rw [hSd]
          exact h1
      _ = ENNReal.ofReal (δ / ε ^ 2) := (ENNReal.ofReal_div_of_pos hε2).symm
  calc P {ω | ε ≤ |∑ i ∈ Finset.range N, ξ i ω|}
      ≤ P {ω | ε ≤ |S ω|} + P {ω | δ < ∑ i ∈ Finset.range N, V i ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by gcongr

/-- Signed Lenglart at an `F 0`-measurable scale `R ≥ 0`: for
`M ≥ 0`, `c > 0`, `P(cR < |∑_{i<N} ξ_i|) ≤ M/c² + P(MR² < ∑_{i<N} V_i)` (stop at
`∑_{j≤i} V_j ≤ MR²`; conditional Chebyshev given `F 0` with the weight `(c²R²)⁻¹ ∈ [0, ∞]`,
which is `∞` on `{R = 0}`, where the stopped sum vanishes a.s.). -/
theorem mds_lenglart_scale {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
    (hF_le : ∀ i, F i ≤ mΩ) (hF_mono : ∀ i, F i ≤ F (i + 1)) {ξ V : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable[F (i + 1)] (ξ i)) (hV : ∀ i, Measurable[F i] (V i))
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hξV : ∀ i, CondLE P (F i) (fun ω => ξ i ω ^ 2) (V i))
    (hmds : ∀ i, CondMeanZeroLoc P (F i) (ξ i) (V i)) {R : Ω → ℝ} (hR : Measurable[F 0] R)
    (hR0 : ∀ ω, 0 ≤ R ω) (N : ℕ) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    P {ω | c * R ω < |∑ i ∈ Finset.range N, ξ i ω|}
      ≤ ENNReal.ofReal (M / c ^ 2) + P {ω | M * R ω ^ 2 < ∑ i ∈ Finset.range N, V i ω} := by
  have hξm : ∀ i, Measurable (ξ i) := fun i => (hξ i).mono (hF_le _) le_rfl
  have hVm : ∀ i, Measurable (V i) := fun i => (hV i).mono (hF_le _) le_rfl
  have hRm : Measurable R := hR.mono (hF_le 0) le_rfl
  have hθ : Measurable[F 0] fun ω => M * R ω ^ 2 := (hR.pow_const 2).const_mul M
  have hcore := mds_stopped_condLE hF_le hF_mono hξ hV hV0 hξV hmds hθ
    (fun ω => mul_nonneg hM (sq_nonneg _)) N
  obtain ⟨S, hSd⟩ : ∃ S : Ω → ℝ, S = fun ω => ∑ i ∈ Finset.range N,
      {ω | ∑ j ∈ Finset.range (i + 1), V j ω ≤ M * R ω ^ 2}.indicator (ξ i) ω := ⟨_, rfl⟩
  replace hcore : CondLE P (F 0) (fun ω => S ω ^ 2) (fun ω => M * R ω ^ 2) := by
    rw [hSd]; exact hcore
  have hSm : Measurable S := by
    rw [hSd]
    exact Finset.measurable_sum _ fun i _ => (hξm i).indicator
      (measurableSet_le (Finset.measurable_sum _ fun j _ => hVm j)
        ((hRm.pow_const 2).const_mul M))
  have hsub : {ω | c * R ω < |∑ i ∈ Finset.range N, ξ i ω|}
      ⊆ {ω | c * R ω < |S ω|} ∪ {ω | M * R ω ^ 2 < ∑ i ∈ Finset.range N, V i ω} := by
    intro ω hω
    by_cases hcase : M * R ω ^ 2 < ∑ i ∈ Finset.range N, V i ω
    · exact Or.inr hcase
    · left
      push Not at hcase
      have e : S ω = ∑ i ∈ Finset.range N, ξ i ω := by
        rw [hSd]
        refine Finset.sum_congr rfl fun i hi => Set.indicator_of_mem ?_ _
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Finset.mem_range.1 hi)) fun j _ _ => hV0 j ω) hcase
      simp only [Set.mem_ofPred_eq, e]
      exact hω
  -- the `F 0`-measurable weight `g = (c² R²)⁻¹` (`= ∞` on `{R = 0}`)
  obtain ⟨g, hgd⟩ : ∃ g : Ω → ENNReal, g = fun ω => (ENNReal.ofReal (c ^ 2 * R ω ^ 2))⁻¹ :=
    ⟨_, rfl⟩
  have hg : Measurable[F 0] g := by
    rw [hgd]
    exact ((hR.pow_const 2).const_mul (c ^ 2)).ennreal_ofReal.inv
  have hmark : P {ω | c * R ω < |S ω|} ≤ ∫⁻ ω, ENNReal.ofReal (S ω ^ 2) * g ω ∂P := by
    have hk := mul_meas_ge_le_lintegral₀ (μ := P)
      ((hSm.pow_const 2).ennreal_ofReal.mul (hg.mono (hF_le 0) le_rfl)).aemeasurable 1
    rw [one_mul] at hk
    refine (measure_mono fun ω hω => ?_).trans hk
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases (hR0 ω).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, abs_pos] at hω
      have hS : 0 < S ω ^ 2 := by positivity
      rw [hgd]
      simp only [Pi.mul_apply]
      rw [← h0, show c ^ 2 * (0 : ℝ) ^ 2 = 0 by ring, ENNReal.ofReal_zero, ENNReal.inv_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hS).ne']
      exact le_top
    · have hcR : 0 < c ^ 2 * R ω ^ 2 := by positivity
      have hle : c ^ 2 * R ω ^ 2 ≤ S ω ^ 2 := by
        have h1 : 0 ≤ c * R ω := by positivity
        have h2 : (c * R ω) ^ 2 ≤ |S ω| ^ 2 := pow_le_pow_left₀ h1 hω.le 2
        rw [sq_abs] at h2
        linarith [show (c * R ω) ^ 2 = c ^ 2 * R ω ^ 2 by ring]
      rw [hgd]
      simp only [Pi.mul_apply]
      calc (1 : ENNReal) = ENNReal.ofReal (c ^ 2 * R ω ^ 2) * (ENNReal.ofReal (c ^ 2 * R ω ^ 2))⁻¹ :=
            (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hcR).ne' ENNReal.ofReal_ne_top).symm
        _ ≤ ENNReal.ofReal (S ω ^ 2) * (ENNReal.ofReal (c ^ 2 * R ω ^ 2))⁻¹ := by
            gcongr
  have hcond := CondLE.lintegral_mul_le (hF_le 0) hcore (hSm.pow_const 2)
    ((hRm.pow_const 2).const_mul M) hg
  have hfin : ∫⁻ ω, ENNReal.ofReal (M * R ω ^ 2) * g ω ∂P ≤ ENNReal.ofReal (M / c ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal (M * R ω ^ 2) * g ω ∂P ≤ ∫⁻ _, ENNReal.ofReal (M / c ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [hgd]
          beta_reduce
          rcases (hR0 ω).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hcR : 0 < c ^ 2 * R ω ^ 2 := by positivity
            rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hcR]
            refine le_of_eq (congrArg ENNReal.ofReal ?_)
            field_simp
      _ = ENNReal.ofReal (M / c ^ 2) := by simp
  calc P {ω | c * R ω < |∑ i ∈ Finset.range N, ξ i ω|}
      ≤ P {ω | c * R ω < |S ω|} + P {ω | M * R ω ^ 2 < ∑ i ∈ Finset.range N, V i ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by
        gcongr
        exact hmark.trans (hcond.trans hfin)

/-- Signed Lenglart in `o_p` form: `∑_i V n i →_p 0` gives `∑_i ξ n i →_p 0`.
Used in the proofs of Theorem G.1 (`E_OOS[fη]`, `E_OOS[eη] = o_p(1)`) and of Propositions G.2
and G.3. -/
theorem LittleOP.of_mds_qv {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ n i, F n i ≤ mΩ)
    (hF_mono : ∀ n i, F n i ≤ F n (i + 1)) (N : ℕ → ℕ) {ξ V : ℕ → ℕ → Ω → ℝ}
    (hξ : ∀ n i, Measurable[F n (i + 1)] (ξ n i)) (hV : ∀ n i, Measurable[F n i] (V n i))
    (hV0 : ∀ n i ω, 0 ≤ V n i ω)
    (hξV : ∀ n i, CondLE P (F n i) (fun ω => ξ n i ω ^ 2) (V n i))
    (hmds : ∀ n i, CondMeanZeroLoc P (F n i) (ξ n i) (V n i))
    (hsum : LittleOP P (fun n ω => ∑ i ∈ Finset.range (N n), V n i ω)) :
    LittleOP P (fun n ω => ∑ i ∈ Finset.range (N n), ξ n i ω) := by
  intro η hη
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  have hδ : 0 < r * η ^ 2 / 2 := by positivity
  filter_upwards [eventually_le_ofReal_of_tendsto_zero (hsum _ hδ) (half_pos hr)] with n hn
  calc P {ω | η ≤ |∑ i ∈ Finset.range (N n), ξ n i ω|}
      ≤ ENNReal.ofReal (r * η ^ 2 / 2 / η ^ 2)
          + P {ω | r * η ^ 2 / 2 < ∑ i ∈ Finset.range (N n), V n i ω} :=
        mds_lenglart (hF_le n) (hF_mono n) (hξ n) (hV n) (hV0 n) (hξV n) (hmds n) (N n) hη hδ
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
        refine add_le_add (le_of_eq (congrArg ENNReal.ofReal (by field_simp))) ?_
        refine (measure_mono fun ω hω => ?_).trans hn
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.le.trans (le_abs_self _)
    _ = ENNReal.ofReal r := ofReal_half_add_half hr

/-- Signed Lenglart at a random `F n 0`-measurable scale `R ≥ 0`, without division:
`∑_i V n i = O_p(R²)` gives `∑_i ξ n i = O_p(R)`. -/
theorem BigOPScale.of_mds_qv {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ n i, F n i ≤ mΩ)
    (hF_mono : ∀ n i, F n i ≤ F n (i + 1)) (N : ℕ → ℕ) {ξ V : ℕ → ℕ → Ω → ℝ}
    {R : ℕ → Ω → ℝ} (hξ : ∀ n i, Measurable[F n (i + 1)] (ξ n i))
    (hV : ∀ n i, Measurable[F n i] (V n i)) (hV0 : ∀ n i ω, 0 ≤ V n i ω)
    (hξV : ∀ n i, CondLE P (F n i) (fun ω => ξ n i ω ^ 2) (V n i))
    (hmds : ∀ n i, CondMeanZeroLoc P (F n i) (ξ n i) (V n i))
    (hR : ∀ n, Measurable[F n 0] (R n)) (hR0 : ∀ n ω, 0 ≤ R n ω)
    (hsum : BigOPScale P (fun n ω => ∑ i ∈ Finset.range (N n), V n i ω)
      (fun n ω => R n ω ^ 2)) :
    BigOPScale P (fun n ω => ∑ i ∈ Finset.range (N n), ξ n i ω) R := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hsum (ε / 2) (half_pos hε)
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = max M₀ 0 := ⟨_, rfl⟩
  have hM : 0 ≤ M := hMd ▸ le_max_right _ _
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 2 * M / ε + 1 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by have : 0 ≤ 2 * M / ε := by positivity
                         linarith
  have hc : 0 < c := by linarith
  have hMc : M / c ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ε * c = 2 * M + ε := by rw [hcd]; field_simp
    nlinarith
  refine ⟨c, ?_⟩
  filter_upwards [hM₀] with n hn
  calc P {ω | c * R n ω < |∑ i ∈ Finset.range (N n), ξ n i ω|}
      ≤ ENNReal.ofReal (M / c ^ 2)
          + P {ω | M * R n ω ^ 2 < ∑ i ∈ Finset.range (N n), V n i ω} :=
        mds_lenglart_scale (hF_le n) (hF_mono n) (hξ n) (hV n) (hV0 n) (hξV n) (hmds n)
          (hR n) (hR0 n) (N n) hM hc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal hMc) ((measure_mono fun ω hω => ?_).trans hn)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have h1 : M₀ * R n ω ^ 2 ≤ M * R n ω ^ 2 :=
          mul_le_mul_of_nonneg_right (hMd ▸ le_max_left _ _) (sq_nonneg _)
        exact lt_of_le_of_lt h1 (hω.trans_le (le_abs_self _))
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

end MdsLenglart

/-- `E[(X² − Y)² | m] ≤ E[X⁴ | m]` when `Y` is a version of `E[X² | m]` (generic form of
`AssHet.mds_sq_condLE_G`). -/
lemma condLE_sq_sub_of_condEq {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hXm : Measurable[mΩ] X) (hY : Measurable[m] Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) (h : CondEq (mΩ := mΩ) P m (fun ω => X ω ^ 2) Y) :
    CondLE (mΩ := mΩ) P m (fun ω => (X ω ^ 2 - Y ω) ^ 2) (fun ω => X ω ^ 4) := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  have hx : Measurable fun ω => X ω ^ 2 := hXm.pow_const 2
  have hy : Measurable Y := hY.mono hm le_rfl
  have hd : Measurable fun ω => (X ω ^ 2 - Y ω) ^ 2 := (hx.sub hy).pow_const 2
  have hJ := CondEq.setLIntegral_mul_eq hm h hx hy hA hY.ennreal_ofReal
  have hσ : ∫⁻ ω in A, ENNReal.ofReal (Y ω) * ENNReal.ofReal (Y ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P :=
    lintegral_congr fun ω => by rw [← ENNReal.ofReal_mul (hY0 ω), sq]
  have hid : ∫⁻ ω in A, ENNReal.ofReal ((X ω ^ 2 - Y ω) ^ 2) ∂P
      + 2 * ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 2) * ENNReal.ofReal (Y ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 4) ∂P + ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left hd.ennreal_ofReal,
      ← lintegral_add_left (hXm.pow_const 4).ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    have hx0 : 0 ≤ X ω ^ 2 := sq_nonneg _
    have hy0 := hY0 ω
    have h1 : 0 ≤ 2 * (X ω ^ 2 * Y ω) := by positivity
    have h2 : 0 ≤ X ω ^ 4 := by positivity
    calc ENNReal.ofReal ((X ω ^ 2 - Y ω) ^ 2)
          + 2 * (ENNReal.ofReal (X ω ^ 2) * ENNReal.ofReal (Y ω))
        = ENNReal.ofReal ((X ω ^ 2 - Y ω) ^ 2) + ENNReal.ofReal (2 * (X ω ^ 2 * Y ω)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_mul hx0]
      _ = ENNReal.ofReal ((X ω ^ 2 - Y ω) ^ 2 + 2 * (X ω ^ 2 * Y ω)) :=
          (ENNReal.ofReal_add (sq_nonneg _) h1).symm
      _ = ENNReal.ofReal (X ω ^ 4 + Y ω ^ 2) := by congr 1; ring
      _ = _ := ENNReal.ofReal_add h2 (sq_nonneg _)
  have hle : ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 4) ∂P :=
    ((CondEq.condLE_sq hm h hx (fun ω => sq_nonneg _) hY hY0).mono (fun ω => le_rfl)
      (fun ω => le_of_eq (by ring))) A hA
  rw [hJ, hσ] at hid
  by_cases hfin : ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P = ⊤
  · rw [hfin, top_le_iff] at hle
    rw [hle]
    exact le_top
  · have h3 : ∫⁻ ω in A, ENNReal.ofReal ((X ω ^ 2 - Y ω) ^ 2) ∂P
        + ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P + ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P
        ≤ ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 4) ∂P + ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P := by
      rw [add_assoc, ← two_mul]
      exact hid.le
    exact le_self_add.trans (ENNReal.le_of_add_le_add_right hfin h3)

section GenericFiltration

variable {P : Measure Ω} {F : ℕ → MeasurableSpace Ω}

/-- Generic-filtration form of `garch_mds_sum_fin`: with `σ²_{t+1}` a version of
`E[ε²_{t+1} | F_t]` and `E[ε⁴_{t+1} | F_0] ≤ C_0`, for `F_0`-measurable weights `w_i`,
`E[(∑_{i∈s} w_i (ε²_{a+i+1} − σ²_{a+i+1}))² | F_0] ≤ C_0 ∑_{i∈s} w_i²`.
Used in the proof of Theorem G.1 (`E_OOS[η²] − b = o_p(1)`). -/
theorem mds_sum_condLE [IsFiniteMeasure P] (hF_le : ∀ t, F t ≤ mΩ)
    (hF_mono : ∀ t, F t ≤ F (t + 1)) {ε σ2 : ℕ → Ω → ℝ} {C0 : Ω → ℝ}
    (hε : ∀ t, Measurable[F (t + 1)] (ε (t + 1))) (hσ : ∀ t, Measurable[F t] (σ2 (t + 1)))
    (hσ0 : ∀ t ω, 0 ≤ σ2 (t + 1) ω) (hC0 : Measurable[F 0] C0)
    (hvar : ∀ t, CondEq P (F t) (fun ω => ε (t + 1) ω ^ 2) (σ2 (t + 1)))
    (hfourth : ∀ t, CondLE P (F 0) (fun ω => ε (t + 1) ω ^ 4) C0)
    (a : ℕ) {n : ℕ} (s : Finset (Fin n)) (w : Fin n → Ω → ℝ)
    (hw : ∀ i ∈ s, Measurable[F 0] (w i)) :
    CondLE P (F 0)
      (fun ω => (∑ i ∈ s, w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω)) ^ 2)
      (fun ω => C0 ω * ∑ i ∈ s, w i ω ^ 2) := by
  have hmono : Monotone F := monotone_nat_of_le_succ hF_mono
  have hF0 : ∀ t, F 0 ≤ F t := fun t => hmono (Nat.zero_le t)
  have hεm : ∀ t, Measurable (ε (t + 1)) := fun t => (hε t).mono (hF_le _) le_rfl
  have hσm : ∀ t, Measurable (σ2 (t + 1)) := fun t => (hσ t).mono (hF_le _) le_rfl
  have hC0m : Measurable C0 := hC0.mono (hF_le 0) le_rfl
  have hwm : ∀ i ∈ s, Measurable (w i) := fun i hi => (hw i hi).mono (hF_le 0) le_rfl
  have hsig4 : ∀ t, CondLE P (F 0) (fun ω => σ2 (t + 1) ω ^ 2) C0 := fun t =>
    (((CondEq.condLE_sq (hF_le t) (hvar t) ((hεm t).pow_const 2) (fun ω => sq_nonneg _) (hσ t)
      (hσ0 t)).mono (fun ω => le_rfl) (fun ω => le_of_eq (by ring))).of_le (hF0 t)).trans
      (hfourth t)
  have hmom : ∀ t, CondLE P (F 0) (fun ω => (ε (t + 1) ω ^ 2 - σ2 (t + 1) ω) ^ 2) C0 := fun t =>
    ((condLE_sq_sub_of_condEq (hF_le t) (hεm t) (hσ t) (hσ0 t) (hvar t)).of_le (hF0 t)).trans
      (hfourth t)
  have hF : Measurable[F 0] fun ω => max (C0 ω) 0 + ∑ i ∈ s, |w i ω| :=
    (hC0.max measurable_const).add
      (Finset.measurable_sum _ fun i hi => continuous_abs.measurable.comp (hw i hi))
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hCK : ∀ ω ∈ A, C0 ω ≤ K := fun ω hω =>
    ((le_max_left _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hAK ω hω)
  have hwK : ∀ i ∈ s, ∀ ω ∈ A, |w i ω| ≤ K := fun i hi ω hω =>
    ((Finset.single_le_sum (f := fun i => |w i ω|)
      (fun _ _ => abs_nonneg _) hi).trans (le_add_of_nonneg_left (le_max_right _ _))).trans
      (hAK ω hω)
  have hξm : ∀ t, Measurable fun ω => ε (t + 1) ω ^ 2 - σ2 (t + 1) ω := fun t =>
    ((hεm t).pow_const 2).sub (hσm t)
  have hterm : ∀ i ∈ s, CondLE P (F 0)
      (fun ω => (w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω)) ^ 2)
      (fun ω => w i ω ^ 2 * max (C0 ω) 0) := fun i hi =>
    (((hmom (a + i)).mono (fun ω => le_rfl) (fun ω => le_max_left _ _)).mul_left
      (hF_le 0) ((hξm (a + i)).pow_const 2) (hC0m.max measurable_const)
      ((hw i hi).pow_const 2) (fun ω => sq_nonneg _)).mono
      (fun ω => le_of_eq (by ring)) (fun ω => le_rfl)
  have hζ : ∀ i ∈ s, MemLp (fun ω => w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω)) 2
      (P.restrict A) := by
    intro i hi
    have hm : Measurable fun ω => w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω) :=
      (hwm i hi).mul (hξm (a + i))
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine (hterm i hi).integrable_restrict (hm.pow_const 2) (fun ω => sq_nonneg _) hA
      (K := (K : ℝ) ^ 2 * K) (fun ω hω => ?_)
    have h1 : w i ω ^ 2 ≤ (K : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwK i hi ω hω) 2
    exact mul_le_mul h1 (max_le (hCK ω hω) hK0) (le_max_right _ _) (sq_nonneg _)
  have hε2 : ∀ t, Integrable (fun ω => ε (t + 1) ω ^ 2) (P.restrict A) := fun t =>
    ((integrable_const (1 : ℝ)).add ((hfourth t).integrable_restrict ((hεm t).pow_const 4)
      (fun ω => by positivity) hA hCK)).mono'
      ((hεm t).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        show _ ≤ 1 + ε (t + 1) ω ^ 4
        nlinarith [sq_nonneg (ε (t + 1) ω ^ 2 - 1)])
  have hσ2 : ∀ t, Integrable (σ2 (t + 1)) (P.restrict A) := fun t =>
    ((integrable_const (1 : ℝ)).add ((hsig4 t).integrable_restrict ((hσm t).pow_const 2)
      (fun _ => sq_nonneg _) hA hCK)).mono'
      (hσm t).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hσ0 _ ω)]
        show _ ≤ 1 + σ2 (t + 1) ω ^ 2
        nlinarith [sq_nonneg (σ2 (t + 1) ω - 1)])
  have horth : ∀ i ∈ s, ∀ k ∈ s, i < k →
      ∫ ω, (w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω))
        * (w k ω * (ε (a + k + 1) ω ^ 2 - σ2 (a + k + 1) ω)) ∂(P.restrict A) = 0 := by
    intro i hi k hk hik
    have hik' : (i : ℕ) < k := hik
    have hg : Measurable[F (a + k)]
        fun ω => w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω) * w k ω :=
      (((hw i hi).mono (hF0 _) le_rfl).mul
        ((((hε (a + i)).mono (hmono (by omega)) le_rfl).pow_const 2).sub
          ((hσ (a + i)).mono (hmono (by omega)) le_rfl))).mul
        ((hw k hk).mono (hF0 _) le_rfl)
    have hint : Integrable (fun ω => w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω) * w k ω
        * ((fun ω => ε (a + k + 1) ω ^ 2) ω - σ2 (a + k + 1) ω)) (P.restrict A) :=
      ((hζ i hi).integrable_mul (hζ k hk)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    have h0 := CondEq.setIntegral_mul_sub_eq_zero (hF_le (a + k)) (hvar (a + k))
      (fun ω => sq_nonneg _) (fun ω => hσ0 _ ω) (hF0 (a + k) _ hA) (hε2 (a + k)) (hσ2 (a + k))
      hg hint
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans h0
    ring
  have hmeas : ∀ i ∈ s, Measurable fun ω => ENNReal.ofReal (w i ω ^ 2 * max (C0 ω) 0) :=
    fun i hi => (((hwm i hi).pow_const 2).mul (hC0m.max measurable_const)).ennreal_ofReal
  have hsum := lintegral_sq_sum_of_orth s
    (fun i ω => w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω)) hζ horth
  rw [hsum]
  calc ∑ i ∈ s, ∫⁻ ω in A,
        ENNReal.ofReal ((w i ω * (ε (a + i + 1) ω ^ 2 - σ2 (a + i + 1) ω)) ^ 2) ∂P
      ≤ ∑ i ∈ s, ∫⁻ ω in A, ENNReal.ofReal (w i ω ^ 2 * max (C0 ω) 0) ∂P :=
        Finset.sum_le_sum fun i hi => hterm i hi A hA
    _ = ∫⁻ ω in A, ∑ i ∈ s, ENNReal.ofReal (w i ω ^ 2 * max (C0 ω) 0) ∂P :=
        (lintegral_finsetSum _ hmeas).symm
    _ = ∫⁻ ω in A, ENNReal.ofReal (C0 ω * ∑ i ∈ s, w i ω ^ 2) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (sq_nonneg _) (le_max_right _ _)), ← Finset.sum_mul]
        rcases le_total (C0 ω) 0 with hC | hC
        · rw [max_eq_right hC, mul_zero, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
        · rw [max_eq_left hC, mul_comm]

/-- Generic-filtration form of `garch_cs_fin`: if `Y_i` is
`F_{a+i}`-measurable with `E[Y_i⁴ | F_0] ≤ b_i`, `b_i` `F_0`-measurable, and `ε` is a
martingale difference sequence (localized on `{C_0 ≤ M}`) with `E[ε⁴_{t+1} | F_0] ≤ C_0`, then
`E[(∑_{i∈s} ε_{a+i+1} Y_i)² | F_0] ≤ C_0^{1/2} ∑_{i∈s} b_i^{1/2}`. -/
theorem mds_linear_condLE [IsFiniteMeasure P] (hF_le : ∀ t, F t ≤ mΩ)
    (hF_mono : ∀ t, F t ≤ F (t + 1)) {ε : ℕ → Ω → ℝ} {C0 : Ω → ℝ}
    (hε : ∀ t, Measurable[F (t + 1)] (ε (t + 1))) (hC0 : Measurable[F 0] C0)
    (hmds : ∀ t, CondMeanZeroLoc P (F t) (ε (t + 1)) C0)
    (hfourth : ∀ t, CondLE P (F 0) (fun ω => ε (t + 1) ω ^ 4) C0)
    (a : ℕ) {n : ℕ} (s : Finset (Fin n)) (Y b : Fin n → Ω → ℝ)
    (hY : ∀ i ∈ s, Measurable[F (a + i)] (Y i)) (hb : ∀ i ∈ s, Measurable[F 0] (b i))
    (hYb : ∀ i ∈ s, CondLE P (F 0) (fun ω => Y i ω ^ 4) (b i)) :
    CondLE P (F 0) (fun ω => (∑ i ∈ s, ε (a + i + 1) ω * Y i ω) ^ 2)
      (fun ω => √(C0 ω) * ∑ i ∈ s, √(b i ω)) := by
  have hmono : Monotone F := monotone_nat_of_le_succ hF_mono
  have hF0 : ∀ t, F 0 ≤ F t := fun t => hmono (Nat.zero_le t)
  have hεm : ∀ t, Measurable (ε (t + 1)) := fun t => (hε t).mono (hF_le _) le_rfl
  have hC0m : Measurable C0 := hC0.mono (hF_le 0) le_rfl
  have hYm : ∀ i ∈ s, Measurable (Y i) := fun i hi => (hY i hi).mono (hF_le _) le_rfl
  have hbm : ∀ i ∈ s, Measurable (b i) := fun i hi => (hb i hi).mono (hF_le 0) le_rfl
  have hF : Measurable[F 0] fun ω => max (C0 ω) 0 + ∑ i ∈ s, |b i ω| :=
    (hC0.max measurable_const).add
      (Finset.measurable_sum _ fun i hi => continuous_abs.measurable.comp (hb i hi))
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hCK : ∀ ω ∈ A, C0 ω ≤ K := fun ω hω =>
    ((le_max_left _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hAK ω hω)
  have hbK : ∀ i ∈ s, ∀ ω ∈ A, b i ω ≤ K := fun i hi ω hω =>
    ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |b i ω|)
      (fun _ _ => abs_nonneg _) hi).trans (le_add_of_nonneg_left (le_max_right _ _)))).trans
      (hAK ω hω)
  have hε4 : ∀ t, Integrable (fun ω => ε (t + 1) ω ^ 4) (P.restrict A) := fun t =>
    (hfourth t).integrable_restrict ((hεm t).pow_const 4) (fun ω => by positivity) hA hCK
  have hY4 : ∀ i ∈ s, Integrable (fun ω => Y i ω ^ 4) (P.restrict A) := fun i hi =>
    (hYb i hi).integrable_restrict ((hYm i hi).pow_const 4) (fun ω => by positivity) hA
      (hbK i hi)
  have hζ : ∀ i ∈ s, MemLp (fun ω => ε (a + i + 1) ω * Y i ω) 2 (P.restrict A) := by
    intro i hi
    have hm : Measurable fun ω => ε (a + i + 1) ω * Y i ω := (hεm (a + i)).mul (hYm i hi)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine ((hε4 (a + i)).add (hY4 i hi)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact (le_abs_self _).trans (sq_mul_sq_le _ _)
  have horth : ∀ i ∈ s, ∀ k ∈ s, i < k →
      ∫ ω, (ε (a + i + 1) ω * Y i ω) * (ε (a + k + 1) ω * Y k ω) ∂(P.restrict A) = 0 := by
    intro i hi k hk hik
    have hik' : (i : ℕ) < k := hik
    have hg : Measurable[F (a + k)] fun ω => ε (a + i + 1) ω * Y i ω * Y k ω :=
      (((hε (a + i)).mono (hmono (by omega)) le_rfl).mul
        ((hY i hi).mono (hmono (by omega)) le_rfl)).mul (hY k hk)
    have hint : Integrable (fun ω => ε (a + i + 1) ω * Y i ω * Y k ω * ε (a + k + 1) ω)
        (P.restrict A) :=
      ((hζ i hi).integrable_mul (hζ k hk)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    have h0 := CondMeanZeroLoc.setIntegral_mul_eq_zero (hF_le (a + k)) (hmds (a + k))
      (hF0 (a + k) _ hA) hCK hg hint
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans h0
    ring
  have hsum := lintegral_sq_sum_of_orth s (fun i ω => ε (a + i + 1) ω * Y i ω) hζ horth
  rw [hsum]
  have hterm : ∀ i ∈ s, ∫⁻ ω in A, ENNReal.ofReal ((ε (a + i + 1) ω * Y i ω) ^ 2) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (√(C0 ω) * √(b i ω)) ∂P := by
    intro i hi
    have hcs := CondLE.mul_sqrt (hF_le 0) ((hεm (a + i)).pow_const 2) ((hYm i hi).pow_const 2)
      hC0 (hb i hi)
      ((hfourth (a + i)).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl))
      ((hYb i hi).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl))
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hcs A hA)
    rw [mul_pow]
  calc ∑ i ∈ s, ∫⁻ ω in A, ENNReal.ofReal ((ε (a + i + 1) ω * Y i ω) ^ 2) ∂P
      ≤ ∑ i ∈ s, ∫⁻ ω in A, ENNReal.ofReal (√(C0 ω) * √(b i ω)) ∂P := Finset.sum_le_sum hterm
    _ = ∫⁻ ω in A, ∑ i ∈ s, ENNReal.ofReal (√(C0 ω) * √(b i ω)) ∂P :=
        (lintegral_finsetSum _ fun i hi =>
          (hC0m.sqrt.mul (hbm i hi).sqrt).ennreal_ofReal).symm
    _ = ∫⁻ ω in A, ENNReal.ofReal (√(C0 ω) * ∑ i ∈ s, √(b i ω)) ∂P :=
        lintegral_congr fun ω => by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]

end GenericFiltration

/-- `max_{t<N} X_t² = O_p(√N)` when `E[X_t⁴ | G] ≤ C` for every `t < N` with `C = O_p(1)`
(`max X² ≤ (∑ X⁴)^{1/2}` and conditional Markov, as `BigOP.of_condLE`). The maximum over an
empty index set is `0`.
Used in the proof of Theorem G.1 (`σ̄²_m = max_r σ²_{T+r} = O_p(m^{1/2})`, with `X = σ` and
`E[σ⁴ | F_0] ≤ C_0`). -/
theorem max_sq_bigOPScale {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → MeasurableSpace Ω} (hG : ∀ n, G n ≤ mΩ) (N : ℕ → ℕ) {X : ℕ → ℕ → Ω → ℝ}
    {C : ℕ → Ω → ℝ} (hX : ∀ n t, Measurable (X n t)) (hC : ∀ n, Measurable[G n] (C n))
    (hXC : ∀ n t, t < N n → CondLE P (G n) (fun ω => X n t ω ^ 4) (C n))
    (hCb : BigOP P C) :
    BigOPScale P (fun n ω => ⨆ t : Fin (N n), X n t ω ^ 2) (fun n _ => Real.sqrt (N n)) := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hCb (ε / 2) (half_pos hε)
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max K₀ 0 + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKd]; positivity
  have hK₀K : K₀ < K := by rw [hKd]; linarith [le_max_left K₀ 0]
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = 2 * K / ε + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * K / ε := by positivity
    linarith
  have hKM : K / M ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ε * M = 2 * K + ε := by rw [hMd]; field_simp
    nlinarith
  refine ⟨M, ?_⟩
  filter_upwards [hK₀] with n hn
  rcases Nat.eq_zero_or_pos (N n) with h0 | hpos
  · have hempty : {ω | M * √(N n : ℝ) < |⨆ t : Fin (N n), X n t ω ^ 2|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : IsEmpty (Fin (N n)) := by rw [h0]; infer_instance
      rw [Real.iSup_of_isEmpty, abs_zero]
      positivity
    simp only [hempty, measure_empty]
    exact zero_le
  · obtain ⟨Xp, hXpd⟩ : ∃ Xp : ℕ → Ω → ℝ,
        Xp = fun t ω => if t < N n then X n t ω ^ 4 else 0 := ⟨_, rfl⟩
    have hXp0 : ∀ t ω, 0 ≤ Xp t ω := fun t ω => by
      rw [hXpd]; dsimp only; split_ifs <;> positivity
    have hXpm : ∀ t, Measurable (Xp t) := fun t => by
      rw [hXpd]; dsimp only; split_ifs
      · exact (hX n t).pow_const 4
      · exact measurable_const
    have hXpA : ∀ t, CondLE P (G n) (Xp t) (fun ω => max (C n ω) 0) := fun t => by
      by_cases ht : t < N n
      · have e : Xp t = fun ω => X n t ω ^ 4 := by rw [hXpd]; simp [ht]
        rw [e]
        exact (hXC n t ht).mono (fun ω => le_rfl) (fun ω => le_max_left _ _)
      · have e : Xp t = fun _ => 0 := by rw [hXpd]; simp [ht]
        rw [e]
        intro A _
        simp
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.2 hpos
    have hlen := lenglart (F := fun _ => G n) (fun _ => hG n) (fun _ => le_rfl) hXpm hXp0
      (A := fun _ ω => max (C n ω) 0) (fun _ => (hC n).max measurable_const)
      (fun _ ω => le_max_right _ _) hXpA (N n) (ε := M ^ 2 * N n) (δ := K * N n)
      (by positivity) (by positivity)
    calc P {ω | M * √(N n : ℝ) < |⨆ t : Fin (N n), X n t ω ^ 2|}
        ≤ P {ω | M ^ 2 * N n ≤ ∑ t ∈ Finset.range (N n), Xp t ω} := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have : Nonempty (Fin (N n)) := ⟨⟨0, hpos⟩⟩
          obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t : Fin (N n) => X n t ω ^ 2)
          rw [← ht, abs_of_nonneg (sq_nonneg _)] at hω
          have h1 : (M * √(N n : ℝ)) ^ 2 ≤ (X n t ω ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hω.le 2
          rw [mul_pow, Real.sq_sqrt hNpos.le] at h1
          have h2 : Xp t ω = X n t ω ^ 4 := by rw [hXpd]; simp [t.2]
          calc M ^ 2 * N n ≤ X n t ω ^ 4 := by linarith [show (X n t ω ^ 2) ^ 2 = X n t ω ^ 4 by ring]
            _ = Xp t ω := h2.symm
            _ ≤ ∑ t ∈ Finset.range (N n), Xp t ω :=
                Finset.single_le_sum (fun t _ => hXp0 t ω) (Finset.mem_range.2 t.2)
      _ ≤ ENNReal.ofReal (K * N n / (M ^ 2 * N n))
            + P {ω | K * N n < ∑ t ∈ Finset.range (N n), max (C n ω) 0} := hlen
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ((measure_mono fun ω hω => ?_).trans hn)
          · rw [show K * N n / (M ^ 2 * N n) = K / M ^ 2 by field_simp]
            exact hKM
          · simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hω ⊢
            have h1 : K < max (C n ω) 0 := by
              rw [mul_comm] at hω
              exact lt_of_mul_lt_mul_left hω hNpos.le
            exact hK₀K.trans (h1.trans_le (max_le (le_abs_self _) (abs_nonneg _)))
      _ = ENNReal.ofReal ε := ofReal_half_add_half hε

end LimitsToLearning
