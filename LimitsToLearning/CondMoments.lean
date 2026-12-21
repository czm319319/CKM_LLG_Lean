import LimitsToLearning.Asymptotics

/-! # Conditional moments in set-integral form

Conditional moment statements written with set integrals over the events of the conditioning
σ-algebra: `CondLE`, `CondEq` and the localized mean-zero condition `CondMeanZeroLoc`; the array
filtration `arrayFiltration`; conditional Chebyshev (`LittleOP.of_condLE_sq`); bridges to
integrals of products; and independent enlargement of the conditioning field. -/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `E[X | m] ≤ Y` for `X ≥ 0` and `m`-measurable `Y ≥ 0` (generalized conditional expectation). -/
def CondLE (P : Measure Ω) (m : MeasurableSpace Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ A, MeasurableSet[m] A →
    ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P

/-- `E[X | m] = Y` for `X ≥ 0` and `m`-measurable `Y ≥ 0`. -/
def CondEq (P : Measure Ω) (m : MeasurableSpace Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ A, MeasurableSet[m] A →
    ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P = ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P

/-- `E[X | m] = 0` for signed `X`, localized on the `m`-events `{L ≤ M}`. With `L ≡ 0`
this is the ordinary statement together with integrability. -/
def CondMeanZeroLoc (P : Measure Ω) (m : MeasurableSpace Ω) (X L : Ω → ℝ) : Prop :=
  ∀ M : ℝ, ∀ A, MeasurableSet[m] A →
    IntegrableOn X (A ∩ {ω | L ω ≤ M}) P ∧ ∫ ω in A ∩ {ω | L ω ≤ M}, X ω ∂P = 0

/-- `𝒢_{i}` for a finite array: `H ∨ σ(u_j : j < i)`. For `u i = ε_{i+1}` this is the
paper's `𝒢_{i}`; Lemma E.1, which indexes `u` from `1`, conditions `u_i` on `𝒢_{i-1}`. -/
def arrayFiltration (H : MeasurableSpace Ω) {n : ℕ} (u : Fin n → Ω → ℝ) (i : Fin n) :
    MeasurableSpace Ω :=
  H ⊔ ⨆ (j : Fin n) (_ : j < i), MeasurableSpace.comap (u j) inferInstance

/-- Conditional Chebyshev: if `E[X_n² | m_n] ≤ V_n` with `V_n = o_p(1)`,
then `X_n = o_p(1)`. -/
theorem LittleOP.of_condLE_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mΩ) {X V : ℕ → Ω → ℝ}
    (hXm : ∀ n, Measurable (X n)) (hVm : ∀ n, Measurable[m n] (V n))
    (hcond : ∀ n, CondLE P (m n) (fun ω => X n ω ^ 2) (V n)) (hV : LittleOP P V) :
    LittleOP P X := by
  intro δ hδ
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  have hc : 0 < r * δ ^ 2 / 2 := by positivity
  filter_upwards [eventually_le_ofReal_of_tendsto_zero (hV _ hc) (half_pos hr)] with n hn
  -- the `m n`-event `A = {V_n ≤ c}` with `c = r δ² / 2`
  have hAm : MeasurableSet[m n] {ω | V n ω ≤ r * δ ^ 2 / 2} := hVm n measurableSet_Iic
  have hA : MeasurableSet {ω | V n ω ≤ r * δ ^ 2 / 2} := hm n _ hAm
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hδ2' : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hδ2).ne'
  -- conditional Markov on `A`: `P({δ ≤ |X_n|} ∩ A) ≤ δ⁻² ∫_A X_n² ≤ δ⁻² ∫_A V_n ≤ c / δ²`
  have key : P ({ω | δ ≤ |X n ω|} ∩ {ω | V n ω ≤ r * δ ^ 2 / 2}) ≤ ENNReal.ofReal (r / 2) := by
    calc P ({ω | δ ≤ |X n ω|} ∩ {ω | V n ω ≤ r * δ ^ 2 / 2})
        ≤ P ({ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (X n ω ^ 2)}
            ∩ {ω | V n ω ≤ r * δ ^ 2 / 2}) := by
          refine measure_mono (Set.inter_subset_inter_left _ fun ω hω => ?_)
          simp only [Set.mem_ofPred_eq] at hω ⊢
          apply ENNReal.ofReal_le_ofReal
          rw [← sq_abs (X n ω)]
          exact pow_le_pow_left₀ hδ.le hω 2
      _ = P.restrict {ω | V n ω ≤ r * δ ^ 2 / 2}
            {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (X n ω ^ 2)} :=
          (Measure.restrict_apply' hA).symm
      _ ≤ (∫⁻ ω in {ω | V n ω ≤ r * δ ^ 2 / 2}, ENNReal.ofReal (X n ω ^ 2) ∂P)
            / ENNReal.ofReal (δ ^ 2) :=
          meas_ge_le_lintegral_div ((hXm n).pow_const 2).ennreal_ofReal.aemeasurable hδ2'
            ENNReal.ofReal_ne_top
      _ ≤ (∫⁻ ω in {ω | V n ω ≤ r * δ ^ 2 / 2}, ENNReal.ofReal (V n ω) ∂P)
            / ENNReal.ofReal (δ ^ 2) := by
          gcongr ?_ / _
          exact hcond n _ hAm
      _ ≤ (∫⁻ _ in {ω | V n ω ≤ r * δ ^ 2 / 2}, ENNReal.ofReal (r * δ ^ 2 / 2) ∂P)
            / ENNReal.ofReal (δ ^ 2) := by
          gcongr ?_ / _
          exact setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal hω
      _ = ENNReal.ofReal (r * δ ^ 2 / 2) * P {ω | V n ω ≤ r * δ ^ 2 / 2}
            / ENNReal.ofReal (δ ^ 2) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (r * δ ^ 2 / 2) / ENNReal.ofReal (δ ^ 2) := by
          gcongr
          exact mul_le_of_le_one_right' prob_le_one
      _ = ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_div_of_pos hδ2]
          congr 1
          field_simp
  calc P {ω | δ ≤ |X n ω|}
      ≤ P ({ω | δ ≤ |X n ω|} ∩ {ω | V n ω ≤ r * δ ^ 2 / 2})
          + P {ω | r * δ ^ 2 / 2 ≤ |V n ω|} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        by_cases hv : V n ω ≤ r * δ ^ 2 / 2
        · exact Or.inl ⟨hω, hv⟩
        · exact Or.inr (le_trans (not_le.1 hv).le (le_abs_self _))
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add key hn
    _ = ENNReal.ofReal r := ofReal_half_add_half hr

/-! ### Bridges from set-integral conditional moments to integrals of products

The conditional-moment hypotheses are stated with set integrals over `m`-events. The lemmas
below turn them into statements about `E[g X]` for `m`-measurable `g`: the mean-zero bridge goes
through Mathlib's `condExp` (uniqueness and pull-out), the inequality bridge through the
`withDensity` measures trimmed to `m`. -/

section Bridges

omit mΩ in
/-- `H ⊆ 𝒢_i`. -/
lemma le_arrayFiltration (H : MeasurableSpace Ω) {n : ℕ} (u : Fin n → Ω → ℝ) (i : Fin n) :
    H ≤ arrayFiltration H u i := le_sup_left

/-- `𝒢_i` is a sub-σ-algebra of the ambient one. -/
lemma arrayFiltration_le {H : MeasurableSpace Ω} (hH : H ≤ mΩ) {n : ℕ} {u : Fin n → Ω → ℝ}
    (hu : ∀ i, Measurable[mΩ] (u i)) (i : Fin n) : arrayFiltration H u i ≤ mΩ :=
  sup_le hH (iSup₂_le fun j _ => (hu j).comap_le)

omit mΩ in
/-- `u_j` is `𝒢_i`-measurable for `j < i`. -/
lemma measurable_arrayFiltration (H : MeasurableSpace Ω) {n : ℕ} (u : Fin n → Ω → ℝ)
    {i j : Fin n} (hji : j < i) : Measurable[arrayFiltration H u i] (u j) :=
  measurable_iff_comap_le.2 (le_sup_of_le_right (le_iSup₂_of_le j hji le_rfl))

/-- `E[X | m] ≤ c` with `X ≥ 0` makes `X` integrable. -/
lemma CondLE.integrable_of_const {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    {X : Ω → ℝ} {c : ℝ} (h : CondLE (mΩ := mΩ) P m X (fun _ => c)) (hXm : AEStronglyMeasurable[mΩ] X P)
    (hX0 : 0 ≤ᵐ[P] X) : Integrable X P := by
  refine ⟨hXm, (hasFiniteIntegral_iff_ofReal hX0).2 ?_⟩
  have h1 := h Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ, lintegral_const] at h1
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- `E[X | m] = Y` (both `≥ 0`, integrable) gives `∫_s (X − Y) = 0` on `m`-events. -/
lemma CondEq.setIntegral_sub_eq_zero {P : Measure Ω} {m : MeasurableSpace Ω}
    {X Y : Ω → ℝ} (h : CondEq (mΩ := mΩ) P m X Y) (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hX : Integrable X P) (hY : Integrable Y P) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ ω in s, (X ω - Y ω) ∂P = 0 := by
  rw [integral_sub hX.integrableOn hY.integrableOn,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hX0) hX.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hY0) hY.aestronglyMeasurable.restrict,
    h s hs, sub_self]

/-- Mean-zero bridge: if `∫_s Z = 0` on every `m`-event, then `E[g Z] = 0` for every
`m`-measurable `g` with `g Z` integrable (`E[Z | m] = 0` and the pull-out property). -/
theorem integral_mul_eq_zero_of_setIntegral_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z g : Ω → ℝ} (hZ : Integrable Z P)
    (h0 : ∀ s, MeasurableSet[m] s → ∫ ω in s, Z ω ∂P = 0) (hg : StronglyMeasurable[m] g)
    (hgZ : Integrable (fun ω => g ω * Z ω) P) : ∫ ω, g ω * Z ω ∂P = 0 := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hc : (0 : Ω → ℝ) =ᵐ[P] P[Z | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hZ (fun s _ _ => integrableOn_zero)
      (fun s hs _ => by simp [h0 s hs]) stronglyMeasurable_zero.aestronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hg hgZ hZ
  calc ∫ ω, g ω * Z ω ∂P = ∫ ω, (P[g * Z | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (g * P[Z | m]) ω ∂P := integral_congr_ae hpull
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae (hc.mono fun ω hω => by simp [← hω])
    _ = 0 := integral_zero _ _

/-- `CondLE` tested against an `m`-measurable weight `g ≥ 0`: `∫⁻ X g ≤ ∫⁻ Y g`. -/
theorem CondLE.lintegral_mul_le {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (h : CondLE (mΩ := mΩ) P m X Y) (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    {g : Ω → ENNReal} (hg : Measurable[m] g) :
    ∫⁻ ω, ENNReal.ofReal (X ω) * g ω ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) * g ω ∂P := by
  have hle : (P.withDensity fun ω => ENNReal.ofReal (X ω)).trim hm ≤
      (P.withDensity fun ω => ENNReal.ofReal (Y ω)).trim hm := by
    rw [Measure.le_iff]
    intro s hs
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      withDensity_apply _ (hm s hs), withDensity_apply _ (hm s hs)]
    exact h s hs
  calc ∫⁻ ω, ENNReal.ofReal (X ω) * g ω ∂P
      = ∫⁻ ω, g ω ∂(P.withDensity fun ω => ENNReal.ofReal (X ω)) :=
        (lintegral_withDensity_eq_lintegral_mul P hX.ennreal_ofReal (hg.mono hm le_rfl)).symm
    _ = ∫⁻ ω, g ω ∂((P.withDensity fun ω => ENNReal.ofReal (X ω)).trim hm) :=
        (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((P.withDensity fun ω => ENNReal.ofReal (Y ω)).trim hm) :=
        lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(P.withDensity fun ω => ENNReal.ofReal (Y ω)) := lintegral_trim hm hg
    _ = ∫⁻ ω, ENNReal.ofReal (Y ω) * g ω ∂P :=
        lintegral_withDensity_eq_lintegral_mul P hY.ennreal_ofReal (hg.mono hm le_rfl)

/-- `E[X | m] ≤ c` gives `E[g X] ≤ max c 0 · E[g]` for integrable `m`-measurable `g ≥ 0`. -/
theorem CondLE.integral_mul_le {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} {c : ℝ}
    (h : CondLE (mΩ := mΩ) P m X (fun _ => c)) (hX : Measurable[mΩ] X) (hX0 : ∀ ω, 0 ≤ X ω) {g : Ω → ℝ}
    (hg : Measurable[m] g) (hg0 : ∀ ω, 0 ≤ g ω) (hgi : Integrable g P)
    (hgX : Integrable (fun ω => g ω * X ω) P) :
    ∫ ω, g ω * X ω ∂P ≤ max c 0 * ∫ ω, g ω ∂P := by
  have key := CondLE.lintegral_mul_le (mΩ := mΩ) hm h hX measurable_const hg.ennreal_ofReal
  rw [lintegral_const_mul _ (hg.mono hm le_rfl).ennreal_ofReal] at key
  have e : ∫⁻ ω, ENNReal.ofReal (g ω * X ω) ∂P
      = ∫⁻ ω, ENNReal.ofReal (X ω) * ENNReal.ofReal (g ω) ∂P :=
    lintegral_congr fun ω => by rw [ENNReal.ofReal_mul (hg0 ω), mul_comm]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hg0 ω) (hX0 ω))
      hgX.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgi.aestronglyMeasurable, e]
  calc _ ≤ (ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (g ω) ∂P).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgi.lintegral_lt_top.ne) key
    _ = max c 0 * (∫⁻ ω, ENNReal.ofReal (g ω) ∂P).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal']

end Bridges

section L2

/-- Orthogonality: if `E[ξ_i ξ_k] = 0` for `i < k` (all in `L²`), then
`E[(∑ ξ_i)²] = ∑ E[ξ_i²]`. -/
lemma integral_sq_sum_of_orth {P : Measure Ω} {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (ξ : ι → Ω → ℝ) (hξ : ∀ i ∈ s, MemLp (ξ i) 2 P)
    (horth : ∀ i ∈ s, ∀ k ∈ s, i < k → ∫ ω, ξ i ω * ξ k ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, ξ i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ξ i ω ^ 2 ∂P := by
  have hint : ∀ i ∈ s, ∀ k ∈ s, Integrable (fun ω => ξ i ω * ξ k ω) P :=
    fun i hi k hk => (hξ i hi).integrable_mul (hξ k hk)
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun k hk => hint i hi k hk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun k hk => hint i hi k hk]
  refine Finset.sum_eq_single_of_mem i hi fun k hk hki => ?_
  rcases lt_or_gt_of_ne hki with hlt | hlt
  · rw [integral_congr_ae (ae_of_all _ fun ω => mul_comm (ξ i ω) (ξ k ω))]
    exact horth k hk i hi hlt
  · exact horth i hi k hk hlt

/-- A bounded factor keeps a function in `L²`. -/
lemma memLp_two_bdd_mul {P : Measure Ω} {c f : Ω → ℝ} {K : ℝ} (hc : AEStronglyMeasurable c P)
    (hcK : ∀ ω, |c ω| ≤ K) (hf : MemLp f 2 P) : MemLp (fun ω => c ω * f ω) 2 P :=
  hf.of_le_mul (hc.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => by
    rw [norm_mul, Real.norm_eq_abs (c ω)]
    exact mul_le_mul_of_nonneg_right (hcK ω) (norm_nonneg _))


end L2

section FinsetSum

variable {P : Measure Ω}

/-- A finite sum of `o_p(1)` arrays is `o_p(1)` (used in `CondLawTransport`,
`SignFlipMDS`, `Merged` and `MainCaseB`). -/
theorem LittleOP.finset_sum {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, LittleOP P (X i)) : LittleOP P (fun n ω => ∑ i ∈ s, X i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp [not_le.2 hε]
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact h1

end FinsetSum

/-! ### Independent enlargement of the conditioning field

If `Θ` is independent of `𝒢 ∨ σ(X)`, conditioning `X` on `𝒢 ∨ Θ` gives the same as conditioning
on `𝒢` (used in the proof of Theorem M.1). Mathlib has only the unenlarged `condExp_indep_eq`.
The set-integral forms `CondEq`, `CondLE` and `CondMeanZeroLoc` follow. Here `𝒢`, `Θ` are
sub-σ-fields of the ambient `mΩ`. -/

section SupIndep

open ProbabilityTheory ENNReal

variable {P : Measure Ω}

/-- On a generator `A ∩ B` (`A ∈ 𝒢`, `B ∈ Θ`) of `𝒢 ∨ Θ`, independence of `Θ` and `m₁ ⊇ 𝒢`
factors the set integral of an `m₁`-measurable `g`: `∫_{A∩B} g = P(B) ∫_A g`. -/
private lemma setIntegral_inter_indep [IsProbabilityMeasure P] {𝒢 Θ m₁ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ m₁) (hm₁ : m₁ ≤ mΩ) (hΘ : Θ ≤ mΩ) (hind : Indep Θ m₁ P) {g : Ω → ℝ}
    (hg : Measurable[m₁] g) {A B : Set Ω} (hA : MeasurableSet[𝒢] A) (hB : MeasurableSet[Θ] B) :
    ∫ ω in A ∩ B, g ω ∂P = P.real B * ∫ ω in A, g ω ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hAm : MeasurableSet A := hm₁ _ (h𝒢 _ hA)
  have hBm : MeasurableSet B := hΘ _ hB
  have hind' : IndepFun (B.indicator fun _ => (1 : ℝ)) (A.indicator g) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind
      (measurable_const.indicator hB).comap_le) (hg.indicator (h𝒢 _ hA)).comap_le
  have h1 := hind'.integral_mul_eq_mul_integral
    (measurable_const.indicator hBm).aestronglyMeasurable
    ((hg.mono hm₁ le_rfl).indicator hAm).aestronglyMeasurable
  have heq : (A ∩ B).indicator g = (B.indicator fun _ => (1 : ℝ)) * A.indicator g := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb, Set.indicator]
  rw [← integral_indicator (hAm.inter hBm), heq, h1, integral_indicator hAm,
    integral_indicator_const _ hBm, smul_eq_mul, mul_one]

/-- **Independent enlargement**: for integrable measurable `X` and
`Θ ⊥ 𝒢 ∨ σ(X)`, `E[X | 𝒢 ∨ Θ] = E[X | 𝒢]` a.e.
Used in the proof of Theorem M.1, through the three corollaries below. -/
theorem condExp_sup_indep [IsProbabilityMeasure P] {𝒢 Θ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hΘ : Θ ≤ mΩ) {X : Ω → ℝ} (hXm : Measurable[mΩ] X) (hX : Integrable X P)
    (hind : Indep Θ (𝒢 ⊔ MeasurableSpace.comap X inferInstance) P) :
    P[X | 𝒢 ⊔ Θ] =ᵐ[P] P[X | 𝒢] := by
  let _ : MeasurableSpace Ω := mΩ
  have hsup : 𝒢 ⊔ Θ ≤ mΩ := sup_le h𝒢 hΘ
  have : IsFiniteMeasure (P.trim h𝒢) := isFiniteMeasure_trim h𝒢
  have : IsFiniteMeasure (P.trim hsup) := isFiniteMeasure_trim hsup
  have hm₁ : 𝒢 ⊔ MeasurableSpace.comap X inferInstance ≤ mΩ := sup_le h𝒢 hXm.comap_le
  let S : Set (Set Ω) :=
    {u | ∃ A B, MeasurableSet[𝒢] A ∧ MeasurableSet[Θ] B ∧ u = A ∩ B}
  have hgen : 𝒢 ⊔ Θ = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · refine sup_le (fun A hA => ?_) (fun B hB => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.inter_univ A).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter B).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (le_sup_left (a := 𝒢) (b := Θ) _ hA).inter (le_sup_right (a := 𝒢) (b := Θ) _ hB)
  have hpi : IsPiSystem S := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩ _
    exact ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', Set.inter_inter_inter_comm A B A' B'⟩
  have hcm : Measurable[𝒢 ⊔ MeasurableSpace.comap X inferInstance] (P[X | 𝒢]) :=
    stronglyMeasurable_condExp.measurable.mono le_sup_left le_rfl
  have hXm' : Measurable[𝒢 ⊔ MeasurableSpace.comap X inferInstance] X :=
    (comap_measurable X).mono le_sup_right le_rfl
  have hsm : StronglyMeasurable[𝒢 ⊔ Θ] (P[X | 𝒢]) :=
    stronglyMeasurable_condExp.mono (le_sup_left : 𝒢 ≤ 𝒢 ⊔ Θ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup hX
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (hsm.aestronglyMeasurable (μ := P))).symm
  refine MeasurableSpace.induction_on_inter (m := 𝒢 ⊔ Θ)
    (C := fun s _ => ∫ x in s, (P[X | 𝒢]) x ∂P = ∫ x in s, X x ∂P) hgen hpi ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    rw [setIntegral_inter_indep le_sup_left hm₁ hΘ hind hcm hA hB,
      setIntegral_inter_indep le_sup_left hm₁ hΘ hind hXm' hA hB, setIntegral_condExp h𝒢 hX hA]
  · intro t htm ht
    have htm' : MeasurableSet t := hsup _ htm
    rw [setIntegral_compl htm' integrable_condExp, setIntegral_compl htm' hX,
      integral_condExp h𝒢, ht]
  · intro f hd hfm hf
    have hfm' : ∀ i, MeasurableSet (f i) := fun i => hsup _ (hfm i)
    rw [integral_iUnion hfm' hd integrable_condExp.integrableOn,
      integral_iUnion hfm' hd hX.integrableOn]
    exact tsum_congr hf

/-- Monotone localization: a set-lintegral inequality on every `{Y ≤ n} ∩ s` gives it on `s`. -/
private lemma setLIntegral_le_of_loc {s : Set Ω} {Y : Ω → ℝ} (hY : Measurable Y)
    {f g : Ω → ℝ≥0∞}
    (h : ∀ n : ℕ, ∫⁻ ω in {ω | Y ω ≤ n} ∩ s, f ω ∂P ≤ ∫⁻ ω in {ω | Y ω ≤ n} ∩ s, g ω ∂P) :
    ∫⁻ ω in s, f ω ∂P ≤ ∫⁻ ω in s, g ω ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hL : ∀ n : ℕ, MeasurableSet {ω | Y ω ≤ n} := fun n => hY measurableSet_Iic
  have hmono : Monotone fun n : ℕ => {ω | Y ω ≤ (n : ℝ)} := fun a b hab ω (hω : Y ω ≤ a) =>
    show Y ω ≤ b from hω.trans (by exact_mod_cast hab)
  have hU : ⋃ n : ℕ, {ω | Y ω ≤ (n : ℝ)} = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge (Y ω)
  have key : ∀ F : Ω → ℝ≥0∞,
      ∫⁻ ω in s, F ω ∂P = ⨆ n : ℕ, ∫⁻ ω in {ω | Y ω ≤ n} ∩ s, F ω ∂P := by
    intro F
    have := hmono.measure_iUnion (μ := (P.restrict s).withDensity F)
    rw [hU, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]
    congr 1
    funext n
    rw [withDensity_apply _ (hL n), Measure.restrict_restrict (hL n)]
  rw [key f, key g]
  exact iSup_mono h

/-- Localized core of the corollaries: on a `𝒢`-event `L` with `∫_L X⁺ < ∞`, there is a
`𝒢`-measurable density `c` with `∫_A c = ∫_{L∩A} X⁺` for `A ∈ 𝒢` and
`∫_{L∩s} X⁺ = ∫_s c` for every `s ∈ 𝒢 ∨ Θ` (from `condExp_sup_indep` applied to `1_L X⁺`). -/
private lemma sup_indep_loc [IsProbabilityMeasure P] {𝒢 Θ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hΘ : Θ ≤ mΩ) {X : Ω → ℝ} (hXm : Measurable[mΩ] X)
    (hind : Indep Θ (𝒢 ⊔ MeasurableSpace.comap X inferInstance) P) {L : Set Ω}
    (hL : MeasurableSet[𝒢] L) (hfin : ∫⁻ ω in L, ENNReal.ofReal (X ω) ∂P < ⊤) :
    ∃ c : Ω → ℝ≥0∞, Measurable[𝒢] c ∧
      (∀ A, MeasurableSet[𝒢] A → ∫⁻ ω in A, c ω ∂P = ∫⁻ ω in L ∩ A, ENNReal.ofReal (X ω) ∂P) ∧
      (∀ s, MeasurableSet[𝒢 ⊔ Θ] s →
        ∫⁻ ω in L ∩ s, ENNReal.ofReal (X ω) ∂P = ∫⁻ ω in s, c ω ∂P) := by
  let _ : MeasurableSpace Ω := mΩ
  have hLm : MeasurableSet L := h𝒢 _ hL
  have hsup : 𝒢 ⊔ Θ ≤ mΩ := sup_le h𝒢 hΘ
  have : IsFiniteMeasure (P.trim h𝒢) := isFiniteMeasure_trim h𝒢
  have : IsFiniteMeasure (P.trim hsup) := isFiniteMeasure_trim hsup
  set Z : Ω → ℝ := L.indicator fun ω => max (X ω) 0 with hZdef
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Set.indicator_nonneg (fun _ _ => le_max_right _ _) ω
  have hZm1 : Measurable[𝒢 ⊔ MeasurableSpace.comap X inferInstance] Z :=
    (((comap_measurable X).max measurable_const).mono le_sup_right le_rfl).indicator
      (le_sup_left (a := 𝒢) _ hL)
  have hZm : Measurable Z := hZm1.mono (sup_le h𝒢 hXm.comap_le) le_rfl
  have hofZ : ∀ s, ∫⁻ ω in s, ENNReal.ofReal (Z ω) ∂P
      = ∫⁻ ω in L ∩ s, ENNReal.ofReal (X ω) ∂P := by
    intro s
    have : (fun ω => ENNReal.ofReal (Z ω)) = L.indicator fun ω => ENNReal.ofReal (X ω) := by
      funext ω
      by_cases hω : ω ∈ L
      · simp [hZdef, hω]
      · simp [hZdef, hω]
    rw [this, setLIntegral_indicator hLm]
  have hZi : Integrable Z P := by
    refine ⟨hZm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hZ0)]
    have := hofZ Set.univ
    rw [Measure.restrict_univ, Set.inter_univ] at this
    rw [this]
    exact hfin
  have hindZ : Indep Θ (𝒢 ⊔ MeasurableSpace.comap Z inferInstance) P :=
    indep_of_indep_of_le_right hind (sup_le le_sup_left hZm1.comap_le)
  have hce := condExp_sup_indep h𝒢 hΘ hZm hZi hindZ
  have hcnn : 0 ≤ᵐ[P] P[Z | 𝒢] := condExp_nonneg (ae_of_all _ hZ0)
  refine ⟨fun ω => ENNReal.ofReal (P[Z | 𝒢] ω),
    stronglyMeasurable_condExp.measurable.ennreal_ofReal, fun A hA => ?_, fun s hs => ?_⟩
  · rw [← hofZ, ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hcnn), ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn
      (ae_restrict_of_ae (ae_of_all _ hZ0)), setIntegral_condExp h𝒢 hZi hA]
  · rw [← hofZ, ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hcnn), ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn
      (ae_restrict_of_ae (ae_of_all _ hZ0)), ← setIntegral_condExp hsup hZi hs,
      setIntegral_congr_ae (hsup _ hs) (hce.mono fun ω h _ => h)]

/-- `∫_L X⁺ < ∞` on `L = {Y ≤ n}` from a `CondLE` bound by a `𝒢`-measurable `Y`. -/
private lemma condLE_loc_fin [IsProbabilityMeasure P] {𝒢 : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hY : Measurable[𝒢] Y) (h : CondLE (mΩ := mΩ) P 𝒢 X Y) (h𝒢 : 𝒢 ≤ mΩ) (n : ℕ) :
    ∫⁻ ω in {ω | Y ω ≤ n}, ENNReal.ofReal (X ω) ∂P < ⊤ := by
  let _ : MeasurableSpace Ω := mΩ
  have hL : MeasurableSet[𝒢] {ω | Y ω ≤ n} := hY measurableSet_Iic
  calc ∫⁻ ω in {ω | Y ω ≤ n}, ENNReal.ofReal (X ω) ∂P
      ≤ ∫⁻ ω in {ω | Y ω ≤ n}, ENNReal.ofReal (Y ω) ∂P := h _ hL
    _ ≤ ∫⁻ _ in {ω | Y ω ≤ n}, ENNReal.ofReal n ∂P :=
        setLIntegral_mono' (h𝒢 _ hL) fun ω hω => ENNReal.ofReal_le_ofReal hω
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- `c ≤ w` a.e. for `𝒢`-measurable `c`, `w` with `∫_A c ≤ ∫_A w` for every `A ∈ 𝒢`. -/
private lemma ae_le_of_setLIntegral_le_sub [IsProbabilityMeasure P] {𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {c w : Ω → ℝ≥0∞} (hc : Measurable[𝒢] c) (hw : Measurable[𝒢] w)
    (h : ∀ A, MeasurableSet[𝒢] A → ∫⁻ ω in A, c ω ∂P ≤ ∫⁻ ω in A, w ω ∂P) : c ≤ᵐ[P] w := by
  let _ : MeasurableSpace Ω := mΩ
  have : IsFiniteMeasure (P.trim h𝒢) := isFiniteMeasure_trim h𝒢
  refine ae_of_ae_trim h𝒢 (ae_le_of_forall_setLIntegral_le_of_sigmaFinite hc fun A hA _ => ?_)
  rw [setLIntegral_trim h𝒢 hc hA, setLIntegral_trim h𝒢 hw hA]
  exact h A hA

/-- `CondEq` survives an independent enlargement: if `E[X | 𝒢] = Y` (set-lintegral form) with
`Y` `𝒢`-measurable and `Θ ⊥ 𝒢 ∨ σ(X)`, then `E[X | 𝒢 ∨ Θ] = Y`. No integrability of `X` is
assumed (localize on the `𝒢`-events `{Y ≤ M}`).
Used in the proof of Theorem M.1 (`E[ε² | 𝒢_t ∨ σ(θ₀)] = σ_ε²`, `E[ε⁴ | ⋯] = 3σ_ε⁴`). -/
theorem CondEq.sup_indep [IsProbabilityMeasure P] {𝒢 Θ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hΘ : Θ ≤ mΩ) {X Y : Ω → ℝ} (hXm : Measurable[mΩ] X) (hY : Measurable[𝒢] Y)
    (hind : Indep Θ (𝒢 ⊔ MeasurableSpace.comap X inferInstance) P)
    (h : CondEq (mΩ := mΩ) P 𝒢 X Y) : CondEq (mΩ := mΩ) P (𝒢 ⊔ Θ) X Y := by
  let _ : MeasurableSpace Ω := mΩ
  intro s hs
  have hYm : Measurable Y := hY.mono h𝒢 le_rfl
  have hloc : ∀ n : ℕ, ∫⁻ ω in {ω | Y ω ≤ n} ∩ s, ENNReal.ofReal (X ω) ∂P
      = ∫⁻ ω in {ω | Y ω ≤ n} ∩ s, ENNReal.ofReal (Y ω) ∂P := by
    intro n
    have hL : MeasurableSet[𝒢] {ω | Y ω ≤ n} := hY measurableSet_Iic
    obtain ⟨c, hc, hcA, hcs⟩ := sup_indep_loc h𝒢 hΘ hXm hind hL
      (condLE_loc_fin hY (fun A hA => (h A hA).le) h𝒢 n)
    have hw : Measurable[𝒢] ({ω | Y ω ≤ n}.indicator fun ω => ENNReal.ofReal (Y ω)) :=
      hY.ennreal_ofReal.indicator hL
    have hwA : ∀ A, ∫⁻ ω in A, ({ω | Y ω ≤ n}.indicator fun ω => ENNReal.ofReal (Y ω)) ω ∂P
        = ∫⁻ ω in {ω | Y ω ≤ n} ∩ A, ENNReal.ofReal (Y ω) ∂P :=
      fun A => setLIntegral_indicator (h𝒢 _ hL) _
    have hcw : c =ᵐ[P] ({ω | Y ω ≤ n}.indicator fun ω => ENNReal.ofReal (Y ω)) := by
      refine (ae_le_of_setLIntegral_le_sub h𝒢 hc hw fun A hA => ?_).antisymm
        (ae_le_of_setLIntegral_le_sub h𝒢 hw hc fun A hA => ?_)
      · rw [hcA A hA, hwA A]; exact (h _ (hL.inter hA)).le
      · rw [hcA A hA, hwA A]; exact (h _ (hL.inter hA)).ge
    rw [hcs s hs, lintegral_congr_ae (ae_restrict_of_ae hcw), hwA]
  exact le_antisymm (setLIntegral_le_of_loc hYm fun n => (hloc n).le)
    (setLIntegral_le_of_loc hYm fun n => (hloc n).ge)

/-- `CondLE` survives an independent enlargement (same hypotheses as `CondEq.sup_indep`).
Used in the proof of Theorem M.1 (the `|ε|^{4+δ}` moment bound of Assumption 4). -/
theorem CondLE.sup_indep [IsProbabilityMeasure P] {𝒢 Θ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hΘ : Θ ≤ mΩ) {X Y : Ω → ℝ} (hXm : Measurable[mΩ] X) (hY : Measurable[𝒢] Y)
    (hind : Indep Θ (𝒢 ⊔ MeasurableSpace.comap X inferInstance) P)
    (h : CondLE (mΩ := mΩ) P 𝒢 X Y) : CondLE (mΩ := mΩ) P (𝒢 ⊔ Θ) X Y := by
  let _ : MeasurableSpace Ω := mΩ
  intro s hs
  have hYm : Measurable Y := hY.mono h𝒢 le_rfl
  refine setLIntegral_le_of_loc hYm fun n => ?_
  have hL : MeasurableSet[𝒢] {ω | Y ω ≤ n} := hY measurableSet_Iic
  obtain ⟨c, hc, hcA, hcs⟩ := sup_indep_loc h𝒢 hΘ hXm hind hL (condLE_loc_fin hY h h𝒢 n)
  have hw : Measurable[𝒢] ({ω | Y ω ≤ n}.indicator fun ω => ENNReal.ofReal (Y ω)) :=
    hY.ennreal_ofReal.indicator hL
  have hwA : ∀ A, ∫⁻ ω in A, ({ω | Y ω ≤ n}.indicator fun ω => ENNReal.ofReal (Y ω)) ω ∂P
      = ∫⁻ ω in {ω | Y ω ≤ n} ∩ A, ENNReal.ofReal (Y ω) ∂P :=
    fun A => setLIntegral_indicator (h𝒢 _ hL) _
  have hcw : c ≤ᵐ[P] ({ω | Y ω ≤ n}.indicator fun ω => ENNReal.ofReal (Y ω)) :=
    ae_le_of_setLIntegral_le_sub h𝒢 hc hw fun A hA => by
      rw [hcA A hA, hwA A]; exact h _ (hL.inter hA)
  rw [hcs s hs, ← hwA]
  exact lintegral_mono_ae (ae_restrict_of_ae hcw)

/-- `CondMeanZeroLoc` survives an independent enlargement, for a `𝒢`-measurable localizer `L`.
Used in the proof of Theorem M.1 (`E[ε_{t+1} | 𝒢_t ∨ σ(θ₀)] = 0`, with `L ≡ 0`). -/
theorem CondMeanZeroLoc.sup_indep [IsProbabilityMeasure P] {𝒢 Θ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (hΘ : Θ ≤ mΩ) {X L : Ω → ℝ} (hXm : Measurable[mΩ] X) (hL : Measurable[𝒢] L)
    (hind : Indep Θ (𝒢 ⊔ MeasurableSpace.comap X inferInstance) P)
    (h : CondMeanZeroLoc (mΩ := mΩ) P 𝒢 X L) : CondMeanZeroLoc (mΩ := mΩ) P (𝒢 ⊔ Θ) X L := by
  let _ : MeasurableSpace Ω := mΩ
  intro M s hs
  have hsup : 𝒢 ⊔ Θ ≤ mΩ := sup_le h𝒢 hΘ
  have : IsFiniteMeasure (P.trim h𝒢) := isFiniteMeasure_trim h𝒢
  have : IsFiniteMeasure (P.trim hsup) := isFiniteMeasure_trim hsup
  have hLs : MeasurableSet[𝒢] {ω | L ω ≤ M} := hL measurableSet_Iic
  have hLm : MeasurableSet {ω | L ω ≤ M} := h𝒢 _ hLs
  have hint : IntegrableOn X {ω | L ω ≤ M} P := by
    simpa using (h M Set.univ MeasurableSet.univ).1
  refine ⟨hint.mono_set Set.inter_subset_right, ?_⟩
  have hZi : Integrable ({ω | L ω ≤ M}.indicator X) P := (integrable_indicator_iff hLm).2 hint
  have hZm1 : Measurable[𝒢 ⊔ MeasurableSpace.comap X inferInstance]
      ({ω | L ω ≤ M}.indicator X) :=
    ((comap_measurable X).mono le_sup_right le_rfl).indicator (le_sup_left (a := 𝒢) _ hLs)
  have hZm : Measurable ({ω | L ω ≤ M}.indicator X) :=
    hZm1.mono (sup_le h𝒢 hXm.comap_le) le_rfl
  have hindZ := indep_of_indep_of_le_right hind (sup_le le_sup_left hZm1.comap_le)
  have hce := condExp_sup_indep h𝒢 hΘ hZm hZi hindZ
  have h0 : (0 : Ω → ℝ) =ᵐ[P] P[{ω | L ω ≤ M}.indicator X | 𝒢] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hZi (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
    rw [setIntegral_indicator hLm, (h M A hA).2]
    simp
  calc ∫ ω in s ∩ {ω | L ω ≤ M}, X ω ∂P = ∫ ω in s, {ω | L ω ≤ M}.indicator X ω ∂P :=
        (setIntegral_indicator hLm).symm
    _ = ∫ ω in s, (P[{ω | L ω ≤ M}.indicator X | 𝒢 ⊔ Θ]) ω ∂P :=
        (setIntegral_condExp hsup hZi hs).symm
    _ = ∫ ω in s, (P[{ω | L ω ≤ M}.indicator X | 𝒢]) ω ∂P :=
        setIntegral_congr_ae (hsup _ hs) (hce.mono fun ω h _ => h)
    _ = ∫ ω in s, (0 : Ω → ℝ) ω ∂P :=
        setIntegral_congr_ae (hsup _ hs) (h0.mono fun ω h _ => h.symm)
    _ = 0 := by simp

/-- A `CondEq` statement given `m` holds given any smaller `m'` (tower property in the
set-integral form; the analogue of `CondLE.of_le`, Moments.lean).
Used in the proof of Theorem M.1 (`E[ε² | 𝓗_ℰ] = σ_ε²` from the statement given
`𝒢'_t ⊇ 𝓗_ℰ`). -/
theorem CondEq.of_le {m m' : MeasurableSpace Ω} (hm' : m' ≤ m) {X Y : Ω → ℝ}
    (h : CondEq (mΩ := mΩ) P m X Y) : CondEq (mΩ := mΩ) P m' X Y := by
  exact fun A hA => h A (hm' A hA)

end SupIndep

end LimitsToLearning
