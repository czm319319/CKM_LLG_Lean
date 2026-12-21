import LimitsToLearning.LLG

/-!
# Propositions 2 and 3: Hansen–Jagannathan bounds

Proves Proposition 2 (`paper_param_learning`) and Proposition 3 (`paper_gap`).

Two reference objects enter:
* the econometrician's experiments `E : ℕ → Experiment Ω`, which carry `R²_OOS`, `𝓛̂` and the
  hypotheses of `paper_llg1_case_a` exactly as that theorem takes them;
* a reference process `E₀ : Experiment Ω` at the SDF date `t`, with
  `R_{t+1} = y_{t+1} = f_t + ε_{t+1}`. The proof links it to the experiments only through
  `μ_f = E[f_t²]` and `σ_ε²` (as in the proofs of Propositions 2 and 3, where the `lim sup` is
  over the econometrician's sample sizes). The paper takes both from one process; Lean allows
  them to differ.

Conditional moments of the SDF. `E_t[M̃²] < ∞` and `E_t[M̃] ≠ 0` are a.s.
properties of conditional moments; `M̃` is not assumed integrable. (`R` is square integrable
under the hypotheses on `E₀`, since `E[f_t²] = μ_f` and `E[ε_{t+1}²] = σ_ε²`; the localized
formulation below does not need this.) They enter
through versions `m1 = E[M̃ | 𝒜]` and `m2 = E[M̃² | 𝒜]` (`SdfMoments`), with the signed mean
localized on the `𝒜`-events `{m2 ≤ M}` (`CondMeanZeroLoc`, as in Assumption 2). Then
`Var[M̃ | 𝒜] = m2 − m1²`.

Zero denominators and infinite values:
* The left side `E[Var_t M̃ / (E_t M̃)²]` is a `lintegral` in `[0, ∞]` (`hjLHS`). The integrand
  divides by `m1²`, which is nonzero a.s. by hypothesis, so `x/0 = 0` acts only on a null set.
  `ENNReal.ofReal` cuts negative values, which occur only on the null set where `m2 < m1²`.
* The right side is `φ(x_T)` with `x_T = (R²_OOS + 𝓛̂)/(1 + 𝓛̂)` (`Sample.RLB`) and
  `φ(x) = x/(1 − x)`, as in the proof of Proposition 2. Since `𝓛̂ ≥ 0`,
  `φ(x_T) = (R²_OOS + 𝓛̂)/(1 − R²_OOS)` whenever `x_T < 1`, which is the right side of (43).
  The pole at `x = 1` is handled explicitly: `hjPhi` is `+∞` on `x ≥ 1`, so the events
  `{x_T ≥ 1}` (in Lean, `R²_OOS = 1`, which includes `MSE_OOS = 0` and `E_OOS[y²] = 0`) count
  as violations of the bound whenever the left side is finite. This matches the paper's
  convention that the ratio on the right of (43) is `+∞` when `R²_OOS = 1`; Lean's `x/0 = 0`
  would instead drop these events.
* If the left side is `+∞`, the bound holds trivially (`⊤ + δ < φ` is false).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

section ParamLearning

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `φ(x) = x/(1 − x)` on `x < 1`, extended by `+∞` on `x ≥ 1` (its pole), as in the proof
of Proposition 2. -/
noncomputable def hjPhi (x : ℝ) : EReal := if x < 1 then ((x / (1 - x) : ℝ) : EReal) else ⊤

/-- `E[Var M̃ / (E M̃)²] = ∫⁻ (m2 − m1²)/m1²` from versions `m1` of the conditional mean and
`m2` of the conditional second moment (left side of (43) and (46)). -/
noncomputable def hjLHS (P : Measure Ω) (m1 m2 : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((m2 ω - m1 ω ^ 2) / m1 ω ^ 2) ∂P

/-- "`lhs ≥ lim sup (R²_OOS + 𝓛̂)/(1 − R²_OOS)` in the sense of (25)", read as in the
proof of Proposition 2: for every `δ > 0`, `P{φ(x_T) > lhs + δ} → 0`, with
`x_T = (R²_OOS + 𝓛̂)/(1 + 𝓛̂)`. -/
def HJBoundInProb (P : Measure Ω) (E : ℕ → Experiment Ω) (lhs : ℝ≥0∞) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto
    (fun n => P {ω | (lhs : EReal) + (δ : EReal) < hjPhi ((E n).sample ω).RLB}) atTop (𝓝 0)

/-- Conditional moments of an SDF `M̃` given a σ-field `𝒜` (paper: `E_t[M̃²] < ∞`,
`E_t[M̃] ≠ 0`): `m2` is a version of `E[M̃² | 𝒜]` (real-valued, so a.s. finite), `m1` is a
version of `E[M̃ | 𝒜]` (localized on `{m2 ≤ M}`, where `M̃` is integrable), and `m1 ≠ 0` a.s. -/
structure SdfMoments (P : Measure Ω) (𝒜 : MeasurableSpace Ω) (M m1 m2 : Ω → ℝ) : Prop where
  m1_meas : Measurable[𝒜] m1
  m2_meas : Measurable[𝒜] m2
  m2_nonneg : ∀ ω, 0 ≤ m2 ω
  /-- `E[M̃² | 𝒜] = m2`. -/
  second : CondEq (mΩ := mΩ) P 𝒜 (fun ω => M ω ^ 2) m2
  /-- `E[M̃ | 𝒜] = m1`, localized on `{m2 ≤ M}`. -/
  first : CondMeanZeroLoc (mΩ := mΩ) P 𝒜 (fun ω => M ω - m1 ω) m2
  /-- `E[M̃ | 𝒜] ≠ 0`. -/
  m1_ne : ∀ᵐ ω ∂P, m1 ω ≠ 0

end ParamLearning

section HJCore
variable {Ω : Type} {𝒜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma integrableOn_bdd_mul' {S : Set Ω} {Z g : Ω → ℝ} (hZ : IntegrableOn Z S P)
    (hg : Measurable g) (hS : MeasurableSet S) {B : ℝ} (hgB : ∀ ω ∈ S, |g ω| ≤ B) :
    IntegrableOn (fun ω => g ω * Z ω) S P :=
  Integrable.bdd_mul hZ hg.aestronglyMeasurable
    ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => by rw [Real.norm_eq_abs]; exact hgB ω hω))

lemma integrableOn_bdd [IsFiniteMeasure P] {S : Set Ω} {g : Ω → ℝ}
    (hg : Measurable g) (hS : MeasurableSet S) {B : ℝ} (hgB : ∀ ω ∈ S, |g ω| ≤ B) :
    IntegrableOn g S P := by
  simpa using integrableOn_bdd_mul' (Z := fun _ => (1 : ℝ))
    (integrable_const (μ := P.restrict S) (1 : ℝ)) hg hS hgB

lemma setIntegral_add_zero {S : Set Ω} {F G : Ω → ℝ} (hF : IntegrableOn F S P)
    (hG : IntegrableOn G S P) (h1 : ∫ ω in S, F ω ∂P = 0) (h2 : ∫ ω in S, G ω ∂P = 0) :
    IntegrableOn (fun ω => F ω + G ω) S P ∧ ∫ ω in S, F ω + G ω ∂P = 0 :=
  ⟨hF.add hG, by rw [integral_add hF hG, h1, h2, add_zero]⟩

lemma setIntegral_const_mul_zero (c : ℝ) {S : Set Ω} {F : Ω → ℝ} (hF : IntegrableOn F S P)
    (h1 : ∫ ω in S, F ω ∂P = 0) :
    IntegrableOn (fun ω => c * F ω) S P ∧ ∫ ω in S, c * F ω ∂P = 0 :=
  ⟨hF.const_mul c, by rw [integral_const_mul, h1, mul_zero]⟩

/-- `E[X | 𝒜] = 0` localized on `{L ≤ M}` with `X` integrable and `L` `𝒜`-measurable gives
the unlocalized statement `∫_A X = 0` on every `𝒜`-event `A` (monotone convergence in `M`). -/
lemma setIntegral_eq_zero_of_condMeanZeroLoc (h𝒜 : 𝒜 ≤ mΩ) {X L : Ω → ℝ}
    (hX : Integrable X P) (hL : Measurable[𝒜] L) (h : CondMeanZeroLoc P 𝒜 X L) {A : Set Ω}
    (hA : MeasurableSet[𝒜] A) : ∫ ω in A, X ω ∂P = 0 := by
  have hmono : Monotone (fun n : ℕ => A ∩ {ω | L ω ≤ n}) := fun i j hij =>
    Set.inter_subset_inter_right _ fun ω (hω : L ω ≤ i) =>
      show L ω ≤ j from hω.trans (Nat.cast_le.2 hij)
  have hU : (⋃ n : ℕ, A ∩ {ω | L ω ≤ n}) = A := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, (exists_nat_ge (L ω)).choose_spec⟩⟩
  have ht := tendsto_setIntegral_of_monotone (μ := P) (f := X)
    (s := fun n : ℕ => A ∩ {ω | L ω ≤ n})
    (fun n => h𝒜 _ (hA.inter (hL measurableSet_Iic))) hmono (by rw [hU]; exact hX.integrableOn)
  rw [hU] at ht
  have h0 : (fun n : ℕ => ∫ ω in A ∩ {ω | L ω ≤ n}, X ω ∂P) = fun _ => 0 :=
    funext fun n => (h (n : ℝ) A hA).2
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The innovation of the reference process at the SDF date (Assumption 1 with
`σ²_{t+1} = σ_ε²`): `ε_{t+1}² ` and `ε_{t+1}` are integrable, `E[ε_{t+1} | 𝒢_t] = 0` and
`E[ε²_{t+1} | 𝒢_t] = σ_ε²`. -/
lemma hj_eps_facts [IsProbabilityMeasure P] {E₀ : Experiment Ω} {C₀ : Ω → ℝ}
    {sigLow₀ sigEps : ℝ} (hA₀ : Ass1 P E₀ C₀ sigLow₀ sigEps)
    (hconst : ∀ s ω, E₀.sig2 (s + 1) ω = sigEps) (t : ℕ) :
    Integrable (fun ω => E₀.eps (t + 1) ω ^ 2) P ∧ Integrable (E₀.eps (t + 1)) P ∧
    (∀ A, MeasurableSet[E₀.G t] A → ∫ ω in A, E₀.eps (t + 1) ω ∂P = 0) ∧
    CondLE P (E₀.G t) (fun ω => E₀.eps (t + 1) ω ^ 2) (fun _ => sigEps) := by
  have hε := hA₀.eps_meas (t + 1)
  have hε2i : Integrable (fun ω => E₀.eps (t + 1) ω ^ 2) P := by
    refine ⟨(hε.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)).2 ?_⟩
    have := hA₀.var_H t Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at this
    rw [this]
    exact ENNReal.ofReal_lt_top
  have hεi : Integrable (E₀.eps (t + 1)) P :=
    ((memLp_two_iff_integrable_sq hε.aestronglyMeasurable).2 hε2i).integrable one_le_two
  refine ⟨hε2i, hεi, fun A hA => setIntegral_eq_zero_of_condMeanZeroLoc
    (hA₀.toAssHet.G_le t) hεi (hA₀.C_meas.mono (E₀.H_le_G t) le_rfl) (hA₀.mds t) hA,
    fun A hA => ?_⟩
  refine (hA₀.sig2_def t A hA).le.trans (le_of_eq ?_)
  simp only [hconst t]

/-- Conditional Cauchy–Schwarz (42), localized: if `E[M̃ R | 𝒜] = 0` with `R = f + ε`,
`E[ε | 𝒜] = 0` and `E[ε² | 𝒜] ≤ σ²`, then `(E[M̃|𝒜])² f² ≤ σ² Var[M̃ | 𝒜]` a.s. -/
theorem hj_condCS [IsFiniteMeasure P] (h𝒜 : 𝒜 ≤ mΩ)
    {f ε M m1 m2 : Ω → ℝ} {σ2 : ℝ} (hσ : 0 < σ2)
    (hf : Measurable[𝒜] f) (hε : Measurable ε) (hεi : Integrable ε P)
    (hε0 : ∀ A, MeasurableSet[𝒜] A → ∫ ω in A, ε ω ∂P = 0)
    (hε2 : CondLE P 𝒜 (fun ω => ε ω ^ 2) (fun _ => σ2))
    (hM : Measurable M) (hmom : SdfMoments P 𝒜 M m1 m2)
    (hprice : CondMeanZeroLoc P 𝒜 (fun ω => M ω * (f ω + ε ω)) (fun ω => m2 ω + f ω ^ 2)) :
    ∀ᵐ ω ∂P, m1 ω ^ 2 * f ω ^ 2 ≤ σ2 * (m2 ω - m1 ω ^ 2) := by
  set Q : Ω → ℝ := fun ω => σ2 * (m2 ω - m1 ω ^ 2) - m1 ω ^ 2 * f ω ^ 2 with hQ
  have hm1A := hmom.m1_meas
  have hm2A := hmom.m2_meas
  have hQA : Measurable[𝒜] Q :=
    (measurable_const.mul (hm2A.sub (hm1A.pow_const 2))).sub ((hm1A.pow_const 2).mul (hf.pow_const 2))
  have hfm : Measurable f := hf.mono h𝒜 le_rfl
  have hm1m : Measurable m1 := hm1A.mono h𝒜 le_rfl
  have hm2m : Measurable m2 := hm2A.mono h𝒜 le_rfl
  have hQm : Measurable Q := hQA.mono h𝒜 le_rfl
  have hεloc : CondMeanZeroLoc P 𝒜 ε (fun _ => 0) := fun K A hA =>
    ⟨hεi.integrableOn, hε0 _ (hA.inter (MeasurableSet.const _))⟩
  have key : ∀ K : ℕ, P ({ω | m2 ω ≤ K} ∩ {ω | |m1 ω| ≤ K} ∩ {ω | |f ω| ≤ K}
      ∩ {ω | Q ω < 0}) = 0 := by
    intro K
    set S := {ω | m2 ω ≤ K} ∩ {ω | |m1 ω| ≤ K} ∩ {ω | |f ω| ≤ K} ∩ {ω | Q ω < 0} with hS_def
    have hSA : MeasurableSet[𝒜] S :=
      (((hm2A measurableSet_Iic).inter ((continuous_abs.measurable.comp hm1A) measurableSet_Iic)).inter
        ((continuous_abs.measurable.comp hf) measurableSet_Iic)).inter (hQA measurableSet_Iio)
    have hS : MeasurableSet S := h𝒜 _ hSA
    have hm2S : ∀ ω ∈ S, m2 ω ≤ K := fun ω hω => hω.1.1.1
    have hm1S : ∀ ω ∈ S, |m1 ω| ≤ K := fun ω hω => hω.1.1.2
    have hfS : ∀ ω ∈ S, |f ω| ≤ K := fun ω hω => hω.1.2
    have hQS : ∀ ω ∈ S, Q ω < 0 := fun ω hω => hω.2
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have bnd : ∀ ω ∈ S, ∀ i j : ℕ, |m1 ω ^ i * f ω ^ j| ≤ (K : ℝ) ^ (i + j) := by
      intro ω hω i j
      rw [abs_mul, abs_pow, abs_pow, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hm1S ω hω) i)
        (pow_le_pow_left₀ (abs_nonneg _) (hfS ω hω) j) (by positivity) (by positivity)
    have hpS : ∀ ω ∈ S, m2 ω + f ω ^ 2 ≤ K + K ^ 2 := fun ω hω => by
      have := bnd ω hω 0 2
      simp only [pow_zero, one_mul, zero_add] at this
      linarith [hm2S ω hω, le_abs_self (f ω ^ 2)]
    -- integrability on `S`
    have iM2 : IntegrableOn (fun ω => M ω ^ 2) S P :=
      CondLE.integrable_restrict (mΩ := mΩ) (CondEq.condLE (mΩ := mΩ) hmom.second)
        (hM.pow_const 2) (fun ω => sq_nonneg _) hSA hm2S
    have iε2 : IntegrableOn (fun ω => ε ω ^ 2) S P :=
      CondLE.integrable_restrict (mΩ := mΩ) hε2 (hε.pow_const 2) (fun ω => sq_nonneg _) hSA
        (K := σ2) (fun _ _ => le_rfl)
    have iMm : IntegrableOn (fun ω => M ω - m1 ω) S P := by
      have := (hmom.first K S hSA).1
      rwa [Set.inter_eq_left.2 (fun ω hω => hm2S ω hω)] at this
    have iMR : IntegrableOn (fun ω => M ω * (f ω + ε ω)) S P := by
      have := (hprice (K + K ^ 2) S hSA).1
      rwa [Set.inter_eq_left.2 (fun ω hω => hpS ω hω)] at this
    have iε : IntegrableOn ε S P := hεi.integrableOn
    have iw : IntegrableOn (fun ω => m1 ω ^ 2 * f ω ^ 2) S P :=
      integrableOn_bdd ((hm1m.pow_const 2).mul (hfm.pow_const 2)) hS (fun ω hω => bnd ω hω 2 2)
    have iQ : IntegrableOn Q S P := by
      refine integrableOn_bdd hQm hS (B := σ2 * (K + K ^ 2) + K ^ 4) fun ω hω => ?_
      have ha : |m1 ω ^ 2| ≤ (K : ℝ) ^ 2 := by simpa using bnd ω hω 2 0
      have hb : |m1 ω ^ 2 * f ω ^ 2| ≤ (K : ℝ) ^ 4 := by simpa using bnd ω hω 2 2
      have ha0 : 0 ≤ m1 ω ^ 2 := sq_nonneg _
      have hb0 : 0 ≤ m1 ω ^ 2 * f ω ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [abs_of_nonneg ha0] at ha
      rw [abs_of_nonneg hb0] at hb
      have h3 := hm2S ω hω
      have h4 := hmom.m2_nonneg ω
      have f1 : σ2 * m1 ω ^ 2 ≤ σ2 * K ^ 2 := mul_le_mul_of_nonneg_left ha hσ.le
      have f2 : 0 ≤ σ2 * m1 ω ^ 2 := mul_nonneg hσ.le ha0
      have f3 : σ2 * m2 ω ≤ σ2 * K := mul_le_mul_of_nonneg_left h3 hσ.le
      have f4 : 0 ≤ σ2 * m2 ω := mul_nonneg hσ.le h4
      have f5 : 0 ≤ σ2 * (K : ℝ) ^ 2 := by positivity
      have f6 : 0 ≤ (K : ℝ) ^ 4 := by positivity
      simp only [hQ]
      rw [abs_le, mul_sub]
      constructor <;> nlinarith
    have im2 : IntegrableOn m2 S P := integrableOn_bdd hm2m hS (B := K) fun ω hω => by
      rw [abs_of_nonneg (hmom.m2_nonneg ω)]; exact hm2S ω hω
    have iMm2 : IntegrableOn (fun ω => M ω ^ 2 - m2 ω) S P := iM2.sub im2
    -- the five mean-zero pieces
    have Z1 : ∫ ω in S, m1 ω * (M ω - m1 ω) ∂P = 0 :=
      CondMeanZeroLoc.setIntegral_mul_eq_zero (mΩ := mΩ) h𝒜 hmom.first hSA hm2S hm1A
        (integrableOn_bdd_mul' iMm hm1m hS (fun ω hω => by simpa using bnd ω hω 1 0))
    have Z2 : ∫ ω in S, (m1 ω * f ω) * (M ω * (f ω + ε ω)) ∂P = 0 :=
      CondMeanZeroLoc.setIntegral_mul_eq_zero (mΩ := mΩ) h𝒜 hprice hSA hpS (hm1A.mul hf)
        (integrableOn_bdd_mul' iMR (hm1m.mul hfm) hS (fun ω hω => by simpa using bnd ω hω 1 1))
    have Z3 : ∫ ω in S, (m1 ω * f ω ^ 2) * (M ω - m1 ω) ∂P = 0 :=
      CondMeanZeroLoc.setIntegral_mul_eq_zero (mΩ := mΩ) h𝒜 hmom.first hSA hm2S
        (hm1A.mul (hf.pow_const 2))
        (integrableOn_bdd_mul' iMm (hm1m.mul (hfm.pow_const 2)) hS
          (fun ω hω => by simpa using bnd ω hω 1 2))
    have Z4 : ∫ ω in S, (m1 ω ^ 2 * f ω) * ε ω ∂P = 0 :=
      CondMeanZeroLoc.setIntegral_mul_eq_zero (mΩ := mΩ) h𝒜 hεloc hSA (K := 0)
        (fun _ _ => le_rfl) ((hm1A.pow_const 2).mul hf)
        (integrableOn_bdd_mul' iε ((hm1m.pow_const 2).mul hfm) hS
          (fun ω hω => by simpa using bnd ω hω 2 1))
    have Z0 : ∫ ω in S, (1 : ℝ) * (M ω ^ 2 - m2 ω) ∂P = 0 :=
      CondEq.setIntegral_mul_sub_eq_zero (mΩ := mΩ) h𝒜 hmom.second (fun ω => sq_nonneg _)
        hmom.m2_nonneg hSA iM2 im2 measurable_const
        (iMm2.const_mul 1)
    -- `E[w ε² | 𝒜] ≤ σ² w`
    have iwε : IntegrableOn (fun ω => m1 ω ^ 2 * f ω ^ 2 * ε ω ^ 2) S P :=
      integrableOn_bdd_mul' iε2 ((hm1m.pow_const 2).mul (hfm.pow_const 2)) hS
        (fun ω hω => bnd ω hω 2 2)
    have I2 : ∫ ω in S, m1 ω ^ 2 * f ω ^ 2 * ε ω ^ 2 ∂P
        ≤ σ2 * ∫ ω in S, m1 ω ^ 2 * f ω ^ 2 ∂P := by
      have := CondLE.integral_mul_le (mΩ := mΩ) (P := P.restrict S) h𝒜
        (CondLE.restrict (mΩ := mΩ) h𝒜 hε2 hSA) (hε.pow_const 2) (fun ω => sq_nonneg _)
        ((hm1A.pow_const 2).mul (hf.pow_const 2))
        (fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _)) iw iwε
      rwa [max_eq_left hσ.le] at this
    -- the zero-mean remainder
    have j0 := setIntegral_const_mul_zero (σ2 ^ 2)
      (iMm2.const_mul 1) Z0
    have j1 := setIntegral_const_mul_zero (-2 * σ2 ^ 2) (integrableOn_bdd_mul' iMm hm1m hS
      (fun ω hω => by simpa using bnd ω hω 1 0)) Z1
    have j2 := setIntegral_const_mul_zero (2 * σ2) (integrableOn_bdd_mul' iMR (hm1m.mul hfm) hS
      (fun ω hω => by simpa using bnd ω hω 1 1)) Z2
    have j3 := setIntegral_const_mul_zero (-2 * σ2) (integrableOn_bdd_mul' iMm
      (hm1m.mul (hfm.pow_const 2)) hS (fun ω hω => by simpa using bnd ω hω 1 2)) Z3
    have j4 := setIntegral_const_mul_zero (-2 * σ2) (integrableOn_bdd_mul' iε
      ((hm1m.pow_const 2).mul hfm) hS (fun ω hω => by simpa using bnd ω hω 2 1)) Z4
    have a34 := setIntegral_add_zero j3.1 j4.1 j3.2 j4.2
    have a234 := setIntegral_add_zero j2.1 a34.1 j2.2 a34.2
    have a1234 := setIntegral_add_zero j1.1 a234.1 j1.2 a234.2
    have aR := setIntegral_add_zero j0.1 a1234.1 j0.2 a1234.2
    set Rz : Ω → ℝ := fun ω => σ2 ^ 2 * (1 * (M ω ^ 2 - m2 ω)) + (-2 * σ2 ^ 2 * (m1 ω * (M ω - m1 ω))
      + (2 * σ2 * ((m1 ω * f ω) * (M ω * (f ω + ε ω))) + (-2 * σ2 * ((m1 ω * f ω ^ 2)
        * (M ω - m1 ω)) + -2 * σ2 * ((m1 ω ^ 2 * f ω) * ε ω)))) with hRz
    have iRz : IntegrableOn Rz S P := aR.1
    have hRz0 : ∫ ω in S, Rz ω ∂P = 0 := aR.2
    have iσQ : IntegrableOn (fun ω => σ2 * Q ω) S P := iQ.const_mul σ2
    have iσw : IntegrableOn (fun ω => σ2 * (m1 ω ^ 2 * f ω ^ 2)) S P := iw.const_mul σ2
    have iW : IntegrableOn (fun ω => m1 ω ^ 2 * f ω ^ 2 * ε ω ^ 2 - σ2 * (m1 ω ^ 2 * f ω ^ 2))
        S P := iwε.sub iσw
    have iQW : IntegrableOn (fun ω => σ2 * Q ω
        + (m1 ω ^ 2 * f ω ^ 2 * ε ω ^ 2 - σ2 * (m1 ω ^ 2 * f ω ^ 2))) S P := iσQ.add iW
    have hid : ∀ ω, (σ2 * (M ω - m1 ω) + m1 ω * f ω * ε ω) ^ 2
        = (σ2 * Q ω + (m1 ω ^ 2 * f ω ^ 2 * ε ω ^ 2 - σ2 * (m1 ω ^ 2 * f ω ^ 2))) + Rz ω := by
      intro ω; simp only [hQ, hRz]; ring
    have hX : ∫ ω in S, (σ2 * (M ω - m1 ω) + m1 ω * f ω * ε ω) ^ 2 ∂P
        = σ2 * ∫ ω in S, Q ω ∂P + (∫ ω in S, m1 ω ^ 2 * f ω ^ 2 * ε ω ^ 2 ∂P
          - σ2 * ∫ ω in S, m1 ω ^ 2 * f ω ^ 2 ∂P) := by
      rw [integral_congr_ae (ae_of_all _ hid), integral_add iQW iRz, hRz0, add_zero,
        integral_add iσQ iW, integral_sub iwε iσw, integral_const_mul, integral_const_mul]
    have hX0 : 0 ≤ ∫ ω in S, (σ2 * (M ω - m1 ω) + m1 ω * f ω * ε ω) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    have hQ0 : 0 ≤ ∫ ω in S, Q ω ∂P :=
      le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hσ
    by_contra hne
    have iQn : IntegrableOn (fun ω => -Q ω) S P := iQ.neg
    have hpos : 0 < ∫ ω in S, -Q ω ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω =>
          show (0 : ℝ) ≤ -Q ω by linarith [hQS ω hω])) iQn]
      have : Function.support (fun ω => -Q ω) ∩ S = S := Set.inter_eq_right.2 fun ω hω => by
        simp only [Function.mem_support]; linarith [hQS ω hω]
      rw [this]; exact pos_iff_ne_zero.2 hne
    rw [integral_neg] at hpos
    linarith
  have hnull : P {ω | Q ω < 0} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null key)
    obtain ⟨K, hK⟩ := exists_nat_ge (max (m2 ω) (max |m1 ω| |f ω|))
    exact Set.mem_iUnion.2 ⟨K, ⟨⟨⟨(le_max_left _ _).trans hK,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hK⟩,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hK⟩, hω⟩⟩
  have hae : ∀ᵐ ω ∂P, 0 ≤ Q ω := by
    rw [ae_iff]; simpa only [not_le] using hnull
  filter_upwards [hae] with ω hω
  simp only [hQ] at hω; linarith

/-- Integrated form: `E[Var M̃/(E M̃)²] ≥ E[f²]/σ²`. -/
theorem hjLHS_ge [IsFiniteMeasure P] (h𝒜 : 𝒜 ≤ mΩ)
    {f ε M m1 m2 : Ω → ℝ} {σ2 : ℝ} (hσ : 0 < σ2)
    (hf : Measurable[𝒜] f) (hε : Measurable ε) (hεi : Integrable ε P)
    (hε0 : ∀ A, MeasurableSet[𝒜] A → ∫ ω in A, ε ω ∂P = 0)
    (hε2 : CondLE P 𝒜 (fun ω => ε ω ^ 2) (fun _ => σ2))
    (hM : Measurable M) (hmom : SdfMoments P 𝒜 M m1 m2)
    (hprice : CondMeanZeroLoc P 𝒜 (fun ω => M ω * (f ω + ε ω)) (fun ω => m2 ω + f ω ^ 2))
    {μf : ℝ} (hf2 : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P = ENNReal.ofReal μf) :
    ENNReal.ofReal (μf / σ2) ≤ hjLHS P m1 m2 := by
  have hcs := hj_condCS h𝒜 hσ hf hε hεi hε0 hε2 hM hmom hprice
  calc ENNReal.ofReal (μf / σ2)
      = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) * ENNReal.ofReal σ2⁻¹ ∂P := by
        rw [lintegral_mul_const _ ((hf.mono h𝒜 le_rfl).pow_const 2).ennreal_ofReal, hf2,
          ← ENNReal.ofReal_mul' (inv_nonneg.2 hσ.le), div_eq_mul_inv]
    _ ≤ hjLHS P m1 m2 := by
        unfold hjLHS
        refine lintegral_mono_ae ?_
        filter_upwards [hcs, hmom.m1_ne] with ω h1 h2
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hm : 0 < m1 ω ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h2))
        rw [← div_eq_mul_inv, div_le_div_iff₀ hσ hm]
        nlinarith [h1]

end HJCore

section HJAsymptotic
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
/-- `x_T = 1 − (MSE_OOS/(1 + 𝓛̂))/D` when `D ≠ 0`. -/
lemma Sample.RLB_eq_of_D_ne {T m : ℕ} (x : Sample T m) (hD : x.D ≠ 0) :
    x.RLB = 1 - x.mse / (1 + x.Lhat) / x.D := by
  have hL : 1 + x.Lhat ≠ 0 := by linarith [x.Lhat_nonneg]
  unfold Sample.RLB Sample.R2
  field_simp
  ring

omit mΩ in
/-- `D − (μ_f + σ_ε²) = (E_OOS[f²] − μ_f) + 2E_OOS[fε] + (E_OOS[ε²] − b) + (b − σ_ε²)`. -/
lemma Experiment.D_sub_eq (E : Experiment Ω) (μf σ2 : ℝ) (ω : Ω) :
    (E.sample ω).D - (μf + σ2) = ((E.sample ω).a - μf)
      + ∑ t : Fin E.m, E.eps (E.T + t + 1) ω * (2 * (E.sample ω).fO t / E.m)
      + (avgO (fun t => (E.sample ω).eO t ^ 2) - E.b ω) + (E.b ω - σ2) := by
  have heO : ∀ t : Fin E.m, E.eps (E.T + t + 1) ω = (E.sample ω).eO t := fun _ => rfl
  simp only [heO]
  have hs : ∑ t, ((E.sample ω).fO t + (E.sample ω).eO t) ^ 2 = ∑ t, (E.sample ω).fO t ^ 2
      + 2 * ∑ t, (E.sample ω).fO t * (E.sample ω).eO t + ∑ t, (E.sample ω).eO t ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : ∑ t, (E.sample ω).eO t * (2 * (E.sample ω).fO t / E.m)
      = 2 * (∑ t, (E.sample ω).fO t * (E.sample ω).eO t) / E.m := by
    simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [Sample.D, Sample.yO, Pi.add_apply, avgO, Sample.a]
  rw [hs, h2]
  ring

/-- Asymptotic side of Proposition 2 (from (25)): `μ_f ≥ 0` and
`P(x_T > R*² + η) → 0` for every `η > 0`, with `R*² = μ_f/(μ_f + σ_ε²)`. -/
theorem hj_asymptotic [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hratio : BigO1 (fun n => ((E n).T : ℝ) / (E n).m))
    (hA : ∀ n, Ass1 P (E n) (C n) sigLow sigEps) (hC : BigOP P C)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (htrA : LittleOP P (fun n ω => (((E n).sample ω).A * ((E n).sample ω).A).trace))
    (μf : ℝ) (ha : LittleOP P (fun n ω => ((E n).sample ω).a - μf)) :
    0 ≤ μf ∧ ∀ η : ℝ, 0 < η → Tendsto
      (fun n => P {ω | μf / (μf + sigEps) + η < ((E n).sample ω).RLB}) atTop (𝓝 0) := by
  have hσ : 0 < sigEps := (hA 0).sigEps_pos
  have hH : ∀ n, AssHet P (E n) (C n) sigLow := fun n => (hA n).toAssHet
  have ha0 : ∀ n ω, 0 ≤ ((E n).sample ω).a := fun n ω =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  -- `μ_f ≥ 0`
  have hμ : 0 ≤ μf := by
    by_contra hneg
    push Not at hneg
    have h1 := ha (-μf) (by linarith)
    have h2 : (fun n => P {ω | -μf ≤ |((E n).sample ω).a - μf|}) = fun _ => 1 := by
      funext n
      rw [show {ω | -μf ≤ |((E n).sample ω).a - μf|} = Set.univ from
        Set.eq_univ_of_forall fun ω => by
          show -μf ≤ |((E n).sample ω).a - μf|
          linarith [le_abs_self (((E n).sample ω).a - μf), ha0 n ω], measure_univ]
    rw [h2] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  refine ⟨hμ, fun η hη => ?_⟩
  have hminv : LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hsqC : BigOP P (fun n ω => √(C n ω)) := hC.sqrt
  have haB : BigOP P (fun n ω => ((E n).sample ω).a) := by
    have := ha.bigOP.add (BigOP.of_bigO1 (P := P) (a := fun _ => μf) ⟨|μf|, by simp⟩)
    convert this using 2 with n
    ext ω
    simp
  -- `E_OOS[ε²] − b = o_p(1)`
  have hinvsum : ∀ n, ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2 = ((E n).m : ℝ)⁻¹ := fun n => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne ((E n).m : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hnoise : LittleOP P (fun n ω => avgO (fun t => ((E n).sample ω).eO t ^ 2) - (E n).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
      (fun n => RobustPieces.meas_noise (hH n)) (fun n => (hH n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hH n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    simp only [Pi.mul_apply]
    rw [hinvsum n, mul_comm]
  -- `b − σ_ε² = o_p(1)`
  have hbvol : LittleOP P (fun n ω => (E n).b ω - sigEps) := by
    have h0 : LittleOP P (fun n ω => RobustPieces.bvol (E n) sigEps ω) := by
      refine LittleOP.of_condLE_sq (fun n => (hH n).H_le)
        (fun n => Finset.measurable_sum _ fun t _ =>
          measurable_const.mul (((hH n).meas_sig2 _).sub_const _))
        (fun n => ((hmix n).C'_meas.max measurable_const).mul measurable_const)
        (fun n => (hmix n).condLE_sum_fin (hH n) (E n).T Finset.univ
          (fun _ _ => ((E n).m : ℝ)⁻¹) (fun _ _ => measurable_const))
        (LittleOP.of_abs_le (hminv.mul_bigOP hC'.abs) fun n ω => ?_)
      simp only [Pi.mul_apply]
      rw [hinvsum n, abs_of_nonneg (mul_nonneg (le_max_right _ _) (inv_nonneg.2 (Nat.cast_nonneg _))),
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (abs_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
        (inv_nonneg.2 (Nat.cast_nonneg _))
    refine h0.congr_eventually ?_
    filter_upwards [hm.eventually_ge_atTop 1] with n hn ω
    exact RobustPieces.bvol_eq sigEps (by omega) ω
  -- `2 E_OOS[f ε] = o_p(1)`, by (B.7) with weights `2 f_{T+t}/m`
  set Y : (n : ℕ) → Fin (E n).m → Ω → ℝ := fun n t ω =>
    2 * ((E n).sample ω).fO t / (E n).m with hY_def
  have hYm : ∀ n t, Measurable[(E n).H] (Y n t) := fun n t =>
    (((hA n).f_meas ((E n).T + t)).const_mul 2).div_const _
  have hcross : LittleOP P (fun n ω =>
      ∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω * Y n t ω) := by
    refine LittleOP.of_condLE_sq (m := fun n => (E n).H)
      (V := fun n ω => √(C n ω) * ∑ t : Fin (E n).m, √(Y n t ω ^ 4)) (fun n => (hA n).H_le)
      (fun n => ?_) (fun n => ?_) (fun n => ?_) ?_
    · exact Finset.measurable_sum _ fun t _ => ((hA n).eps_meas _).mul
        (((hYm n t).mono (hA n).H_le le_rfl))
    · exact ((hH n).C_meas.sqrt).mul (Finset.measurable_sum _ fun t _ =>
        ((hYm n t).pow_const 4).sqrt)
    · exact (hH n).garch_cs_fin (E n).T Finset.univ (Y n) (fun t ω => Y n t ω ^ 4)
        (fun t _ => (hYm n t).mono ((E n).H_le_G _) le_rfl) (fun t _ => (hYm n t).pow_const 4)
        (fun t _ => fun A _ => le_rfl)
    · refine LittleOP.of_abs_le (((hminv.mul_bigOP hsqC).mul_bigOP haB).const_mul 4)
        fun n ω => le_of_eq ?_
      congr 1
      simp only [Pi.mul_apply, sqrt_pow_four, hY_def, Sample.a, avgO, Finset.mul_sum,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
  have hD : LittleOP P (fun n ω => ((E n).sample ω).D - (μf + sigEps)) := by
    refine (((ha.add hcross).add hnoise).add hbvol).congr_eventually
      (Eventually.of_forall fun n ω => ?_)
    simp only [Pi.add_apply, hY_def]
    exact ((E n).D_sub_eq μf sigEps ω).symm
  have hU := (paper_llg1_case_a E C C' sigLow sigEps hm hratio hA hC hmix hC' htrA).1
  -- the margin `d`
  set S0 := μf + sigEps with hS0
  have hS0pos : 0 < S0 := by linarith
  set d := min (sigEps / 2) (η * S0 / 2) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by positivity)
  have hd1 : d ≤ sigEps / 2 := min_le_left _ _
  have hd2 : d ≤ η * S0 / 2 := min_le_right _ _
  have hsum := (hU d hd0).add (hD d hd0)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hU1, hD1⟩ := hcon
  set x := (E n).sample ω
  have hDlt := (abs_lt.1 hD1)
  have hDpos : 0 < x.D := by linarith
  rw [x.RLB_eq_of_D_ne hDpos.ne'] at hω
  set U := x.mse / (1 + x.Lhat)
  set c := sigEps / S0 - η with hc
  have h1 : U / x.D < c := by
    have : μf / S0 = 1 - sigEps / S0 := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hS0pos.ne', hS0]
    rw [hc]; linarith
  rw [div_lt_iff₀ hDpos] at h1
  have hcS : c * S0 = sigEps - η * S0 := by rw [hc, sub_mul, div_mul_cancel₀ _ hS0pos.ne']
  have hc1 : c ≤ 1 := by
    have : sigEps / S0 ≤ 1 := (div_le_one hS0pos).2 (by linarith)
    linarith
  rcases le_or_gt 0 c with hc0 | hc0
  · have h3 : c * x.D ≤ c * (S0 + d) := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h4 : c * d ≤ d := mul_le_of_le_one_left hd0.le hc1
    have h5 : c * (S0 + d) = c * S0 + c * d := by ring
    linarith
  · have : c * x.D < 0 := mul_neg_of_neg_of_pos hc0 hDpos
    linarith

/-- From `lhs ≥ μ_f/σ_ε² = φ(R*²)` and `P(x_T > R*² + η) → 0` to `HJBoundInProb`: `φ` is
increasing and continuous on `(−∞, 1)` and `R*² < 1`. -/
theorem hjBound_of_asymptotic {E : ℕ → Experiment Ω} {lhs : ℝ≥0∞} {μf σ2 : ℝ}
    (hμ : 0 ≤ μf) (hσ : 0 < σ2) (hL : ENNReal.ofReal (μf / σ2) ≤ lhs)
    (hasym : ∀ η : ℝ, 0 < η → Tendsto
      (fun n => P {ω | μf / (μf + σ2) + η < ((E n).sample ω).RLB}) atTop (𝓝 0)) :
    HJBoundInProb P E lhs := by
  intro δ hδ
  by_cases htop : lhs = ⊤
  · have : ∀ n, P {ω | (lhs : EReal) + (δ : EReal) < hjPhi ((E n).sample ω).RLB} = 0 := by
      intro n
      rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe]
      simp
    simp only [this]
    exact tendsto_const_nhds
  set L := lhs.toReal with hLdef
  have hLe : (lhs : EReal) = (L : EReal) := (EReal.coe_ennreal_toReal htop).symm
  have hLge : μf / σ2 ≤ L := (ENNReal.ofReal_le_iff_le_toReal htop).1 hL
  set S0 := μf + σ2 with hS0
  have hS0pos : 0 < S0 := by linarith
  set x0 := μf / S0 with hx0
  set v := 1 - x0 with hv
  have hS0ne := hS0pos.ne'
  have hσne := hσ.ne'
  have hv_eq : v = σ2 / S0 := by
    rw [hv, hx0, eq_div_iff hS0ne, sub_mul, div_mul_cancel₀ _ hS0ne, one_mul, hS0]; ring
  have hvpos : 0 < v := by rw [hv_eq]; positivity
  have hphi0 : x0 / v = μf / σ2 := by rw [hv_eq, hx0]; field_simp
  set η := min (v / 2) (δ * v ^ 2 / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : η ≤ v / 2 := min_le_left _ _
  have hη2 : η ≤ δ * v ^ 2 / 4 := min_le_right _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hasym η hη0)
    (fun n => zero_le) (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hx
  push Not at hx
  set x := ((E n).sample ω).RLB
  have hx1 : x < 1 := by linarith
  have hphi : hjPhi x = ((x / (1 - x) : ℝ) : EReal) := by simp [hjPhi, hx1]
  rw [hLe, hphi, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hω
  have hu : v / 2 ≤ 1 - x := by linarith
  have hupos : 0 < 1 - x := by linarith
  have key : x / (1 - x) ≤ x0 / v + δ / 2 := by
    rw [div_add' _ _ _ hvpos.ne', div_le_div_iff₀ hupos hvpos]
    have h1 : δ / 2 * v * (v / 2) ≤ δ / 2 * v * (1 - x) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have e1 : x * v = x - x * x0 := by rw [hv]; ring
    have e2 : (x0 + δ / 2 * v) * (1 - x) = x0 - x0 * x + δ / 2 * v * (1 - x) := by ring
    have e3 : δ * v ^ 2 / 4 = δ / 2 * v * (v / 2) := by ring
    nlinarith [e1, e2, e3, h1, hx, hη2]
  linarith

end HJAsymptotic

section ParamLearning

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Proposition 2 ("LLG for HJ Bounds"): the bound (43), from (42) and (25). Hypotheses:
* the econometrician's experiments `E n` satisfy the hypotheses of `paper_llg1_case_a`
  (Assumption 1, Assumption 3, `T_OOS → ∞`, `T/T_OOS = O(1)`), and `E_OOS[f²] →_p μ_f`;
* the reference process `E₀` satisfies Assumption 1 with constant conditional variance
  `σ²_{s+1} = σ_ε²` (the same `σ_ε²`), and `E[f_s²] = μ_f` for every `s`;
* at the reference date `t`, `M̃` is an SDF: conditional moments given `𝒢_t` as in
  `SdfMoments`, and `E_t[M̃ R_{t+1}] = 0` with `R_{t+1} = f_t + ε_{t+1}` (localized on the
  `𝒢_t`-events `{m2 + f_t² ≤ M}`, on which `M̃ R_{t+1}` is integrable).
Conclusion: `E[Var_t M̃/(E_t M̃)²] ≥ lim sup (R²_OOS + 𝓛̂)/(1 − R²_OOS)` in the sense of
`HJBoundInProb`.

Constant conditional variance is assumed for `E₀`, where the Cauchy–Schwarz step uses
it; for the experiments `E n` Lean assumes `VolMixing` instead, which it implies (with
`C' = 0`). `T → ∞` is not assumed, as in `paper_llg1_case_a`. -/
theorem paper_param_learning [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hratio : BigO1 (fun n => ((E n).T : ℝ) / (E n).m))
    (hA : ∀ n, Ass1 P (E n) (C n) sigLow sigEps) (hC : BigOP P C)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (htrA : LittleOP P (fun n ω => (((E n).sample ω).A * ((E n).sample ω).A).trace))
    (μf : ℝ) (ha : LittleOP P (fun n ω => ((E n).sample ω).a - μf))
    (E₀ : Experiment Ω) (C₀ : Ω → ℝ) (sigLow₀ : ℝ)
    (hA₀ : Ass1 P E₀ C₀ sigLow₀ sigEps)
    (hconst : ∀ s ω, E₀.sig2 (s + 1) ω = sigEps)
    (hf2 : ∀ s, ∫⁻ ω, ENNReal.ofReal (E₀.f s ω ^ 2) ∂P = ENNReal.ofReal μf)
    (t : ℕ) (M m1 m2 : Ω → ℝ) (hM : Measurable M)
    (hmom : SdfMoments P (E₀.G t) M m1 m2)
    (hprice : CondMeanZeroLoc P (E₀.G t) (fun ω => M ω * (E₀.f t ω + E₀.eps (t + 1) ω))
      (fun ω => m2 ω + E₀.f t ω ^ 2)) :
    HJBoundInProb P E (hjLHS P m1 m2) := by
  obtain ⟨-, hεi, hε0, hε2⟩ := hj_eps_facts hA₀ hconst t
  have hL := hjLHS_ge (hA₀.toAssHet.G_le t) hA₀.sigEps_pos
    ((hA₀.f_meas t).mono (E₀.H_le_G t) le_rfl) (hA₀.eps_meas _) hεi hε0 hε2 hM hmom hprice
    (hf2 t)
  obtain ⟨hμ, hasym⟩ := hj_asymptotic E C C' sigLow sigEps hm hratio hA hC hmix hC' htrA μf ha
  exact hjBound_of_asymptotic hμ hA₀.sigEps_pos hL hasym

end ParamLearning

section Disintegration
variable {Ω : Type} {m0 : MeasurableSpace Ω} [m𝒜 : MeasurableSpace Ω]

theorem lintegral_condLaw (h𝒜 : m𝒜 ≤ m0) {P : @Measure Ω m0} [@IsFiniteMeasure Ω m0 P]
    {R : Ω → ℝ} (hR : Measurable[m0] R)
    (ν : Ω → Measure ℝ) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ B, MeasurableSet B → Measurable (fun ω => ν ω B))
    (hν_law : ∀ B, MeasurableSet B → ∀ S, MeasurableSet S →
      P (S ∩ R ⁻¹' B) = ∫⁻ ω in S, ν ω B ∂P)
    {H : Ω × ℝ → ℝ≥0∞} (hH : Measurable H) {S : Set Ω} (hS : MeasurableSet S) :
    ∫⁻ ω in S, H (ω, R ω) ∂P = ∫⁻ ω in S, ∫⁻ r, H (ω, r) ∂(ν ω) ∂P := by
  let κ : Kernel Ω ℝ := ⟨ν, Measure.measurable_of_measurable_coe _ hν_meas⟩
  have : IsMarkovKernel κ := ⟨fun ω => hν_prob ω⟩
  have hid : @Measurable Ω Ω m0 m𝒜 id := (@measurable_id Ω m𝒜).mono h𝒜 le_rfl
  have hg : @Measurable Ω (Ω × ℝ) m0 _ (fun ω => (ω, R ω)) := hid.prodMk hR
  have hS0 : MeasurableSet[m0] S := h𝒜 _ hS
  have hfin : IsFiniteMeasure (@Measure.map Ω (Ω × ℝ) m0 _ (fun ω => (ω, R ω)) (P.restrict S)) :=
    Measure.isFiniteMeasure_map (m := m0) (P.restrict S) (fun ω => (ω, R ω))
  have hrect : ∀ s t, MeasurableSet s → MeasurableSet t →
      @Measure.map Ω (Ω × ℝ) m0 _ (fun ω => (ω, R ω)) (P.restrict S) (s ×ˢ t)
        = (((P.restrict S).trim h𝒜) ⊗ₘ κ) (s ×ˢ t) := by
    intro s t hs ht
    rw [@Measure.map_apply Ω (Ω × ℝ) m0 _ _ _ hg _ (hs.prod ht),
      Measure.compProd_apply_prod hs ht, restrict_trim h𝒜 _ hs]
    change _ = ∫⁻ a, ν a t ∂(((P.restrict S).restrict s).trim h𝒜)
    rw [lintegral_trim h𝒜 (hν_meas t ht), Measure.restrict_restrict (h𝒜 _ hs),
      Measure.restrict_apply (hg (hs.prod ht))]
    have : (fun ω => (ω, R ω)) ⁻¹' (s ×ˢ t) ∩ S = (s ∩ S) ∩ R ⁻¹' t := by
      ext ω; simp [and_comm, and_assoc]
    rw [this]
    exact hν_law t ht _ (hs.inter hS)
  have hmeq : @Measure.map Ω (Ω × ℝ) m0 _ (fun ω => (ω, R ω)) (P.restrict S)
      = ((P.restrict S).trim h𝒜) ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro - ⟨s, hs, t, ht, rfl⟩
      exact hrect s t hs ht
    · rw [← Set.univ_prod_univ]
      exact hrect _ _ MeasurableSet.univ MeasurableSet.univ
  calc ∫⁻ ω in S, H (ω, R ω) ∂P
      = ∫⁻ p, H p ∂(@Measure.map Ω (Ω × ℝ) m0 _ (fun ω => (ω, R ω)) (P.restrict S)) :=
        (@lintegral_map Ω (Ω × ℝ) m0 _ _ _ _ hH hg).symm
    _ = ∫⁻ ω, ∫⁻ r, H (ω, r) ∂(κ ω) ∂((P.restrict S).trim h𝒜) := by
        rw [hmeq, Measure.lintegral_compProd hH]
    _ = ∫⁻ ω in S, ∫⁻ r, H (ω, r) ∂(ν ω) ∂P :=
        lintegral_trim h𝒜 hH.lintegral_kernel_prod_right'

end Disintegration

section Gap

-- `F` and `𝒜` are declared before `mΩ`, so that instance search picks the ambient `mΩ`.
variable {Ω : Type} {F 𝒜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Proposition 3, in the general form stated in its proof: the bound (46) for the agent's
SDF (45). Same experiments and reference process as `paper_param_learning`, at the agent's
date `t` (the paper's `T`), with `R = R_{t+1} = f_t + ε_{t+1}`.

Conditioning σ-field. A σ-field `𝒜` with `ℱ_T ⊆ 𝒜 ⊆ 𝒢_T` is fixed: `ν_*` is the
`𝒜`-conditional law of `R`, and `E_T`, `Var_T` are conditional on `𝒜`. The statement in the
main text is the case `𝒜 = ℱ_T ∨ σ(y_1, …, y_T)`, which contains the agent's data; `𝒜` need
not contain past returns (`𝒜 = ℱ_T` is allowed, with an `ℱ_T`-measurable posterior). Lean has
no signal object, so `ℱ_T` enters as a σ-field `F` for which `f_T` is measurable
(`f_T = f(S_T)` is `ℱ_T`-measurable). Lean requires only that `f_T` be `F`-measurable and that
`ν_*`, `ℓ_T` and `g` be `𝒜`-measurable.

Objects:
* `ν_*` (`νs`): probability kernel, `𝒜`-measurable, with `P(S ∩ {R ∈ B}) = ∫_S ν_*(B) dP` for
  `S ∈ 𝒜` and Borel `B` (the `𝒜`-conditional law of `R`);
* `ν_T` (`νT`): the agent's posterior predictive, a family of probability measures with
  `ν_T ≪ ν_*` a.s.; its measurability in `ω` is not used (`ν_T` enters only through `ℓ_T` and
  the subjective pricing condition). The paper's densities `ν(R) dR` are not required;
* `ℓ_T = dν_T/dν_*` (`ℓ`): a jointly `𝒜 ⊗ ℬ`-measurable version of `Measure.rnDeriv`
  (`Measure.rnDeriv` is chosen measure by measure and need not be jointly measurable; a jointly
  measurable version exists, e.g. `Kernel.rnDeriv`);
* `g(ω, r)` (`g`): the agent's `E[I_{T+1} | R_{T+1} = r]`, jointly `𝒜 ⊗ ℬ`-measurable, with the
  subjective pricing condition `∫ ν_T(dr) g(r) r = 0` a.s. (`g(r) r` integrable under `ν_T`);
* `M̃ = ℓ_T(R) g(R)` (45), with conditional moments given `𝒜` as in `SdfMoments`.
Objective pricing `E_T[M̃ R] = 0` is not assumed. Conclusions:
* `M̃` is an objective SDF for `R`: `E[M̃ R | 𝒜] = 0`, localized on the `𝒜`-events
  `{m2 + f_t² ≤ M}` (`CondMeanZeroLoc`, as the pricing hypothesis of `paper_param_learning`);
* `E[Var_T(ℓ_T g)/(E_T ℓ_T g)²] ≥ lim sup (R²_OOS + 𝓛̂)/(1 − R²_OOS)` in the sense of
  `HJBoundInProb`. -/
theorem paper_gap [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hratio : BigO1 (fun n => ((E n).T : ℝ) / (E n).m))
    (hA : ∀ n, Ass1 P (E n) (C n) sigLow sigEps) (hC : BigOP P C)
    (hmix : ∀ n, VolMixing P (E n) (C n) (C' n) sigEps) (hC' : BigOP P C')
    (htrA : LittleOP P (fun n ω => (((E n).sample ω).A * ((E n).sample ω).A).trace))
    (μf : ℝ) (ha : LittleOP P (fun n ω => ((E n).sample ω).a - μf))
    (E₀ : Experiment Ω) (C₀ : Ω → ℝ) (sigLow₀ : ℝ)
    (hA₀ : Ass1 P E₀ C₀ sigLow₀ sigEps)
    (hconst : ∀ s ω, E₀.sig2 (s + 1) ω = sigEps)
    (hf2 : ∀ s, ∫⁻ ω, ENNReal.ofReal (E₀.f s ω ^ 2) ∂P = ENNReal.ofReal μf)
    (t : ℕ)
    -- the conditioning σ-field `ℱ_T ⊆ 𝒜 ⊆ 𝒢_T`
    (hfF : Measurable[F] (E₀.f t)) (hF𝒜 : F ≤ 𝒜)
    (h𝒜G : 𝒜 ≤ E₀.G t)
    -- `ν_*`: the `𝒜`-conditional law of `R_{t+1}`
    (νs : Ω → Measure ℝ) (hνs_prob : ∀ ω, IsProbabilityMeasure (νs ω))
    (hνs_meas : ∀ B, MeasurableSet B → Measurable[𝒜] (fun ω => νs ω B))
    (hνs_law : ∀ B, MeasurableSet B → ∀ S, MeasurableSet[𝒜] S →
      P (S ∩ (fun ω => E₀.f t ω + E₀.eps (t + 1) ω) ⁻¹' B) = ∫⁻ ω in S, νs ω B ∂P)
    -- `ν_T`: the agent's posterior predictive, `ν_T ≪ ν_*`
    (νT : Ω → Measure ℝ) (hνT_prob : ∀ ω, IsProbabilityMeasure (νT ω))
    (hac : ∀ᵐ ω ∂P, νT ω ≪ νs ω)
    -- `ℓ_T = dν_T/dν_*` (a jointly measurable version) and `g = E[I_{T+1} | R_{T+1}]`
    (ℓ g : Ω → ℝ → ℝ)
    (hℓ_meas : Measurable[𝒜.prod (inferInstance : MeasurableSpace ℝ)] (Function.uncurry ℓ))
    (hℓ_nonneg : ∀ ω r, 0 ≤ ℓ ω r)
    (hℓ : ∀ᵐ ω ∂P, ∀ᵐ r ∂(νs ω), ENNReal.ofReal (ℓ ω r) = (νT ω).rnDeriv (νs ω) r)
    (hg_meas : Measurable[𝒜.prod (inferInstance : MeasurableSpace ℝ)] (Function.uncurry g))
    (hgprice : ∀ᵐ ω ∂P, Integrable (fun r => g ω r * r) (νT ω) ∧
      ∫ r, g ω r * r ∂(νT ω) = 0)
    -- conditional moments of `M̃ = ℓ_T(R) g(R)` given `𝒜`
    (m1 m2 : Ω → ℝ)
    (hmom : SdfMoments P 𝒜
      (fun ω => ℓ ω (E₀.f t ω + E₀.eps (t + 1) ω) * g ω (E₀.f t ω + E₀.eps (t + 1) ω))
      m1 m2) :
    CondMeanZeroLoc P 𝒜
      (fun ω => ℓ ω (E₀.f t ω + E₀.eps (t + 1) ω) * g ω (E₀.f t ω + E₀.eps (t + 1) ω)
        * (E₀.f t ω + E₀.eps (t + 1) ω))
      (fun ω => m2 ω + E₀.f t ω ^ 2) ∧
    HJBoundInProb P E (hjLHS P m1 m2) := by
  have hσ : 0 < sigEps := hA₀.sigEps_pos
  have hH₀ := hA₀.toAssHet
  have hGle : E₀.G t ≤ mΩ := hH₀.G_le t
  have h𝒜le : 𝒜 ≤ mΩ := h𝒜G.trans hGle
  have hf𝒜 : Measurable[𝒜] (E₀.f t) := hfF.mono hF𝒜 le_rfl
  have hfm : Measurable (E₀.f t) := hH₀.meas_H (hA₀.f_meas t)
  have hε : Measurable (E₀.eps (t + 1)) := hA₀.eps_meas _
  set R : Ω → ℝ := fun ω => E₀.f t ω + E₀.eps (t + 1) ω with hR_def
  have hRm : Measurable R := hfm.add hε
  have hpair : Measurable[mΩ, 𝒜.prod (inferInstance : MeasurableSpace ℝ)] (fun ω => (ω, R ω)) :=
    ((@measurable_id Ω 𝒜).mono h𝒜le le_rfl).prodMk hRm
  set Mt : Ω → ℝ := fun ω => ℓ ω (R ω) * g ω (R ω) with hMt_def
  have hMt : Measurable Mt := (hℓ_meas.comp hpair).mul (hg_meas.comp hpair)
  obtain ⟨hε2i, hεi, hε0G, hε2G⟩ := hj_eps_facts hA₀ hconst t
  have hε0 : ∀ A, MeasurableSet[𝒜] A → ∫ ω in A, E₀.eps (t + 1) ω ∂P = 0 :=
    fun A hA => hε0G A (h𝒜G A hA)
  have hε2 : CondLE P 𝒜 (fun ω => E₀.eps (t + 1) ω ^ 2) (fun _ => sigEps) :=
    CondLE.of_le (mΩ := mΩ) h𝒜G hε2G
  -- `R ∈ L²`
  have hR2 : Integrable (fun ω => R ω ^ 2) P := by
    have hf2i : Integrable (fun ω => E₀.f t ω ^ 2) P := by
      refine ⟨(hfm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)).2 ?_⟩
      rw [hf2 t]; exact ENNReal.ofReal_lt_top
    refine ((hf2i.const_mul 2).add (hε2i.const_mul 2)).mono' (hRm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have h2 : (E₀.f t ω + E₀.eps (t + 1) ω) ^ 2 ≤ 2 * E₀.f t ω ^ 2 + 2 * E₀.eps (t + 1) ω ^ 2 := by
      nlinarith [sq_nonneg (E₀.f t ω - E₀.eps (t + 1) ω)]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2
  -- objective pricing: change of measure and disintegration of the `𝒜`-conditional law
  have hprice : CondMeanZeroLoc P 𝒜 (fun ω => Mt ω * R ω) (fun ω => m2 ω + E₀.f t ω ^ 2) := by
    intro K A hA
    set S := A ∩ {ω | m2 ω + E₀.f t ω ^ 2 ≤ K} with hS_def
    have hSA : MeasurableSet[𝒜] S :=
      hA.inter ((hmom.m2_meas.add (hf𝒜.pow_const 2)) measurableSet_Iic)
    have iM2 : Integrable (fun ω => Mt ω ^ 2) (P.restrict S) :=
      CondLE.integrable_restrict (mΩ := mΩ) (CondEq.condLE (mΩ := mΩ) hmom.second)
        (hMt.pow_const 2) (fun _ => sq_nonneg _) hSA (K := K)
        (fun ω hω => by
          have h : m2 ω + E₀.f t ω ^ 2 ≤ K := hω.2
          nlinarith [sq_nonneg (E₀.f t ω)])
    have hint : Integrable (fun ω => Mt ω * R ω) (P.restrict S) :=
      ((memLp_two_iff_integrable_sq hMt.aestronglyMeasurable).2 iM2).integrable_mul
        ((memLp_two_iff_integrable_sq hRm.aestronglyMeasurable).2 hR2.restrict)
    refine ⟨hint, ?_⟩
    have hh : Measurable[𝒜.prod (inferInstance : MeasurableSpace ℝ)]
        (fun p : Ω × ℝ => ℓ p.1 p.2 * g p.1 p.2 * p.2) :=
      (hℓ_meas.mul hg_meas).mul measurable_snd
    have d1 := lintegral_condLaw (m𝒜 := 𝒜) (m0 := mΩ) h𝒜le hRm νs hνs_prob hνs_meas hνs_law
      hh.ennreal_ofReal hSA
    have d2 := lintegral_condLaw (m𝒜 := 𝒜) (m0 := mΩ) h𝒜le hRm νs hνs_prob hνs_meas hνs_law
      hh.neg.ennreal_ofReal hSA
    have hpt : ∀ᵐ ω ∂P, ∫⁻ r, ENNReal.ofReal (ℓ ω r * g ω r * r) ∂(νs ω)
        = ∫⁻ r, ENNReal.ofReal (-(ℓ ω r * g ω r * r)) ∂(νs ω) := by
      filter_upwards [hac, hℓ, hgprice] with ω hac' hℓ' hgp
      obtain ⟨hgi, hg0⟩ := hgp
      have hgm : Measurable fun r => g ω r * r :=
        (Measurable.of_uncurry_left (f := g) hg_meas).mul measurable_id
      have cm : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
          ∫⁻ r, ENNReal.ofReal (ℓ ω r) * φ r ∂(νs ω) = ∫⁻ r, φ r ∂(νT ω) := fun φ hφ => by
        rw [← lintegral_rnDeriv_mul hac' hφ.aemeasurable]
        exact lintegral_congr_ae (hℓ'.mono fun r hr => by simp only [hr])
      have e1 : ∫⁻ r, ENNReal.ofReal (ℓ ω r * g ω r * r) ∂(νs ω)
          = ∫⁻ r, ENNReal.ofReal (g ω r * r) ∂(νT ω) := by
        rw [← cm _ hgm.ennreal_ofReal]
        exact lintegral_congr fun r => by rw [mul_assoc, ENNReal.ofReal_mul (hℓ_nonneg ω r)]
      have e2 : ∫⁻ r, ENNReal.ofReal (-(ℓ ω r * g ω r * r)) ∂(νs ω)
          = ∫⁻ r, ENNReal.ofReal (-(g ω r * r)) ∂(νT ω) := by
        have hgm' : Measurable fun r => -(g ω r * r) := hgm.neg
        rw [← cm _ hgm'.ennreal_ofReal]
        exact lintegral_congr fun r => by
          rw [← ENNReal.ofReal_mul (hℓ_nonneg ω r)]; congr 1; ring
      rw [e1, e2]
      have h0 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi
      rw [hg0] at h0
      have ha' : ∫⁻ r, ENNReal.ofReal (g ω r * r) ∂(νT ω) ≠ ⊤ := hgi.lintegral_lt_top.ne
      have hb' : ∫⁻ r, ENNReal.ofReal (-(g ω r * r)) ∂(νT ω) ≠ ⊤ := hgi.neg.lintegral_lt_top.ne
      exact (ENNReal.toReal_eq_toReal_iff' ha' hb').1 (by linarith)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    have e1 : ∫⁻ ω in S, ENNReal.ofReal (Mt ω * R ω) ∂P
        = ∫⁻ ω in S, ∫⁻ r, ENNReal.ofReal (ℓ ω r * g ω r * r) ∂(νs ω) ∂P := d1
    have e2 : ∫⁻ ω in S, ENNReal.ofReal (-(Mt ω * R ω)) ∂P
        = ∫⁻ ω in S, ∫⁻ r, ENNReal.ofReal (-(ℓ ω r * g ω r * r)) ∂(νs ω) ∂P := d2
    rw [e1, e2, lintegral_congr_ae (ae_restrict_of_ae hpt), sub_self]
  refine ⟨hprice, ?_⟩
  have hL := hjLHS_ge h𝒜le hσ hf𝒜 hε hεi hε0 hε2 hMt hmom hprice (hf2 t)
  obtain ⟨hμ, hasym⟩ := hj_asymptotic E C C' sigLow sigEps hm hratio hA hC hmix hC' htrA μf ha
  exact hjBound_of_asymptotic hμ hσ hL hasym

end Gap

end LimitsToLearning
