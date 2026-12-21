import LimitsToLearning.FeedbackCltTc
import LimitsToLearning.Merged
import LimitsToLearning.PenaltyFeedback
import LimitsToLearning.GeneralFeedbackHighDim

/-!
# Case (b) of Theorem I.1 and Lemma G.3

This file proves case (b) of Theorem I.1 under Assumption 8
(`paper_main_th_main_text_case_b_lowrank`) and under Assumption 9
(`paper_main_th_main_text_case_b_tc`), and Lemma G.3
(`paper_lem_penalty_feedback_i`, `paper_lem_penalty_feedback_i_robust`,
`paper_lem_penalty_feedback_ii_lowrank`, `paper_lem_penalty_feedback_ii_tc`).

Structure:
* `main_th_main_text_case_b_transfer`: the transfer from `f̂_⊥` to `f̂`. Inputs:
  experiments `E n` of `f̂_⊥` at the reporting penalty (`(E n).H = 𝓗_Z`), a finite grid of
  comparison weights `Kp n u` (`K_⊥` at grid penalty `u`) and of actual weights `Kg n u`;
  case (a) for `f̂_⊥` (`MainCaseAConditions`), the conclusions of Proposition G.2 (or G.3)
  comparing `f̂` with `f̂_⊥` at every grid penalty (`FeedbackCltConclusion`), and `O_p(1)` of the
  arguments of `σ̂_{R²}` and `σ_{R²}` for `f̂_⊥` (`PerpTightness`, see below). Conclusion: the
  two conclusions of `paper_main_th_main_text_case_a` for `f̂ = (E n).withK (Kg n z)` with the
  pivotal estimator on the grid `Kg`.
* `main_th_case_b_facts`: the facts established inside that proof that Lemma G.3(ii) uses
  (`CaseBPivotalFacts`).
* The public theorems for case (b): `paper_main_th_main_text_case_b_lowrank` (Assumption 8) and
  `paper_main_th_main_text_case_b_tc` (Assumption 9). Their hypotheses are the paper's: ridge
  weights on the actual signals at every grid penalty (`hK` at the reporting penalty), the
  assumption, and its clause "the conditions of case (a) of Theorem I.1 hold for `f̂_⊥`" at every
  grid penalty as the separate hypothesis `hperp` (the structures `AssFeedbackClt` and
  `AssFeedbackCltTc` do not contain this clause). They do not take `PerpTightness`; the proofs
  derive it from these hypotheses.
* End of file: Lemma G.3, with the premises stated in the paper. Part (i):
  `paper_lem_penalty_feedback_i` (Theorem 1(b)) and `paper_lem_penalty_feedback_i_robust`
  (Theorem 2(b)), composing the case (b) theorems at `ž(z_ref)` with the transfer steps of
  PenaltyFeedback.lean. Part (ii): `paper_lem_penalty_feedback_ii_lowrank` (Assumption 8) and
  `paper_lem_penalty_feedback_ii_tc` (Assumption 9), composing Propositions G.2/G.3 and
  `main_th_case_b_facts` at the penalties `ž(u)` with `lem_penalty_feedback_ii_of_facts`.

**Tightness of the arguments.** The proof of Theorem I.1(b) transfers `σ̂_{R²}` from `f̂_⊥` to
`f̂` as a continuous function of `D, M, C, 𝓛̂(z), σ_V², T T_OOS⁻²‖q̂_OOS‖², x̄`, each of which
changes by `o_p(1)`. This uses that the arguments are `O_p(1)` for `f̂_⊥`: on compact sets the
function is uniformly continuous. The same holds for `σ_{R²}` (through `\widehat{MSE}` and `Σ`)
and for `Λ_T`, whose term `\widehat{MSE}ΔV/b²` changes by `o_p(1)` because
`√T_OOS ΔV/b = O_p(1)` (`bigOP_sqrt_D_div_mse0`). In Lean the tightness is the structure
`PerpTightness`, a hypothesis of the transfer theorem; the public theorems derive it
(`perpTightness_of_caseA`) from the case-(a) conditions for `f̂_⊥` at every grid penalty
(Assumption 4 and `E[ε_t⁴ | 𝒢_{t−1}] = 3σ_ε⁴`; (A.4), through `MSE_OOS − \widehat{MSE} = o_p(1)`;
Proposition I.1; `A₁, A₂ = O_p(1)` in their one-signed forms; `D` bounded away from zero;
`T/T_OOS = O(1)`) and `E_OOS[f²] = O_p(1)` (`LowRankHyp.a`;
`1 + E_OOS[f⁴]` from `GeneralHypRatio.f4O` under Assumption 9).

**Proof.** `caseB_sigR22_sub` (`σ²_{R²}` moves by `o_p(1)`), `caseB_lambdaT_sub` (`Λ_T` moves by
`o_p(1)`), `caseB_sigHat_sub` (`σ̂_{R²}` moves by `o_p(1)`, with the explicit modulus
`abs_supPoly_sub_le`); the bound of Theorem I.2 for `f̂` by `limsup_stat_le_of_lambdaT_approx`
(the step of the proof of Theorem I.2 from the normal limit of `Λ_T` to the bound, with
`Λ_T(f̂) = Λ_T(f̂_⊥) + o_p(1)`: the weights of `f̂` carry no measurability, so `Λ_T(f̂)` itself
is not shown to converge in distribution); then `limsup_hat_le` and `liminf_conf_of_limsup` as in
case (a).

Targets: `f_t`, `ε_{t+1}` and `σ_ε²` are as in case (b) of Theorem 1, relative to `𝒢^Z`;
`R̃²_*` is `Experiment.Rtilde2` (37) with these.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Tightness of the `f̂_⊥` quantities on which `σ̂_{R²}` (I.41) and `σ_{R²}` (I.13)
depend, at every grid penalty `u`:
`D = E_OOS[y²]` and, for `f̂_⊥(u) = (E n).withK (Kp n u)`, `MSE_OOS`, `𝓛̂`, `𝓑̂`, `σ_V²`, `σ_I²`
and `T T_OOS⁻²‖q̂_OOS‖²` are `O_p(1)`. A hypothesis of the transfer theorem only; the public
theorems derive it from the case-(a) conditions for `f̂_⊥` (`perpTightness_of_caseA`). The proof
of the transfer uses every field except `Qhat` (`A₁ = O_p(1)` is a case-(a) condition, so `Q̂_⊥`
is not needed separately). -/
structure PerpTightness (P : Measure Ω) (E : ℕ → Experiment Ω) {ι : Type}
    (Kp : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) : Prop where
  D : BigOP P (fun n ω => ((E n).sample ω).D)
  mse : ∀ u, BigOP P (fun n ω => (((E n).withK (Kp n u)).sample ω).mse)
  Lhat : ∀ u, BigOP P (fun n ω => (((E n).withK (Kp n u)).sample ω).Lhat)
  Bhat : ∀ u, BigOP P (fun n ω => (((E n).withK (Kp n u)).sample ω).Bhat)
  sigV2 : ∀ u, BigOP P (fun n ω => ((E n).withK (Kp n u)).sigV2 ω)
  sigI2 : ∀ u, BigOP P (fun n ω => ((E n).withK (Kp n u)).sigI2 ω)
  Qhat : ∀ u, BigOP P (fun n ω => ((E n).withK (Kp n u)).Qhat ω)

/-! ## Helpers

General-purpose lemmas and lemmas specific to the transfer from `f̂_⊥` to `f̂`. -/

namespace Experiment
variable (E : Experiment Ω)
omit mΩ

lemma withK_withK (K1 : Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
    (K2 : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) : (E.withK K1).withK K2 = E.withK K2 := rfl

@[simp] lemma withK_m (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) : (E.withK K).m = E.m := rfl
@[simp] lemma withK_T (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) : (E.withK K).T = E.T := rfl
@[simp] lemma withK_pivS (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) :
    (E.withK K).pivS = E.pivS := rfl
@[simp] lemma withK_mse0 (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (σ2 : ℝ) (ω : Ω) :
    (E.withK K).mse0 σ2 ω = E.mse0 σ2 ω := rfl
@[simp] lemma withK_Sig22 (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (σ2 : ℝ) (ω : Ω) :
    (E.withK K).Sig22 σ2 ω = E.Sig22 σ2 ω := rfl
@[simp] lemma withK_D (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).D = (E.sample ω).D := rfl
@[simp] lemma withK_a (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).a = (E.sample ω).a := rfl
@[simp] lemma withK_fO (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).fO = (E.sample ω).fO := rfl
@[simp] lemma withK_yO (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).yO = (E.sample ω).yO := rfl

end Experiment

/-- Transport along `K' = (E n).K`: a statement about `(E n).withK (K' n)` is one about `E n`. -/
lemma FeedbackCltConclusion.of_withK_self {P : Measure Ω} {E : ℕ → Experiment Ω}
    {K' Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {sigEps : ℝ}
    (hK : ∀ n, K' n = (E n).K)
    (h : FeedbackCltConclusion P (fun n => (E n).withK (K' n)) Kf sigEps) :
    FeedbackCltConclusion P E Kf sigEps := by
  obtain rfl : K' = fun n => (E n).K := funext hK
  exact h

/-- Transport along `K' = (E n).K` for an `O_p(1)` statement. -/
lemma BigOP.of_withK_self {P : Measure Ω} {E : ℕ → Experiment Ω}
    {K' : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ}
    (hK : ∀ n, K' n = (E n).K) (F : Experiment Ω → Ω → ℝ)
    (h : BigOP P (fun n ω => F ((E n).withK (K' n)) ω)) : BigOP P (fun n ω => F (E n) ω) := by
  obtain rfl : K' = fun n => (E n).K := funext hK
  exact h

section OPHelpers
variable {P : Measure Ω}

/-- `O_p(1)` is preserved by eventual equality. -/
lemma BigOP.congr_ev {X Y : ℕ → Ω → ℝ} (hX : BigOP P X) (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    BigOP P Y := by
  intro ε hε
  obtain ⟨M, hM⟩ := hX ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, h] with n hn hn'
  simpa only [hn'] using hn

/-- `X = O_p(1)` if `X² = O_p(1)`. -/
lemma BigOP.of_sq {X : ℕ → Ω → ℝ} (h : BigOP P (fun n ω => X n ω ^ 2)) : BigOP P X :=
  BigOP.of_abs_le' h.sqrt fun n ω => by
    rw [Real.sqrt_sq_eq_abs, abs_abs]

/-- `X = o_p(1)` if `√t_n X_n = o_p(1)` for deterministic `t_n ≥ 1` eventually. -/
lemma LittleOP.of_sqrt_mul {t : ℕ → ℝ} {X : ℕ → Ω → ℝ} (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (h : LittleOP P (fun n ω => Real.sqrt (t n) * X n ω)) : LittleOP P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ => zero_le) (ht.mono fun n hn => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : 1 ≤ Real.sqrt (t n) := Real.one_le_sqrt.2 hn
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [abs_nonneg (X n ω)]

/-- An eventually empty deterministic event has probability `→ 0`. -/
lemma tendsto_measure_ite {p : ℕ → Prop} [DecidablePred p] (hp : ∀ᶠ n in atTop, p n) :
    Tendsto (fun n => P (if p n then (∅ : Set Ω) else Set.univ)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp] with n hn
  simp [hn]

end OPHelpers

/-- **Slutsky with an outer-measure `o_p(1)` perturbation** (no measurability of `Y`): if
`X_n ⇒ μ` and `Y_n − X_n = o_p(1)`, then `limsup P(Y_n ≤ α) ≤ μ(−∞, α]` for every `α`. -/
theorem limsup_le_cdf_of_littleOP {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hYX : LittleOP P (fun n ω => Y n ω - X n ω)) (α : ℝ) :
    limsup (fun n => P {ω | Y n ω ≤ α}) atTop ≤ ENNReal.ofReal (cdf μ α) := by
  have key : ∀ η : ℝ, 0 < η →
      limsup (fun n => P {ω | Y n ω ≤ α}) atTop ≤ ENNReal.ofReal (cdf μ (α + η)) := by
    intro η hη
    have hsub : ∀ n, P {ω | Y n ω ≤ α}
        ≤ P {ω | X n ω ≤ α + η} + P {ω | η ≤ |Y n ω - X n ω|} := by
      intro n
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have := neg_abs_le (Y n ω - X n ω)
      linarith
    calc limsup (fun n => P {ω | Y n ω ≤ α}) atTop
        ≤ limsup (fun n => P {ω | X n ω ≤ α + η} + P {ω | η ≤ |Y n ω - X n ω|}) atTop :=
          limsup_le_limsup (Eventually.of_forall hsub)
      _ ≤ limsup (fun n => P {ω | X n ω ≤ α + η}) atTop
          + limsup (fun n => P {ω | η ≤ |Y n ω - X n ω|}) atTop := ENNReal.limsup_add_le _ _
      _ = limsup (fun n => P {ω | X n ω ≤ α + η}) atTop := by
          rw [(hYX η hη).limsup_eq, add_zero]
      _ ≤ μ (Set.Iic (α + η)) := TendstoInDistribution.limsup_measure_le_Iic hX (α + η)
      _ = ENNReal.ofReal (cdf μ (α + η)) := (ofReal_cdf μ _).symm
  have hg : Tendsto (fun η : ℝ => α + η) (𝓝[>] 0) (𝓝[Set.Ici α] α) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun η : ℝ => α + η) (𝓝[>] (0 : ℝ)) (𝓝 (α + 0)) :=
        ((continuous_const.add continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [Set.mem_Ici]
      have : (0 : ℝ) < η := hη
      linarith
  have hcdf := ((cdf μ).right_continuous α).tendsto.comp hg
  have hlim' := ENNReal.tendsto_ofReal hcdf
  refine ge_of_tendsto hlim' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη using key η hη

section RealBounds
omit mΩ

/-- `|a'/(1 + L')² − a/(1 + L)²| ≤ |a' − a| + 2|a||L' − L|` for `L, L' ≥ 0`. -/
lemma abs_div_one_add_sq_sub_le {a a' L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L') :
    |a' / (1 + L') ^ 2 - a / (1 + L) ^ 2| ≤ |a' - a| + 2 * |a| * |L' - L| := by
  have h1 : 0 < 1 + L := by linarith
  have h2 : 0 < 1 + L' := by linarith
  have e : a' / (1 + L') ^ 2 - a / (1 + L) ^ 2 = (a' - a) / (1 + L') ^ 2
      + a * ((L - L') * (2 + L + L') / ((1 + L) ^ 2 * (1 + L') ^ 2)) := by
    field_simp; ring
  rw [e]
  have k1 : |(a' - a) / (1 + L') ^ 2| ≤ |a' - a| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + L') ^ 2)]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  have k2 : |a * ((L - L') * (2 + L + L') / ((1 + L) ^ 2 * (1 + L') ^ 2))|
      ≤ 2 * |a| * |L' - L| := by
    rw [abs_mul, show 2 * |a| * |L' - L| = |a| * (2 * |L' - L|) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 + L + L'),
      abs_of_pos (by positivity : (0 : ℝ) < (1 + L) ^ 2 * (1 + L') ^ 2), abs_sub_comm L L',
      div_le_iff₀ (by positivity)]
    have : 2 + L + L' ≤ 2 * ((1 + L) ^ 2 * (1 + L') ^ 2) := by nlinarith [mul_nonneg hL hL']
    nlinarith [abs_nonneg (L' - L)]
  exact (abs_add_le _ _).trans (add_le_add k1 k2)

/-- The maximum in (I.41): `S(A₂, A₁, x̄) = max_{0≤x≤x̄} max{0, A₂x² + A₁x}`. -/
noncomputable def supPoly (A2 A1 xb : ℝ) : ℝ :=
  ⨆ x : Set.Icc (0 : ℝ) xb, max 0 (A2 * (x : ℝ) ^ 2 + A1 * x)

lemma supPoly_bdd (A2 A1 xb : ℝ) : BddAbove (Set.range fun y : Set.Icc (0 : ℝ) xb =>
    max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)) := by
  refine ⟨|A2| * xb ^ 2 + |A1| * xb, ?_⟩
  rintro _ ⟨⟨y, hy0, hy1⟩, rfl⟩
  have hxb : 0 ≤ xb := hy0.trans hy1
  refine max_le (by positivity) ?_
  have h1 : A2 * y ^ 2 ≤ |A2| * xb ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2)
                                (abs_nonneg _))
  have h2 : A1 * y ≤ |A1| * xb :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                              exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
  linarith

lemma supPoly_nonneg {A2 A1 xb : ℝ} (hxb : 0 ≤ xb) : 0 ≤ supPoly A2 A1 xb :=
  (le_max_left _ _).trans (le_ciSup (supPoly_bdd A2 A1 xb) (⟨0, le_rfl, hxb⟩ : Set.Icc (0 : ℝ) xb))

lemma supPoly_le {A2 A1 xb : ℝ} (hxb : 0 ≤ xb) :
    supPoly A2 A1 xb ≤ |A2| * (xb * xb) + |A1| * xb := by
  rw [← sq]
  have : Nonempty (Set.Icc (0 : ℝ) xb) := ⟨⟨0, le_rfl, hxb⟩⟩
  refine ciSup_le fun ⟨y, hy0, hy1⟩ => ?_
  refine max_le (by positivity) ?_
  have h1 : A2 * y ^ 2 ≤ |A2| * xb ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2)
                                (abs_nonneg _))
  have h2 : A1 * y ≤ |A1| * xb :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                              exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
  show A2 * y ^ 2 + A1 * y ≤ _
  linarith

/-- One side of the continuity of `S` used in the proof of Theorem I.1(b), made quantitative:
for `0 ≤ x̄, x̄' ≤ X`,
`S(A₂', A₁', x̄') ≤ S(A₂, A₁, x̄) + |A₂' − A₂|X² + |A₁' − A₁|X + |x̄' − x̄|(2X|A₂| + |A₁|)`. -/
lemma supPoly_le_add {A2 A1 A2' A1' xb xb' X : ℝ} (hxb : 0 ≤ xb) (hxb' : 0 ≤ xb')
    (hX : xb ≤ X) (hX' : xb' ≤ X) :
    supPoly A2' A1' xb' ≤ supPoly A2 A1 xb + (|A2' - A2| * X ^ 2 + |A1' - A1| * X
      + |xb' - xb| * (2 * X * |A2| + |A1|)) := by
  have : Nonempty (Set.Icc (0 : ℝ) xb') := ⟨⟨0, le_rfl, hxb'⟩⟩
  have hX0 : 0 ≤ X := hxb.trans hX
  have hS0 := supPoly_nonneg (A2 := A2) (A1 := A1) hxb
  refine ciSup_le fun ⟨y, hy0, hy1⟩ => ?_
  have hyX : y ≤ X := hy1.trans hX'
  have hE : 0 ≤ |A2' - A2| * X ^ 2 + |A1' - A1| * X + |xb' - xb| * (2 * X * |A2| + |A1|) := by
    positivity
  refine max_le (by linarith) ?_
  have hd : A2' * y ^ 2 + A1' * y
      ≤ A2 * y ^ 2 + A1 * y + (|A2' - A2| * X ^ 2 + |A1' - A1| * X) := by
    have e : A2' * y ^ 2 + A1' * y
        = A2 * y ^ 2 + A1 * y + ((A2' - A2) * y ^ 2 + (A1' - A1) * y) := by ring
    rw [e]
    have k1 : (A2' - A2) * y ^ 2 ≤ |A2' - A2| * X ^ 2 :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyX 2)
                                  (abs_nonneg _))
    have k2 : (A1' - A1) * y ≤ |A1' - A1| * X :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                                exact mul_le_mul_of_nonneg_left hyX (abs_nonneg _))
    linarith
  have hp := poly_le_iSup_add (A1 := A1) (A2 := A2) hy0 hxb
  have hq : max 0 (y - xb) * (2 * y * |A2| + |A1|) ≤ |xb' - xb| * (2 * X * |A2| + |A1|) := by
    refine mul_le_mul (max_le (abs_nonneg _) ?_) ?_ (by positivity) (abs_nonneg _)
    · exact (by linarith : y - xb ≤ xb' - xb).trans (le_abs_self _)
    · nlinarith [abs_nonneg A2]
  have : supPoly A2 A1 xb = ⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y) := rfl
  rw [this]
  show A2' * y ^ 2 + A1' * y ≤ _
  linarith

/-- `|S(A₂', A₁', x̄') − S(A₂, A₁, x̄)|
≤ |ΔA₂|X² + |ΔA₁|X + |Δx̄|(2X(|A₂| + |A₂'|) + |A₁| + |A₁'|)` with `X = x̄ + x̄'`. -/
lemma abs_supPoly_sub_le {A2 A1 A2' A1' xb xb' : ℝ} (hxb : 0 ≤ xb) (hxb' : 0 ≤ xb') :
    |supPoly A2' A1' xb' - supPoly A2 A1 xb| ≤ |A2' - A2| * ((xb + xb') * (xb + xb'))
      + |A1' - A1| * (xb + xb')
      + |xb' - xb| * (2 * (xb + xb') * (|A2| + |A2'|) + |A1| + |A1'|) := by
  have h1 := supPoly_le_add (A2 := A2) (A1 := A1) (A2' := A2') (A1' := A1') hxb hxb'
    (X := xb + xb') (by linarith) (by linarith)
  have h2 := supPoly_le_add (A2 := A2') (A1 := A1') (A2' := A2) (A1' := A1) hxb' hxb
    (X := xb + xb') (by linarith) (by linarith)
  rw [abs_sub_comm A2 A2', abs_sub_comm A1 A1', abs_sub_comm xb xb'] at h2
  rw [sq] at h1 h2
  have hX : 0 ≤ xb + xb' := by linarith
  have k1 : |xb' - xb| * (2 * (xb + xb') * |A2| + |A1|)
      ≤ |xb' - xb| * (2 * (xb + xb') * (|A2| + |A2'|) + |A1| + |A1'|) :=
    mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg A2', abs_nonneg A1']) (abs_nonneg _)
  have k2 : |xb' - xb| * (2 * (xb + xb') * |A2'| + |A1'|)
      ≤ |xb' - xb| * (2 * (xb + xb') * (|A2| + |A2'|) + |A1| + |A1'|) :=
    mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg A2, abs_nonneg A1]) (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- `|E_OOS[y f̂]| ≤ (3/2)E_OOS[y²] + E_OOS[(y − f̂)²]`. -/
lemma abs_avgO_mul_le {m : ℕ} (y f : Fin m → ℝ) :
    |avgO (fun t => y t * f t)|
      ≤ 3 / 2 * avgO (fun t => y t ^ 2) + avgO (fun t => (y t - f t) ^ 2) := by
  have hpt : ∀ t, |y t * f t| ≤ 3 / 2 * y t ^ 2 + (y t - f t) ^ 2 := by
    intro t
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y t + f t), sq_nonneg (y t - f t),
      sq_nonneg (2 * y t - f t), sq_nonneg (2 * y t + f t), sq_nonneg (y t - 2 * f t)]
  simp only [avgO]
  rw [abs_div, Nat.abs_cast, mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => hpt t

end RealBounds

/-- Conditional Markov with a constant bound: a nonnegative sequence with `E[X_n | m_n] ≤ K` is
`O_p(1)` (a special case of `BigOP.of_condLE`, GarchInference.lean). -/
lemma BigOP.of_condLE_const {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hXm : ∀ n, Measurable (X n)) (hX0 : ∀ n ω, 0 ≤ X n ω) {K : ℝ}
    (hcond : ∀ n, CondLE P (m n) (X n) (fun _ => K)) : BigOP P X := by
  intro ε hε
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = max K 0 + 1 := ⟨_, rfl⟩
  have hK'0 : 0 < K' := by rw [hK']; positivity
  refine ⟨K' / ε, Eventually.of_forall fun n => ?_⟩
  have hint : ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P ≤ ENNReal.ofReal K' := by
    have h := hcond n Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by rw [hK']; linarith [le_max_left K 0]))
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P) ((hXm n).ennreal_ofReal.aemeasurable)
    (ENNReal.ofReal (K' / ε))
  have hsub : {ω | K' / ε < |X n ω|}
      ⊆ {ω | ENNReal.ofReal (K' / ε) ≤ ENNReal.ofReal (X n ω)} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_of_nonneg (hX0 n ω)] at hω
    exact ENNReal.ofReal_le_ofReal hω.le
  have hpos : ENNReal.ofReal (K' / ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc P {ω | K' / ε < |X n ω|}
      ≤ P {ω | ENNReal.ofReal (K' / ε) ≤ ENNReal.ofReal (X n ω)} := measure_mono hsub
    _ ≤ ENNReal.ofReal K' / ENNReal.ofReal (K' / ε) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmk.trans hint
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

/-! ### `√T_OOS ΔV/b_T = O_p(1)`; Theorem I.2 for an `o_p(1)` perturbation of `Λ_T` -/

/-- `√T_OOS (V_T/b_T − 1) = O_p(1)` (the scale of `ΔV` in (I.14)), by
conditional Markov: under Assumption 4 and `E[ε⁴ | 𝒢] = 3σ_ε⁴`,
`E[{√T_OOS(V_T/b_T − 1)}² | 𝓗]` is bounded by a constant (the bounds of `littleOP_D_div_mse0`,
multiplied by `T_OOS`). -/
theorem bigOP_sqrt_D_div_mse0 {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 δ Cmom : ℝ} (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom)
    (h4 : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * σ2 ^ 2)) :
    BigOP P (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((E n).sample ω).D / (E n).mse0 σ2 ω - 1)) := by
  have hσ : 0 < σ2 := (hA 0).sigEps_pos
  have hH : ∀ n, AssHet P ((E n).withSig σ2) (fun _ => 3 * σ2 ^ 2) σ2 := fun n =>
    Experiment.assHet_withSig (hA n) (h4 n)
  -- the cross term `Z₁ = ∑_t ε_{T+t+1} Y_t`, `Y_t = 2√T_OOS f_{T+t}/(T_OOS b_T)`
  obtain ⟨Y, hY⟩ : ∃ Y : (n : ℕ) → Fin (E n).m → Ω → ℝ, ∀ n t ω, Y n t ω =
      2 * Real.sqrt ((E n).m : ℝ) * ((E n).sample ω).fO t / ((E n).m * (E n).mse0 σ2 ω) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hYm : ∀ n t, Measurable[(E n).H] (Y n t) := fun n t => by
    have e : Y n t = fun ω => 2 * Real.sqrt ((E n).m : ℝ) * ((E n).sample ω).fO t
        / ((E n).m * (E n).mse0 σ2 ω) := funext (hY n t)
    rw [e]
    exact (((hA n).f_meas ((E n).T + t)).const_mul _).div
      (measurable_const.mul ((E n).measurable_mse0 (hA n).f_meas σ2))
  obtain ⟨Z1, hZ1d⟩ : ∃ Z1 : ℕ → Ω → ℝ, ∀ n ω,
      Z1 n ω = ∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω * Y n t ω :=
    ⟨_, fun _ _ => rfl⟩
  have hZ1m : ∀ n, Measurable (Z1 n) := fun n => by
    have e : Z1 n = fun ω => ∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω * Y n t ω :=
      funext (hZ1d n)
    rw [e]
    exact Finset.measurable_sum _ fun t _ => ((hA n).eps_meas _).mul
      ((hYm n t).mono (hA n).H_le le_rfl)
  have hZ1c : ∀ n, CondLE P (E n).H (fun ω => Z1 n ω ^ 2)
      (fun _ => √(3 * σ2 ^ 2) * (4 / σ2)) := by
    intro n
    have key := (hH n).garch_cs_fin (E n).T Finset.univ (Y n) (fun t ω => Y n t ω ^ 4)
      (fun t _ => (hYm n t).mono ((E n).H_le_G _) le_rfl) (fun t _ => (hYm n t).pow_const 4)
      (fun t _ => fun A _ => le_rfl)
    refine key.mono (fun ω => le_of_eq (by rw [hZ1d]; rfl)) (fun ω => ?_)
    simp only [sqrt_pow_four]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
    · have : IsEmpty (Fin (E n).m) := by rw [h0]; infer_instance
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hb := (E n).mse0_pos hσ ω
      have hmR : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hpos
      have ha := (E n).a_nonneg ω
      have hab : ((E n).sample ω).a ≤ (E n).mse0 σ2 ω := by
        rw [Experiment.mse0]; linarith
      have hσb : σ2 ≤ (E n).mse0 σ2 ω := by rw [Experiment.mse0]; linarith
      have e1 : ∑ t, Y n t ω ^ 2 = 4 * (E n).m / ((E n).m * (E n).mse0 σ2 ω) ^ 2
          * ∑ t, ((E n).sample ω).fO t ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hY, div_pow, mul_pow, mul_pow, Real.sq_sqrt hmR.le]
        ring
      have e2 : ∑ t, ((E n).sample ω).fO t ^ 2 = (E n).m * ((E n).sample ω).a := by
        simp only [Sample.a, avgO]; field_simp
      rw [e1, e2]
      have e3 : 4 * ((E n).m : ℝ) / ((E n).m * (E n).mse0 σ2 ω) ^ 2
          * ((E n).m * ((E n).sample ω).a)
          = 4 * (((E n).sample ω).a / (E n).mse0 σ2 ω ^ 2) := by
        field_simp
      rw [e3]
      have hfrac : ((E n).sample ω).a / (E n).mse0 σ2 ω ^ 2 ≤ 1 / σ2 := by
        rw [div_le_div_iff₀ (by positivity) hσ]; nlinarith
      calc 4 * (((E n).sample ω).a / (E n).mse0 σ2 ω ^ 2) ≤ 4 * (1 / σ2) := by gcongr
        _ = 4 / σ2 := by ring
  have hZ1 : BigOP P Z1 := BigOP.of_sq (BigOP.of_condLE_const (m := fun n => (E n).H)
    (fun n => (hZ1m n).pow_const 2) (fun n ω => sq_nonneg _) hZ1c)
  -- the noise term `Z₂ = √T_OOS (E_OOS[ε²] − σ_ε²)`
  obtain ⟨Z2, hZ2d⟩ : ∃ Z2 : ℕ → Ω → ℝ, ∀ n ω, Z2 n ω = Real.sqrt ((E n).m : ℝ)
      * (avgO (fun t => ((E n).sample ω).eO t ^ 2) - σ2) := ⟨_, fun _ _ => rfl⟩
  have hbσ : ∀ n ω, 0 < (E n).m → ((E n).withSig σ2).b ω = σ2 := fun n ω hn => by
    have : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    show avgO (fun _ : Fin (E n).m => σ2) = σ2
    simp only [avgO, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hZ2c : ∀ n, CondLE P (E n).H (fun ω => Z2 n ω ^ 2) (fun _ => 3 * σ2 ^ 2) := by
    intro n
    have h1 := RobustPieces.condLE_noise (hH n)
    have h2 := CondLE.mul_left (w := fun _ => ((E n).m : ℝ)) (hA n).H_le h1
      ((RobustPieces.meas_noise (hH n)).pow_const 2) measurable_const measurable_const
      (fun _ => Nat.cast_nonneg _)
    refine h2.mono (fun ω => ?_) (fun ω => ?_)
    · rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
      · have hm0 : ((E n).m : ℝ) = 0 := by exact_mod_cast h0
        rw [hZ2d, hm0]; simp
      · rw [hZ2d, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hbσ n ω hpos]
        rfl
    · rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
      · simp only [h0, Nat.cast_zero, zero_mul]; positivity
      · have hm' : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
        show ((E n).m : ℝ) * (3 * σ2 ^ 2 * ∑ _t : Fin (E n).m, ((E n).m : ℝ)⁻¹ ^ 2)
          ≤ 3 * σ2 ^ 2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        apply le_of_eq
        field_simp
  have hZ2m : ∀ n, Measurable (Z2 n) := fun n => by
    have e : Z2 n = fun ω => Real.sqrt ((E n).m : ℝ)
        * (avgO (fun t => ((E n).sample ω).eO t ^ 2) - σ2) := funext (hZ2d n)
    rw [e]
    exact measurable_const.mul ((((Finset.measurable_sum (Finset.univ : Finset (Fin (E n).m))
      fun (t : Fin (E n).m) _ => ((hA n).eps_meas ((E n).T + t + 1)).pow_const 2).div_const
        ((E n).m : ℝ))).sub_const σ2)
  have hZ2 : BigOP P Z2 := BigOP.of_sq (BigOP.of_condLE_const (m := fun n => (E n).H)
    (fun n => (hZ2m n).pow_const 2) (fun n ω => sq_nonneg _) hZ2c)
  -- assembly: `√T_OOS (V_T/b_T − 1) = Z₁ + Z₂/b_T`
  refine BigOP.of_abs_le' ((BigOP.abs hZ1).add' ((BigOP.const' (1 / σ2)).mul' (BigOP.abs hZ2)))
    fun n ω => ?_
  have hR : 0 ≤ |Z1 n ω| + 1 / σ2 * |Z2 n ω| := by positivity
  rw [abs_of_nonneg hR]
  rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
  · simp only [h0, Nat.cast_zero, Real.sqrt_zero, zero_mul, abs_zero]
    exact hR
  · have hb := (E n).mse0_pos hσ ω
    have hσb : σ2 ≤ (E n).mse0 σ2 ω := by
      have := (E n).a_nonneg ω; rw [Experiment.mse0]; linarith
    have e : Real.sqrt ((E n).m : ℝ) * (((E n).sample ω).D / (E n).mse0 σ2 ω - 1)
        = Z1 n ω + Z2 n ω / (E n).mse0 σ2 ω := by
      rw [(E n).D_div_mse0_eq hσ hpos ω, mul_add, Finset.mul_sum, hZ1d, hZ2d]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by rw [hY]; ring
      · ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos hb, div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ hσb) (abs_nonneg _)

/-- **The bound of Theorem I.2 for a perturbed `Λ_T`** (without measurability of the
weights): `limsup_stat_le_of_lambdaT_withK`, with the hypothesis "`Λ_T(E') ⇒ N(0, 1)`"
replaced by "`Λ_T(E') = Λ + o_p(1)` with `Λ ⇒ N(0, 1)`". In case (b) the weights `Kf` of `f̂`
carry no measurability, so `Λ_T(f̂)` need not be measurable; `o_p` is in outer measure. -/
theorem limsup_stat_le_of_lambdaT_approx {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomoskInnov P (E n) sigEps δ Cmom)
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (Λ : ℕ → Ω → ℝ) (hΛD : TendstoInDistribution Λ atTop id (fun _ => P) (gaussianReal 0 1))
    (hΛ : LittleOP P (fun n ω => ((E n).withK (Kf n)).LambdaT sigEps ω - Λ n ω)) :
    ∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | Real.sqrt ((E n).m : ℝ)
          * (((E n).withK (Kf n)).Rtilde2 sigEps ω - (((E n).withK (Kf n)).sample ω).RLB)
          / ((E n).withK (Kf n)).sigR2 sigEps ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
  intro α hα
  set E' : ℕ → Experiment Ω := fun n => (E n).withK (Kf n) with hE'
  show limsup (fun n => P {ω | Real.sqrt ((E' n).m : ℝ)
      * ((E' n).Rtilde2 sigEps ω - ((E' n).sample ω).RLB)
      / (E' n).sigR2 sigEps ω < α}) atTop ≤ _
  replace hΛ : LittleOP P (fun n ω => (E' n).LambdaT sigEps ω - Λ n ω) := hΛ
  -- `MSE(0)` and `D` do not involve the weights: `littleOP_D_div_mse0` for the zero kernel
  have hR : LittleOP P (fun n ω => ((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1) := by
    have hA0 : ∀ n, AssHomosk P ((E n).withK (fun _ => 0)) sigEps δ Cmom := fun n =>
      ⟨(hA n).H_le, (hA n).f_meas, fun _ _ => measurable_const, (hA n).eps_meas,
        (hA n).sigEps_pos, (hA n).mds, (hA n).var, (hA n).δ_pos, (hA n).moment,
        (hA n).sig2_const⟩
    have h := littleOP_D_div_mse0 (fun n => (E n).withK (fun _ => 0)) hm hA0 hfourth
    have e : ∀ n ω, ((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1
        = (((E n).withK (fun _ => 0)).sample ω).D / ((E n).withK (fun _ => 0)).mse0 sigEps ω
          - 1 := fun n ω => by
      rw [hE']
      rfl
    simp only [e]
    exact h
  replace hA : ∀ n, AssHomoskInnov P (E' n) sigEps δ Cmom := fun n =>
    ⟨(hA n).H_le, (hA n).f_meas, (hA n).eps_meas, (hA n).sigEps_pos, (hA n).mds,
      (hA n).var, (hA n).δ_pos, (hA n).moment, (hA n).sig2_const⟩
  have hσ : 0 < sigEps := (hA 0).sigEps_pos
  have hHle : ∀ n, (E' n).H ≤ mΩ := fun n => (hA n).H_le
  have hfm : ∀ n t, Measurable ((E' n).f t) := fun n t => ((hA n).f_meas t).mono (hHle n) le_rfl
  -- `b_T / V_T → 1` in probability
  set Y : ℕ → Ω → ℝ := fun n ω => (E' n).mse0 sigEps ω / ((E' n).sample ω).D with hY_def
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    (((E' n).measurable_mse0 (hA n).f_meas sigEps).mono (hHle n) le_rfl).div
      ((E' n).measurable_D (hfm n) (hA n).eps_meas)
  have hY : TendstoInMeasure P Y atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hR _ (lt_min one_half_pos (half_pos hε))) (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra hlt
    exact absurd hω (not_le.2 (abs_div_sub_one_lt ((E' n).mse0_pos hσ ω) hε (not_le.1 hlt)))
  have hbad := hR (1 / 2) one_half_pos
  -- `b_T/V_T = O_p(1)`
  have hYB : BigOP P Y := by
    refine BigOP.of_abs_le_off (BigOP.const' 2) hbad fun n ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hω
    have h2 := abs_div_sub_one_lt ((E' n).mse0_pos hσ ω) one_pos (lt_min hω hω)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_sub_abs_le_abs_sub (Y n ω) 1
    simp only [hY_def, abs_one] at this ⊢
    linarith
  -- Slutsky, the perturbation, and portmanteau
  have hW := TendstoInDistribution.mul_of_tendstoInMeasure_one hΛD hY
    (fun n => (hYm n).aemeasurable)
  have hdiff : LittleOP P (fun n ω => Y n ω * (E' n).LambdaT sigEps ω - Y n ω * Λ n ω) :=
    (LittleOP.Bmul hYB hΛ).congr_eventually (Eventually.of_forall fun n ω => by ring)
  have hlim := limsup_le_cdf_of_littleOP hW hdiff α
  -- comparison: on `{V_T ≠ 0}`, the statistic is `≥ (b_T/V_T) Λ_T`
  have hle : ∀ n, P {ω | Real.sqrt ((E' n).m : ℝ)
        * ((E' n).Rtilde2 sigEps ω - ((E' n).sample ω).RLB) / (E' n).sigR2 sigEps ω < α}
      ≤ P {ω | Y n ω * (E' n).LambdaT sigEps ω ≤ α}
        + P {ω | 1 / 2 ≤ |((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1|} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hD : ((E' n).sample ω).D = 0
    · right
      rw [hD, zero_div, zero_sub, abs_neg, abs_one]
      norm_num
    by_cases hR0 : (E' n).sigR2 sigEps ω = 0
    · rw [hR0, div_zero] at hω
      exact absurd (hω.trans_le hα) (lt_irrefl 0)
    left
    rw [(E' n).stat_eq hσ ω hD hR0] at hω
    have hnn : 0 ≤ Real.sqrt ((E' n).m : ℝ) * ((E' n).sample ω).Bhat
        / ((E' n).mse0 sigEps ω * (1 + ((E' n).sample ω).Lhat) * (E' n).sigR2 sigEps ω) := by
      have := (E' n).Bhat_nonneg' ω
      have := ((E' n).sample ω).Lhat_nonneg
      have := (E' n).mse0_pos hσ ω
      have := Real.sqrt_nonneg ((E' n).sigR22 sigEps ω)
      unfold Experiment.sigR2
      positivity
    simp only [hY_def]
    linarith
  calc limsup (fun n => P {ω | Real.sqrt ((E' n).m : ℝ)
          * ((E' n).Rtilde2 sigEps ω - ((E' n).sample ω).RLB) / (E' n).sigR2 sigEps ω < α}) atTop
      ≤ limsup (fun n => P {ω | Y n ω * (E' n).LambdaT sigEps ω ≤ α}
          + P {ω | 1 / 2 ≤ |((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1|}) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ ≤ limsup (fun n => P {ω | Y n ω * (E' n).LambdaT sigEps ω ≤ α}) atTop
          + limsup (fun n => P {ω | 1 / 2 ≤ |((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1|})
            atTop := ENNReal.limsup_add_le _ _
    _ = limsup (fun n => P {ω | Y n ω * (E' n).LambdaT sigEps ω ≤ α}) atTop := by
        rw [hbad.limsup_eq, add_zero]
    _ ≤ _ := hlim

/-! ### The transfer of `σ_{R²}`, `σ̂_{R²}` and `Λ_T` from `f̂_⊥` to `f̂` -/

omit mΩ in
/-- `|x/b| ≤ |c⁻¹x|` for `0 < c ≤ b`. -/
lemma abs_div_le_abs_one_div_mul {x b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
    |x / b| ≤ |1 / c * x| := by
  rw [abs_div, abs_of_pos (hc.trans_le hcb), abs_mul, abs_of_pos (one_div_pos.2 hc),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hcb

namespace Experiment
variable (E : Experiment Ω)
omit mΩ

/-- `Σ₁₁/b²` (`b = MSE(0)`). -/
noncomputable def nU (σ2 : ℝ) (ω : Ω) : ℝ := E.Sig11 σ2 ω / E.mse0 σ2 ω ^ 2
/-- `\widehat{MSE}/b`. -/
noncomputable def nR (σ2 : ℝ) (ω : Ω) : ℝ := E.mseHat σ2 ω / E.mse0 σ2 ω
/-- `Σ₂₂/b²` (does not involve the weights). -/
noncomputable def nV (σ2 : ℝ) (ω : Ω) : ℝ := E.Sig22 σ2 ω / E.mse0 σ2 ω ^ 2
/-- `Σ₁₂/b²`. -/
noncomputable def nW (σ2 : ℝ) (ω : Ω) : ℝ := E.Sig12 σ2 ω / E.mse0 σ2 ω ^ 2
/-- `(1 + 𝓛̂)²σ²_{R²} = Σ₁₁/b² + (â/b)²Σ₂₂/b² − 2(â/b)Σ₁₂/b²` (`sigR22_mul`). -/
noncomputable def nS (σ2 : ℝ) (ω : Ω) : ℝ :=
  E.nU σ2 ω + E.nR σ2 ω ^ 2 * E.nV σ2 ω - 2 * E.nR σ2 ω * E.nW σ2 ω

lemma nV_withK (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (σ2 : ℝ) (ω : Ω) :
    (E.withK K).nV σ2 ω = E.nV σ2 ω := rfl

lemma Sig12_withK (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (σ2 : ℝ) (ω : Ω) :
    (E.withK K).Sig12 σ2 ω
      = 2 * σ2 ^ 2 + 4 * σ2 * avgO (fun t => (E.sample ω).fO t * (E.withK K).gvec ω t) := rfl

lemma pivC_withK (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).pivC ω
      = (E.sample ω).D - avgO (fun t => (E.sample ω).yO t * ((E.withK K).sample ω).fhat t) :=
  rfl

lemma pivA2_withK (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).pivA2 ω = (E.sample ω).D ^ 2 * (2 - (E.m : ℝ) / E.T * (E.withK K).sigV2 ω
      - 4 * (1 + ((E.withK K).sample ω).Lhat)) - 2 * ((E.withK K).sample ω).mse ^ 2
      + 4 * (E.sample ω).D * ((E.withK K).sample ω).mse := rfl

lemma pivA1_withK (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).pivA1 ω = (E.sample ω).D ^ 2 * (4 * ((E.m : ℝ) / E.T) * (E.withK K).Qhat ω
      + 4 * ((E.withK K).sample ω).mse) + 4 * ((E.withK K).sample ω).mse ^ 2 * (E.sample ω).D
      - 8 * (E.sample ω).D * ((E.withK K).sample ω).mse * (E.withK K).pivC ω := rfl

lemma sigR22_eq_nS {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) :
    E.sigR22 σ2 ω = E.nS σ2 ω / (1 + (E.sample ω).Lhat) ^ 2 := by
  have hL : (1 + (E.sample ω).Lhat) ≠ 0 := by
    have := (E.sample ω).Lhat_nonneg; positivity
  rw [eq_div_iff (pow_ne_zero 2 hL), mul_comm, E.sigR22_mul hσ ω]
  rfl

/-- The numerator of `Λ_T`: `√T_OOS (ΔU/b − âΔV/b²)`, so that `Λ_T = num/{(1 + 𝓛̂)σ_{R²}}`. -/
noncomputable def lamNum (σ2 : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (E.m : ℝ) * (((E.sample ω).mse - E.mseHat σ2 ω) / E.mse0 σ2 ω
    - E.mseHat σ2 ω * ((E.sample ω).D - E.mse0 σ2 ω) / E.mse0 σ2 ω ^ 2)

lemma lamNum_withK (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (σ2 : ℝ) (ω : Ω) :
    (E.withK K).lamNum σ2 ω = Real.sqrt (E.m : ℝ) * ((((E.withK K).sample ω).mse
      - (E.withK K).mseHat σ2 ω) / E.mse0 σ2 ω
      - (E.withK K).mseHat σ2 ω * ((E.sample ω).D - E.mse0 σ2 ω) / E.mse0 σ2 ω ^ 2) := rfl

lemma LambdaT_eq_num (σ2 : ℝ) (ω : Ω) :
    E.LambdaT σ2 ω = E.lamNum σ2 ω / ((1 + (E.sample ω).Lhat) * E.sigR2 σ2 ω) := by
  simp only [LambdaT, lamNum]
  ring

/-- `σ̂²_{R²} = S(A₂, A₁, x̄)/{(1 + 𝓛̂)²D⁴}`. -/
lemma sigHat2_eq {ι : Type} (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    E.sigHat2 Kg ω = supPoly (E.pivA2 ω) (E.pivA1 ω) (E.xbar Kg ω)
      / ((1 + (E.sample ω).Lhat) ^ 2 * (E.sample ω).D ^ 4) := rfl

end Experiment

/-- `MSE_OOS(f̂) − MSE_OOS(f̂_⊥) = o_p(1)` (in the proof of Theorem I.1(b),
`MSE_OOS(f̂) − MSE_OOS(f̂_⊥) = 𝓑̂ − 𝓑̂_⊥ + σ_ε²(𝓛̂ − 𝓛̂_⊥) + o_p(T^{−1/2})`), from the
comparison of `f̂` with `f̂_⊥` (`FeedbackCltConclusion`). -/
lemma FeedbackCltConclusion.mse_sub {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Experiment Ω}
    {Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {σ : ℝ}
    (h : FeedbackCltConclusion P E Kf σ) (hT : ∀ᶠ n in atTop, 0 < (E n).T) :
    LittleOP P (fun n ω => (((E n).withK (Kf n)).sample ω).mse - ((E n).sample ω).mse) := by
  have hpv := LittleOP.of_sqrt_mul (t := fun n => ((E n).T : ℝ))
    (hT.mono fun n hn => Nat.one_le_cast.2 hn) h.pivot
  exact ((hpv.add' h.Bhat).add' (h.Lhat.const_mul σ)).congr_eventually
    (Eventually.of_forall fun n ω => by ring)

/-- `\widehat{MSE}(f̂)/b − \widehat{MSE}(f̂_⊥)/b = o_p(1)` (`b = MSE(0) ≥ σ_ε²`). -/
lemma FeedbackCltConclusion.nR_sub {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Experiment Ω}
    {Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {σ : ℝ} (hσ : 0 < σ)
    (h : FeedbackCltConclusion P E Kf σ) :
    LittleOP P (fun n ω => ((E n).withK (Kf n)).nR σ ω - (E n).nR σ ω) := by
  refine LittleOP.of_abs_le ((h.Bhat.add' (h.Lhat.const_mul σ)).const_mul (1 / σ)) fun n ω => ?_
  have hbσ : σ ≤ (E n).mse0 σ ω := by
    have := (E n).a_nonneg ω; rw [Experiment.mse0]; linarith
  simp only [Experiment.nR, Experiment.withK_mse0]
  rw [← sub_div]
  have e : ((E n).withK (Kf n)).mseHat σ ω - (E n).mseHat σ ω
      = ((((E n).withK (Kf n)).sample ω).Bhat - ((E n).sample ω).Bhat)
        + σ * ((((E n).withK (Kf n)).sample ω).Lhat - ((E n).sample ω).Lhat) := by
    simp only [Experiment.mseHat]; ring
  rw [e]
  exact abs_div_le_abs_one_div_mul hσ hbσ

/-- `\widehat{MSE}/b = O_p(1)` from `𝓑̂, 𝓛̂ = O_p(1)`. -/
lemma bigOP_nR {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Experiment Ω} {σ : ℝ} (hσ : 0 < σ)
    (hL : BigOP P (fun n ω => ((E n).sample ω).Lhat))
    (hB : BigOP P (fun n ω => ((E n).sample ω).Bhat)) :
    BigOP P (fun n ω => (E n).nR σ ω) := by
  have hmh : BigOP P (fun n ω => (E n).mseHat σ ω) :=
    hB.add' ((BigOP.const' σ).mul' ((BigOP.const' 1).add' hL))
  refine BigOP.of_abs_le' ((BigOP.const' (1 / σ)).mul' hmh) fun n ω => ?_
  have hbσ : σ ≤ (E n).mse0 σ ω := by
    have := (E n).a_nonneg ω; rw [Experiment.mse0]; linarith
  exact abs_div_le_abs_one_div_mul hσ hbσ

/-- **`σ²_{R²}(f̂) − σ²_{R²}(f̂_⊥) = o_p(1)`** (proof of Theorem I.1(b): the entries of `Σ` and
`\widehat{MSE}` change by `o_p(1)`), and `σ²_{R²}(f̂_⊥) = O_p(1)`. The `O_p(1)` inputs are
fields of `PerpTightness` (`𝓛̂_⊥, 𝓑̂_⊥, σ²_{V,⊥}, σ²_{I,⊥} = O_p(1)`) and `T_OOS/T = O(1)`. -/
theorem caseB_sigR22_sub {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ : ℝ} (hσ : 0 < σ) (Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m) (hs : BigO1 (fun n => (E n).pivS))
    (hfb : FeedbackCltConclusion P E Kf σ)
    (hL : BigOP P (fun n ω => ((E n).sample ω).Lhat))
    (hB : BigOP P (fun n ω => ((E n).sample ω).Bhat))
    (hV : BigOP P (fun n ω => (E n).sigV2 ω)) (hI : BigOP P (fun n ω => (E n).sigI2 ω)) :
    LittleOP P (fun n ω => ((E n).withK (Kf n)).sigR22 σ ω - (E n).sigR22 σ ω) ∧
      BigOP P (fun n ω => (E n).sigR22 σ ω) := by
  have hbσ : ∀ n ω, σ ≤ (E n).mse0 σ ω := fun n ω => by
    have := (E n).a_nonneg ω; rw [Experiment.mse0]; linarith
  have hbσ2 : ∀ n ω, σ ^ 2 ≤ (E n).mse0 σ ω ^ 2 := fun n ω =>
    pow_le_pow_left₀ hσ.le (hbσ n ω) 2
  have hsB : BigOP P (fun n (_ : Ω) => (E n).pivS) := BigOP.of_bigO1 hs
  have dL := hfb.Lhat
  have dB := hfb.Bhat
  have dV := hfb.sigV2
  have dI := hfb.sigI2
  have dG := hfb.fGap
  -- `Σ₁₁`
  have hS11 : LittleOP P (fun n ω => ((E n).withK (Kf n)).Sig11 σ ω - (E n).Sig11 σ ω) := by
    have h := (((LittleOP.Bmul hsB dV).const_mul (σ ^ 2)).add'
      ((LittleOP.Bmul hsB dI).const_mul σ)).add' ((dB.add' (dL.const_mul σ)).const_mul (4 * σ))
    refine h.congr_eventually ?_
    filter_upwards [hTm] with n hn ω
    rw [((E n).withK (Kf n)).Sig11_eq hn.1 hn.2, (E n).Sig11_eq hn.1 hn.2,
      Experiment.withK_pivS]
    ring
  have hS11B : BigOP P (fun n ω => (E n).Sig11 σ ω) := by
    have h := (((BigOP.const' (2 * σ ^ 2)).add' ((hsB.mul' hV).mul' (BigOP.const' (σ ^ 2)))).add'
      ((hsB.mul' hI).mul' (BigOP.const' σ))).add'
      ((BigOP.const' (4 * σ)).mul' (hB.add' ((BigOP.const' σ).mul' hL)))
    refine h.congr_ev ?_
    filter_upwards [hTm] with n hn ω
    rw [(E n).Sig11_eq hn.1 hn.2]
    ring
  have hU : LittleOP P (fun n ω => ((E n).withK (Kf n)).nU σ ω - (E n).nU σ ω) := by
    refine LittleOP.of_abs_le (hS11.const_mul (1 / σ ^ 2)) fun n ω => ?_
    simp only [Experiment.nU, Experiment.withK_mse0]
    rw [← sub_div]
    exact abs_div_le_abs_one_div_mul (by positivity) (hbσ2 n ω)
  have hUB : BigOP P (fun n ω => (E n).nU σ ω) :=
    BigOP.of_abs_le' ((BigOP.const' (1 / σ ^ 2)).mul' hS11B) fun n ω =>
      abs_div_le_abs_one_div_mul (by positivity) (hbσ2 n ω)
  have hR := hfb.nR_sub hσ
  have hRB : BigOP P (fun n ω => (E n).nR σ ω) := bigOP_nR hσ hL hB
  have hRB' : BigOP P (fun n ω => ((E n).withK (Kf n)).nR σ ω) :=
    (hRB.add' hR.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  have hVB : BigOP P (fun n ω => (E n).nV σ ω) := by
    refine BigOP.of_abs_le' (BigOP.const' 4) fun n ω => ?_
    have hb := (E n).mse0_pos hσ ω
    have h1 := (E n).Sig22_nonneg hσ ω
    have h2 := (E n).Sig22_le hσ ω
    rw [Experiment.nV, abs_of_nonneg (by positivity), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      div_le_iff₀ (by positivity)]
    exact h2
  have hW : LittleOP P (fun n ω => ((E n).withK (Kf n)).nW σ ω - (E n).nW σ ω) := by
    refine LittleOP.of_abs_le ((dG.const_mul (4 * σ)).const_mul (1 / σ ^ 2)) fun n ω => ?_
    simp only [Experiment.nW, Experiment.withK_mse0]
    rw [← sub_div]
    have e : ((E n).withK (Kf n)).Sig12 σ ω - (E n).Sig12 σ ω
        = 4 * σ * (avgO (fun t => ((E n).sample ω).fO t * ((E n).withK (Kf n)).gvec ω t)
          - avgO (fun t => ((E n).sample ω).fO t * (E n).gvec ω t)) := by
      rw [Experiment.Sig12_withK, Experiment.Sig12]; ring
    rw [e]
    exact abs_div_le_abs_one_div_mul (by positivity) (hbσ2 n ω)
  have hWB : BigOP P (fun n ω => (E n).nW σ ω) := by
    refine BigOP.of_abs_le' ((BigOP.const' 2).add' ((BigOP.const' (2 / σ)).mul' hB))
      fun n ω => ?_
    have hb := (E n).mse0_pos hσ ω
    have h12 := (E n).abs_Sig12_le hσ ω
    have hB0 := (E n).Bhat_nonneg' ω
    have hb' := hbσ n ω
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 + 2 / σ * ((E n).sample ω).Bhat),
      Experiment.nW, abs_div, abs_of_pos (pow_pos hb 2), div_le_iff₀ (pow_pos hb 2)]
    have k2 : 2 / σ * ((E n).sample ω).Bhat * σ ^ 2
        ≤ 2 / σ * ((E n).sample ω).Bhat * (E n).mse0 σ ω ^ 2 :=
      mul_le_mul_of_nonneg_left (hbσ2 n ω) (by positivity)
    have k3 : 2 / σ * ((E n).sample ω).Bhat * σ ^ 2 = 2 * σ * ((E n).sample ω).Bhat := by
      field_simp
    have k1 : σ * (E n).mse0 σ ω ≤ (E n).mse0 σ ω ^ 2 := by nlinarith
    nlinarith
  have hWB' : BigOP P (fun n ω => ((E n).withK (Kf n)).nW σ ω) :=
    (hWB.add' hW.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  -- `(1 + 𝓛̂)²σ²_{R²}`
  have hS : LittleOP P (fun n ω => ((E n).withK (Kf n)).nS σ ω - (E n).nS σ ω) := by
    have h := (hU.add' (hR.mulB ((hRB'.add' hRB).mul' hVB))).sub'
      (((hR.mulB hWB').add' (LittleOP.Bmul hRB hW)).const_mul 2)
    refine h.congr_eventually (Eventually.of_forall fun n ω => ?_)
    simp only [Experiment.nS, Experiment.nV_withK]
    ring
  have hSB : BigOP P (fun n ω => (E n).nS σ ω) :=
    ((hUB.add' ((hRB.mul' hRB).mul' hVB)).add' ((BigOP.const' (-2)).mul' (hRB.mul' hWB))).congr_ev
      (Eventually.of_forall fun n ω => by simp only [Experiment.nS]; ring)
  refine ⟨?_, ?_⟩
  · refine LittleOP.of_abs_le (hS.abs'.add'
      (LittleOP.Bmul ((BigOP.const' 2).mul' (BigOP.abs hSB)) dL.abs')) fun n ω => ?_
    rw [((E n).withK (Kf n)).sigR22_eq_nS hσ, (E n).sigR22_eq_nS hσ]
    exact (abs_div_one_add_sq_sub_le (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)).trans
      (le_abs_self _)
  · refine BigOP.of_abs_le' (BigOP.abs hSB) fun n ω => ?_
    have hL0 := ((E n).sample ω).Lhat_nonneg
    rw [(E n).sigR22_eq_nS hσ, abs_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (1 + ((E n).sample ω).Lhat) ^ 2)]
    exact div_le_self (abs_nonneg _) (by nlinarith)

/-- **`σ̂_{R²}(f̂) − σ̂_{R²}(f̂_⊥) = o_p(1)`** (proof of Theorem I.1(b)): the arguments
`D, M, C, 𝓛̂(z), σ_V², T T_OOS⁻²‖q̂_OOS‖², x̄` of (I.41) move by `o_p(1)` (by the comparison
of `f̂` with `f̂_⊥` at every grid penalty), they are `O_p(1)` (`D`, `M`, `𝓛̂`, `M(u)`,
`A₁`, `A₂` here; `C` and `x̄` follow), and `D` is bounded away from zero, so the explicit
modulus of continuity (`abs_supPoly_sub_le`, `abs_div_one_add_sq_sub_le`) gives the claim. -/
theorem caseB_sigHat_sub {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ : ℝ} {ι : Type} [Fintype ι]
    (Kp Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (z : ι)
    (hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m) (hs : BigO1 (fun n => (E n).pivS))
    (hfb : ∀ u, FeedbackCltConclusion P (fun n => (E n).withK (Kp n u)) (fun n => Kg n u) σ)
    (hfbz : FeedbackCltConclusion P E (fun n => Kg n z) σ)
    (hD : BigOP P (fun n ω => ((E n).sample ω).D))
    (hDc : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D))
    (hM : BigOP P (fun n ω => ((E n).sample ω).mse))
    (hMu : ∀ u, BigOP P (fun n ω => (((E n).withK (Kp n u)).sample ω).mse))
    (hA1 : BigOP P (fun n ω => (E n).pivA1 ω)) (hA2 : BigOP P (fun n ω => (E n).pivA2 ω)) :
    LittleOP P (fun n ω => ((E n).withK (Kg n z)).sigHat (Kg n) ω - (E n).sigHat (Kp n) ω) := by
  classical
  have : Nonempty ι := ⟨z⟩
  have hT : ∀ᶠ n in atTop, 0 < (E n).T := hTm.mono fun n hn => hn.1
  have hsB : BigOP P (fun n (_ : Ω) => (E n).pivS) := BigOP.of_bigO1 hs
  -- the ratios `MSE/(1 + 𝓛̂)` at every grid point
  have hrat : ∀ u, LittleOP P (fun n ω =>
      (((E n).withK (Kg n u)).sample ω).mse / (1 + (((E n).withK (Kg n u)).sample ω).Lhat)
      - (((E n).withK (Kp n u)).sample ω).mse
        / (1 + (((E n).withK (Kp n u)).sample ω).Lhat)) := by
    intro u
    have dM : LittleOP P (fun n ω => (((E n).withK (Kg n u)).sample ω).mse
        - (((E n).withK (Kp n u)).sample ω).mse) := (hfb u).mse_sub hT
    have dL : LittleOP P (fun n ω => (((E n).withK (Kg n u)).sample ω).Lhat
        - (((E n).withK (Kp n u)).sample ω).Lhat) := (hfb u).Lhat
    refine LittleOP.of_abs_le (dM.abs'.add' (LittleOP.Bmul (BigOP.abs (hMu u)) dL.abs'))
      fun n ω => ?_
    exact (abs_div_one_add_sub_le (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)).trans
      (le_abs_self _)
  -- `x̄`
  have hxb : LittleOP P (fun n ω => ((E n).withK (Kg n z)).xbar (Kg n) ω
      - (E n).xbar (Kp n) ω) := by
    refine LittleOP.of_abs_le (LittleOP.finset_sum Finset.univ fun u _ => (hrat u).abs')
      fun n ω => ?_
    exact (abs_ciInf_sub_ciInf_le
      (fun u => (((E n).withK (Kg n u)).sample ω).mse
        / (1 + (((E n).withK (Kg n u)).sample ω).Lhat))
      (fun u => (((E n).withK (Kp n u)).sample ω).mse
        / (1 + (((E n).withK (Kp n u)).sample ω).Lhat))).trans (le_abs_self _)
  have hxbB : BigOP P (fun n ω => (E n).xbar (Kp n) ω) := by
    refine BigOP.of_abs_le' (hMu z) fun n ω => ?_
    rw [abs_of_nonneg ((E n).xbar_nonneg (Kp n) ω)]
    refine (ciInf_le (Set.finite_range _).bddBelow z).trans ?_
    refine (div_le_self (((E n).withK (Kp n z)).mse_nonneg ω) ?_).trans (le_abs_self _)
    linarith [Sample.Lhat_nonneg ((((E n).withK (Kp n z)).sample ω))]
  have hxbB' : BigOP P (fun n ω => ((E n).withK (Kg n z)).xbar (Kg n) ω) :=
    (hxbB.add' hxb.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  -- the reporting-point differences
  have dM : LittleOP P (fun n ω => (((E n).withK (Kg n z)).sample ω).mse
      - ((E n).sample ω).mse) := hfbz.mse_sub hT
  have dL := hfbz.Lhat
  have dV := hfbz.sigV2
  have dQ := hfbz.Qhat
  have dY := hfbz.yfhat
  have hM' : BigOP P (fun n ω => (((E n).withK (Kg n z)).sample ω).mse) :=
    (hM.add' dM.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  -- `C = D − E_OOS[y f̂]`
  have hC : BigOP P (fun n ω => (E n).pivC ω) := by
    refine BigOP.of_abs_le' ((hD.mul' (BigOP.const' (5 / 2))).add' hM) fun n ω => ?_
    have h := abs_avgO_mul_le ((E n).sample ω).yO ((E n).sample ω).fhat
    have hD0 := (E n).D_nonneg ω
    have hM0 := (E n).mse_nonneg ω
    change _ ≤ 3 / 2 * ((E n).sample ω).D + ((E n).sample ω).mse at h
    refine le_trans ?_ (le_abs_self _)
    change |((E n).sample ω).D
      - avgO (fun t => ((E n).sample ω).yO t * ((E n).sample ω).fhat t)| ≤ _
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [abs_le]; constructor <;> linarith
  have dC : LittleOP P (fun n ω => ((E n).withK (Kg n z)).pivC ω - (E n).pivC ω) := by
    refine (dY.const_mul (-1)).congr_eventually (Eventually.of_forall fun n ω => ?_)
    rw [Experiment.pivC_withK, Experiment.pivC]
    ring
  have hC' : BigOP P (fun n ω => ((E n).withK (Kg n z)).pivC ω) :=
    (hC.add' dC.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  -- `A₂`, `A₁`
  have hD2 := hD.mul' hD
  have hA2d : LittleOP P (fun n ω => ((E n).withK (Kg n z)).pivA2 ω - (E n).pivA2 ω) := by
    have h := ((LittleOP.Bmul hD2 (((LittleOP.Bmul hsB dV).const_mul (-1)).add'
      (dL.const_mul (-4)))).add' ((LittleOP.mulB dM (hM'.add' hM)).const_mul (-2))).add'
      ((LittleOP.Bmul hD dM).const_mul 4)
    refine h.congr_eventually (Eventually.of_forall fun n ω => ?_)
    rw [Experiment.pivA2_withK, Experiment.pivA2, Experiment.pivS]
    ring
  have hA1d : LittleOP P (fun n ω => ((E n).withK (Kg n z)).pivA1 ω - (E n).pivA1 ω) := by
    have h := ((LittleOP.Bmul hD2 (((LittleOP.Bmul hsB dQ).const_mul 4).add'
      (dM.const_mul 4))).add' ((LittleOP.Bmul hD (LittleOP.mulB dM (hM'.add' hM))).const_mul 4)).sub'
      ((LittleOP.Bmul hD ((LittleOP.mulB dM hC').add' (LittleOP.Bmul hM dC))).const_mul 8)
    refine h.congr_eventually (Eventually.of_forall fun n ω => ?_)
    rw [Experiment.pivA1_withK, Experiment.pivA1, Experiment.pivS]
    ring
  have hA2B' : BigOP P (fun n ω => ((E n).withK (Kg n z)).pivA2 ω) :=
    (hA2.add' hA2d.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  have hA1B' : BigOP P (fun n ω => ((E n).withK (Kg n z)).pivA1 ω) :=
    (hA1.add' hA1d.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  -- `S(A₂, A₁, x̄)`
  have hXB := hxbB.add' hxbB'
  have hSd : LittleOP P (fun n ω =>
      supPoly (((E n).withK (Kg n z)).pivA2 ω) (((E n).withK (Kg n z)).pivA1 ω)
        (((E n).withK (Kg n z)).xbar (Kg n) ω)
      - supPoly ((E n).pivA2 ω) ((E n).pivA1 ω) ((E n).xbar (Kp n) ω)) := by
    have h := ((LittleOP.mulB hA2d.abs' (hXB.mul' hXB)).add' (LittleOP.mulB hA1d.abs' hXB)).add'
      (LittleOP.mulB hxb.abs' ((((BigOP.const' 2).mul' hXB).mul'
        ((BigOP.abs hA2).add' (BigOP.abs hA2B'))).add' (BigOP.abs hA1) |>.add'
          (BigOP.abs hA1B')))
    refine LittleOP.of_abs_le h fun n ω => ?_
    exact (abs_supPoly_sub_le ((E n).xbar_nonneg (Kp n) ω)
      (((E n).withK (Kg n z)).xbar_nonneg (Kg n) ω)).trans (le_abs_self _)
  have hSB : BigOP P (fun n ω => supPoly ((E n).pivA2 ω) ((E n).pivA1 ω) ((E n).xbar (Kp n) ω)) :=
    BigOP.of_abs_le' (((BigOP.abs hA2).mul' (hxbB.mul' hxbB)).add' ((BigOP.abs hA1).mul' hxbB))
      fun n ω => by
        have h0 := (E n).xbar_nonneg (Kp n) ω
        rw [abs_of_nonneg (supPoly_nonneg h0)]
        exact (supPoly_le h0).trans (le_abs_self _)
  -- `σ̂²_{R²}`
  obtain ⟨c, hc, hDc'⟩ := hDc
  have hsh2 : LittleOP P (fun n ω => ((E n).withK (Kg n z)).sigHat2 (Kg n) ω
      - (E n).sigHat2 (Kp n) ω) := by
    refine LittleOP.of_abs_le_off (B := fun n => {ω | ((E n).sample ω).D < c})
      (((hSd.abs'.add' (LittleOP.Bmul ((BigOP.const' 2).mul' (BigOP.abs hSB)) dL.abs')).const_mul
        (1 / c ^ 4))) hDc' fun n ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    show |supPoly (((E n).withK (Kg n z)).pivA2 ω) (((E n).withK (Kg n z)).pivA1 ω)
          (((E n).withK (Kg n z)).xbar (Kg n) ω)
          / ((1 + (((E n).withK (Kg n z)).sample ω).Lhat) ^ 2 * ((E n).sample ω).D ^ 4)
        - supPoly ((E n).pivA2 ω) ((E n).pivA1 ω) ((E n).xbar (Kp n) ω)
          / ((1 + ((E n).sample ω).Lhat) ^ 2 * ((E n).sample ω).D ^ 4)| ≤ _
    set S' := supPoly (((E n).withK (Kg n z)).pivA2 ω) (((E n).withK (Kg n z)).pivA1 ω)
        (((E n).withK (Kg n z)).xbar (Kg n) ω)
    set S := supPoly ((E n).pivA2 ω) ((E n).pivA1 ω) ((E n).xbar (Kp n) ω)
    set L' := (((E n).withK (Kg n z)).sample ω).Lhat
    set L := ((E n).sample ω).Lhat
    set D := ((E n).sample ω).D
    have hD0 : 0 < D := hc.trans_le hω
    have hL0 : 0 ≤ L := Sample.Lhat_nonneg _
    have hL0' : 0 ≤ L' := Sample.Lhat_nonneg _
    have e : S' / ((1 + L') ^ 2 * D ^ 4) - S / ((1 + L) ^ 2 * D ^ 4)
        = (S' / (1 + L') ^ 2 - S / (1 + L) ^ 2) / D ^ 4 := by
      rw [sub_div, div_div, div_div]
    rw [e, abs_div, abs_of_pos (pow_pos hD0 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / c ^ 4 * (|S' - S| + 2 * |S| * |L' - L|))]
    have k := abs_div_one_add_sq_sub_le (a := S) (a' := S') hL0 hL0'
    calc |S' / (1 + L') ^ 2 - S / (1 + L) ^ 2| / D ^ 4
        ≤ (|S' - S| + 2 * |S| * |L' - L|) / D ^ 4 :=
          div_le_div_of_nonneg_right k (by positivity)
      _ ≤ (|S' - S| + 2 * |S| * |L' - L|) / c ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hc.le hω 4)
      _ = 1 / c ^ 4 * (|S' - S| + 2 * |S| * |L' - L|) := by ring
  exact LittleOP.sqrt_sub (X := fun n ω => ((E n).withK (Kg n z)).sigHat2 (Kg n) ω)
    (Y := fun n ω => (E n).sigHat2 (Kp n) ω) hsh2

/-- **`Λ_T(f̂) − Λ_T(f̂_⊥) = o_p(1)`** (proof of Theorem I.1(b): `ΔV` does not depend on the
forecast, `√T_OOS ΔU` changes by `o_p(1)` by the pivot comparison of Proposition G.2 or G.3 and
`T_OOS/T = O(1)`, `\widehat{MSE}` by `o_p(1)` against `√T_OOS ΔV/b = O_p(1)`, and
`(1 + 𝓛̂)σ_{R²}` by `o_p(1)` with `σ_{R²,⊥} ≥ c` w.p. → 1).
`Λ_T(f̂_⊥) = O_p(1)` is the tightness of its normal limit. -/
theorem caseB_lambdaT_sub {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ : ℝ} (hσ : 0 < σ) (Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m) (hs : BigO1 (fun n => (E n).pivS))
    (hfb : FeedbackCltConclusion P E Kf σ)
    (hL : BigOP P (fun n ω => ((E n).sample ω).Lhat))
    (hσd : LittleOP P (fun n ω => ((E n).withK (Kf n)).sigR2 σ ω - (E n).sigR2 σ ω))
    (hσB : BigOP P (fun n ω => (E n).sigR2 σ ω))
    (hnd : AwayFromZeroInProb P (fun n ω => (E n).sigR2 σ ω))
    (hΛ : BigOP P (fun n ω => (E n).LambdaT σ ω))
    (hZ : BigOP P (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((E n).sample ω).D / (E n).mse0 σ ω - 1))) :
    LittleOP P (fun n ω => ((E n).withK (Kf n)).LambdaT σ ω - (E n).LambdaT σ ω) := by
  have hsB : BigOP P (fun n (_ : Ω) => (E n).pivS) := BigOP.of_bigO1 hs
  have dL := hfb.Lhat
  -- `√T_OOS (ΔU(f̂) − ΔU(f̂_⊥))/b = o_p(1)`, via `√T_OOS = √(T_OOS/T) √T`
  have hpiv0 : LittleOP P (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((((E n).withK (Kf n)).sample ω).mse - ((E n).withK (Kf n)).mseHat σ ω)
        - (((E n).sample ω).mse - (E n).mseHat σ ω))) := by
    refine (LittleOP.Bmul hsB.sqrt hfb.pivot).congr_eventually ?_
    filter_upwards [hTm] with n hn ω
    have hT0 : ((E n).T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
    have e1 : (E n).pivS * (E n).T = (E n).m := by rw [Experiment.pivS]; field_simp
    rw [← mul_assoc, ← Real.sqrt_mul (E n).pivS_nonneg, e1]
    simp only [Experiment.mseHat]
    ring
  have hpiv : LittleOP P (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((((E n).withK (Kf n)).sample ω).mse - ((E n).withK (Kf n)).mseHat σ ω)
        - (((E n).sample ω).mse - (E n).mseHat σ ω)) / (E n).mse0 σ ω) := by
    refine LittleOP.of_abs_le (hpiv0.const_mul (1 / σ)) fun n ω => ?_
    have hbσ : σ ≤ (E n).mse0 σ ω := by
      have := (E n).a_nonneg ω; rw [Experiment.mse0]; linarith
    exact abs_div_le_abs_one_div_mul hσ hbσ
  -- the numerator
  have hR := hfb.nR_sub hσ
  have dnum : LittleOP P (fun n ω => ((E n).withK (Kf n)).lamNum σ ω - (E n).lamNum σ ω) := by
    refine (hpiv.sub' (hR.mulB hZ)).congr_eventually (Eventually.of_forall fun n ω => ?_)
    have hb := ((E n).mse0_pos hσ ω).ne'
    rw [Experiment.lamNum_withK, Experiment.lamNum]
    simp only [Experiment.nR, Experiment.withK_mse0]
    field_simp
    ring
  -- the denominator `(1 + 𝓛̂)σ_{R²}`
  have hσB' : BigOP P (fun n ω => ((E n).withK (Kf n)).sigR2 σ ω) :=
    (hσB.add' hσd.bigOP).congr_ev (Eventually.of_forall fun n ω => by ring)
  have dden : LittleOP P (fun n ω =>
      (1 + (((E n).withK (Kf n)).sample ω).Lhat) * ((E n).withK (Kf n)).sigR2 σ ω
      - (1 + ((E n).sample ω).Lhat) * (E n).sigR2 σ ω) :=
    ((dL.mulB hσB').add' (LittleOP.Bmul ((BigOP.const' 1).add' hL) hσd)).congr_eventually
      (Eventually.of_forall fun n ω => by ring)
  obtain ⟨c, hc, hσc⟩ := hnd
  have hB : Tendsto (fun n => P ({ω | (E n).sigR2 σ ω < c} ∪ {ω | c / 2 ≤
      |(1 + (((E n).withK (Kf n)).sample ω).Lhat) * ((E n).withK (Kf n)).sigR2 σ ω
        - (1 + ((E n).sample ω).Lhat) * (E n).sigR2 σ ω|})) atTop (𝓝 0) := by
    have h := hσc.add (dden (c / 2) (half_pos hc))
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => measure_union_le _ _
  refine LittleOP.of_abs_le_off ((dnum.abs'.add' (LittleOP.Bmul (BigOP.abs hΛ) dden.abs')).const_mul
    (2 / c)) hB fun n ω hω => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hω
  obtain ⟨h1, h2⟩ := hω
  have hσR0 : 0 ≤ (E n).sigR2 σ ω := Real.sqrt_nonneg _
  have hdσ : (E n).sigR2 σ ω ≤ (1 + ((E n).sample ω).Lhat) * (E n).sigR2 σ ω := by
    nlinarith [((E n).sample ω).Lhat_nonneg]
  rw [((E n).withK (Kf n)).LambdaT_eq_num, (E n).LambdaT_eq_num]
  set nm' := ((E n).withK (Kf n)).lamNum σ ω
  set nm := (E n).lamNum σ ω
  set d' := (1 + (((E n).withK (Kf n)).sample ω).Lhat) * ((E n).withK (Kf n)).sigR2 σ ω
  set d := (1 + ((E n).sample ω).Lhat) * (E n).sigR2 σ ω
  have hd : c ≤ d := le_trans h1 hdσ
  have hd' : c / 2 ≤ d' := by
    have := neg_abs_le (d' - d)
    linarith
  have hd'0 : 0 < d' := by linarith
  have hd0 : 0 < d := by linarith
  have e : nm' / d' - nm / d = (nm' - nm) / d' + nm / d * (d - d') / d' := by
    field_simp; ring
  rw [e, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / c * (|nm' - nm| + |nm / d| * |d' - d|))]
  have k1 : |(nm' - nm) / d'| ≤ |nm' - nm| / (c / 2) := by
    rw [abs_div, abs_of_pos hd'0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hc) hd'
  have k2 : |nm / d * (d - d') / d'| ≤ |nm / d| * |d' - d| / (c / 2) := by
    rw [abs_div, abs_mul, abs_of_pos hd'0, abs_sub_comm d d']
    exact div_le_div_of_nonneg_left (by positivity) (half_pos hc) hd'
  calc |(nm' - nm) / d' + nm / d * (d - d') / d'|
      ≤ |(nm' - nm) / d'| + |nm / d * (d - d') / d'| := abs_add_le _ _
    _ ≤ |nm' - nm| / (c / 2) + |nm / d| * |d' - d| / (c / 2) := add_le_add k1 k2
    _ = 2 / c * (|nm' - nm| + |nm / d| * |d' - d|) := by field_simp

/-- **Facts of the proof of Theorem I.1(b)** that Lemma G.3(ii) uses: under the hypotheses of
`main_th_main_text_case_b_transfer`, for `f̂ = (E n).withK (Kg n z)`:
the bound of Theorem I.2 with `σ_{R²}` for every `α ≤ 0`, Assumption 11 for `f̂`, and
`σ̂_{R²} ≥ σ_{R²} − o_p(1)` with the pivotal estimator on the grid `Kg`
(`CaseBPivotalFacts`). Uses the named input `Assumed.HallHeydeCor31` (through the CLT for
`Λ_T` of `f̂_⊥`). Used by `main_th_main_text_case_b_transfer` and
`lem_penalty_feedback_ii_of_feedbackClt`. -/
theorem main_th_case_b_facts (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    {ι : Type} [Fintype ι] (Kp Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : ι)
    (hA : MainCaseAConditions P E sigEps δ Cmom Kp z)
    (hfb : ∀ u, FeedbackCltConclusion P (fun n => (E n).withK (Kp n u)) (fun n => Kg n u) sigEps)
    (htight : PerpTightness P E Kp) :
    CaseBPivotalFacts P (fun n => (E n).withK (Kg n z)) sigEps Kg := by
  have hσ : 0 < sigEps := (hA.hA 0).sigEps_pos
  obtain ⟨c0, C0, hc0, hrat⟩ := hA.hratio
  have hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hrat, hA.hm.eventually_gt_atTop 0] with n h1 hn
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
  -- the comparison with `f̂_⊥` at the reporting penalty, for `E n = f̂_⊥` itself
  have hfbz : FeedbackCltConclusion P E (fun n => Kg n z) sigEps :=
    FeedbackCltConclusion.of_withK_self hA.hKz (hfb z)
  -- the `f̂_⊥` arguments are `O_p(1)` (`htight`, at the reporting penalty)
  have hL : BigOP P (fun n ω => ((E n).sample ω).Lhat) :=
    BigOP.of_withK_self hA.hKz (fun X ω => (X.sample ω).Lhat) (htight.Lhat z)
  have hB : BigOP P (fun n ω => ((E n).sample ω).Bhat) :=
    BigOP.of_withK_self hA.hKz (fun X ω => (X.sample ω).Bhat) (htight.Bhat z)
  have hM : BigOP P (fun n ω => ((E n).sample ω).mse) :=
    BigOP.of_withK_self hA.hKz (fun X ω => (X.sample ω).mse) (htight.mse z)
  have hV : BigOP P (fun n ω => (E n).sigV2 ω) :=
    BigOP.of_withK_self hA.hKz (fun X ω => X.sigV2 ω) (htight.sigV2 z)
  have hI : BigOP P (fun n ω => (E n).sigI2 ω) :=
    BigOP.of_withK_self hA.hKz (fun X ω => X.sigI2 ω) (htight.sigI2 z)
  -- `σ_{R²}(f̂) − σ_{R²}(f̂_⊥) = o_p(1)`
  obtain ⟨hσ2d, hσ2B⟩ := caseB_sigR22_sub E hσ (fun n => Kg n z) hTm hs hfbz hL hB hV hI
  have hσd : LittleOP P (fun n ω => ((E n).withK (Kg n z)).sigR2 sigEps ω
      - (E n).sigR2 sigEps ω) :=
    LittleOP.sqrt_sub (X := fun n ω => ((E n).withK (Kg n z)).sigR22 sigEps ω)
      (Y := fun n ω => (E n).sigR22 sigEps ω) hσ2d
  have hσB : BigOP P (fun n ω => (E n).sigR2 sigEps ω) := hσ2B.sqrt
  -- `Λ_T(f̂) − Λ_T(f̂_⊥) = o_p(1)`, with `Λ_T(f̂_⊥) ⇒ N(0, 1)` (case (a))
  have hΛD := lambdaT_tendsto_of_caseA hHH E sigEps δ Cmom hTm hA.hA hA.hthird hA.hfourth
    hA.hLam
  have hΛ : BigOP P (fun n ω => (E n).LambdaT sigEps ω) :=
    BigOP.of_abs_le' (MergedAppI.bigOP_norm_of_tendstoInDistribution hΛD) fun n ω => by
      rw [Real.norm_eq_abs, abs_abs]
  have hZ := bigOP_sqrt_D_div_mse0 E hA.hA hA.hfourth
  have hΛd := caseB_lambdaT_sub E hσ (fun n => Kg n z) hTm hs hfbz hL hσd hσB hA.hnondeg hΛ hZ
  -- `σ̂_{R²}(f̂) − σ̂_{R²}(f̂_⊥) = o_p(1)`
  have hshd := caseB_sigHat_sub E Kp Kg z hTm hs hfb hfbz htight.D hA.hD hM
    (fun u => htight.mse u) hA.hA1 hA.hA2
  -- `σ̂_{R²}(f̂_⊥) ≥ σ_{R²}(f̂_⊥) − o_p(1)` (case (a))
  have hclose := liminfGe_sigHat_of_caseA E sigEps δ Cmom Kp z hA.hKz hA.hm hA.hA hA.hllg
    hA.hfourth hA.hnondeg hA.hv hA.hratio hA.hD hA.hA1 hA.hA2 hA.hfK hA.hgrid
  refine ⟨?_, ?_, ?_⟩
  · -- the bound of Theorem I.2 for `f̂`
    exact limsup_stat_le_of_lambdaT_approx E sigEps δ Cmom (fun n => Kg n z) hA.hm
      (fun n => (hA.hA n).toInnov) hA.hfourth (fun n ω => (E n).LambdaT sigEps ω) hΛD hΛd
  · -- Assumption 11 for `f̂`
    obtain ⟨c, hc, hσc⟩ := hA.hnondeg
    show ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => P {ω | ((E n).withK (Kg n z)).sigR2 sigEps ω < c})
      atTop (𝓝 0)
    refine ⟨c / 2, half_pos hc, ?_⟩
    have h := hσc.add (hσd (c / 2) (half_pos hc))
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have := neg_abs_le (((E n).withK (Kg n z)).sigR2 sigEps ω - (E n).sigR2 sigEps ω)
    linarith
  · -- `σ̂_{R²}(f̂) ≥ σ_{R²}(f̂) − o_p(1)`
    intro η hη
    have h := ((hclose (η / 3) (by positivity)).add (hshd (η / 3) (by positivity))).add
      (hσd (η / 3) (by positivity))
    rw [add_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have := neg_abs_le (((E n).withK (Kg n z)).sigHat (Kg n) ω - (E n).sigHat (Kp n) ω)
    have := le_abs_self (((E n).withK (Kg n z)).sigR2 sigEps ω - (E n).sigR2 sigEps ω)
    linarith

/-- **Transfer step** of Theorem I.1, case (b): `E n` is the experiment of `f̂_⊥` at the
reporting penalty (`(E n).K = Kp n z`, `(E n).H = 𝓗_Z`), `Kp n u` / `Kg n u` the weights of
`f̂_⊥` / `f̂` at grid penalty `u`. If case (a) holds for `f̂_⊥` (`hA`), the conclusions of
Proposition G.2 (or G.3) comparing `f̂` with `f̂_⊥` hold at every grid penalty (`hfb`), and the
`f̂_⊥` arguments are `O_p(1)` (`htight`), then for `f̂ = (E n).withK (Kg n z)`, with `σ̂_{R²}`
(I.41) computed from `f̂` on the grid `Kg`:
* (I.2): for every `α ≤ 0`,
  `limsup P(σ̂_{R²} = 0 or √T_OOS (R̃²_* − R̂²_LB)/σ̂_{R²} < α) ≤ Φ(α)`;
* (I.3): for `0 < γ ≤ 1/2` and `Φ(z_{1−γ}) = 1 − γ`,
  `liminf P(R̃²_* ≥ R̂²_LB − z_{1−γ} σ̂_{R²}/√T_OOS) ≥ 1 − γ`.
The conclusions are those of `paper_main_th_main_text_case_a` (with `E := f̂`). Uses the named
input `Assumed.HallHeydeCor31`. Used by `paper_main_th_main_text_case_b_lowrank` and
`paper_main_th_main_text_case_b_tc`. -/
theorem main_th_main_text_case_b_transfer (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    {ι : Type} [Fintype ι] (Kp Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : ι)
    (hA : MainCaseAConditions P E sigEps δ Cmom Kp z)
    (hfb : ∀ u, FeedbackCltConclusion P (fun n => (E n).withK (Kp n u)) (fun n => Kg n u) sigEps)
    (htight : PerpTightness P E Kp) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | ((E n).withK (Kg n z)).sigHat (Kg n) ω = 0 ∨
          Real.sqrt ((E n).m : ℝ) * (((E n).withK (Kg n z)).Rtilde2 sigEps ω
            - (((E n).withK (Kg n z)).sample ω).RLB)
            / ((E n).withK (Kg n z)).sigHat (Kg n) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          (((E n).withK (Kg n z)).sample ω).RLB
              - zq * ((E n).withK (Kg n z)).sigHat (Kg n) ω / Real.sqrt ((E n).m : ℝ)
            ≤ ((E n).withK (Kg n z)).Rtilde2 sigEps ω}) atTop) := by
  have hF := main_th_case_b_facts hHH E sigEps δ Cmom Kp Kg z hA hfb htight
  obtain ⟨c, hc, hσc⟩ := hF.nondeg
  have hfirst := limsup_hat_le (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((E n).withK (Kg n z)).Rtilde2 sigEps ω - (((E n).withK (Kg n z)).sample ω).RLB))
    (fun n ω => ((E n).withK (Kg n z)).sigR2 sigEps ω)
    (fun n ω => ((E n).withK (Kg n z)).sigHat (Kg n) ω) (fun n ω => Real.sqrt_nonneg _) hc hσc
    hF.close hF.limsup_sig
  exact ⟨hfirst, liminf_conf_of_limsup (fun n ω => ((E n).withK (Kg n z)).Rtilde2 sigEps ω)
    (fun n ω => (((E n).withK (Kg n z)).sample ω).RLB)
    (fun n ω => ((E n).withK (Kg n z)).sigHat (Kg n) ω) (fun n => (E n).m)
    (hA.hm.eventually_gt_atTop 0) (fun n ω => Real.sqrt_nonneg _) hfirst⟩

/-! ## The `O_p(1)` arguments of `σ̂_{R²}` for `f̂_⊥`, from case (a) for `f̂_⊥`

As in the proof of Theorem I.1(b), for `f̂_⊥` at every grid penalty the arguments are `O_p(1)` by
the case-(a) conditions of Theorem I.1 for `f̂_⊥` (which Assumptions 8 and 9 impose) and
`E_OOS[f²] = O_p(1)`:
* `D = MSE(0)(V_T/b_T) = O_p(1)` (`littleOP_D_div_mse0`, `b_T = E_OOS[f²] + σ_ε²`);
* `A₂ = −2(D − M)² − D²(sσ_V² + 4𝓛̂)` (all terms `≤ 0`) gives `M`, `𝓛̂`, `sσ_V² = O_p(1)` from
  `A₂ = O_p(1)` and `D` bounded away from zero;
* `A₁ = 4sQ̂D² + 4MD E_OOS[f̂²]` (both terms `≥ 0`) gives `sQ̂ = O_p(1)`;
* Proposition I.1 gives `σ_I² = 4Q̂ − 2σ_ε²σ_V² − 4σ_ε²(T/T_OOS)𝓛̂ + o_p(1) = O_p(1)`;
* `MSE_OOS − \widehat{MSE} = o_p(1)` gives `𝓑̂ = O_p(1)`;
and `T/T_OOS = O(1)` turns `sσ_V², sQ̂` into `σ_V², Q̂`. -/

omit mΩ in
/-- `E_OOS[x²] ≤ 1 + E_OOS[x⁴]` (with `E_OOS[x⁴]` written `(∑ x⁴)/m`). -/
lemma avgO_sq_le_one_add {m : ℕ} (x : Fin m → ℝ) :
    avgO (fun t => x t ^ 2) ≤ 1 + (∑ t, x t ^ 4) / m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp [avgO]
  · have hm : (0 : ℝ) < m := Nat.cast_pos.2 hpos
    simp only [avgO]
    rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne', one_mul]
    have h : ∑ t, x t ^ 2 ≤ ∑ t, (1 + x t ^ 4) :=
      Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (x t ^ 2 - 1), sq_nonneg (x t)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    linarith

/-- The `O_p(1)` bounds of `PerpTightness` for one sequence satisfying case (a)
(`MainCaseAConditions`) and `E_OOS[f²] = O_p(1)`: `D`, `MSE_OOS`, `𝓛̂`, `𝓑̂`, `σ_V²`, `σ_I²`, `Q̂`
are `O_p(1)`. -/
theorem caseA_tight {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (sigEps δ Cmom : ℝ) {ι : Type} [Fintype ι]
    (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (z : ι)
    (hc : MainCaseAConditions P E sigEps δ Cmom Kg z)
    (ha : BigOP P (fun n ω => ((E n).sample ω).a)) :
    BigOP P (fun n ω => ((E n).sample ω).D) ∧ BigOP P (fun n ω => ((E n).sample ω).mse) ∧
      BigOP P (fun n ω => ((E n).sample ω).Lhat) ∧ BigOP P (fun n ω => ((E n).sample ω).Bhat) ∧
      BigOP P (fun n ω => (E n).sigV2 ω) ∧ BigOP P (fun n ω => (E n).sigI2 ω) ∧
      BigOP P (fun n ω => (E n).Qhat ω) := by
  have hσ : 0 < sigEps := (hc.hA 0).sigEps_pos
  obtain ⟨c0, C0, hc0, hrat⟩ := hc.hratio
  have hTm : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hrat, hc.hm.eventually_gt_atTop 0] with n h1 hn
    refine ⟨Nat.pos_of_ne_zero fun hT0 => ?_, hn⟩
    have := h1.1
    rw [hT0, Nat.cast_zero, zero_div] at this
    linarith
  -- `T/T_OOS = O(1)`
  have hTmB : BigOP P (fun n (_ : Ω) => ((E n).T : ℝ) / (E n).m) := by
    refine BigOP.of_bigO1 ⟨C0, ?_⟩
    filter_upwards [hrat] with n h1
    rw [abs_of_nonneg (by linarith [h1.1])]
    exact h1.2
  have hsT : ∀ᶠ n in atTop, ((E n).T : ℝ) / (E n).m * (E n).pivS = 1 := by
    filter_upwards [hTm] with n hn
    have hT : ((E n).T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
    have hm : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.2.ne'
    rw [Experiment.pivS]; field_simp
  -- `D`
  have hbB : BigOP P (fun n ω => (E n).mse0 sigEps ω) := ha.add' (BigOP.const' sigEps)
  have hDb := littleOP_D_div_mse0 E hc.hm hc.hA hc.hfourth
  have hD : BigOP P (fun n ω => ((E n).sample ω).D) :=
    ((hbB.mul' hDb.bigOP).add' hbB).congr_ev (Eventually.of_forall fun n ω => by
      have hb := ((E n).mse0_pos hσ ω).ne'
      field_simp; ring)
  obtain ⟨c, hcpos, hDc⟩ := hc.hD
  -- `A₂ = −2(D − M)² − D²(sσ_V² + 4𝓛̂)`
  have hA2e : ∀ n ω, (E n).pivA2 ω = -2 * (((E n).sample ω).D - ((E n).sample ω).mse) ^ 2
      - ((E n).sample ω).D ^ 2 * ((E n).pivS * (E n).sigV2 ω + 4 * ((E n).sample ω).Lhat) :=
    fun n ω => by simp only [Experiment.pivA2, Experiment.pivS]; ring
  have hpos2 : ∀ n ω, 0 ≤ (E n).pivS * (E n).sigV2 ω :=
    fun n ω => mul_nonneg (E n).pivS_nonneg ((E n).sigV2_nonneg ω)
  have hM : BigOP P (fun n ω => ((E n).sample ω).mse) := by
    refine BigOP.of_sq (BigOP.of_abs_le' (((BigOP.const' 2).mul' (hD.mul' hD)).add'
      (BigOP.abs hc.hA2)) fun n ω => ?_)
    have e := hA2e n ω
    have h1 := hpos2 n ω
    have h2 := ((E n).sample ω).Lhat_nonneg
    have h3 := neg_abs_le ((E n).pivA2 ω)
    have h4 : 0 ≤ ((E n).sample ω).D ^ 2 * ((E n).pivS * (E n).sigV2 ω
        + 4 * ((E n).sample ω).Lhat) := by positivity
    rw [abs_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    have k1 : 2 * (((E n).sample ω).D - ((E n).sample ω).mse) ^ 2 ≤ |(E n).pivA2 ω| := by
      linarith
    have k2 : ((E n).sample ω).mse ^ 2 ≤ 2 * (((E n).sample ω).D * ((E n).sample ω).D)
        + 2 * (((E n).sample ω).D - ((E n).sample ω).mse) ^ 2 := by
      nlinarith [sq_nonneg (2 * ((E n).sample ω).D - ((E n).sample ω).mse)]
    linarith
  -- the one-signed parts of `A₂` off `{D < c}`
  have hL : BigOP P (fun n ω => ((E n).sample ω).Lhat) := by
    refine BigOP.of_abs_le_off ((BigOP.const' (1 / (4 * c ^ 2))).mul' (BigOP.abs hc.hA2)) hDc
      fun n ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    have e := hA2e n ω
    have h1 := hpos2 n ω
    have h2 := ((E n).sample ω).Lhat_nonneg
    have hD2 : c ^ 2 ≤ ((E n).sample ω).D ^ 2 := pow_le_pow_left₀ hcpos.le hω 2
    rw [abs_of_nonneg h2, abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    have h3 := neg_abs_le ((E n).pivA2 ω)
    have h5 : 0 ≤ (((E n).sample ω).D - ((E n).sample ω).mse) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hD2 h2]
  have hsV : BigOP P (fun n ω => (E n).pivS * (E n).sigV2 ω) := by
    refine BigOP.of_abs_le_off ((BigOP.const' (1 / c ^ 2)).mul' (BigOP.abs hc.hA2)) hDc
      fun n ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    have e := hA2e n ω
    have h1 := hpos2 n ω
    have h2 := ((E n).sample ω).Lhat_nonneg
    have hD2 : c ^ 2 ≤ ((E n).sample ω).D ^ 2 := pow_le_pow_left₀ hcpos.le hω 2
    rw [abs_of_nonneg h1, abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    have h3 := neg_abs_le ((E n).pivA2 ω)
    have h5 : 0 ≤ (((E n).sample ω).D - ((E n).sample ω).mse) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hD2 h1]
  have hV : BigOP P (fun n ω => (E n).sigV2 ω) :=
    (hTmB.mul' hsV).congr_ev (by
      filter_upwards [hsT] with n hn ω
      rw [← mul_assoc, hn, one_mul])
  -- `A₁ = 4sQ̂D² + 4MD E_OOS[f̂²]`
  have hsQ : BigOP P (fun n ω => (E n).pivS * (E n).Qhat ω) := by
    refine BigOP.of_abs_le_off ((BigOP.const' (1 / (4 * c ^ 2))).mul' (BigOP.abs hc.hA1)) hDc
      fun n ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    have hMe : ((E n).sample ω).mse = ((E n).sample ω).D
        - 2 * avgO (fun t => ((E n).sample ω).yO t * ((E n).sample ω).fhat t)
        + avgO (fun t => ((E n).sample ω).fhat t ^ 2) :=
      Experiment.avgO_sub_sq ((E n).sample ω).yO ((E n).sample ω).fhat
    have e : (E n).pivA1 ω = 4 * ((E n).pivS * (E n).Qhat ω) * ((E n).sample ω).D ^ 2
        + 4 * ((E n).sample ω).mse * ((E n).sample ω).D
          * avgO (fun t => ((E n).sample ω).fhat t ^ 2) := by
      rw [Experiment.pivA1, Experiment.pivC, Experiment.pivS]
      linear_combination (4 * ((E n).sample ω).mse * ((E n).sample ω).D) * hMe
    have hQ0 : 0 ≤ (E n).pivS * (E n).Qhat ω :=
      mul_nonneg (E n).pivS_nonneg ((E n).Qhat_nonneg ω)
    have hF0 : 0 ≤ avgO (fun t => ((E n).sample ω).fhat t ^ 2) :=
      Experiment.avgO_sq_nonneg _
    have hM0 : 0 ≤ ((E n).sample ω).mse := (E n).mse_nonneg ω
    have hD0 : 0 ≤ ((E n).sample ω).D := (E n).D_nonneg ω
    have hD2 : c ^ 2 ≤ ((E n).sample ω).D ^ 2 := pow_le_pow_left₀ hcpos.le hω 2
    rw [abs_of_nonneg hQ0, abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    have h3 := le_abs_self ((E n).pivA1 ω)
    have h6 : 0 ≤ 4 * ((E n).sample ω).mse * ((E n).sample ω).D
        * avgO (fun t => ((E n).sample ω).fhat t ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hD2 hQ0]
  have hQ : BigOP P (fun n ω => (E n).Qhat ω) :=
    (hTmB.mul' hsQ).congr_ev (by
      filter_upwards [hsT] with n hn ω
      rw [← mul_assoc, hn, one_mul])
  -- `σ_I²` (Proposition I.1) and `𝓑̂` (`MSE_OOS − \widehat{MSE} = o_p(1)`)
  have hz := (paper_super_short_estim E sigEps δ Cmom hc.hA hc.hv).2.1
  have hI : BigOP P (fun n ω => (E n).sigI2 ω) :=
    (((BigOP.const' 4).mul' hz.bigOP).add' ((BigOP.const' 4).mul' (hQ.add'
      ((BigOP.const' (-sigEps)).mul' (((BigOP.const' (1 / 2)).mul' hV).add'
        (hTmB.mul' hL)))))).congr_ev (Eventually.of_forall fun n ω => by ring)
  have hdU := littleOP_mse_sub_mseHat E hc.hm hc.hA hc.hllg
  have hB : BigOP P (fun n ω => ((E n).sample ω).Bhat) :=
    ((hM.add' ((BigOP.const' (-1)).mul' hdU.bigOP)).add' ((BigOP.const' (-sigEps)).mul'
      ((BigOP.const' 1).add' hL))).congr_ev (Eventually.of_forall fun n ω => by
        simp only [Experiment.mseHat]; ring)
  exact ⟨hD, hM, hL, hB, hV, hI, hQ⟩

/-- **`PerpTightness` from case (a)** for `f̂_⊥` at every grid penalty and
`E_OOS[f²] = O_p(1)` (`caseA_tight` at each grid point). -/
theorem perpTightness_of_caseA {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (sigEps δ Cmom : ℝ) {ι : Type} [Fintype ι]
    (Kp : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (z : ι)
    (hcase : ∀ u, MainCaseAConditions P (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u)
    (ha : BigOP P (fun n ω => ((E n).sample ω).a)) :
    PerpTightness P E Kp where
  D := (caseA_tight (fun n => (E n).withK (Kp n z)) sigEps δ Cmom Kp z (hcase z) ha).1
  mse u := (caseA_tight (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u (hcase u) ha).2.1
  Lhat u := (caseA_tight (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u (hcase u) ha).2.2.1
  Bhat u := (caseA_tight (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u (hcase u) ha).2.2.2.1
  sigV2 u := (caseA_tight (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u (hcase u) ha).2.2.2.2.1
  sigI2 u := (caseA_tight (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u (hcase u) ha).2.2.2.2.2.1
  Qhat u := (caseA_tight (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u (hcase u) ha).2.2.2.2.2.2

/-- Transport of the two conclusions of the transfer theorem along `K' n = (E n).K`. -/
theorem caseB_concl_of_withK_self {P : Measure Ω} {E : ℕ → Experiment Ω} {sigEps : ℝ}
    {ι : Type} {K' : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ}
    {G : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ}
    (hK : ∀ n, K' n = (E n).K)
    (h : (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | ((E n).withK (K' n)).sigHat (G n) ω = 0 ∨
          Real.sqrt ((E n).m : ℝ) * (((E n).withK (K' n)).Rtilde2 sigEps ω
            - (((E n).withK (K' n)).sample ω).RLB)
            / ((E n).withK (K' n)).sigHat (G n) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
      (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
        ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
            (((E n).withK (K' n)).sample ω).RLB
                - zq * ((E n).withK (K' n)).sigHat (G n) ω / Real.sqrt ((E n).m : ℝ)
              ≤ ((E n).withK (K' n)).Rtilde2 sigEps ω}) atTop)) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | (E n).sigHat (G n) ω = 0 ∨
          Real.sqrt ((E n).m : ℝ) * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB)
            / (E n).sigHat (G n) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
      (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
        ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
            ((E n).sample ω).RLB - zq * (E n).sigHat (G n) ω / Real.sqrt ((E n).m : ℝ)
              ≤ (E n).Rtilde2 sigEps ω}) atTop) := by
  obtain rfl : K' = fun n => (E n).K := funext hK
  exact h

/-- Theorem I.1, case (b) under Assumption 8: `f̂` is ridge regression on the lowrank feedback
signals (G.3) at every grid penalty `zg u` (the grid `Kg n u ω = Kfb (zg u n ω)`, and `hK`:
the reported forecast is the one at `zg z`); Assumption 8 holds (`hA`) together with its clause
"the conditions of case (a) of Theorem I.1 hold for `f̂_⊥`, with `𝓗_Z` in place of the signal
path" at every grid penalty (`hperp`; the structure `AssFeedbackClt` does not contain this
clause). `f_t`, `ε_{t+1}`, `σ_ε²` are `𝒢^Z`-conditional.
Then (I.2) holds for every `α ≤ 0` and (I.3) is a one-sided `(1 − γ)` confidence bound, with
`σ̂_{R²}` computed from `f̂` on the grid. The conclusions are stated as in
`paper_main_th_main_text_case_a`. Uses the named input `Assumed.HallHeydeCor31`. -/
theorem paper_main_th_main_text_case_b_lowrank (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} {J : ℕ} (D : (n : ℕ) → LowRankDesign Ω (Pd n) J)
    {ι : Type} [Fintype ι] (zg : ι → ℕ → Ω → ℝ) (z : ι) (C : ℕ → Ω → ℝ)
    (sigLow sigEps δ Cmom : ℝ)
    (hK : ∀ n ω, (E n).K ω = ((D n).frame (E n)).Kfb (E n) (zg z n ω) ω)
    (hA : AssFeedbackClt P E D zg C sigLow sigEps)
    (hperp : ∀ u, MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n)).Kperp (E n) (zg v n ω) ω) u) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω |
          (E n).sigHat (fun u ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω') ω = 0 ∨
          Real.sqrt ((E n).m : ℝ) * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB)
            / (E n).sigHat (fun u ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω') ω
            < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          ((E n).sample ω).RLB
              - zq * (E n).sigHat (fun u ω' => ((D n).frame (E n)).Kfb (E n) (zg u n ω') ω') ω
                / Real.sqrt ((E n).m : ℝ)
            ≤ (E n).Rtilde2 sigEps ω}) atTop) := by
  have hKeq : ∀ n, (fun ω => ((D n).frame (E n)).Kfb (E n) (zg z n ω) ω) = (E n).K :=
    fun n => funext fun ω => (hK n ω).symm
  -- tightness of the `f̂_⊥` arguments, from case (a) for `f̂_⊥` and `E_OOS[f²] = O_p(1)`
  have htight := perpTightness_of_caseA
    (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg z n ω) ω)) sigEps δ Cmom
    (fun n v ω => ((D n).frame (E n)).Kperp (E n) (zg v n ω) ω) z hperp (hA.lowrank z).a
  -- the comparison with `f̂_⊥` at every grid penalty (Proposition G.2)
  have hfb := fun u => paper_prop_feedback_clt E D zg C sigLow sigEps δ Cmom hA u (hperp u)
  have h := main_th_main_text_case_b_transfer hHH
    (fun n => (E n).withK (fun ω => ((D n).frame (E n)).Kperp (E n) (zg z n ω) ω)) sigEps δ Cmom
    (fun n v ω => ((D n).frame (E n)).Kperp (E n) (zg v n ω) ω)
    (fun n u ω => ((D n).frame (E n)).Kfb (E n) (zg u n ω) ω) z (hperp z) hfb htight
  exact caseB_concl_of_withK_self (G := fun n u ω => ((D n).frame (E n)).Kfb (E n) (zg u n ω) ω)
    hKeq h

/-- Theorem I.1, case (b) under Assumption 9: as `paper_main_th_main_text_case_b_lowrank`, for
the general (trace-class) feedback design (G.6) with `J = J_n` leading directions given by the
orthonormal frames `UJ n`, `f̂_⊥` the ridge forecast on `(I − U_JU_J')Z_t`. `UJ n` may be any
orthonormal frame with `J_n` columns, `τ_J` computed from it; with the leading eigenvectors of
`Ω` this is the paper's statement. Assumption 9 (`AssFeedbackCltTc`) takes the hypotheses of
Theorem G.3 together with `P/T = O(1)` (`GeneralHypRatio`). Uses the named input
`Assumed.HallHeydeCor31`. -/
theorem paper_main_th_main_text_case_b_tc (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n))
    {ι : Type} [Fintype ι] (zg : ι → ℕ → Ω → ℝ) (z : ι) (C : ℕ → Ω → ℝ)
    (sigLow sigEps δ Cmom : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hK : ∀ n ω, (E n).K ω = ((D n).frame (E n) (UJ n)).Kfb (E n) (zg z n ω) ω)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ)
    (hperp : ∀ u, MainCaseAConditions P
      (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg u n ω) ω))
      sigEps δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω) u) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω |
          (E n).sigHat (fun u ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω = 0 ∨
          Real.sqrt ((E n).m : ℝ) * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB)
            / (E n).sigHat (fun u ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω
            < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          ((E n).sample ω).RLB
              - zq * (E n).sigHat (fun u ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
                ω / Real.sqrt ((E n).m : ℝ)
            ≤ (E n).Rtilde2 sigEps ω}) atTop) := by
  have hKeq : ∀ n, (fun ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg z n ω) ω) = (E n).K :=
    fun n => funext fun ω => (hK n ω).symm
  -- `E_OOS[f²] ≤ 1 + E_OOS[f⁴] = O_p(1)` (`GeneralHypRatio.f4O`)
  have ha : BigOP P (fun n ω => ((E n).sample ω).a) := by
    refine BigOP.of_abs_le' ((BigOP.const' 1).add' (hA.general z).f4O) fun n ω => ?_
    rw [abs_of_nonneg ((E n).a_nonneg ω)]
    exact (avgO_sq_le_one_add (fun t : Fin (E n).m => (E n).f ((E n).T + t) ω)).trans
      (le_abs_self _)
  -- tightness of the `f̂_⊥` arguments, from case (a) for `f̂_⊥` and `E_OOS[f²] = O_p(1)`
  have htight := perpTightness_of_caseA
    (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg z n ω) ω)) sigEps
    δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω) z hperp ha
  -- the comparison with `f̂_⊥` at every grid penalty (Proposition G.3)
  have hfb := fun u => paper_prop_feedback_clt_tc E D zg C sigLow sigEps δ Cmom J UJ hA u
    (hperp u)
  have h := main_th_main_text_case_b_transfer hHH
    (fun n => (E n).withK (fun ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg z n ω) ω)) sigEps
    δ Cmom (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) (zg v n ω) ω)
    (fun n u ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) z (hperp z) hfb htight
  exact caseB_concl_of_withK_self
    (G := fun n u ω => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) hKeq h

/-! ## Lemma G.3

The transfer steps of Lemma G.3 (PenaltyFeedback.lean) take the conclusions of the case (b)
theorems at the penalties `ž(u)` (part (i)) or the facts of the proof of Theorem I.1(b) there
(part (ii), `lem_penalty_feedback_ii_of_facts`). The theorems below take instead the case (b)
assumptions at `ž(u)`, exactly as the case (b) theorems state them, and compose. -/

/-- Lemma G.3(ii) from case (b) of Theorem I.1 in the form in which Assumptions 8 and 9 enter its
proof: at every grid penalty `ž(u)`, case (a) of Theorem I.1 holds for the comparison forecast
`f̂_⊥` with weights `Kp n u` (`hcase`), and the conclusions of Proposition G.2/G.3 comparing the
ridge forecast `K̂(ž(u))` on the actual signals with `f̂_⊥` hold (`hfb`). The `O_p(1)` bounds of
the `f̂_⊥` arguments of the pivotal estimator follow from `hcase` and `E_OOS[f²] = O_p(1)` (a
premise of Lemma G.3; `perpTightness_of_caseA`). Conclusion as in
`lem_penalty_feedback_ii_of_facts`. The public forms are `paper_lem_penalty_feedback_ii_lowrank`
and `paper_lem_penalty_feedback_ii_tc`. -/
theorem lem_penalty_feedback_ii_of_feedbackClt (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ)
    {ι : Type} [Fintype ι] (mult : ι → ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hmult : ∀ u, u₀ ≤ mult u)
    (zref : ι) (hTP : Tendsto (fun n => Real.sqrt ((E n).T : ℝ) / Pd n) atTop (𝓝 0))
    (sigEps δ Cmom : ℝ) (Kp : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hcase : ∀ u, MainCaseAConditions P (fun n => (E n).withK (Kp n u)) sigEps δ Cmom Kp u)
    (hfb : ∀ u, FeedbackCltConclusion P (fun n => (E n).withK (Kp n u))
      (fun n => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) sigEps) :
    (∀ α : ℝ, α < 0 →
      limsup (fun n => P {ω |
          ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
              (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω = 0 ∨
            Real.sqrt ((E n).m : ℝ)
              * (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω
                - (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB)
              / ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                  (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ < 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB
            - zq * ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
              / Real.sqrt ((E n).m : ℝ)
            ≤ ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω}) atTop) := by
  -- tightness of the `f̂_⊥` arguments: case (a) for `f̂_⊥` at every grid penalty and
  -- `E_OOS[f²] = ‖f_OOS‖²/T_OOS = O_p(1)` (a premise of Lemma G.3)
  have ha : BigOP P (fun n ω => ((E n).sample ω).a) := h.fO2.congr' fun n ω => sample_a_eq _ _
  have htight := perpTightness_of_caseA (fun n => (E n).withK (Kp n zref)) sigEps δ Cmom Kp zref
    hcase ha
  exact lem_penalty_feedback_ii_of_facts E D sigZ h mult u₀ hu₀ hmult zref hTP sigEps
    (main_th_case_b_facts hHH (fun n => (E n).withK (Kp n zref)) sigEps δ Cmom Kp
      (fun n u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) zref (hcase zref) hfb htight)

/-- **Lemma G.3(ii)** under Assumption 8. The signals follow (G.6) (`D n`, the representation
of Lemma G.3) and the hypotheses of Lemma G.3 hold (`h`); the finite multiplier set
`𝒰 = {mult u : u ∈ ι} ⊂ [u₀, ∞)`, `u₀ > 0`, contains `mult zref`; and `√T/P → 0`. Case (b)
of Theorem I.1 holds under Assumption 8 with the grid `{ž(u) : u ∈ 𝒰}` and the reporting
penalty `ž(z_ref)`, stated as `paper_main_th_main_text_case_b_lowrank` states it:
the signals follow the lowrank model (G.3) (`D' n`; they are those of `D n` once the
`𝓗_Z`-measurable responses to past conditional means are absorbed into `Z_t`, `hsig`),
Assumption 8 holds at the grid `ž(u)` (`hA`), and case (a) of Theorem I.1 holds for `f̂_⊥` at
every grid penalty (`hperp`). Then, with all quantities computed from the grid `{ẑ(u)}` and the
reporting penalty `ẑ(z_ref)`:
* (I.2) holds for every `α < 0`:
  `limsup P(σ̂_{R²} = 0 or √T_OOS (R̃²_* − R̂²_LB)/σ̂_{R²} < α) ≤ Φ(α)`;
* (I.3) is an asymptotic `(1 − γ)` lower confidence bound for every `γ ∈ (0, 1/2)`:
  `liminf P(R̃²_* ≥ R̂²_LB − z_{1−γ} σ̂_{R²}/√T_OOS) ≥ 1 − γ`.
Uses the named input `Assumed.HallHeydeCor31` (through the proof of Theorem I.1(b)). -/
theorem paper_lem_penalty_feedback_ii_lowrank (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ)
    {ι : Type} [Fintype ι] (mult : ι → ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hmult : ∀ u, u₀ ≤ mult u)
    (zref : ι) (hTP : Tendsto (fun n => Real.sqrt ((E n).T : ℝ) / Pd n) atTop (𝓝 0))
    (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    {J : ℕ} (D' : (n : ℕ) → LowRankDesign Ω (Pd n) J)
    (hsig : ∀ n t ω, (D' n).sig (E n) t ω = (D n).sig (E n) t ω)
    (hA : AssFeedbackClt P E D' (fun u n => (D n).zCheck (E n) (mult u)) C sigLow sigEps)
    (hperp : ∀ u, MainCaseAConditions P
      (fun n => (E n).withK (fun ω =>
        ((D' n).frame (E n)).Kperp (E n) ((D n).zCheck (E n) (mult u) ω) ω))
      sigEps δ Cmom
      (fun n v ω => ((D' n).frame (E n)).Kperp (E n) ((D n).zCheck (E n) (mult v) ω) ω) u) :
    (∀ α : ℝ, α < 0 →
      limsup (fun n => P {ω |
          ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
              (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω = 0 ∨
            Real.sqrt ((E n).m : ℝ)
              * (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω
                - (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB)
              / ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                  (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ < 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB
            - zq * ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
              / Real.sqrt ((E n).m : ℝ)
            ≤ ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω}) atTop) := by
  -- the actual weights of Assumption 8 are the ridge weights `K̂(ž(u))` on the signals of `D n`
  have hKf : ∀ u, (fun n ω =>
      ((D' n).frame (E n)).Kfb (E n) ((D n).zCheck (E n) (mult u) ω) ω)
      = fun n => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u)) := by
    intro u
    funext n ω
    show ridgeKernel (fun t => (D' n).sig (E n) t ω) _ (E n).T (E n).m
      = ridgeKernel (fun t => (D n).sig (E n) t ω) _ (E n).T (E n).m
    simp only [hsig]
  -- Proposition G.2 at every grid penalty
  have hfb := fun u => paper_prop_feedback_clt E D' (fun u n => (D n).zCheck (E n) (mult u)) C
    sigLow sigEps δ Cmom hA u (hperp u)
  exact lem_penalty_feedback_ii_of_feedbackClt hHH E D sigZ h mult u₀ hu₀ hmult zref hTP sigEps
    δ Cmom (fun n v ω => ((D' n).frame (E n)).Kperp (E n) ((D n).zCheck (E n) (mult v) ω) ω)
    hperp fun u => hKf u ▸ hfb u

/-- **Lemma G.3(ii)** under Assumption 9. As `paper_lem_penalty_feedback_ii_lowrank`, with
case (b) of Theorem I.1 under Assumption 9 stated as `paper_main_th_main_text_case_b_tc` states
it: the general design (G.6) of Lemma G.3 with orthonormal frames `UJ n` of `J n` leading
directions, Assumption 9 at the grid `ž(u)` (`hA`), and case (a) of Theorem I.1 for `f̂_⊥`
(ridge on `(I − U_JU_J')Z_t`) at every grid penalty (`hperp`). Then (I.2) holds for every
`α < 0` and (I.3) is an asymptotic `(1 − γ)` lower confidence bound for every `γ ∈ (0, 1/2)`,
with all quantities computed from the grid `{ẑ(u)}` and the reporting penalty `ẑ(z_ref)`. Uses
the named input `Assumed.HallHeydeCor31`. -/
theorem paper_lem_penalty_feedback_ii_tc (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ)
    {ι : Type} [Fintype ι] (mult : ι → ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hmult : ∀ u, u₀ ≤ mult u)
    (zref : ι) (hTP : Tendsto (fun n => Real.sqrt ((E n).T : ℝ) / Pd n) atTop (𝓝 0))
    (C : ℕ → Ω → ℝ) (sigLow sigEps δ Cmom : ℝ)
    (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D (fun u n => (D n).zCheck (E n) (mult u)) C sigLow sigEps J UJ)
    (hperp : ∀ u, MainCaseAConditions P
      (fun n => (E n).withK (fun ω =>
        ((D n).frame (E n) (UJ n)).Kperp (E n) ((D n).zCheck (E n) (mult u) ω) ω))
      sigEps δ Cmom
      (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) ((D n).zCheck (E n) (mult v) ω) ω)
      u) :
    (∀ α : ℝ, α < 0 →
      limsup (fun n => P {ω |
          ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
              (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω = 0 ∨
            Real.sqrt ((E n).m : ℝ)
              * (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω
                - (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB)
              / ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                  (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ < 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB
            - zq * ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
              / Real.sqrt ((E n).m : ℝ)
            ≤ ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω}) atTop) :=
  -- Proposition G.3 at every grid penalty; its actual weights are `K̂(ž(u))` by definition
  lem_penalty_feedback_ii_of_feedbackClt hHH E D sigZ h mult u₀ hu₀ hmult zref hTP sigEps δ Cmom
    (fun n v ω => ((D n).frame (E n) (UJ n)).Kperp (E n) ((D n).zCheck (E n) (mult v) ω) ω)
    hperp fun u => paper_prop_feedback_clt_tc E D (fun u n => (D n).zCheck (E n) (mult u)) C
      sigLow sigEps δ Cmom J UJ hA u (hperp u)

/-- **Lemma G.3(i)** for case (b) of Theorem 1. The signals follow (G.6) and the hypotheses of
Lemma G.3 hold (`h`), `P → ∞`, and case (b) of Theorem 1 holds at the penalty `ž(z_ref)`
(`u_ref > 0` the reporting multiplier), stated as `paper_llg1_case_b` states it: the forecast is
ridge regression on the signals at `ž(u_ref)` (`hK`) and Assumption 7 holds at that penalty
(`hA`). Then the conclusions of Theorem 1(b) hold at `ẑ(u_ref)`:
`liminf MSE_OOS/(1 + 𝓛̂) ≥ σ_ε²` in probability, with equality up to `o_p(1)` when `f_t = 0`
for all `t`. -/
theorem paper_lem_penalty_feedback_i
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ) (hP : Tendsto Pd atTop atTop) (uref : ℝ) (huref : 0 < uref)
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hA : AssFeedbackLlg P E D (fun n => (D n).zCheck (E n) uref) C C' sigLow sigEps UJ)
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω)
      ((D n).zCheck (E n) uref ω) (E n).T (E n).m) :
    LiminfGeInProb P
        (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat))
        (fun _ _ => sigEps) ∧
      ((∀ n t ω, (E n).f t ω = 0) →
        LittleOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat) - sigEps)) := by
  have hs : ∀ n ω, (E n).sample ω = (D n).penSample (E n) ((D n).zCheck (E n) uref) ω :=
    fun n ω => caseB_sample_eq (hK n) ω
  have hb := paper_llg1_case_b E D (fun n => (D n).zCheck (E n) uref) C C' sigLow sigEps UJ hA hK
  simp only [hs] at hb
  exact lem_penalty_feedback_i_llg_transfer E D sigZ h hP uref huref sigEps hb

/-- **Lemma G.3(i)** for case (b) of Theorem 2 with a fixed `κ ≥ 0`.
The signals follow (G.6) and the hypotheses of Lemma G.3 hold (`h`), `P → ∞`, and case (b) of
Theorem 2 holds at the penalty `ž(z_ref)`, stated as `paper_thm_robust_llg_case_b_i` and
`paper_thm_robust_llg_case_b_ii` state it: the forecast is ridge regression on the
signals at `ž(u_ref)` (`hK`) and Assumption 6 holds at that penalty (`hA`). Then the
conclusions of Theorem 2(b) hold at `ẑ(u_ref)`:
* part (i): `R²_OOS + 𝓛̂_rob = o_p(1)` when `f_t = 0` for all `t`;
* part (ii): if `∑_s w_s f_{s−1}² ≤ κ 𝓛̂ E_OOS[f²] + o_p(1)` (35), then
  `R̃²_* ≥ (R²_OOS + 𝓛̂_rob)/(1 + κ𝓛̂) − o_p(1)` (36).
As in Theorem 2(ii), there is no premise `κ𝓛̂ = O_p(1)`. Assumption 6 is `AssFeedbackRob`:
it takes the hypotheses of Theorem G.3 without `P/T = O(1)`. -/
theorem paper_lem_penalty_feedback_i_robust
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ) (hP : Tendsto Pd atTop atTop) (uref : ℝ) (huref : 0 < uref)
    (κ : ℝ) (hκ : 0 ≤ κ) (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (UJ : (n J : ℕ) → Matrix (Fin (Pd n)) (Fin (min J (Pd n))) ℝ)
    (hA : AssFeedbackRob P E D (fun n => (D n).zCheck (E n) uref) C sigLow UJ)
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (D n).sig (E n) t ω)
      ((D n).zCheck (E n) uref ω) (E n).T (E n).m) :
    ((∀ n t ω, (E n).f t ω = 0) →
        LittleOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).R2
          + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lrob)) ∧
      (LiminfGeInProb P
          (fun n ω => κ * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat
            * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).a)
          (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).q) →
        LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
          (fun n ω => (((D n).penSample (E n) ((D n).zHat (E n) uref) ω).R2
              + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lrob)
            / (1 + κ * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat))) := by
  have hs : ∀ n ω, (E n).sample ω = (D n).penSample (E n) ((D n).zCheck (E n) uref) ω :=
    fun n ω => caseB_sample_eq (hK n) ω
  have hb1 := fun hf => paper_thm_robust_llg_case_b_i E D
    (fun n => (D n).zCheck (E n) uref) C sigLow UJ hA hK hf
  have hb2 := paper_thm_robust_llg_case_b_ii E D (fun n => (D n).zCheck (E n) uref) C
    sigLow UJ hA hK (fun _ => κ) (fun _ => hκ)
  simp only [hs] at hb1 hb2
  exact lem_penalty_feedback_i_robust_transfer E D sigZ h hP uref huref κ hκ ⟨hb1, hb2⟩

end LimitsToLearning
