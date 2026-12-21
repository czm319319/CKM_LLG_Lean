import LimitsToLearning.Feedback
import LimitsToLearning.Assumed

/-!
# Proposition G.1: the product-shock model and the two bounds

Proposition G.1 (Appendix G) with its product-shock model made explicit:
* finitely many shocks `u k : Ω → ℝ × β`, `k < N` (`u 0` is the fitting randomness, `u s` the
  shocks of period `s`); the first coordinate of `u s` is `ν_s`, the second collects the other
  components of `u s` (e.g. shocks to the signals). As in the paper, the statistic depends on
  finitely many shocks (`X₁, X₂, X₃` depend on `u_0, …, u_{T+m}`);
* independent copies `u' k`: the `2N` variables `u_0, …, u_{N−1}, u'_0, …, u'_{N−1}` are
  mutually independent (`iIndepFun`) and `u'_k` has the law of `u_k` (`IdentDistrib`);
* for `s ≥ 1`, `ν_s` is independent of the other components of `u_s`, integrable, with mean `0`
  and variance `1`;
* a statistic is `X = Φ(u)` with `Φ(x) = ∑_{s ≥ 1} σ_s(x) ν_s H_s(x)` (`shockStat`), where
  `σ_s` depends only on `x_0, …, x_{s−1}` and `σ_s`, `H_s` are measurable; so `ε_s = σ_s ν_s`;
* `H_s^{[s]}` is `H_s` at `x` with `ν_s` replaced by `ν'_s` (`replaceNu`), and `X^{[k]}` is `Φ`
  at `Function.update x k x'_k`.
`Γ₁(X) = ∑_{s≥1} E|ε_s (H_s − H_s^{[s]})|` (`gamma1`, real-valued), `Γ₂(X) = ∑_k E(X − X^{[k]})²`
(`gamma2`). This module proves the mean bound for `Γ₁(X) < ∞`
(`prop_stability_mean_of_integrable_Gamma1`) and the variance bound `paper_prop_stability_var`,
which is the Efron–Stein inequality (named input `Assumed.EfronStein`). The mean bound with the
paper's extended-valued `Γ₁` and the consequences of Proposition G.1 are in StabilityExtended.lean.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

section ShockModel

variable {β : Type} [MeasurableSpace β] {N : ℕ}

/-- The shock vector `(u_0(ω), …, u_{N−1}(ω))`. -/
def shockVec (u : Fin N → Ω → ℝ × β) (ω : Ω) : Fin N → ℝ × β := fun k => u k ω

/-- The periods `s ≥ 1` (shock `0` is the fitting randomness, which carries no innovation). -/
def shockPeriods (N : ℕ) : Finset (Fin N) := Finset.univ.filter (fun s => 1 ≤ (s : ℕ))

/-- `Φ(x) = ∑_{s≥1} σ_s(x) ν_s H_s(x)` with `ν_s = (x_s).1`: the statistic `X = ∑_s ε_s H_s`
as a function of the shocks. -/
noncomputable def shockStat (σ H : Fin N → (Fin N → ℝ × β) → ℝ) (x : Fin N → ℝ × β) : ℝ :=
  ∑ s ∈ shockPeriods N, σ s x * (x s).1 * H s x

/-- `x` with `ν_s` replaced by the first coordinate of `c` and the other components of `x_s`
kept: the argument of `H_s^{[s]}`. -/
def replaceNu (x : Fin N → ℝ × β) (s : Fin N) (c : ℝ × β) : Fin N → ℝ × β :=
  Function.update x s (c.1, (x s).2)

/-- `Γ₁(X) = ∑_{s≥1} E|ε_s (H_s − H_s^{[s]})|`, with `ε_s = σ_s ν_s` and `H_s^{[s]}` computed
with `ν'_s` in place of `ν_s`. -/
noncomputable def gamma1 (P : Measure Ω) (u u' : Fin N → Ω → ℝ × β)
    (σ H : Fin N → (Fin N → ℝ × β) → ℝ) : ℝ :=
  ∑ s ∈ shockPeriods N, ∫ ω, |σ s (shockVec u ω) * (u s ω).1
    * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))| ∂P

/-- `Γ₂(X) = ∑_k E(X − X^{[k]})²` for `X = Φ(u)`, `X^{[k]}` computed with `u'_k` in place of
`u_k`. -/
noncomputable def gamma2 (P : Measure Ω) (u u' : Fin N → Ω → ℝ × β)
    (Φ : (Fin N → ℝ × β) → ℝ) : ℝ :=
  ∑ k, ∫ ω, (Φ (shockVec u ω) - Φ (Function.update (shockVec u ω) k (u' k ω))) ^ 2 ∂P

/-- The product-shock model of Proposition G.1: measurable shocks `u_k` and copies
`u'_k`, the `2N` variables mutually independent, `u'_k ~ u_k`, and for each period `s ≥ 1` the
innovation component `ν_s = (u_s).1` independent of the other components of `u_s`, with mean `0`
and variance `1`. -/
structure ShockModel (P : Measure Ω) (u u' : Fin N → Ω → ℝ × β) : Prop where
  meas : ∀ k, Measurable (u k)
  meas' : ∀ k, Measurable (u' k)
  indep : iIndepFun (fun i : Fin N ⊕ Fin N => Sum.elim u u' i) P
  ident : ∀ k, IdentDistrib (u' k) (u k) P P
  nu_indep : ∀ s : Fin N, 1 ≤ (s : ℕ) →
    IndepFun (fun ω => (u s ω).1) (fun ω => (u s ω).2) P
  nu_int : ∀ s : Fin N, 1 ≤ (s : ℕ) → Integrable (fun ω => (u s ω).1) P
  nu_mean : ∀ s : Fin N, 1 ≤ (s : ℕ) → ∫ ω, (u s ω).1 ∂P = 0
  nu_var : ∀ s : Fin N, 1 ≤ (s : ℕ) → ∫ ω, (u s ω).1 ^ 2 ∂P = 1

/-- The conditions of Proposition G.1 on a statistic `X = ∑_s ε_s H_s`: `σ_s` is a
measurable function of `u_0, …, u_{s−1}`, `H_s` is measurable, `X` is square integrable, and
`σ_s H_s`, `σ_s H_s^{[s]}` are integrable. Finiteness of `Γ₁(X)` is not part of this bundle: it
is the separate hypothesis `Gamma1Int`, taken only by the theorems that use `Γ₁`. -/
structure ShockStatHyp (P : Measure Ω) (u u' : Fin N → Ω → ℝ × β)
    (σ H : Fin N → (Fin N → ℝ × β) → ℝ) : Prop where
  σ_meas : ∀ s, Measurable (σ s)
  H_meas : ∀ s, Measurable (H s)
  σ_past : ∀ (s : Fin N) (x y : Fin N → ℝ × β), (∀ k : Fin N, k < s → x k = y k) →
    σ s x = σ s y
  memLp : MemLp (fun ω => shockStat σ H (shockVec u ω)) 2 P
  σH_int : ∀ s ∈ shockPeriods N,
    Integrable (fun ω => σ s (shockVec u ω) * H s (shockVec u ω)) P
  σH'_int : ∀ s ∈ shockPeriods N,
    Integrable (fun ω => σ s (shockVec u ω) * H s (replaceNu (shockVec u ω) s (u' s ω))) P

/-- Every term `ε_s (H_s − H_s^{[s]})` of `Γ₁(X)` is integrable, i.e. `Γ₁(X) < ∞`. Not implied by
`ShockStatHyp`. The paper's `Γ₁` is extended-valued: when `Γ₁(X) = ∞` its mean bound is trivial,
whereas the Lean `gamma1` (a Bochner integral) would drop the non-integrable terms. The
extended-valued `Γ₁` is `gamma1E` (StabilityExtended.lean). -/
def Gamma1Int (P : Measure Ω) (u u' : Fin N → Ω → ℝ × β)
    (σ H : Fin N → (Fin N → ℝ × β) → ℝ) : Prop :=
  ∀ s ∈ shockPeriods N,
    Integrable (fun ω => σ s (shockVec u ω) * (u s ω).1
      * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))) P

/-! ### Helpers -/

/-- If `A ⟂ B` and `(A, B) ⟂ C`, then `A ⟂ (B, C)` (laws: `P_{A,B,C} = P_A ⊗ P_B ⊗ P_C`). -/
lemma indepFun_prodMk_of_indepFun [IsProbabilityMeasure P] {α γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace δ] {A : Ω → α} {B : Ω → γ} {C : Ω → δ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hAB : IndepFun A B P)
    (hABC : IndepFun (fun ω => (A ω, B ω)) C P) :
    IndepFun A (fun ω => (B ω, C ω)) P := by
  have hBC : IndepFun B C P := hABC.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable (hB.prodMk hC).aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable).1 hBC]
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable
    hC.aemeasurable).1 hABC
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB
  have e : (fun ω => (A ω, (B ω, C ω)))
      = MeasurableEquiv.prodAssoc ∘ (fun ω => ((A ω, B ω), C ω)) := rfl
  rw [e, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hA.prodMk hB).prodMk hC), h1,
    h2, Measure.prodAssoc_prod]

/-- `Φ = shockStat σ H` is measurable. -/
lemma ShockStatHyp.measurable_shockStat
    {u u' : Fin N → Ω → ℝ × β} {σ H : Fin N → (Fin N → ℝ × β) → ℝ}
    (hX : ShockStatHyp P u u' σ H) : Measurable (shockStat σ H) := by
  unfold shockStat
  exact Finset.measurable_sum _ fun s _ =>
    ((hX.σ_meas s).mul (measurable_fst.comp (measurable_pi_apply s))).mul (hX.H_meas s)

/-- The key step of the proof of Proposition G.1 for one period `s ≥ 1`: `ε_s H_s` is integrable
and `E[ε_s H_s] = E[ε_s (H_s − H_s^{[s]})]`, because `σ_s H_s^{[s]}` is a function of the shocks
other than `ν_s` and of the copy, hence independent of `ν_s`, which has mean zero. -/
lemma stability_term [IsProbabilityMeasure P]
    {u u' : Fin N → Ω → ℝ × β} {σ H : Fin N → (Fin N → ℝ × β) → ℝ} (hM : ShockModel P u u')
    (hX : ShockStatHyp P u u' σ H) (hΓ1 : Gamma1Int P u u' σ H) (s : Fin N)
    (hs : s ∈ shockPeriods N) :
    Integrable (fun ω => σ s (shockVec u ω) * (u s ω).1 * H s (shockVec u ω)) P ∧
    ∫ ω, σ s (shockVec u ω) * (u s ω).1 * H s (shockVec u ω) ∂P
      = ∫ ω, σ s (shockVec u ω) * (u s ω).1
          * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω))) ∂P := by
  classical
  have hs1 : 1 ≤ (s : ℕ) := (Finset.mem_filter.1 hs).2
  -- the shocks other than `u_s`: `u_k` (`k ≠ s`) and all copies
  set T : Finset (Fin N ⊕ Fin N) := Finset.univ.erase (Sum.inl s) with hTdef
  have hinr : (Sum.inr s : Fin N ⊕ Fin N) ∈ T := Finset.mem_erase.2 ⟨Sum.inr_ne_inl, Finset.mem_univ _⟩
  have hinl : ∀ k : Fin N, k ≠ s → (Sum.inl k : Fin N ⊕ Fin N) ∈ T := fun k hk =>
    Finset.mem_erase.2 ⟨fun h => hk (Sum.inl_injective h), Finset.mem_univ _⟩
  have hmeasF : ∀ i, Measurable (Sum.elim u u' i) := fun i => by
    cases i with
    | inl k => exact hM.meas k
    | inr k => exact hM.meas' k
  have hST := hM.indep.indepFun_finset {Sum.inl s} T
    (Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)) hmeasF
  set R : Ω → (T → ℝ × β) := fun ω i => Sum.elim u u' i ω with hRdef
  have hR : Measurable R := measurable_pi_iff.2 fun i => hmeasF i
  have hUR : IndepFun (u s) R P :=
    hST.comp (measurable_pi_apply (⟨Sum.inl s, Finset.mem_singleton_self _⟩ :
      ({Sum.inl s} : Finset (Fin N ⊕ Fin N)))) measurable_id
  set ν : Ω → ℝ := fun ω => (u s ω).1 with hνdef
  set B : Ω → β := fun ω => (u s ω).2 with hBdef
  have hν : Measurable ν := measurable_fst.comp (hM.meas s)
  have hB : Measurable B := measurable_snd.comp (hM.meas s)
  have hνBR : IndepFun ν (fun ω => (B ω, R ω)) P :=
    indepFun_prodMk_of_indepFun hν hB hR (hM.nu_indep s hs1) hUR
  -- `H_s^{[s]}` and `σ_s` as functions of `(B, R)`
  let Ψ : β × (T → ℝ × β) → (Fin N → ℝ × β) := fun p k =>
    if h : k = s then ((p.2 ⟨Sum.inr s, hinr⟩).1, p.1) else p.2 ⟨Sum.inl k, hinl k h⟩
  have hΨ : Measurable Ψ := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases h : k = s
    · subst h
      simp only [Ψ, dif_pos rfl]
      exact (measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)).prodMk
        measurable_fst
    · simp only [Ψ, dif_neg h]
      exact (measurable_pi_apply _).comp measurable_snd
  set W : Ω → (Fin N → ℝ × β) := fun ω => replaceNu (shockVec u ω) s (u' s ω) with hWdef
  have hW : ∀ ω, Ψ (B ω, R ω) = W ω := fun ω => by
    funext k
    by_cases h : k = s
    · subst h
      simp [Ψ, hWdef, replaceNu, hRdef, hBdef, shockVec]
    · simp [Ψ, hWdef, replaceNu, hRdef, shockVec, h]
  have hσ : ∀ ω, σ s (shockVec u ω) = σ s (W ω) := fun ω =>
    hX.σ_past s _ _ fun k hk => by
      simp only [hWdef, replaceNu]
      exact (Function.update_of_ne (ne_of_lt hk) _ _).symm
  set g : Ω → ℝ := fun ω => σ s (W ω) * H s (W ω) with hgdef
  have hνg : IndepFun ν g P := by
    have hgeq : g = (fun x => σ s x * H s x) ∘ Ψ ∘ (fun ω => (B ω, R ω)) := by
      funext ω
      simp only [Function.comp, hgdef, hW ω]
    rw [hgeq]
    exact hνBR.comp measurable_id (((hX.σ_meas s).mul (hX.H_meas s)).comp hΨ)
  have hg : Integrable g P := (hX.σH'_int s hs).congr (ae_of_all _ fun ω => by
    show σ s (shockVec u ω) * H s (W ω) = σ s (W ω) * H s (W ω)
    rw [← hσ ω])
  have hνg_int : Integrable (fun ω => ν ω * g ω) P := hνg.integrable_mul (hM.nu_int s hs1) hg
  have hνg0 : ∫ ω, ν ω * g ω ∂P = 0 := by
    rw [hνg.integral_fun_mul_eq_mul_integral hν.aestronglyMeasurable hg.aestronglyMeasurable,
      hM.nu_mean s hs1, zero_mul]
  have hsplit : ∀ ω, σ s (shockVec u ω) * (u s ω).1 * H s (shockVec u ω)
      = σ s (shockVec u ω) * (u s ω).1
          * (H s (shockVec u ω) - H s (replaceNu (shockVec u ω) s (u' s ω)))
        + ν ω * g ω := fun ω => by
    show σ s (shockVec u ω) * (u s ω).1 * H s (shockVec u ω)
      = σ s (shockVec u ω) * (u s ω).1 * (H s (shockVec u ω) - H s (W ω))
        + (u s ω).1 * (σ s (W ω) * H s (W ω))
    rw [← hσ ω]
    ring
  have hint : Integrable (fun ω => σ s (shockVec u ω) * (u s ω).1 * H s (shockVec u ω)) P :=
    ((hΓ1 s hs).add hνg_int).congr (ae_of_all _ fun ω => (hsplit ω).symm)
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add (hΓ1 s hs) hνg_int, hνg0, add_zero]

/-- Mean bound of Proposition G.1 under `Gamma1Int` (`Γ₁(X) < ∞`), with the real-valued `Γ₁`
(`gamma1`): `|E[X]| ≤ Γ₁(X)`. Intermediate form used by `paper_prop_stability_mean`
(StabilityExtended.lean), which states the bound with the extended-valued `Γ₁` and without
`Gamma1Int`. -/
theorem prop_stability_mean_of_integrable_Gamma1 [IsProbabilityMeasure P] {u u' : Fin N → Ω → ℝ × β}
    {σ H : Fin N → (Fin N → ℝ × β) → ℝ} (hM : ShockModel P u u')
    (hX : ShockStatHyp P u u' σ H) (hΓ1 : Gamma1Int P u u' σ H) :
    |∫ ω, shockStat σ H (shockVec u ω) ∂P| ≤ gamma1 P u u' σ H := by
  have e : (fun ω => shockStat σ H (shockVec u ω))
      = fun ω => ∑ s ∈ shockPeriods N, σ s (shockVec u ω) * (u s ω).1 * H s (shockVec u ω) :=
    rfl
  rw [e, integral_finsetSum _ fun s hs => (stability_term hM hX hΓ1 s hs).1,
    Finset.sum_congr rfl fun s hs => (stability_term hM hX hΓ1 s hs).2]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ => abs_integral_le_integral_abs)

/-- Proposition G.1, variance bound: `Var(X) ≤ Γ₂(X)/2`, by the Efron–Stein inequality (named
input `Assumed.EfronStein`; Boucheron, Lugosi and Massart (2013), Theorem 3.1). -/
theorem paper_prop_stability_var (hES : Assumed.EfronStein) [IsProbabilityMeasure P]
    {u u' : Fin N → Ω → ℝ × β} {σ H : Fin N → (Fin N → ℝ × β) → ℝ}
    (hM : ShockModel P u u') (hX : ShockStatHyp P u u' σ H) :
    variance (fun ω => shockStat σ H (shockVec u ω)) P
      ≤ (1 / 2) * gamma2 P u u' (shockStat σ H) := by
  exact hES Ω P N (ℝ × β) u u' (shockStat σ H) hM.meas hM.meas' hX.measurable_shockStat
    hM.indep hM.ident hX.memLp

end ShockModel

end LimitsToLearning
