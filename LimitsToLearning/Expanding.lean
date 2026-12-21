import LimitsToLearning.Causal
import LimitsToLearning.LLG
import LimitsToLearning.Pivotal

/-!
# Proposition N.1: expanding-window forecasts

The four parts of Proposition N.1 are the statements of `paper_dec`, `paper_llg1_case_a`,
`paper_thm_robust_llg_case_a_i` and `paper_thm_robust_llg_case_a_ii`, with the causal kernel
`𝒦̂ ∈ ℝ^{m×(T+m)}` of `CausalExperiment` in place of `K ∈ ℝ^{m×T}`: every kernel object
(`f̂`, `A`, `w`, `𝓛̂`, `N̂`, `q`, `𝓛̂_rob`) is that of `CausalExperiment.sample`, summed over
`s ≤ T + m`. Assumptions 1, 2 and 3 (with (A.1)) are those of the underlying `Experiment`;
they concern `f`, `ε`, `σ²` and `𝓗` at every date, so they cover `s, t ≤ T + m`. Their clause
`K_meas` concerns the single-split field `E.K`, which the causal objects do not use; it is
satisfied by `E.K = 0`. `𝓛̂_rob = N̂/E_OOS[y²]` and `R²_OOS = 1 − MSE_OOS/E_OOS[y²]` use Lean's
`x/0 = 0` on `{E_OOS[y²] = 0}`, as for the single-split sample; this gives the convention
`R²_OOS = 1`, `𝓛̂_rob = 0` of Theorem 2 on that event.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology
open scoped Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
/-- `𝓛̂² ≤ m tr(A²)` for `A = K'K/m`, `K ∈ ℝ^{m×T}` (`rank A ≤ m`; proof of Proposition N.1),
from the rank bound `trace_KtK_sq_le` of `Pivotal.lean`. -/
lemma Sample.Lhat_sq_le_m {T m : ℕ} (x : Sample T m) :
    x.Lhat ^ 2 ≤ (m : ℝ) * (x.A * x.A).trace := by
  have h := trace_KtK_sq_le x.K
  have e1 : x.Lhat = (1 / (m : ℝ)) * (x.Kᵀ * x.K).trace := by
    rw [Sample.Lhat, Sample.A, Matrix.trace_smul, smul_eq_mul]
  have e2 : (x.A * x.A).trace = (1 / (m : ℝ)) ^ 2 * (x.Kᵀ * x.K * (x.Kᵀ * x.K)).trace := by
    rw [Sample.A, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [e1, e2]
  calc (1 / (m : ℝ) * (x.Kᵀ * x.K).trace) ^ 2
      = (1 / (m : ℝ)) ^ 2 * (x.Kᵀ * x.K).trace ^ 2 := by ring
    _ ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * (x.Kᵀ * x.K * (x.Kᵀ * x.K)).trace) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

omit mΩ in
/-- The expanding-window kernel is `𝓗`-measurable and causal (N.2) (`CausalKernel`). -/
lemma CausalExperiment.causalKernel (X : CausalExperiment Ω) : CausalKernel X.E X.Kx :=
  ⟨X.Kx_meas, X.causal⟩

omit mΩ in
/-- Proposition N.1(i): Proposition 1 ((18)–(20)) holds with `f = (f_0,…,f_{T+m−1})` and
`ε = (ε_1,…,ε_{T+m})`: `MSE_OOS = E_OOS[ε²] + 𝓑̂ + 𝓘̂ + 𝓥̂`, with `𝓑̂, 𝓥̂ ≥ 0`, for the
expanding-window forecast `f̂ = 𝒦̂ y`. Pure algebra; causality and measurability are not used. -/
theorem paper_prop_expanding_i (X : CausalExperiment Ω) (ω : Ω) :
    (X.sample ω).mse = avgO (fun t => (X.sample ω).eO t ^ 2) + (X.sample ω).Bhat
      + (X.sample ω).Ihat + (X.sample ω).Vhat ∧
    0 ≤ (X.sample ω).Bhat ∧ 0 ≤ (X.sample ω).Vhat := by
  exact paper_dec (X.sample ω)

/-- Proposition N.1(ii): under Assumptions 1 and 3 ((A.1) and `tr(A²) = o_p(1)`, with `A` over
`s ≤ T + m`) and `T_OOS → ∞`, the conclusion of Theorem 1 holds for the causal kernel:
`liminf MSE_OOS/(1+𝓛̂) ≥ σ_ε²` in probability (23), with equality up to `o_p(1)` if `f ≡ 0`.
Hypotheses as in `paper_llg1_case_a`, for arbitrary `T/T_OOS`: the proof of Theorem 1 uses
`T/T_OOS = O(1)` only for `𝓛̂/m → 0`, and `rank A ≤ m` gives `𝓛̂ ≤ (m tr A²)^{1/2}`. As in
`paper_llg1_case_a`, only `m = T_OOS → ∞` is assumed. -/
theorem paper_prop_expanding_ii [IsProbabilityMeasure P] (X : ℕ → CausalExperiment Ω)
    (C C' : ℕ → Ω → ℝ) (sigLow sigEps : ℝ)
    (hm : Tendsto (fun n => (X n).E.m) atTop atTop)
    (hA : ∀ n, Ass1 P (X n).E (C n) sigLow sigEps) (hC : BigOP P C)
    (hmix : ∀ n, VolMixing P (X n).E (C n) (C' n) sigEps) (hC' : BigOP P C')
    (htrA : LittleOP P (fun n ω => (((X n).sample ω).A * ((X n).sample ω).A).trace)) :
    LiminfGeInProb P (fun n ω => ((X n).sample ω).mse / (1 + ((X n).sample ω).Lhat))
      (fun _ _ => sigEps) ∧
    ((∀ n t ω, (X n).E.f t ω = 0) →
      LittleOP P (fun n ω => ((X n).sample ω).mse / (1 + ((X n).sample ω).Lhat) - sigEps)) := by
  have hminv : LittleOP P (fun n (_ : Ω) => ((X n).E.m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  -- `𝓛̂/m = o_p(1)` from `𝓛̂² ≤ m tr(A²)`, without `T/T_OOS = O(1)`
  have hLm : LittleOP P (fun n ω => ((X n).E.m : ℝ)⁻¹ * ((X n).sample ω).Lhat) := by
    refine LittleOP.of_sq_le (hminv.mul_bigOP htrA.bigOP) fun n ω => ?_
    have h1 := ((X n).sample ω).Lhat_sq_le_m
    have h2 := ((X n).sample ω).trace_A_sq_nonneg
    have h3 : (0 : ℝ) ≤ ((X n).E.m : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hmm : ((X n).E.m : ℝ)⁻¹ * (X n).E.m ≤ 1 := by
      rcases eq_or_ne ((X n).E.m : ℝ) 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.mul_apply]
    calc (((X n).E.m : ℝ)⁻¹ * ((X n).sample ω).Lhat) ^ 2
        = ((X n).E.m : ℝ)⁻¹ ^ 2 * ((X n).sample ω).Lhat ^ 2 := by ring
      _ ≤ ((X n).E.m : ℝ)⁻¹ ^ 2 * (((X n).E.m : ℝ) * (((X n).sample ω).A * ((X n).sample ω).A).trace) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((X n).E.m : ℝ)⁻¹ * (X n).E.m) * (((X n).E.m : ℝ)⁻¹
            * (((X n).sample ω).A * ((X n).sample ω).A).trace) := by ring
      _ ≤ 1 * (((X n).E.m : ℝ)⁻¹ * (((X n).sample ω).A * ((X n).sample ω).A).trace) :=
          mul_le_mul_of_nonneg_right hmm (by positivity)
      _ = _ := one_mul _
  exact llg1_case_a_causal (fun n => (X n).E) (fun n => (X n).Kx) (fun n => (X n).causalKernel)
    C C' sigLow sigEps hm hA hC hmix hC' htrA hLm

/-- Proposition N.1(iii), first half: under Assumption 2, part (i) of Theorem 2 holds for the
causal kernel under (33): if `f ≡ 0`, `𝓛̂/T_OOS = o_p(1)` and `‖A − W‖_F² = o_p(1)` (with `A`,
`W` of size `(T+m)×(T+m)`), then `R²_OOS + 𝓛̂_rob = o_p(1)`, where `N̂` sums over `s ≤ T + m`.
Hypotheses as in `paper_thm_robust_llg_case_a_i` (only `m = T_OOS → ∞` is assumed, as there). -/
theorem paper_prop_expanding_iii_i [IsProbabilityMeasure P] (X : ℕ → CausalExperiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (X n).E.m) atTop atTop)
    (hA : ∀ n, AssHet P (X n).E (C n) sigLow) (hC : BigOP P C)
    (hf : ∀ n t ω, (X n).E.f t ω = 0)
    (hL : LittleOP P (fun n ω => ((X n).sample ω).Lhat / (X n).E.m))
    (hoff : LittleOP P (fun n ω =>
      frobSq (((X n).sample ω).A - Matrix.diagonal ((X n).sample ω).w))) :
    LittleOP P (fun n ω => ((X n).sample ω).R2 + ((X n).sample ω).Lrob) := by
  exact robust_llg_case_a_i_causal (fun n => (X n).E) (fun n => (X n).Kx)
    (fun n => (X n).causalKernel) C sigLow hm hA hC hf hL hoff

/-- Proposition N.1(iii), second half: under Assumption 2 and Assumption 5 for the causal kernel
(`CausalHetReg`), if `κ_n ≥ 0` and `q = ∑_{s≤T+m} w_s f_{s−1}² ≤ κ_n 𝓛̂ E_OOS[f²] + o_p(1)`,
then `R̃²_* ≥ (R²_OOS + 𝓛̂_rob)/(1 + κ_n 𝓛̂) − o_p(1)` (36). Hypotheses as in
`paper_thm_robust_llg_case_a_ii` (only `m = T_OOS → ∞` is assumed, as there). -/
theorem paper_prop_expanding_iii_ii [IsProbabilityMeasure P] (X : ℕ → CausalExperiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (X n).E.m) atTop atTop)
    (hA : ∀ n, AssHet P (X n).E (C n) sigLow) (hC : BigOP P C) (hreg : CausalHetReg P X)
    (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (hkappa : LiminfGeInProb P
      (fun n ω => κ n * ((X n).sample ω).Lhat * ((X n).sample ω).a)
      (fun n ω => ((X n).sample ω).q)) :
    LiminfGeInProb P (fun n ω => (X n).E.Rstar2 ω)
      (fun n ω => (((X n).sample ω).R2 + ((X n).sample ω).Lrob)
        / (1 + κ n * ((X n).sample ω).Lhat)) := by
  exact robust_llg_case_a_ii_causal (fun n => (X n).E) (fun n => (X n).Kx)
    (fun n => (X n).causalKernel) C sigLow hm hA hC hreg.Lhat hreg.opA hreg.q hreg.a κ hκ hkappa

end LimitsToLearning
