import LimitsToLearning.HJBounds
import LimitsToLearning.LLG

/-!
# Assumption 13 and Theorem M.1: the LLG implied by the NTK

Proves Theorem M.1: part (i) (`paper_thm_ntk_llg_i`) and part (ii) (`paper_thm_ntk_llg_ii_i`,
`paper_thm_ntk_llg_ii_ii`).

## Encoding of the triple split

* The base experiment `E₀ : Experiment Ω` carries the training and evaluation samples. Its
  `σ`-field `E₀.H` is the paper's `𝓗 ∨ σ(ε_{−T₀+1}, …, ε_0)`: the signal path together with
  the feature-learning shocks (the `Experiment` indexes `ε` from `1`, so the pre-sample shocks
  live inside `E₀.H`). Then `E₀.G t` is the paper's `𝒢_t` for `t ≥ 0`.
* `Θ` is `σ(θ₀)` (initialization and all training randomness); `𝒟` is a data `σ`-field
  containing `E₀.H` and every `ε_t`.
* `NtkSplit P E₀ Θ 𝒟` is the independence clause of Assumption 13 (`Θ ⊥ 𝒟`). The moment
  conditions are hypotheses of each theorem, for `t ≥ 0` only: Assumption 4 for the base
  experiment in part (i), Assumption 2 with `𝓗_ℰ` in place of `𝓗` in part (ii). The clause
  that the predictors, the network and the penalty are functions of `θ₀`, the signals and the
  feature-learning sample enters as the `𝓗_ℰ`-measurability of the gradient features and of the
  penalty (`NtkFeatures.Meas`), an explicit hypothesis of each theorem.
* `𝓗_ℰ := E₀.H ⊔ Θ`; `E₀.ntk Θ K` is the experiment with `σ`-field `𝓗_ℰ` and weights `K`
  (`Experiment.ntk_G`: its filtration is `𝒢_t ∨ σ(θ₀)`, as stated before Theorem M.1).
* Gradient features: `ΦI ω` (rows `∇_θ g(X_s; θ_ℰ)'`, training dates `s = 0, …, T−1`) and
  `ΦO ω` (evaluation dates). `K^ℰ(X, X) = ΦI ΦI'`, `K^ℰ(X_OOS, X) = ΦO ΦI'`, and
  `ntkK ΦI ΦO u = ΦO ΦI' (TuI + ΦI ΦI')⁻¹` is (M.3). The network, `θ_ℰ` and gradient descent
  are not formalized: only measurability is used.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Matrix

section Defs

variable {Ω : Type}

/-- The NTK evaluation weights (M.3) at penalty `u`:
`𝒦̂_ℰ(u) = K^ℰ(X_OOS, X)(TuI + K^ℰ(X, X))⁻¹ = ΦO ΦI' (TuI + ΦI ΦI')⁻¹ ∈ ℝ^{T_OOS × T}`, where the
rows of `ΦI` (`T × p`) and `ΦO` (`T_OOS × p`) are the gradient features
`∇_θ g(X_t; θ_ℰ)'` at the training and evaluation dates (see (M.1)). Lean's matrix
inverse is total; for `u > 0` the matrix `TuI + ΦI ΦI'` is positive definite. -/
noncomputable def ntkK {T m p : ℕ} (ΦI : Matrix (Fin T) (Fin p) ℝ) (ΦO : Matrix (Fin m) (Fin p) ℝ)
    (u : ℝ) : Matrix (Fin m) (Fin T) ℝ :=
  ΦO * ΦIᵀ * (((T : ℝ) * u) • (1 : Matrix (Fin T) (Fin T) ℝ) + ΦI * ΦIᵀ)⁻¹

/-- Gradient features of the trained network for the samples of `E₀`: `ΦI ω` has the
training-date rows `∇_θ g(X_s; θ_ℰ)'`, `s = 0, …, T−1` (`X = (X_0, …, X_{T−1})'`), and
`ΦO ω` the evaluation-date rows; `p` is the number of parameters. -/
structure NtkFeatures (E₀ : Experiment Ω) where
  p : ℕ
  ΦI : Ω → Matrix (Fin E₀.T) (Fin p) ℝ
  ΦO : Ω → Matrix (Fin E₀.m) (Fin p) ℝ

namespace NtkFeatures

variable {E₀ : Experiment Ω}

/-- The NTK weights `𝒦̂_ℰ(z(ω))(ω)` for a (possibly random) penalty `z`. -/
noncomputable def K (F : NtkFeatures E₀) (z : Ω → ℝ) : Ω → Matrix (Fin E₀.m) (Fin E₀.T) ℝ :=
  fun ω => ntkK (F.ΦI ω) (F.ΦO ω) (z ω)

/-- The measurability clause of Assumption 13 for the features: every entry of `ΦI` and `ΦO`
is `m`-measurable (in the theorems, `m = 𝓗_ℰ`). -/
def Meas (F : NtkFeatures E₀) (m : MeasurableSpace Ω) : Prop :=
  (∀ s k, Measurable[m] (fun ω => F.ΦI ω s k)) ∧ ∀ t k, Measurable[m] (fun ω => F.ΦO ω t k)

/-- `𝒦̂_ℰ(z)` is `m`-measurable when the features and the penalty are; with `m = 𝓗_ℰ` this is
the measurability of `𝒦̂_ℰ` stated before Theorem M.1 (via `Matrix.inv_def`,
`Continuous.matrix_det`, `Continuous.matrix_adjugate`, `Measurable.inv`). It supplies the field
`K_meas` of the NTK experiment. -/
theorem measurable_K (F : NtkFeatures E₀) {m : MeasurableSpace Ω} (hF : F.Meas m)
    {z : Ω → ℝ} (hz : Measurable[m] z) (i : Fin E₀.m) (j : Fin E₀.T) :
    Measurable[m] (fun ω => F.K z ω i j) := by
  let _ : MeasurableSpace Ω := m
  have hmul : ∀ {a b c : ℕ} {X : Ω → Matrix (Fin a) (Fin b) ℝ}
      {Y : Ω → Matrix (Fin b) (Fin c) ℝ}, (∀ i k, Measurable fun ω => X ω i k) →
      (∀ k j, Measurable fun ω => Y ω k j) → ∀ i j, Measurable fun ω => (X ω * Y ω) i j := by
    intro a b c X Y hX hY i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hX i k).mul (hY k j)
  have hinv : Measurable (fun A : Matrix (Fin E₀.T) (Fin E₀.T) ℝ => A⁻¹) := by
    have : (fun A : Matrix (Fin E₀.T) (Fin E₀.T) ℝ => A⁻¹)
        = fun A => (A.det)⁻¹ • A.adjugate := by
      funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have h1 : ∀ i k, Measurable fun ω => (F.ΦO ω * (F.ΦI ω)ᵀ) i k :=
    hmul hF.2 fun k l => hF.1 l k
  have hII : ∀ k l, Measurable fun ω => (F.ΦI ω * (F.ΦI ω)ᵀ) k l :=
    hmul hF.1 fun k l => hF.1 l k
  have h2 : ∀ k l, Measurable fun ω => (((E₀.T : ℝ) * z ω) • (1 : Matrix (Fin E₀.T) (Fin E₀.T) ℝ)
      + F.ΦI ω * (F.ΦI ω)ᵀ) k l := fun k l => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_const.mul hz).mul measurable_const).add (hII k l)
  have h3 : Measurable fun ω => (((E₀.T : ℝ) * z ω) • (1 : Matrix (Fin E₀.T) (Fin E₀.T) ℝ)
      + F.ΦI ω * (F.ΦI ω)ᵀ)⁻¹ := hinv.comp (Measurable.of_eval_matrix _ h2)
  exact hmul h1 (fun k l => h3.eval_matrix) i j

end NtkFeatures

/-- The NTK experiment: the training and evaluation samples of `E₀`, the field
`𝓗_ℰ = E₀.H ⊔ Θ` and forecast weights `K` (in the theorems, `K = 𝒦̂_ℰ`). -/
def Experiment.ntk (E₀ : Experiment Ω) (Θ : MeasurableSpace Ω)
    (K : Ω → Matrix (Fin E₀.m) (Fin E₀.T) ℝ) : Experiment Ω :=
  { E₀ with H := E₀.H ⊔ Θ, K := K }

/-- `𝓗_ℰ ∨ 𝒢_t = 𝒢_t ∨ σ(θ₀)` for `t ≥ 0`, as stated before Theorem M.1. -/
theorem Experiment.ntk_G (E₀ : Experiment Ω) (Θ : MeasurableSpace Ω)
    (K : Ω → Matrix (Fin E₀.m) (Fin E₀.T) ℝ) (t : ℕ) : (E₀.ntk Θ K).G t = E₀.G t ⊔ Θ :=
  sup_right_comm _ _ _

/-- The sequence of NTK experiments `n ↦ (E₀ n).ntk (Θ n) 𝒦̂_ℰ(z n)`: the forecast `f̂^NTK`
(M.2) with (possibly random) penalty `z n`. -/
noncomputable def ntkSeq (E₀ : ℕ → Experiment Ω) (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) (z : ℕ → Ω → ℝ) : ℕ → Experiment Ω :=
  fun n => (E₀ n).ntk (Θ n) ((F n).K (z n))

end Defs

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The independence clause of Assumption 13 (Triple split). The moment conditions are
hypotheses of each theorem, and the measurability clause is stated separately
(`NtkFeatures.Meas` and the measurability of the penalty). Here `E₀.H` is
`𝓗 ∨ σ(ε_{−T₀+1}, …, ε_0)`, `Θ` is `σ(θ₀)` and `𝒟` is a data `σ`-field:
* `D_le`, `H_le_D`, `eps_meas`: `E₀.H ∨ σ(ε_t : t ≥ 1) ≤ 𝒟 ≤ mΩ`;
* `Θ_le`: `Θ ≤ mΩ`;
* `indep`: `θ₀` is independent of `(S_t, ε_{t+1})_{t ≥ −T₀}`. -/
structure NtkSplit (P : Measure Ω) (E₀ : Experiment Ω) (Θ 𝒟 : MeasurableSpace Ω) : Prop where
  D_le : 𝒟 ≤ mΩ
  H_le_D : E₀.H ≤ 𝒟
  eps_meas : ∀ t, Measurable[𝒟] (E₀.eps t)
  Θ_le : Θ ≤ mΩ
  indep : Indep Θ 𝒟 P

variable {P : Measure Ω}

/-- The first step of the proof of Theorem M.1: under the independence clause (`NtkSplit`),
Assumption 4 for the base experiment (given `𝒢_t`) transfers to the NTK experiment (given
`𝒢_t ∨ σ(θ₀)`), by independent enlargement (`CondMeanZeroLoc.sup_indep`, `CondEq.sup_indep`,
`CondLE.sup_indep`); the weights `K` are `𝓗_ℰ`-measurable by hypothesis (`hK`). The
conditional variance is the constant `σ_ε²`, also at the index `0`, which Assumption 4 leaves
free. -/
theorem NtkSplit.assHomosk_ntk [IsProbabilityMeasure P] {E₀ : Experiment Ω}
    {Θ 𝒟 : ℕ → MeasurableSpace Ω} {n : ℕ} (hs : NtkSplit P E₀ (Θ n) (𝒟 n))
    {K : Ω → Matrix (Fin E₀.m) (Fin E₀.T) ℝ}
    (hK : ∀ i j, Measurable[E₀.H ⊔ Θ n] (fun ω => K ω i j)) {sigEps δ C : ℝ}
    (hA : AssHomoskInnov P E₀ sigEps δ C) :
    AssHomosk P { E₀.ntk (Θ n) K with sig2 := fun _ _ => sigEps } sigEps δ C := by
  have hGD : ∀ t, E₀.G t ≤ 𝒟 n := fun t =>
    sup_le hs.H_le_D (iSup₂_le fun i _ => measurable_iff_comap_le.1 (hs.eps_meas i))
  have hGle : ∀ t, E₀.G t ≤ mΩ := fun t => (hGD t).trans hs.D_le
  have hind : ∀ t {X : Ω → ℝ}, Measurable[𝒟 n] X →
      Indep (Θ n) (E₀.G t ⊔ MeasurableSpace.comap X inferInstance) P := fun t _ hX =>
    indep_of_indep_of_le_right hs.indep (sup_le (hGD t) (measurable_iff_comap_le.1 hX))
  have hG : ∀ t, ({ E₀.ntk (Θ n) K with sig2 := fun _ _ => sigEps } : Experiment Ω).G t
      = E₀.G t ⊔ Θ n := fun t => sup_right_comm _ _ _
  exact
    { H_le := sup_le hA.H_le hs.Θ_le
      f_meas := fun t => (hA.f_meas t).mono le_sup_left le_rfl
      K_meas := hK
      eps_meas := hA.eps_meas
      sigEps_pos := hA.sigEps_pos
      mds := fun t => by
        rw [hG t]
        exact CondMeanZeroLoc.sup_indep (hGle t) hs.Θ_le (hA.eps_meas _) measurable_const
          (hind t (hs.eps_meas _)) (hA.mds t)
      var := fun t => by
        rw [hG t]
        exact CondEq.sup_indep (hGle t) hs.Θ_le ((hA.eps_meas _).pow_const 2) measurable_const
          (hind t ((hs.eps_meas _).pow_const 2)) (hA.var t)
      δ_pos := hA.δ_pos
      moment := fun t => by
        rw [hG t]
        exact CondLE.sup_indep (hGle t) hs.Θ_le ((hA.eps_meas _).abs.pow_const _)
          measurable_const (hind t ((continuous_abs.measurable.comp (hs.eps_meas _)).pow_const _))
          (hA.moment t)
      sig2_const := fun _ _ => rfl }

/-- Theorem M.1(i). Under Assumption 13 (`hsplit`: independence; `hF`, `hz`: measurability of
the features and the penalty), `T_OOS → ∞` (`hm`), `T/T_OOS = O(1)` (`hratio`), Assumption 4
for the base experiment (`hA`: given `𝒢_t`, without `θ₀`, `t ≥ 0`) and `tr(A_ℰ²) = o_p(1)`
for `A_ℰ = 𝒦̂_ℰ'𝒦̂_ℰ/T_OOS` (`htrA`):
* (M.5) `liminf MSE_OOS(f̂^NTK)/(1 + 𝓛̂_ℰ) ≥ σ_ε²` in probability;
* asymptotic exactness if `f_t = 0` for all `t ≥ 0` (the remark after Theorem M.1):
  `MSE_OOS/(1 + 𝓛̂_ℰ) − σ_ε² = o_p(1)`;
* (M.6) if `E_OOS[f²] →_p μ_f`, then `μ_f ≥ 0` and for every `η > 0`,
  `P(R̂²_{LB,ℰ} > R*² + η) → 0`, with `R*² = μ_f/(μ_f + σ_ε²)` and
  `R̂²_{LB,ℰ} = (R²_OOS + 𝓛̂_ℰ)/(1 + 𝓛̂_ℰ)` (`Sample.RLB`); this is the form of (25) proved by
  `hj_asymptotic`. The limit `μ_f` plays the role of `E[f_t²]`; constancy of `E[f_t²]` in `t`
  is not assumed.
The moment conditions are imposed for `t ≥ 0` only. The paper's `T → ∞` is not assumed (as in
`paper_llg1_case_a`). -/
theorem paper_thm_ntk_llg_i [IsProbabilityMeasure P] (E₀ : ℕ → Experiment Ω)
    (Θ 𝒟 : ℕ → MeasurableSpace Ω) (hsplit : ∀ n, NtkSplit P (E₀ n) (Θ n) (𝒟 n))
    (F : (n : ℕ) → NtkFeatures (E₀ n)) (z : ℕ → Ω → ℝ)
    (hF : ∀ n, (F n).Meas ((E₀ n).H ⊔ Θ n)) (hz : ∀ n, Measurable[(E₀ n).H ⊔ Θ n] (z n))
    (sigEps δ C : ℝ) (hA : ∀ n, AssHomoskInnov P (E₀ n) sigEps δ C)
    (hm : Tendsto (fun n => (E₀ n).m) atTop atTop)
    (hratio : BigO1 (fun n => ((E₀ n).T : ℝ) / (E₀ n).m))
    (htrA : LittleOP P (fun n ω =>
      (((ntkSeq E₀ Θ F z n).sample ω).A * ((ntkSeq E₀ Θ F z n).sample ω).A).trace)) :
    LiminfGeInProb P (fun n ω => ((ntkSeq E₀ Θ F z n).sample ω).mse
        / (1 + ((ntkSeq E₀ Θ F z n).sample ω).Lhat)) (fun _ _ => sigEps) ∧
    ((∀ n t ω, (E₀ n).f t ω = 0) →
      LittleOP P (fun n ω => ((ntkSeq E₀ Θ F z n).sample ω).mse
        / (1 + ((ntkSeq E₀ Θ F z n).sample ω).Lhat) - sigEps)) ∧
    (∀ μf : ℝ, LittleOP P (fun n ω => ((ntkSeq E₀ Θ F z n).sample ω).a - μf) →
      0 ≤ μf ∧ ∀ η : ℝ, 0 < η → Tendsto
        (fun n => P {ω | μf / (μf + sigEps) + η < ((ntkSeq E₀ Θ F z n).sample ω).RLB})
        atTop (𝓝 0)) := by
  -- the NTK experiment with `σ²_t ≡ σ_ε²` (same samples; `sig2` enters no conclusion)
  let E : ℕ → Experiment Ω := fun n => { ntkSeq E₀ Θ F z n with sig2 := fun _ _ => sigEps }
  have h1 : ∀ n, Ass1 P (E n) (fun _ => 1 + max C 0) sigEps sigEps := fun n =>
    (NtkSplit.assHomosk_ntk (Θ := Θ) (𝒟 := 𝒟) (hsplit n) ((F n).measurable_K (hF n) (hz n))
      (hA n)).toAss1
      (fun _ => (hA n).sigEps_pos.le)
  have hmix : ∀ n, VolMixing P (E n) (fun _ => 1 + max C 0) (fun _ => 0) sigEps := fun _ =>
    VolMixing.of_const (fun _ _ => rfl)
  have hC : BigOP P (fun (_ : ℕ) (_ : Ω) => 1 + max C 0) :=
    BigOP.of_bigO1 ⟨|1 + max C 0|, Eventually.of_forall fun _ => le_rfl⟩
  have hC' : BigOP P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) :=
    BigOP.of_bigO1 ⟨0, Eventually.of_forall fun _ => by simp⟩
  obtain ⟨hlow, hexact⟩ := paper_llg1_case_a E _ _ sigEps sigEps hm hratio h1 hC hmix hC' htrA
  exact ⟨hlow, hexact, fun μf ha =>
    hj_asymptotic E _ _ sigEps sigEps hm hratio h1 hC hmix hC' htrA μf ha⟩

/-- Theorem M.1(ii), first half: under the measurability clause of Assumption 13 and
Assumption 2 for `t ≥ 0` with `𝓗_ℰ` in place of `𝓗` (`hA`: the innovation part, for the NTK
experiment, whose filtration is `𝓗_ℰ ∨ 𝒢_t`; the `𝓗_ℰ`-measurability of `𝒦̂_ℰ` follows from
`hF`, `hz`), part (i) of Theorem 2 holds for `f̂^NTK` under its conditions
(`paper_thm_robust_llg_case_a_i`): if `C_{𝓗_ℰ} = O_p(1)`, `f ≡ 0`, `𝓛̂_ℰ/T_OOS = o_p(1)` and
`‖A_ℰ − W_ℰ‖_F² = o_p(1)`, then `R²_OOS(f̂^NTK) + 𝓛̂_rob = o_p(1)`.
The paper's `T → ∞` and `T/T_OOS = O(1)` are not needed (as in Theorem 2) and are not
assumed. The independence clause of Assumption 13 is not needed either, since Assumption 2 is
assumed directly with `𝓗_ℰ`: of Assumption 13 only the measurability of the features and the
penalty (`hF`, `hz`) is used. -/
theorem paper_thm_ntk_llg_ii_i [IsProbabilityMeasure P] (E₀ : ℕ → Experiment Ω)
    (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) (z : ℕ → Ω → ℝ)
    (hF : ∀ n, (F n).Meas ((E₀ n).H ⊔ Θ n)) (hz : ∀ n, Measurable[(E₀ n).H ⊔ Θ n] (z n))
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E₀ n).m) atTop atTop)
    (hA : ∀ n, AssHetInnov P (ntkSeq E₀ Θ F z n) (C n) sigLow) (hC : BigOP P C)
    (hf : ∀ n t ω, (E₀ n).f t ω = 0)
    (hL : LittleOP P (fun n ω => ((ntkSeq E₀ Θ F z n).sample ω).Lhat / (E₀ n).m))
    (hoff : LittleOP P (fun n ω => frobSq (((ntkSeq E₀ Θ F z n).sample ω).A
      - Matrix.diagonal ((ntkSeq E₀ Θ F z n).sample ω).w))) :
    LittleOP P (fun n ω => ((ntkSeq E₀ Θ F z n).sample ω).R2
      + ((ntkSeq E₀ Θ F z n).sample ω).Lrob) :=
  paper_thm_robust_llg_case_a_i (ntkSeq E₀ Θ F z) C sigLow hm
    (fun n => { hA n with K_meas := (F n).measurable_K (hF n) (hz n) }) hC hf hL hoff

/-- Theorem M.1(ii), second half: under the measurability clause of Assumption 13 (`hF`, `hz`;
the independence clause is not needed), Assumption 2 with `𝓗_ℰ` (`hA`, as in
`paper_thm_ntk_llg_ii_i`) and Assumption 5 with `𝓗_ℰ` and `𝒦̂_ℰ` (`hreg`), part (ii) of
Theorem 2 holds for `f̂^NTK` under (35) (`paper_thm_robust_llg_case_a_ii`): if `κ_n ≥ 0` and
`∑ w_s f_{s−1}² ≤ κ_n 𝓛̂_ℰ E_OOS[f²] + o_p(1)`, then
`R̃²_* ≥ (R²_OOS + 𝓛̂_rob)/(1 + κ_n 𝓛̂_ℰ) − o_p(1)` (36).
The paper's `T → ∞` and `T/T_OOS = O(1)` are not needed and are not assumed. -/
theorem paper_thm_ntk_llg_ii_ii [IsProbabilityMeasure P] (E₀ : ℕ → Experiment Ω)
    (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) (z : ℕ → Ω → ℝ)
    (hF : ∀ n, (F n).Meas ((E₀ n).H ⊔ Θ n)) (hz : ∀ n, Measurable[(E₀ n).H ⊔ Θ n] (z n))
    (C : ℕ → Ω → ℝ) (sigLow : ℝ)
    (hm : Tendsto (fun n => (E₀ n).m) atTop atTop)
    (hA : ∀ n, AssHetInnov P (ntkSeq E₀ Θ F z n) (C n) sigLow) (hC : BigOP P C)
    (hreg : HetReg P (ntkSeq E₀ Θ F z))
    (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (hkappa : LiminfGeInProb P
      (fun n ω => κ n * ((ntkSeq E₀ Θ F z n).sample ω).Lhat * ((ntkSeq E₀ Θ F z n).sample ω).a)
      (fun n ω => ((ntkSeq E₀ Θ F z n).sample ω).q)) :
    LiminfGeInProb P (fun n ω => (ntkSeq E₀ Θ F z n).Rstar2 ω)
      (fun n ω => (((ntkSeq E₀ Θ F z n).sample ω).R2 + ((ntkSeq E₀ Θ F z n).sample ω).Lrob)
        / (1 + κ n * ((ntkSeq E₀ Θ F z n).sample ω).Lhat)) :=
  paper_thm_robust_llg_case_a_ii (ntkSeq E₀ Θ F z) C sigLow hm
    (fun n => { hA n with K_meas := (F n).measurable_K (hF n) (hz n) }) hC hreg κ hκ hkappa

end LimitsToLearning
