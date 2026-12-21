import LimitsToLearning.CLT

/-!
# Theorem I.2 (predictability lower bound), Proposition I.1 and the pivotal variance

This file contains
* the objects of Theorem I.2 (`σ²_{R²}` of (I.13), `R̃²_*` of (37), `Λ_T` of (I.14) and its
  martingale array) and the step of its proof from the CLT for `Λ_T` to the one-sided bound
  (`limsup_stat_le_of_lambdaT`); Theorem I.2 itself is `paper_main_th_r` (MseCltVarying.lean);
* Proposition I.1 (`paper_super_short_estim`);
* the pivotal variance `σ̂²_{R²}` of (I.41), used in case (a) of Theorem I.1
  (`paper_main_th_main_text_case_a`, Pivotal.lean).

`sigEps = σ_ε²` throughout, so `σ_ε⁴ = sigEps²`. The variance pieces
`σ_V², σ_I², σ_{I,OOS}², σ²_MSE` ((I.5), (I.6)) are defined in `CLT.lean`, where Lemma I.1
needs them.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

namespace Experiment
variable (E : Experiment Ω)

/-- `MSE(0) = E_OOS[f²] + σ_ε²` (`b_T` in the proof of Theorem I.2); `≥ σ_ε² > 0`. -/
noncomputable def mse0 (sigEps : ℝ) (ω : Ω) : ℝ := (E.sample ω).a + sigEps

/-- `\widehat{MSE} = 𝓑̂ + σ_ε²(1 + 𝓛̂)` ((I.13); `a_T` in the proof of Theorem I.2). -/
noncomputable def mseHat (sigEps : ℝ) (ω : Ω) : ℝ :=
  (E.sample ω).Bhat + sigEps * (1 + (E.sample ω).Lhat)

/-- `Σ_{1,1} = (T_OOS/T) σ²_MSE (1 + 𝓛̂)²`. -/
noncomputable def Sig11 (sigEps : ℝ) (ω : Ω) : ℝ :=
  ((E.m : ℝ) / E.T) * E.sigMSE2 sigEps ω * (1 + (E.sample ω).Lhat) ^ 2

/-- `Σ_{1,2} = 2σ_ε⁴ + 4σ_ε² E_OOS[f(f − f̂^s)]`. -/
noncomputable def Sig12 (sigEps : ℝ) (ω : Ω) : ℝ :=
  2 * sigEps ^ 2 + 4 * sigEps * avgO (fun t => (E.sample ω).fO t * E.gvec ω t)

/-- `Σ_{2,2} = 2σ_ε⁴ + 4σ_ε² E_OOS[f²]`. -/
noncomputable def Sig22 (sigEps : ℝ) (ω : Ω) : ℝ :=
  2 * sigEps ^ 2 + 4 * sigEps * (E.sample ω).a

/-- `σ²_{R²}` (I.13). `MSE(0) > 0` and `1 + 𝓛̂ ≥ 1`, so no division is by zero. -/
noncomputable def sigR22 (sigEps : ℝ) (ω : Ω) : ℝ :=
  (E.Sig11 sigEps ω / E.mse0 sigEps ω ^ 2
      + (E.mseHat sigEps ω / E.mse0 sigEps ω ^ 2) ^ 2 * E.Sig22 sigEps ω
      - 2 * E.mseHat sigEps ω / E.mse0 sigEps ω ^ 3 * E.Sig12 sigEps ω)
    / (1 + (E.sample ω).Lhat) ^ 2

/-- `σ_{R²} = √σ²_{R²}`. -/
noncomputable def sigR2 (sigEps : ℝ) (ω : Ω) : ℝ := Real.sqrt (E.sigR22 sigEps ω)

/-- Evaluation-period target `R̃²_* = 1 − σ_ε²/(E_OOS[f²] + σ_ε²)` (37). -/
noncomputable def Rtilde2 (sigEps : ℝ) (ω : Ω) : ℝ :=
  1 - sigEps / ((E.sample ω).a + sigEps)

/-- `Λ_T` (first line of (I.14)):
`√T_OOS/((1 + 𝓛̂) σ_{R²}) · (ΔU/b_T − a_T ΔV/b_T²)` with `U = MSE_OOS`, `V = E_OOS[y²]`,
`a_T = \widehat{MSE}`, `b_T = MSE(0)`. Equals `0` where `σ_{R²} = 0`. -/
noncomputable def LambdaT (sigEps : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (E.m : ℝ) / ((1 + (E.sample ω).Lhat) * E.sigR2 sigEps ω)
    * (((E.sample ω).mse - E.mseHat sigEps ω) / E.mse0 sigEps ω
      - E.mseHat sigEps ω * ((E.sample ω).D - E.mse0 sigEps ω) / E.mse0 sigEps ω ^ 2)

/-- The scale `c_Λ = √T_OOS / ((1 + 𝓛̂) σ_{R²} b_T)` of the second line of (I.14). -/
noncomputable def lamC (sigEps : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (E.m : ℝ) / ((1 + (E.sample ω).Lhat) * E.sigR2 sigEps ω * E.mse0 sigEps ω)

/-- Linear coefficient of the `Λ_T` array in standardized innovations `u = e/σ_ε`:
`c_Λ σ_ε (a₁ + a₂ − (a_T/b_T) a₄)` (second line of (I.14)). -/
noncomputable def lamLin (sigEps : ℝ) (ω : Ω) : Fin (E.T + E.m) → ℝ :=
  (E.lamC sigEps ω * Real.sqrt sigEps) •
    (E.lin1 ω + E.lin2 ω - (E.mseHat sigEps ω / E.mse0 sigEps ω) • E.lin4 ω)

/-- Quadratic coefficient of the `Λ_T` array in standardized innovations:
`c_Λ σ_ε² Ã`, `Ã = (1 − a_T/b_T) A₁ + A₂ + A₃` (I.14). With these,
`∑_t lqDelta (lamLin) (lamMat) (e/σ_ε) t = Λ_T` (an algebraic identity, `sum_lqDelta_lam`). -/
noncomputable def lamMat (sigEps : ℝ) (ω : Ω) : Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ :=
  (E.lamC sigEps ω * sigEps) •
    ((1 - E.mseHat sigEps ω / E.mse0 sigEps ω) • E.quad1 ω + E.quad2 ω + E.quad3 ω)

end Experiment

/-! ## The step from the CLT for `Λ_T` to the bound of Theorem I.2

As in the proof of Theorem I.2: with `U = MSE_OOS`, `V = E_OOS[y²]`, `a = \widehat{MSE}`,
`b = MSE(0)`, the exact identity `U/V − a/b = (b/V)(ΔU/b − aΔV/b²)` gives
`√T_OOS (R̃²_* − R̂²_LB)/σ_{R²} = √T_OOS 𝓑̂/{b(1 + 𝓛̂)σ_{R²}} + (b/V) Λ_T ≥ (b/V) Λ_T`
whenever `V ≠ 0` and `σ_{R²} ≠ 0` (`stat_eq`). The conditional CLT for `Λ_T`
(`condLawTendsto_of_martCond`), `b/V → 1` in probability (`littleOP_D_div_mse0`), Slutsky and
the portmanteau bound for closed half-lines finish the proof. No `T/T_OOS = O(1)` is used. -/

namespace Experiment
variable (E : Experiment Ω)

omit mΩ

lemma Bhat_nonneg' (ω : Ω) : 0 ≤ (E.sample ω).Bhat := by
  rw [Bhat_eq]; exact div_nonneg (eucSq_nonneg _) (Nat.cast_nonneg _)

lemma a_nonneg (ω : Ω) : 0 ≤ (E.sample ω).a := by
  simp only [Sample.a, avgO]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma mse0_pos {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) : 0 < E.mse0 σ2 ω := by
  have := E.a_nonneg ω; rw [mse0]; linarith

/-- `ΔV = a₄'e + (e'A₁e − σ_ε² tr A₁)` (proof of Theorem I.2). -/
lemma D_forms (hm : 0 < E.m) (σ2 : ℝ) (ω : Ω) :
    (E.sample ω).D - E.mse0 σ2 ω = E.lin4 ω ⬝ᵥ (fun i => E.evec i ω)
      + (quadForm (E.quad1 ω) (fun i => E.evec i ω) - σ2 * (E.quad1 ω).trace) := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [evec_eq]
  simp only [lin4, quad1, dotProduct_catV, quadForm_smul, quadForm_catM, Matrix.trace_smul,
    trace_catM, smul_dotProduct, zero_dotProduct, dotProduct_zero, Matrix.zero_mulVec,
    Matrix.one_mulVec, Matrix.trace_zero, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  simp only [Sample.D, Sample.yO, mse0, Sample.a, avgO, dotProduct, Pi.add_apply, add_sq,
    Finset.sum_add_distrib]
  field_simp
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma lin_dot_zero (ω : Ω) : E.lin1 ω ⬝ᵥ E.lin4 ω = 0 := by
  simp [lin1, lin4, dotProduct_catV]

lemma lin_dot_two_four (ω : Ω) :
    E.lin2 ω ⬝ᵥ E.lin4 ω = (2 / (E.m : ℝ)) ^ 2 * (E.gvec ω ⬝ᵥ (E.sample ω).fO) := by
  simp [lin2, lin4, dotProduct_catV, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma lin_dot_one_two (ω : Ω) : E.lin1 ω ⬝ᵥ E.lin2 ω = 0 := by
  simp [lin1, lin2, dotProduct_catV]

lemma eucSq_lin4 (ω : Ω) :
    eucSq (E.lin4 ω) = (2 / (E.m : ℝ)) ^ 2 * eucSq (E.sample ω).fO := by
  rw [lin4, eucSq_catV, eucSq_smul, eucSq_zero, zero_add]

lemma trace_q12 (ω : Ω) : (E.quad1 ω * E.quad2 ω).trace = 0 := by
  simp [quad1, quad2, catM_mul, Matrix.trace_smul, trace_catM]
lemma trace_q21 (ω : Ω) : (E.quad2 ω * E.quad1 ω).trace = 0 := by
  simp [quad1, quad2, catM_mul, Matrix.trace_smul, trace_catM]
lemma trace_q13 (ω : Ω) : (E.quad1 ω * E.quad3 ω).trace = 0 := by
  simp [quad1, quad3, catM_mul, Matrix.trace_smul, trace_catM]
lemma trace_q31 (ω : Ω) : (E.quad3 ω * E.quad1 ω).trace = 0 := by
  simp [quad1, quad3, catM_mul, Matrix.trace_smul, trace_catM]
lemma trace_q23 (ω : Ω) : (E.quad2 ω * E.quad3 ω).trace = 0 := by
  simp [quad2, quad3, catM_mul, Matrix.trace_smul, trace_catM]
lemma trace_q32 (ω : Ω) : (E.quad3 ω * E.quad2 ω).trace = 0 := by
  simp [quad2, quad3, catM_mul, Matrix.trace_smul, trace_catM]

lemma eucSq_eq_dot {n : ℕ} (v : Fin n → ℝ) : eucSq v = v ⬝ᵥ v := by
  simp [eucSq, dotProduct, sq]

lemma quadForm_add' {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_smul_vec {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm A (c • v) = c ^ 2 * quadForm A v := by
  simp [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

lemma lamMat_isSymm (σ2 : ℝ) (ω : Ω) : (E.lamMat σ2 ω).IsSymm := by
  have h := E.mseQuad_isSymm ω
  have h0 : (E.quad1 ω).IsSymm := h 0
  have h1 : (E.quad2 ω).IsSymm := h 1
  have h2 : (E.quad3 ω).IsSymm := h 2
  exact (((h0.smul _).add h1).add h2).smul _

/-- `Λ_T = c_Λ (ΔU − (a_T/b_T) ΔV)`. -/
lemma LambdaT_eq {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) :
    E.LambdaT σ2 ω = E.lamC σ2 ω * (((E.sample ω).mse - E.mseHat σ2 ω)
      - E.mseHat σ2 ω / E.mse0 σ2 ω * ((E.sample ω).D - E.mse0 σ2 ω)) := by
  have hb := (E.mse0_pos hσ ω).ne'
  rw [LambdaT, lamC, ← div_div]
  field_simp

/-- The array of `Λ_T` sums to `Λ_T` (second line of (I.14)). -/
lemma sum_lqDelta_lam {σ2 : ℝ} (hσ : 0 < σ2) (hm : 0 < E.m) (ω : Ω) :
    ∑ t, lqDelta (E.lamLin σ2 ω) (E.lamMat σ2 ω) (normU σ2 E.evec ω) t = E.LambdaT σ2 ω := by
  have hU := E.mse_forms hm σ2 ω
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mseLin, mseQuad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hU
  have hV := E.D_forms hm σ2 ω
  set s := Real.sqrt σ2 with hs_def
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hs2 : s ^ 2 = σ2 := Real.sq_sqrt hσ.le
  set e : Fin (E.T + E.m) → ℝ := fun i => E.evec i ω with he
  have hu : normU σ2 E.evec ω = s⁻¹ • e := by
    funext t; simp [normU, div_eq_inv_mul, he, hs_def]
  set r := E.mseHat σ2 ω / E.mse0 σ2 ω with hr
  have h1 : E.lamLin σ2 ω ⬝ᵥ (s⁻¹ • e) = E.lamC σ2 ω *
      (E.lin1 ω ⬝ᵥ e + E.lin2 ω ⬝ᵥ e - r * (E.lin4 ω ⬝ᵥ e)) := by
    simp only [lamLin, smul_dotProduct, dotProduct_smul, add_dotProduct, sub_dotProduct,
      smul_eq_mul, ← hs_def, ← hr]
    field_simp
  have h2 : quadForm (E.lamMat σ2 ω) (s⁻¹ • e) = E.lamC σ2 ω *
      ((1 - r) * quadForm (E.quad1 ω) e + quadForm (E.quad2 ω) e + quadForm (E.quad3 ω) e) := by
    simp only [lamMat, quadForm_smul, quadForm_smul_vec, quadForm_add', ← hr]
    rw [inv_pow, hs2]
    field_simp
  have h3 : (E.lamMat σ2 ω).trace = E.lamC σ2 ω * σ2 *
      ((1 - r) * (E.quad1 ω).trace + (E.quad2 ω).trace + (E.quad3 ω).trace) := by
    simp only [lamMat, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, ← hr]
  rw [sum_lqDelta _ _ (E.lamMat_isSymm σ2 ω), hu, h1, h2, h3, E.LambdaT_eq hσ ω, ← hr]
  have hU' : (E.sample ω).mse - E.mseHat σ2 ω = E.lin1 ω ⬝ᵥ e + E.lin2 ω ⬝ᵥ e
      + (quadForm (E.quad1 ω) e - σ2 * (E.quad1 ω).trace)
      + (quadForm (E.quad2 ω) e - σ2 * (E.quad2 ω).trace)
      + (quadForm (E.quad3 ω) e - σ2 * (E.quad3 ω).trace) := by
    rw [mseHat]; linarith [hU]
  rw [hU', hV]
  ring

/-- Key variance identity: `T_OOS (σ_ε²‖g‖² + 2σ_ε⁴ tr Ã²) = σ²_{R²} (1 + 𝓛̂)² b_T²`
(the covariances in the proof of Theorem I.2, and (I.13)). -/
lemma lam_var_key {σ2 : ℝ} (hσ : 0 < σ2) (hT : 0 < E.T) (hm : 0 < E.m) (ω : Ω) :
    (E.m : ℝ) * (σ2 * eucSq (E.lin1 ω + E.lin2 ω - (E.mseHat σ2 ω / E.mse0 σ2 ω) • E.lin4 ω)
      + 2 * σ2 ^ 2 * (((1 - E.mseHat σ2 ω / E.mse0 σ2 ω) • E.quad1 ω + E.quad2 ω + E.quad3 ω)
        * ((1 - E.mseHat σ2 ω / E.mse0 σ2 ω) • E.quad1 ω + E.quad2 ω + E.quad3 ω)).trace)
      = E.sigR22 σ2 ω * (1 + (E.sample ω).Lhat) ^ 2 * E.mse0 σ2 ω ^ 2 := by
  have hb := (E.mse0_pos hσ ω).ne'
  have hL : (1 + (E.sample ω).Lhat) ≠ 0 := by
    have := (E.sample ω).Lhat_nonneg; positivity
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hT' : (E.T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  set r := E.mseHat σ2 ω / E.mse0 σ2 ω with hr
  have hg : eucSq (E.lin1 ω + E.lin2 ω - r • E.lin4 ω) = eucSq (E.lin1 ω) + eucSq (E.lin2 ω)
      + r ^ 2 * ((2 / (E.m : ℝ)) ^ 2 * eucSq (E.sample ω).fO)
      - 2 * r * ((2 / (E.m : ℝ)) ^ 2 * (E.gvec ω ⬝ᵥ (E.sample ω).fO)) := by
    rw [← E.eucSq_lin4, ← E.lin_dot_two_four]
    simp only [eucSq_eq_dot, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (E.lin2 ω) (E.lin1 ω), dotProduct_comm (E.lin4 ω) (E.lin1 ω),
      dotProduct_comm (E.lin4 ω) (E.lin2 ω), E.lin_dot_one_two, E.lin_dot_zero]
    ring
  have htr : (((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)
      * ((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)).trace
      = (1 - r) ^ 2 * (E.quad1 ω * E.quad1 ω).trace + (E.quad2 ω * E.quad2 ω).trace
        + (E.quad3 ω * E.quad3 ω).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, E.trace_q12, E.trace_q21, E.trace_q13,
      E.trace_q31, E.trace_q23, E.trace_q32]
    ring
  have h11 : E.Sig11 σ2 ω = (E.m : ℝ) * (σ2 * (eucSq (E.lin1 ω) + eucSq (E.lin2 ω))
      + 2 * σ2 ^ 2 * ((E.quad1 ω * E.quad1 ω).trace + (E.quad2 ω * E.quad2 ω).trace
        + (E.quad3 ω * E.quad3 ω).trace)) := by
    rw [Sig11, E.sigMSE2_eq hm σ2 ω]
    field_simp
  have h22 : E.Sig22 σ2 ω = 2 * σ2 ^ 2 + 4 * σ2 * (eucSq (E.sample ω).fO / E.m) := by
    simp [Sig22, Sample.a, avgO, eucSq]
  have h12 : E.Sig12 σ2 ω = 2 * σ2 ^ 2 + 4 * σ2 * ((E.gvec ω ⬝ᵥ (E.sample ω).fO) / E.m) := by
    simp [Sig12, avgO, dotProduct, mul_comm]
  have hb' : E.mse0 σ2 ω = eucSq (E.sample ω).fO / E.m + σ2 := by
    simp [mse0, Sample.a, avgO, eucSq]
  rw [hg, htr, sigR22, h11, h22, h12, E.trace_quad1_sq]
  rw [hr]
  rw [hb']
  rw [hb'] at hb
  have hmpos : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hF := eucSq_nonneg (E.sample ω).fO
  have hb2 : (E.m : ℝ) * σ2 + eucSq (E.sample ω).fO ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos hmpos hσ) hF).ne'
  have hb3 : eucSq (E.sample ω).fO + (E.m : ℝ) * σ2 ≠ 0 := by rw [add_comm]; exact hb2
  field_simp
  ring


/-- `‖ℓ_Λ‖² + 2 tr(M_Λ²) ≤ 1` (`= 1` when `σ_{R²} > 0`, `= 0` otherwise): the conditional
variance of `Λ_T` (proof of Theorem I.2). -/
lemma lam_bound {σ2 : ℝ} (hσ : 0 < σ2) (hT : 0 < E.T) (hm : 0 < E.m) (ω : Ω) :
    eucSq (E.lamLin σ2 ω) + 2 * (E.lamMat σ2 ω * E.lamMat σ2 ω).trace ≤ 1 := by
  set c := E.lamC σ2 ω with hc
  set r := E.mseHat σ2 ω / E.mse0 σ2 ω with hr
  have hL : eucSq (E.lamLin σ2 ω)
      = c ^ 2 * σ2 * eucSq (E.lin1 ω + E.lin2 ω - r • E.lin4 ω) := by
    rw [lamLin, eucSq_smul, mul_pow, Real.sq_sqrt hσ.le]
  have hM : (E.lamMat σ2 ω * E.lamMat σ2 ω).trace = c ^ 2 * σ2 ^ 2 *
      (((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)
        * ((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)).trace := by
    simp only [lamMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_smul,
      smul_eq_mul, ← hc, ← hr]
    ring
  rw [hL, hM]
  have key := E.lam_var_key hσ hT hm ω
  rw [← hr] at key
  by_cases hR : E.sigR2 σ2 ω = 0
  · have : c = 0 := by simp [hc, lamC, hR]
    simp [this]
  · have hpos : 0 < E.sigR22 σ2 ω := by
      by_contra hneg
      exact hR (Real.sqrt_eq_zero'.2 (not_lt.1 hneg))
    have hsq : E.sigR2 σ2 ω ^ 2 = E.sigR22 σ2 ω := Real.sq_sqrt hpos.le
    have hb := (E.mse0_pos hσ ω).ne'
    have hL1 : (1 + (E.sample ω).Lhat) ≠ 0 := by
      have := (E.sample ω).Lhat_nonneg; positivity
    have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hc2 : c ^ 2 = (E.m : ℝ) / ((1 + (E.sample ω).Lhat) ^ 2 * E.sigR22 σ2 ω
        * E.mse0 σ2 ω ^ 2) := by
      rw [hc, lamC, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    apply le_of_eq
    calc c ^ 2 * σ2 * eucSq (E.lin1 ω + E.lin2 ω - r • E.lin4 ω)
          + 2 * (c ^ 2 * σ2 ^ 2 * (((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)
            * ((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)).trace)
        = c ^ 2 / (E.m : ℝ) * ((E.m : ℝ) * (σ2 * eucSq (E.lin1 ω + E.lin2 ω - r • E.lin4 ω)
          + 2 * σ2 ^ 2 * (((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)
            * ((1 - r) • E.quad1 ω + E.quad2 ω + E.quad3 ω)).trace)) := by
          field_simp
      _ = 1 := by
          rw [key, hc2]
          field_simp

lemma abs_lamLin_le {σ2 : ℝ} (hσ : 0 < σ2) (hT : 0 < E.T) (hm : 0 < E.m) (ω : Ω)
    (t : Fin (E.T + E.m)) : |E.lamLin σ2 ω t| ≤ 1 := by
  have h1 := E.lam_bound hσ hT hm ω
  have h2 := trace_mul_self_nonneg (E.lamMat_isSymm σ2 ω)
  have h3 := sq_le_eucSq (E.lamLin σ2 ω) t
  exact (sq_le_one_iff_abs_le_one _).1 (by linarith)

lemma abs_lamMat_le {σ2 : ℝ} (hσ : 0 < σ2) (hT : 0 < E.T) (hm : 0 < E.m) (ω : Ω)
    (s t : Fin (E.T + E.m)) : |E.lamMat σ2 ω s t| ≤ 1 := by
  have h1 := E.lam_bound hσ hT hm ω
  have h2 := eucSq_nonneg (E.lamLin σ2 ω)
  have h3 := sq_le_trace_mul_self _ (E.lamMat_isSymm σ2 ω) s t
  exact (sq_le_one_iff_abs_le_one _).1 (by linarith)

/-- The exact identity of the proof of Theorem I.2:
`√T_OOS (R̃²_* − R̂²_LB)/σ_{R²} = √T_OOS 𝓑̂/{b_T(1+𝓛̂)σ_{R²}} + (b_T/V_T) Λ_T`
when `V_T ≠ 0` and `σ_{R²} ≠ 0`. -/
lemma stat_eq {σ2 : ℝ} (hσ : 0 < σ2) (ω : Ω) (hD : (E.sample ω).D ≠ 0)
    (hR : E.sigR2 σ2 ω ≠ 0) :
    Real.sqrt (E.m : ℝ) * (E.Rtilde2 σ2 ω - (E.sample ω).RLB) / E.sigR2 σ2 ω
      = Real.sqrt (E.m : ℝ) * (E.sample ω).Bhat
          / (E.mse0 σ2 ω * (1 + (E.sample ω).Lhat) * E.sigR2 σ2 ω)
        + E.mse0 σ2 ω / (E.sample ω).D * E.LambdaT σ2 ω := by
  have hb := (E.mse0_pos hσ ω).ne'
  have hL1 : (1 + (E.sample ω).Lhat) ≠ 0 := by
    have := (E.sample ω).Lhat_nonneg; positivity
  have hb' : (E.sample ω).a + σ2 ≠ 0 := hb
  simp only [Rtilde2, Sample.RLB, Sample.R2, LambdaT, mseHat]
  simp only [mse0] at hb ⊢
  field_simp
  ring

end Experiment

/-! ### Scaling the martingale conditions -/

omit mΩ in
lemma lqB_smul {n : ℕ} (c : ℝ) (ℓ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (t : Fin n) : lqB (c • ℓ) (c • M) u t = c * lqB ℓ M u t := by
  simp only [lqB, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

omit mΩ in
lemma lqDelta_smul {n : ℕ} (c : ℝ) (ℓ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (t : Fin n) : lqDelta (c • ℓ) (c • M) u t = c * lqDelta ℓ M u t := by
  simp only [lqDelta, lqB_smul, Matrix.smul_apply, smul_eq_mul]
  ring

omit mΩ in
@[simp] lemma lqDelta_zero {n : ℕ} (u : Fin n → ℝ) (t : Fin n) : lqDelta 0 0 u t = 0 := by
  simp [lqDelta, lqB]

lemma CondEq.const_mul' {P : Measure Ω} {m : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (h : CondEq (mΩ := mΩ) P m X Y) {c : ℝ} (hc : 0 ≤ c) :
    CondEq (mΩ := mΩ) P m (fun ω => c * X ω) (fun ω => c * Y ω) := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h A hA]

/-- The martingale conditions with limit `1` give them with limit `q²` for the array scaled by
`q`, after switching it off on finitely many `n`. -/
theorem MartCond.smul_ite {P : Measure Ω} {T : ℕ → ℕ} {H : ℕ → MeasurableSpace Ω}
    {e : (n : ℕ) → Fin (T n) → Ω → ℝ} {σ2 : ℝ}
    {ℓ : (n : ℕ) → Ω → Fin (T n) → ℝ} {M : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (T n)) ℝ}
    (h : MartCond P T H e σ2 ℓ M 1) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ᶠ n in atTop, p n) (q : ℝ) :
    MartCond P T H e σ2 (fun n ω => if p n then q • ℓ n ω else 0)
      (fun n ω => if p n then q • M n ω else 0) (q ^ 2) where
  pqv := by
    refine (h.pqv.const_mul (q ^ 2)).congr_eventually ?_
    filter_upwards [hp] with n hn ω
    simp only [hn, ↓reduceIte, lqB_smul, Matrix.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  lindeberg := by
    intro η hη
    by_cases hq : q = 0
    · refine ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, fun _ _ => measurable_const,
        fun n t => ?_, ?_⟩
      · have : (fun ω => Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2)
            (lqDelta (if p n then q • ℓ n ω else 0) (if p n then q • M n ω else 0)
              (normU σ2 (e n) ω) t)) = fun _ => 0 := by
          funext ω
          simp [hq, (not_lt.2 hη.le : ¬ η < 0)]
        rw [this]
        exact fun A hA => rfl
      · refine LittleOP.congr_eventually (X := fun _ _ => 0) ?_ (Eventually.of_forall
          fun n ω => by simp)
        exact LittleOP.of_tendsto_const (d := fun _ => 0) tendsto_const_nhds
    · obtain ⟨L, hL0, hLm, hLc, hLs⟩ := h.lindeberg (η / |q|) (div_pos hη (abs_pos.2 hq))
      refine ⟨fun n t ω => if p n then q ^ 2 * L n t ω else 0, fun n t ω => ?_,
        fun n t => ?_, fun n t => ?_, ?_⟩
      · by_cases hn : p n
        · simp only [hn, ↓reduceIte]; exact mul_nonneg (sq_nonneg q) (hL0 n t ω)
        · simp [hn]
      · by_cases hn : p n
        · simp only [hn, ↓reduceIte]; exact (hLm n t).const_mul _
        · simp only [hn, ↓reduceIte]; exact measurable_const
      · by_cases hn : p n
        · have hfun : (fun ω => Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2)
              (lqDelta (if p n then q • ℓ n ω else 0) (if p n then q • M n ω else 0)
                (normU σ2 (e n) ω) t))
              = fun ω => q ^ 2 * Set.indicator {x : ℝ | η / |q| < |x|} (fun x => x ^ 2)
                (lqDelta (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t) := by
            funext ω
            simp only [hn, ↓reduceIte, lqDelta_smul]
            set d := lqDelta (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t
            have hq' : 0 < |q| := abs_pos.2 hq
            have hiff : η < |q * d| ↔ η / |q| < |d| := by
              rw [abs_mul, div_lt_iff₀ hq', mul_comm]
            by_cases hd : η / |q| < |d|
            · rw [Set.indicator_of_mem (show q * d ∈ {x : ℝ | η < |x|} from hiff.2 hd),
                Set.indicator_of_mem (show d ∈ {x : ℝ | η / |q| < |x|} from hd)]
              ring
            · rw [Set.indicator_of_notMem (show q * d ∉ {x : ℝ | η < |x|} from
                  fun h' => hd (hiff.1 h')),
                Set.indicator_of_notMem (show d ∉ {x : ℝ | η / |q| < |x|} from hd)]
              ring
          rw [hfun]
          simp only [hn, ↓reduceIte]
          exact (hLc n t).const_mul' (sq_nonneg q)
        · have : (fun ω => Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2)
              (lqDelta (if p n then q • ℓ n ω else 0) (if p n then q • M n ω else 0)
                (normU σ2 (e n) ω) t)) = fun _ => 0 := by
            funext ω
            simp [hn, (not_lt.2 hη.le : ¬ η < 0)]
          rw [this]
          simp only [hn, ↓reduceIte]
          exact fun A hA => rfl
      · refine (hLs.const_mul (q ^ 2)).congr_eventually ?_
        filter_upwards [hp] with n hn ω
        simp only [hn, ↓reduceIte, Finset.mul_sum]


/-! ### Measurability of the coefficients of `Λ_T` -/

namespace Experiment
variable (E : Experiment Ω)

section MeasLam
omit mΩ

variable {E} in
lemma measurable_KtK (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j)) (i j : Fin E.T) :
    Measurable[E.H] (fun ω => ((E.K ω)ᵀ * E.K ω) i j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun t _ => (hK t i).mul (hK t j)

lemma measurable_Lhat (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j)) :
    Measurable[E.H] (fun ω => (E.sample ω).Lhat) := by
  simp only [Lhat_eq']
  exact measurable_const.mul (measurable_matrix_trace (measurable_KtK hK))

lemma measurable_a (hf : ∀ t, Measurable[E.H] (E.f t)) :
    Measurable[E.H] (fun ω => (E.sample ω).a) := by
  simp only [Sample.a, avgO, sample]
  exact (Finset.measurable_sum _ fun t _ => (hf _).pow_const 2).div_const _

lemma measurable_mse0 (hf : ∀ t, Measurable[E.H] (E.f t)) (σ2 : ℝ) :
    Measurable[E.H] (fun ω => E.mse0 σ2 ω) :=
  (E.measurable_a hf).add_const _

lemma measurable_Bhat (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) : Measurable[E.H] (fun ω => (E.sample ω).Bhat) := by
  simp only [Bhat_eq]
  exact (measurable_eucSq (E.measurable_gvec hK hf)).div_const _

lemma measurable_mseHat (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (σ2 : ℝ) :
    Measurable[E.H] (fun ω => E.mseHat σ2 ω) :=
  (E.measurable_Bhat hK hf).add (measurable_const.mul (measurable_const.add (E.measurable_Lhat hK)))

lemma measurable_sigR2 (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (σ2 : ℝ) :
    Measurable[E.H] (fun ω => E.sigR2 σ2 ω) := by
  have hL := E.measurable_Lhat hK
  have hB := E.measurable_Bhat hK hf
  have hKg : ∀ s, Measurable[E.H] (fun ω => ((E.K ω)ᵀ *ᵥ E.gvec ω) s) := fun s => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun t _ => (hK t s).mul (E.measurable_gvec hK hf t)
  have hV : Measurable[E.H] (fun ω => E.sigV2 ω) := by
    unfold sigV2; exact measurable_const.mul (measurable_trace_mul_self (measurable_KtK hK))
  have hI : Measurable[E.H] (fun ω => E.sigI2 ω) := by
    unfold sigI2; exact measurable_const.mul (measurable_eucSq hKg)
  have hIO : Measurable[E.H] (fun ω => E.sigIO2 σ2 ω) := by
    unfold sigIO2; exact measurable_const.mul (hB.add (measurable_const.mul hL))
  have hMSE : Measurable[E.H] (fun ω => E.sigMSE2 σ2 ω) := by
    unfold sigMSE2
    exact (((measurable_const.add (measurable_const.mul hV)).add (measurable_const.mul hI)).add
      (measurable_const.mul hIO)).div ((measurable_const.add hL).pow_const 2)
  have h11 : Measurable[E.H] (fun ω => E.Sig11 σ2 ω) := by
    unfold Sig11; exact (measurable_const.mul hMSE).mul ((measurable_const.add hL).pow_const 2)
  have h12 : Measurable[E.H] (fun ω => E.Sig12 σ2 ω) := by
    have hs : Measurable[E.H] (fun ω => ∑ t, (E.sample ω).fO t * E.gvec ω t) :=
      Finset.measurable_sum _ fun t _ => (hf (E.T + t)).mul (E.measurable_gvec hK hf t)
    unfold Sig12 avgO
    exact measurable_const.add (measurable_const.mul (hs.div_const _))
  have h22 : Measurable[E.H] (fun ω => E.Sig22 σ2 ω) := by
    unfold Sig22; exact measurable_const.add (measurable_const.mul (E.measurable_a hf))
  have hb := E.measurable_mse0 hf σ2
  have ha := E.measurable_mseHat hK hf σ2
  unfold sigR2 sigR22
  exact ((((h11.div (hb.pow_const 2)).add (((ha.div (hb.pow_const 2)).pow_const 2).mul h22)).sub
    (((measurable_const.mul ha).div (hb.pow_const 3)).mul h12)).div
      ((measurable_const.add hL).pow_const 2)).sqrt

lemma measurable_lamC (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (σ2 : ℝ) :
    Measurable[E.H] (fun ω => E.lamC σ2 ω) := by
  unfold lamC
  exact measurable_const.div (((measurable_const.add (E.measurable_Lhat hK)).mul
    (E.measurable_sigR2 hK hf σ2)).mul (E.measurable_mse0 hf σ2))

lemma measurable_lamLin (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (σ2 : ℝ) (t : Fin (E.T + E.m)) :
    Measurable[E.H] (fun ω => E.lamLin σ2 ω t) := by
  have h1 : Measurable[E.H] (fun ω => E.lin1 ω t) := E.measurable_mseLin hK hf 0 t
  have h2 : Measurable[E.H] (fun ω => E.lin2 ω t) := E.measurable_mseLin hK hf 1 t
  have h4 : Measurable[E.H] (fun ω => E.lin4 ω t) :=
    measurable_catV_apply (x := fun _ => 0) (y := fun ω => (2 / (E.m : ℝ)) • (E.sample ω).fO)
      (fun _ => measurable_const) (fun s => (hf _).const_mul _) t
  simp only [lamLin, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  exact ((E.measurable_lamC hK hf σ2).mul measurable_const).mul ((h1.add h2).sub
    (((E.measurable_mseHat hK hf σ2).div (E.measurable_mse0 hf σ2)).mul h4))

lemma measurable_lamMat (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (σ2 : ℝ) (s t : Fin (E.T + E.m)) :
    Measurable[E.H] (fun ω => E.lamMat σ2 ω s t) := by
  have h1 : Measurable[E.H] (fun ω => E.quad1 ω s t) := E.measurable_mseQuad hK 0 s t
  have h2 : Measurable[E.H] (fun ω => E.quad2 ω s t) := E.measurable_mseQuad hK 1 s t
  have h3 : Measurable[E.H] (fun ω => E.quad3 ω s t) := E.measurable_mseQuad hK 2 s t
  simp only [lamMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact ((E.measurable_lamC hK hf σ2).mul measurable_const).mul ((((measurable_const.sub
    ((E.measurable_mseHat hK hf σ2).div (E.measurable_mse0 hf σ2))).mul h1).add h2).add h3)

end MeasLam

lemma measurable_D (hf : ∀ t, Measurable (E.f t)) (he : ∀ t, Measurable (E.eps t)) :
    Measurable (fun ω => (E.sample ω).D) := by
  simp only [Sample.D, avgO, Sample.yO, sample, Pi.add_apply]
  exact (Finset.measurable_sum _ fun t _ => ((hf _).add (he _)).pow_const 2).div_const _

end Experiment

omit mΩ in
lemma measurable_sum_lqDelta {m : MeasurableSpace Ω} {n : ℕ} {ℓ : Ω → Fin n → ℝ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {u : Ω → Fin n → ℝ}
    (hℓ : ∀ t, Measurable[m] (fun ω => ℓ ω t)) (hM : ∀ s t, Measurable[m] (fun ω => M ω s t))
    (hu : ∀ t, Measurable[m] (fun ω => u ω t)) :
    Measurable[m] (fun ω => ∑ t, lqDelta (ℓ ω) (M ω) (u ω) t) := by
  simp only [lqDelta, lqB]
  exact Finset.measurable_sum _ fun t _ => (((hℓ t).add (measurable_const.mul
    (Finset.measurable_sum _ fun s _ => (hM s t).mul (hu s)))).mul (hu t)).add
    ((hM t t).mul (((hu t).pow_const 2).sub_const 1))

/-! ### `V_T / b_T → 1` -/

namespace Experiment

/-- `E` with every conditional variance set to the constant `s` (under Assumption 4 they equal
`σ_ε²` for `t ≥ 1` anyway); `sample`, `𝓗` and `𝒢_t` are unchanged. -/
def withSig (E : Experiment Ω) (s : ℝ) : Experiment Ω := { E with sig2 := fun _ _ => s }

lemma assHet_withSig {P : Measure Ω} {E : Experiment Ω} {σ2 δ Cmom : ℝ}
    (h : AssHomosk P E σ2 δ Cmom)
    (h4 : ∀ t, CondEq P (E.G t) (fun ω => E.eps (t + 1) ω ^ 4) (fun _ => 3 * σ2 ^ 2)) :
    AssHet P (E.withSig σ2) (fun _ => 3 * σ2 ^ 2) σ2 where
  H_le := h.H_le
  f_meas := h.f_meas
  K_meas := h.K_meas
  C_meas := measurable_const
  eps_meas := h.eps_meas
  sig2_meas _ := measurable_const
  sig2_nonneg _ _ := h.sigEps_pos.le
  mds t M A hA := by
    by_cases hc : 3 * σ2 ^ 2 ≤ M
    · simpa [hc, withSig] using h.mds t 0 A hA
    · simp [hc]
  sig2_def t := h.var t
  sigLow_pos := h.sigEps_pos
  sig2_low _ _ := le_rfl
  fourth t := ((h4 t).condLE).of_le (E.H_le_G t)

omit mΩ in
lemma D_div_mse0_eq (E : Experiment Ω) {σ2 : ℝ} (hσ : 0 < σ2) (hm : 0 < E.m) (ω : Ω) :
    (E.sample ω).D / E.mse0 σ2 ω - 1
      = ∑ t : Fin E.m, E.eps (E.T + t + 1) ω * (2 * (E.sample ω).fO t / (E.m * E.mse0 σ2 ω))
        + (avgO (fun t => (E.sample ω).eO t ^ 2) - σ2) / E.mse0 σ2 ω := by
  have hb := (E.mse0_pos hσ ω).ne'
  have heO : ∀ t : Fin E.m, E.eps (E.T + t + 1) ω = (E.sample ω).eO t := fun _ => rfl
  simp only [heO]
  have hs : ∑ t, ((E.sample ω).fO t + (E.sample ω).eO t) ^ 2 = ∑ t, (E.sample ω).fO t ^ 2
      + 2 * ∑ t, (E.sample ω).fO t * (E.sample ω).eO t + ∑ t, (E.sample ω).eO t ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h1 : (E.sample ω).D - E.mse0 σ2 ω = 2 * (∑ t, (E.sample ω).fO t * (E.sample ω).eO t) / E.m
      + (avgO (fun t => (E.sample ω).eO t ^ 2) - σ2) := by
    simp only [Sample.D, Sample.yO, Pi.add_apply, avgO, mse0, Sample.a]
    rw [hs]; ring
  have h2 : ∑ t, (E.sample ω).eO t * (2 * (E.sample ω).fO t / (E.m * E.mse0 σ2 ω))
      = 2 * (∑ t, (E.sample ω).fO t * (E.sample ω).eO t) / E.m / E.mse0 σ2 ω := by
    simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp
  rw [div_sub_one hb, h1, h2]
  ring

end Experiment


/-- `V_T/b_T − 1 = o_p(1)`, by conditional Chebyshev: under Assumption 4 and
`E[ε⁴ | 𝒢] = 3σ_ε⁴`, `E[(V_T/b_T − 1)² | 𝓗] ≤ C/T_OOS`. Needs only `T_OOS → ∞`. -/
theorem littleOP_D_div_mse0 {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {σ2 δ Cmom : ℝ} (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom)
    (h4 : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * σ2 ^ 2)) :
    LittleOP P (fun n ω => ((E n).sample ω).D / (E n).mse0 σ2 ω - 1) := by
  have hσ : 0 < σ2 := (hA 0).sigEps_pos
  have hH : ∀ n, AssHet P ((E n).withSig σ2) (fun _ => 3 * σ2 ^ 2) σ2 := fun n =>
    Experiment.assHet_withSig (hA n) (h4 n)
  have hinv : Tendsto (fun n => ((E n).m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hm0 : ∀ᶠ n in atTop, 0 < (E n).m := hm.eventually_gt_atTop 0
  -- the cross term `2 E_OOS[f ε]/b_T`
  set Y : (n : ℕ) → Fin (E n).m → Ω → ℝ := fun n t ω =>
    2 * ((E n).sample ω).fO t / ((E n).m * (E n).mse0 σ2 ω) with hY_def
  have hYm : ∀ n t, Measurable[(E n).H] (Y n t) := fun n t =>
    ((((hA n).f_meas ((E n).T + t)).const_mul 2).div
      (measurable_const.mul ((E n).measurable_mse0 (hA n).f_meas σ2)))
  have hZ1 : LittleOP P (fun n ω => ∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω * Y n t ω) := by
    refine LittleOP.of_condLE_sq (m := fun n => (E n).H)
      (V := fun n _ => √(3 * σ2 ^ 2) * (4 * ((E n).m : ℝ)⁻¹ / σ2)) (fun n => (hA n).H_le)
      (fun n => ?_) (fun n => measurable_const) (fun n => ?_) ?_
    · exact Finset.measurable_sum _ fun t _ => ((hA n).eps_meas _).mul
        (((hYm n t).mono (hA n).H_le le_rfl))
    · have key := (hH n).garch_cs_fin (E n).T Finset.univ (Y n) (fun t ω => Y n t ω ^ 4)
        (fun t _ => (hYm n t).mono ((E n).H_le_G _) le_rfl) (fun t _ => (hYm n t).pow_const 4)
        (fun t _ => fun A _ => le_rfl)
      refine key.mono (fun ω => le_rfl) (fun ω => ?_)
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
        have e1 : ∑ t, Y n t ω ^ 2 = 4 / ((E n).m * (E n).mse0 σ2 ω) ^ 2
            * ∑ t, ((E n).sample ω).fO t ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp only [hY_def]; ring
        have e2 : ∑ t, ((E n).sample ω).fO t ^ 2 = (E n).m * ((E n).sample ω).a := by
          simp only [Sample.a, avgO]; field_simp
        have e3 : 4 / ((E n).m * (E n).mse0 σ2 ω) ^ 2 * ((E n).m * ((E n).sample ω).a)
            = 4 * ((E n).m : ℝ)⁻¹ * (((E n).sample ω).a / (E n).mse0 σ2 ω ^ 2) := by
          field_simp
        have hfrac : ((E n).sample ω).a / (E n).mse0 σ2 ω ^ 2 ≤ 1 / σ2 := by
          rw [div_le_div_iff₀ (by positivity) hσ]; nlinarith
        rw [e1, e2, e3, ← mul_one_div (4 * ((E n).m : ℝ)⁻¹) σ2]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
    · refine LittleOP.of_tendsto_const ?_
      have := ((hinv.const_mul 4).div_const σ2).const_mul √(3 * σ2 ^ 2)
      simp only [mul_zero, zero_div] at this
      exact this
  -- the noise term `E_OOS[ε²] − σ_ε²`
  have hZ2 : LittleOP P (fun n ω => avgO (fun t => ((E n).sample ω).eO t ^ 2) - σ2) := by
    have hX : LittleOP P (fun n ω => avgO (fun t => ((E n).sample ω).eO t ^ 2)
        - ((E n).withSig σ2).b ω) := by
      refine LittleOP.of_condLE_sq (m := fun n => (E n).H)
        (V := fun n _ => 3 * σ2 ^ 2 * ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2)
        (fun n => (hA n).H_le) (fun n => RobustPieces.meas_noise (hH n))
        (fun n => measurable_const) (fun n => RobustPieces.condLE_noise (hH n)) ?_
      refine LittleOP.of_tendsto_const ?_
      have he : ∀ n, 3 * σ2 ^ 2 * ∑ _t : Fin (E n).m, (((E n).m : ℝ)⁻¹) ^ 2
          = 3 * σ2 ^ 2 * ((E n).m : ℝ)⁻¹ := fun n => by
        rcases Nat.eq_zero_or_pos (E n).m with h0 | hpos
        · simp [h0]
        · have : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      simp only [he]
      simpa using hinv.const_mul (3 * σ2 ^ 2)
    refine hX.congr_eventually ?_
    filter_upwards [hm0] with n hn ω
    have : ((E n).withSig σ2).b ω = σ2 := by
      have : ((E n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      show avgO (fun _ : Fin (E n).m => σ2) = σ2
      simp only [avgO, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]
  have hZ2b : LittleOP P (fun n ω => (avgO (fun t => ((E n).sample ω).eO t ^ 2) - σ2)
      / (E n).mse0 σ2 ω) := by
    refine LittleOP.of_abs_le (hZ2.const_mul σ2⁻¹) fun n ω => ?_
    have hb := (E n).mse0_pos hσ ω
    have hσb : σ2 ≤ (E n).mse0 σ2 ω := by
      have := (E n).a_nonneg ω; rw [Experiment.mse0]; linarith
    rw [abs_div, abs_mul, abs_inv, abs_of_pos hb, abs_of_pos hσ, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hσ hσb
  refine (hZ1.add hZ2b).congr_eventually ?_
  filter_upwards [hm0] with n hn ω
  simp only [Pi.add_apply, hY_def]
  exact ((E n).D_div_mse0_eq hσ hn ω).symm

omit mΩ in
/-- If `|D/b − 1| < min(1/2, ε/2)` with `b > 0`, then `|b/D − 1| < ε`. -/
lemma abs_div_sub_one_lt {b D ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (h : |D / b - 1| < min (1 / 2) (ε / 2)) : |b / D - 1| < ε := by
  set R := D / b - 1 with hR
  have h1 : |R| < 1 / 2 := h.trans_le (min_le_left _ _)
  have h2 : |R| < ε / 2 := h.trans_le (min_le_right _ _)
  have hx : 1 / 2 < 1 + R := by have := neg_abs_le R; linarith
  have hD : D = b * (1 + R) := by rw [hR]; field_simp; ring
  have hD0 : D ≠ 0 := by rw [hD]; have : 0 < 1 + R := by linarith
                         positivity
  have key : b / D - 1 = -R / (1 + R) := by
    rw [hD]; field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + R), div_lt_iff₀ (by linarith)]
  nlinarith [abs_nonneg R]

/-! ### Slutsky and portmanteau for real limits -/

section Weak
variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Slutsky** (Mathlib's `continuous_comp_prodMk_of_tendstoInMeasure_const`): `X_n ⇒ μ` and
`Y_n → 1` in probability give `Y_n X_n ⇒ μ`. -/
theorem TendstoInDistribution.mul_of_tendstoInMeasure_one {X Y : ℕ → Ω' → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInMeasure P Y atTop (fun _ => 1)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω => Y n ω * X n ω) atTop id (fun _ => P) μ := by
  have := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.2 * x.1) (by fun_prop) hY hYm
  exact this.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => by simp)

/-- **Portmanteau** for closed half-lines: `X_n ⇒ μ` gives
`limsup P(X_n ≤ α) ≤ μ(−∞, α]`. -/
theorem TendstoInDistribution.limsup_measure_le_Iic {X : ℕ → Ω' → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : TendstoInDistribution X atTop id (fun _ => P) μ) (α : ℝ) :
    limsup (fun n => P {ω | X n ω ≤ α}) atTop ≤ μ (Set.Iic α) := by
  have key := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_Iic (a := α))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at key
  refine le_of_eq_of_le ?_ key
  congr 1
  funext n
  rw [Measure.map_apply₀ (h.forall_aemeasurable n) measurableSet_Iic.nullMeasurableSet]
  rfl

end Weak

namespace Experiment

/-- The same experiment (same `T, T_OOS, 𝓗, f, ε, σ²`) with forecast weights `K'`: the forecast
`f̂(u)` at another penalty `u` of the grid (Appendix I.4). -/
def withK (E : Experiment Ω) (K' : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) : Experiment Ω :=
  { E with K := K' }

end Experiment

/-! ### The step for arbitrary forecast weights

`limsup_stat_le_of_lambdaT` takes `AssHomosk`, which includes the measurability `K_meas` of the
weights, but its proof uses only `f`, `ε`, `D` and `MSE(0)`. The form below allows random
weights `Kf`, as in case (b) of Theorem I.1: the hypothesis is on the kernel-free bundle
`AssHomoskInnov` of `E`, the conclusion for `E.withK Kf`. `limsup_stat_le_of_lambdaT` is the
instance `Kf n = (E n).K` (`(E n).withK (E n).K` is `E n` by definition;
`AssHomosk.toInnov`). -/

/-- `limsup_stat_le_of_lambdaT` for arbitrary forecast weights `Kf`: under the kernel-free
form `AssHomoskInnov` of Assumption 4, `E[ε⁴ | 𝒢] = 3σ_ε⁴` and `T_OOS → ∞`, if a sequence `Λ`
equal to `Λ_T` of `E' n = (E n).withK (Kf n)` for all large `n` tends in distribution to
`N(0, 1)`, then for every `α ≤ 0`,
`limsup P(√T_OOS (R̃²_* − R̂²_LB(E' n))/σ_{R²}(E' n) < α) ≤ Φ(α)`. -/
theorem limsup_stat_le_of_lambdaT_withK {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomoskInnov P (E n) sigEps δ Cmom)
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (Λ' : ℕ → Ω → ℝ)
    (hΛeq : ∀ᶠ n in atTop, ∀ ω, Λ' n ω = ((E n).withK (Kf n)).LambdaT sigEps ω)
    (hΛD : TendstoInDistribution Λ' atTop id (fun _ => P) (gaussianReal 0 1)) :
    ∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | Real.sqrt ((E n).m : ℝ)
          * (((E n).withK (Kf n)).Rtilde2 sigEps ω - (((E n).withK (Kf n)).sample ω).RLB)
          / ((E n).withK (Kf n)).sigR2 sigEps ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
  intro α hα
  -- the experiments with the weights `Kf` (a local definition, so `E' n` unfolds to
  -- `(E n).withK (Kf n)`)
  set E' : ℕ → Experiment Ω := fun n => (E n).withK (Kf n) with hE'
  show limsup (fun n => P {ω | Real.sqrt ((E' n).m : ℝ)
      * ((E' n).Rtilde2 sigEps ω - ((E' n).sample ω).RLB)
      / (E' n).sigR2 sigEps ω < α}) atTop ≤ _
  replace hΛeq : ∀ᶠ n in atTop, ∀ ω, Λ' n ω = (E' n).LambdaT sigEps ω := hΛeq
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
  -- Slutsky and portmanteau
  have hW := TendstoInDistribution.mul_of_tendstoInMeasure_one hΛD hY
    (fun n => (hYm n).aemeasurable)
  have hlim := TendstoInDistribution.limsup_measure_le_Iic hW α
  rw [← ofReal_cdf] at hlim
  -- comparison: on `{V_T ≠ 0}`, the statistic is `≥ (b_T/V_T) Λ_T`
  have hbad := hR (1 / 2) one_half_pos
  have hle : ∀ᶠ n in atTop, P {ω | Real.sqrt ((E' n).m : ℝ)
        * ((E' n).Rtilde2 sigEps ω - ((E' n).sample ω).RLB) / (E' n).sigR2 sigEps ω < α}
      ≤ P {ω | Y n ω * Λ' n ω ≤ α}
        + P {ω | 1 / 2 ≤ |((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1|} := by
    filter_upwards [hΛeq] with n hΛn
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
    simp only [hY_def, hΛn ω]
    linarith
  calc limsup (fun n => P {ω | Real.sqrt ((E' n).m : ℝ)
          * ((E' n).Rtilde2 sigEps ω - ((E' n).sample ω).RLB) / (E' n).sigR2 sigEps ω < α}) atTop
      ≤ limsup (fun n => P {ω | Y n ω * Λ' n ω ≤ α}
          + P {ω | 1 / 2 ≤ |((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1|}) atTop :=
        limsup_le_limsup hle
    _ ≤ limsup (fun n => P {ω | Y n ω * Λ' n ω ≤ α}) atTop
          + limsup (fun n => P {ω | 1 / 2 ≤ |((E' n).sample ω).D / (E' n).mse0 sigEps ω - 1|})
            atTop := ENNReal.limsup_add_le _ _
    _ = limsup (fun n => P {ω | Y n ω * Λ' n ω ≤ α}) atTop := by
        rw [hbad.limsup_eq, add_zero]
    _ ≤ _ := hlim

/-- The step of the proof of Theorem I.2 from the CLT for `Λ_T` to the bound, through the exact
identity `U/V − a/b = (b/V)(ΔU/b − aΔV/b²)`: if a sequence `Λ` equal to `Λ_T` for all
large `n` tends in distribution to `N(0, 1)`, then under Assumption 4, `E[ε⁴ | 𝒢] = 3σ_ε⁴` and
`T_OOS → ∞`, for every `α ≤ 0`, `limsup P(√T_OOS (R̃²_* − R̂²_LB)/σ_{R²} < α) ≤ Φ(α)`.
Uses neither `T/T_OOS = O(1)`, (A.4), Assumption 11, `HallHeydeCor31` nor
`StandardBorelSpace`. -/
theorem limsup_stat_le_of_lambdaT {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ) (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (Λ' : ℕ → Ω → ℝ) (hΛeq : ∀ᶠ n in atTop, ∀ ω, Λ' n ω = (E n).LambdaT sigEps ω)
    (hΛD : TendstoInDistribution Λ' atTop id (fun _ => P) (gaussianReal 0 1)) :
    ∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | Real.sqrt ((E n).m : ℝ)
          * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB) / (E n).sigR2 sigEps ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
  exact limsup_stat_le_of_lambdaT_withK E sigEps δ Cmom (fun n => (E n).K) hm
    (fun n => (hA n).toInnov) hfourth Λ' hΛeq hΛD

/-! ## Proposition I.1 -/

namespace Experiment
variable (E : Experiment Ω)

/-- `q̂_OOS = 𝒦̂'(𝒦̂y − y_OOS)` (Proposition I.1), with `𝒦̂y = f̂` the evaluation forecasts. -/
noncomputable def qhat (ω : Ω) : Fin E.T → ℝ :=
  (E.K ω)ᵀ *ᵥ ((E.sample ω).fhat - (E.sample ω).yO)

/-- `T T_OOS⁻² ‖q̂_OOS‖²` (written `‖q̂_OOS‖²/T` in the coefficients of Appendix I.4). -/
noncomputable def Qhat (ω : Ω) : ℝ := (E.T : ℝ) / (E.m : ℝ) ^ 2 * eucSq (E.qhat ω)

/-- `H_T = [𝒦̂, −I_{T_OOS}]` (Proposition I.1), a `T_OOS × (T + T_OOS)` matrix; columns are
ordered as `e = (ε_IS', ε_OOS')'`. -/
noncomputable def HT (ω : Ω) : Matrix (Fin E.m) (Fin (E.T + E.m)) ℝ :=
  Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols (E.K ω) (-1))

/-- `tr[{H_T'𝒦̂𝒦̂'H_T}²]`, the integrand of (I.16). It is `≥ 0` (trace of the square of a
symmetric matrix). -/
noncomputable def vqTrace (ω : Ω) : ℝ :=
  ((E.HT ω)ᵀ * E.K ω * (E.K ω)ᵀ * E.HT ω * ((E.HT ω)ᵀ * E.K ω * (E.K ω)ᵀ * E.HT ω)).trace

/-- `(f_OOS − f̂^s)'𝒦̂𝒦̂'(𝒦̂𝒦̂' + I)𝒦̂𝒦̂'(f_OOS − f̂^s)`, the integrand of (I.17); `≥ 0`. -/
noncomputable def vsForm (ω : Ω) : ℝ :=
  E.gvec ω ⬝ᵥ ((E.K ω * (E.K ω)ᵀ * (E.K ω * (E.K ω)ᵀ + 1) * (E.K ω * (E.K ω)ᵀ)) *ᵥ E.gvec ω)

end Experiment

/-! ### Proof of Proposition I.1

With `w = H_T e = 𝒦̂ε_IS − ε_OOS` and `c = T T_OOS⁻²`, `q̂_OOS = 𝒦̂'(w − g)`, so
`σ_I²/4 − {T T_OOS⁻²‖q̂_OOS‖² − σ_ε²(σ_V²/2 + (T/T_OOS)𝓛̂)}
  = 2c (H_T'𝒦̂𝒦̂'g)'e − c (e'H_T'𝒦̂𝒦̂'H_T e − σ_ε² tr H_T'𝒦̂𝒦̂'H_T)` exactly (`superShort_eq`).
The first term is `o_p(1)` by its second moment and (I.17), the second by Lemma E.1 and
(I.16). The `σ²_MSE` display is `4σ_ε²/(1 + 𝓛̂)²` times the same error. No `T/T_OOS = O(1)`
and no `T, T_OOS → ∞` is used: (I.16) and (I.17) carry the asymptotics. -/

namespace Experiment
variable (E : Experiment Ω)

/-- `H_T'𝒦̂𝒦̂'H_T`, the matrix of (I.16). -/
noncomputable def vqMat (ω : Ω) : Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ :=
  (E.HT ω)ᵀ * E.K ω * (E.K ω)ᵀ * E.HT ω

/-- `H_T'𝒦̂𝒦̂'g`, the coefficient vector of the cross term `⟨a_OOS, ε̃_OOS⟩ = (H_T'𝒦̂𝒦̂'g)'e`. -/
noncomputable def vsVec (ω : Ω) : Fin (E.T + E.m) → ℝ :=
  (E.HT ω)ᵀ *ᵥ (E.K ω *ᵥ ((E.K ω)ᵀ *ᵥ E.gvec ω))

section SuperShortAlg
omit mΩ

lemma HT_apply_castAdd (ω : Ω) (t : Fin E.m) (s : Fin E.T) :
    E.HT ω t (Fin.castAdd E.m s) = E.K ω t s := by
  simp [HT]

lemma HT_apply_natAdd (ω : Ω) (t u : Fin E.m) :
    E.HT ω t (Fin.natAdd E.T u) = -(1 : Matrix (Fin E.m) (Fin E.m) ℝ) t u := by
  simp [HT]

/-- `H_T e = 𝒦̂ε_IS − ε_OOS = ε̂_OOS`. -/
lemma HT_mulVec_catV (ω : Ω) (x : Fin E.T → ℝ) (y : Fin E.m → ℝ) :
    E.HT ω *ᵥ catV x y = E.K ω *ᵥ x - y := by
  funext t
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, HT_apply_castAdd, HT_apply_natAdd,
    Matrix.one_apply]
  ring

/-- `H_T H_T' = 𝒦̂𝒦̂' + I`. -/
lemma HT_mul_transpose (ω : Ω) : E.HT ω * (E.HT ω)ᵀ = E.K ω * (E.K ω)ᵀ + 1 := by
  ext t u
  simp [Matrix.mul_apply, Fin.sum_univ_add, HT_apply_castAdd, HT_apply_natAdd,
    Matrix.one_apply]

lemma vqTrace_eq (ω : Ω) : E.vqTrace ω = (E.vqMat ω * E.vqMat ω).trace := rfl

lemma vqMat_isSymm (ω : Ω) : (E.vqMat ω).IsSymm := by
  simp [Matrix.IsSymm, vqMat, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `‖H_T'𝒦̂𝒦̂'g‖² = g'𝒦̂𝒦̂'(𝒦̂𝒦̂' + I)𝒦̂𝒦̂'g`. -/
lemma eucSq_vsVec (ω : Ω) : eucSq (E.vsVec ω) = E.vsForm ω := by
  set S := E.K ω * (E.K ω)ᵀ with hS
  have hSt : Sᵀ = S := by simp [hS, Matrix.transpose_mul]
  have h1 : E.vsForm ω = (S *ᵥ E.gvec ω) ⬝ᵥ ((S + 1) *ᵥ (S *ᵥ E.gvec ω)) := by
    rw [vsForm, ← hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← transpose_mulVec_dotProduct, hSt]
  rw [h1, eucSq_eq_dot, vsVec, transpose_mulVec_dotProduct, Matrix.mulVec_mulVec (M := E.HT ω),
    HT_mul_transpose, Matrix.mulVec_mulVec (M := E.K ω), ← hS]

/-- `f̂ − y_OOS = H_T e − g`. -/
lemma fhat_sub_yO (ω : Ω) :
    (E.sample ω).fhat - (E.sample ω).yO = E.HT ω *ᵥ (fun i => E.evec i ω) - E.gvec ω := by
  rw [evec_eq, HT_mulVec_catV]
  funext t
  simp only [Sample.fhat, Sample.yIS, Sample.yO, gvec, Sample.fs, Matrix.mulVec_add,
    Pi.sub_apply, Pi.add_apply]
  simp [sample]
  ring

/-- `e'H_T'𝒦̂𝒦̂'H_T e = ‖𝒦̂'ε̂_OOS‖²`. -/
lemma quadForm_vqMat (ω : Ω) (e : Fin (E.T + E.m) → ℝ) :
    quadForm (E.vqMat ω) e = eucSq ((E.K ω)ᵀ *ᵥ (E.HT ω *ᵥ e)) := by
  rw [quadForm, vqMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec, ← transpose_mulVec_dotProduct, eucSq_eq_dot]

/-- `tr(H_T'𝒦̂𝒦̂'H_T) = tr{(𝒦̂'𝒦̂)²} + tr(𝒦̂'𝒦̂)`. -/
lemma trace_vqMat (ω : Ω) :
    (E.vqMat ω).trace = ((E.K ω)ᵀ * E.K ω * ((E.K ω)ᵀ * E.K ω)).trace
      + ((E.K ω)ᵀ * E.K ω).trace := by
  have h1 : E.HT ω * ((E.HT ω)ᵀ * E.K ω * (E.K ω)ᵀ)
      = (E.HT ω * (E.HT ω)ᵀ) * (E.K ω * (E.K ω)ᵀ) := by simp only [Matrix.mul_assoc]
  rw [vqMat, Matrix.trace_mul_comm, h1, HT_mul_transpose, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_mul_comm (E.K ω) (E.K ω)ᵀ]
  congr 1
  rw [show E.K ω * (E.K ω)ᵀ * (E.K ω * (E.K ω)ᵀ) = E.K ω * ((E.K ω)ᵀ * (E.K ω * (E.K ω)ᵀ)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `⟨a_OOS, ε̃_OOS⟩ = (H_T'𝒦̂𝒦̂'g)'e`. -/
lemma vsVec_dot (ω : Ω) (e : Fin (E.T + E.m) → ℝ) :
    E.vsVec ω ⬝ᵥ e = ((E.K ω)ᵀ *ᵥ E.gvec ω) ⬝ᵥ ((E.K ω)ᵀ *ᵥ (E.HT ω *ᵥ e)) := by
  rw [vsVec, transpose_mulVec_dotProduct, ← dotProduct_transpose_mulVec]

/-- The decomposition of the proof ((I.25) and the trace computation): the error in the
second display of Proposition I.1 is `2c(H_T'𝒦̂𝒦̂'g)'e − c(e'H_T'𝒦̂𝒦̂'H_T e − σ_ε² tr …)`,
`c = T T_OOS⁻²`. -/
lemma superShort_eq (σ2 : ℝ) (ω : Ω) :
    E.sigI2 ω / 4 - (E.Qhat ω - σ2 * (E.sigV2 ω / 2 + (E.T : ℝ) / E.m * (E.sample ω).Lhat))
      = 2 * ((E.T : ℝ) / (E.m : ℝ) ^ 2) * (E.vsVec ω ⬝ᵥ (fun i => E.evec i ω))
        - (E.T : ℝ) / (E.m : ℝ) ^ 2 * (quadForm (E.vqMat ω) (fun i => E.evec i ω)
          - σ2 * (E.vqMat ω).trace) := by
  rw [vsVec_dot, quadForm_vqMat, trace_vqMat, Qhat, qhat, fhat_sub_yO, Matrix.mulVec_sub,
    sigI2, sigV2, Lhat_eq']
  set a := (E.K ω)ᵀ *ᵥ E.gvec ω
  set b := (E.K ω)ᵀ *ᵥ (E.HT ω *ᵥ fun i => E.evec i ω)
  rw [eucSq_eq_dot (b - a), eucSq_eq_dot a, eucSq_eq_dot b]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm a b]
  ring

end SuperShortAlg
end Experiment

/-! ### Proposition I.1: moments and the two negligible terms -/

omit mΩ in
lemma pow_four_le_one_add_rpow {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : x ^ 4 ≤ 1 + |x| ^ (4 + δ) := by
  have h4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs ⟨2, by norm_num⟩ x).symm
  have hr : 0 ≤ |x| ^ (4 + δ) := Real.rpow_nonneg (abs_nonneg x) _
  rcases le_or_gt |x| 1 with h | h
  · have : |x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    linarith
  · have : |x| ^ 4 ≤ |x| ^ (4 + δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h.le (by push_cast; linarith)
    linarith

omit mΩ in
lemma measurable_mul_apply' {m' : MeasurableSpace Ω} {a b c : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} {B : Ω → Matrix (Fin b) (Fin c) ℝ}
    (hA : ∀ i j, Measurable[m'] (fun ω => A ω i j)) (hB : ∀ i j, Measurable[m'] (fun ω => B ω i j))
    (i : Fin a) (j : Fin c) : Measurable[m'] (fun ω => (A ω * B ω) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hB k j)

omit mΩ in
lemma measurable_mulVec_apply' {m' : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} {v : Ω → Fin b → ℝ}
    (hA : ∀ i j, Measurable[m'] (fun ω => A ω i j)) (hv : ∀ j, Measurable[m'] (fun ω => v ω j))
    (i : Fin a) : Measurable[m'] (fun ω => (A ω *ᵥ v ω) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hv k)

namespace Experiment
variable (E : Experiment Ω)

section MeasSuperShort
omit mΩ
variable {E}

lemma measurable_HT (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j)) (i : Fin E.m)
    (j : Fin (E.T + E.m)) : Measurable[E.H] (fun ω => E.HT ω i j) := by
  induction j using Fin.addCases with
  | left s => simpa only [HT_apply_castAdd] using hK i s
  | right u => simp only [HT_apply_natAdd]; exact measurable_const

lemma measurable_vqMat (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (i j : Fin (E.T + E.m)) : Measurable[E.H] (fun ω => E.vqMat ω i j) := by
  unfold vqMat
  exact measurable_mul_apply' (measurable_mul_apply' (measurable_mul_apply'
    (fun i j => measurable_HT hK j i) hK) (fun i j => hK j i)) (measurable_HT hK) i j

lemma measurable_vsVec (hK : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (i : Fin (E.T + E.m)) :
    Measurable[E.H] (fun ω => E.vsVec ω i) := by
  unfold vsVec
  exact measurable_mulVec_apply' (fun i j => measurable_HT hK j i) (measurable_mulVec_apply' hK
    (measurable_mulVec_apply' (fun i j => hK j i) (E.measurable_gvec hK hf))) i

end MeasSuperShort
end Experiment

namespace AssHomosk
variable {P : Measure Ω} {E : Experiment Ω} {σ2 δ Cmom : ℝ}

/-- `E[ε⁴_{t+1} | 𝒢_t] ≤ 1 + max(C, 0)`, from `E[|ε_{t+1}|^{4+δ} | 𝒢_t] ≤ C`. -/
lemma condLE_fourth (h : AssHomosk P E σ2 δ Cmom) (t : ℕ) :
    CondLE P (E.G t) (fun ω => E.eps (t + 1) ω ^ 4) (fun _ => 1 + max Cmom 0) := by
  have h1 : CondLE P (E.G t) (fun ω => |E.eps (t + 1) ω| ^ (4 + δ)) (fun _ => max Cmom 0) :=
    (h.moment t).mono (fun _ => le_rfl) (fun _ => le_max_left _ _)
  have h0 : CondLE P (E.G t) (fun _ => (1 : ℝ)) (fun _ => 1) := fun _ _ => le_rfl
  exact (CondLE.add h0 h1 measurable_const measurable_const (fun _ => zero_le_one)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ => zero_le_one)
    (fun _ => le_max_right _ _)).mono
    (fun ω => pow_four_le_one_add_rpow h.δ_pos.le _) (fun _ => le_rfl)

/-- Assumption 4 as Assumption 2 (for `E` with `σ_t² ≡ σ_ε²`), with `C_𝓗 = 1 + max(C, 0)` from the
`(4+δ)`-th moment bound (no Gaussian fourth moment needed). -/
lemma assHet_mom (h : AssHomosk P E σ2 δ Cmom) :
    AssHet P (E.withSig σ2) (fun _ => 1 + max Cmom 0) σ2 where
  H_le := h.H_le
  f_meas := h.f_meas
  K_meas := h.K_meas
  C_meas := measurable_const
  eps_meas := h.eps_meas
  sig2_meas _ := measurable_const
  sig2_nonneg _ _ := h.sigEps_pos.le
  mds t M A hA := by
    by_cases hc : 1 + max Cmom 0 ≤ M
    · simpa [hc, Experiment.withSig] using h.mds t 0 A hA
    · simp [hc]
  sig2_def t := h.var t
  sigLow_pos := h.sigEps_pos
  sig2_low _ _ := le_rfl
  fourth t := (h.condLE_fourth t).of_le (E.H_le_G t)

/-- The hypotheses of Lemma E.1 for `e = (ε_IS', ε_OOS')'` and any `𝓗`-measurable symmetric
matrix, with `C₄ = 1 + max(C, 0)`. -/
lemma quadHyp_evec (h : AssHomosk P E σ2 δ Cmom)
    {A : Ω → Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ}
    (hA : ∀ i j, Measurable[E.H] (fun ω => A ω i j)) (hS : ∀ ω, (A ω).IsSymm) :
    QuadHyp P E.evec E.H A σ2 (1 + max Cmom 0) where
  H_le := h.H_le
  u_meas _ := h.eps_meas _
  A_meas := hA
  A_symm := hS
  σ2_nonneg := h.sigEps_pos.le
  mean t M B hB := h.mds t M B (E.arrayFiltration_evec_le t B hB)
  var t B hB := h.var t B (E.arrayFiltration_evec_le t B hB)
  fourth t B hB := h.condLE_fourth t B (E.arrayFiltration_evec_le t B hB)

end AssHomosk

namespace Experiment
variable (E : Experiment Ω)

/-- `E[{(H_T'𝒦̂𝒦̂'g)'e}²] ≤ 2(1 + max(C,0))^{1/2} E[g'𝒦̂𝒦̂'(𝒦̂𝒦̂' + I)𝒦̂𝒦̂'g]` (the conditional
variance of the cross term, with the Cauchy–Schwarz constant of Assumption 2). -/
lemma lintegral_vsVec_dot_sq_le {P : Measure Ω} [IsProbabilityMeasure P] {σ2 δ Cmom : ℝ}
    (h : AssHomosk P E σ2 δ Cmom) :
    ∫⁻ ω, ENNReal.ofReal ((E.vsVec ω ⬝ᵥ (fun i => E.evec i ω)) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * √(1 + max Cmom 0)) * ∫⁻ ω, ENNReal.ofReal (E.vsForm ω) ∂P := by
  have hH := h.assHet_mom
  have hvm : ∀ i, Measurable[E.H] (fun ω => E.vsVec ω i) :=
    E.measurable_vsVec h.K_meas h.f_meas
  have k1 := hH.garch_cs_fin0 Finset.univ (fun s ω => E.vsVec ω (Fin.castAdd E.m s))
    (fun s ω => E.vsVec ω (Fin.castAdd E.m s) ^ 4)
    (fun s _ => (hvm _).mono (E.H_le_G _) le_rfl) (fun s _ => (hvm _).pow_const 4)
    (fun _ _ _ _ => le_rfl)
  have k2 := hH.garch_cs_fin E.T Finset.univ (fun t ω => E.vsVec ω (Fin.natAdd E.T t))
    (fun t ω => E.vsVec ω (Fin.natAdd E.T t) ^ 4)
    (fun t _ => (hvm _).mono (E.H_le_G _) le_rfl) (fun t _ => (hvm _).pow_const 4)
    (fun _ _ _ _ => le_rfl)
  have hvm' : ∀ i, Measurable (fun ω => E.vsVec ω i) := fun i => (hvm i).mono h.H_le le_rfl
  have key := CondLE.sq_add h.H_le k1 k2
    (Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul (hvm' _))
    (Finset.measurable_sum _ fun t _ => (h.eps_meas _).mul (hvm' _))
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ =>
      ((hvm' (Fin.castAdd E.m s)).pow_const 4).sqrt))
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ =>
      ((hvm' (Fin.natAdd E.T t)).pow_const 4).sqrt))
    (fun ω => by positivity) (fun ω => by positivity) Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at key
  have hsplit : ∀ ω, E.vsVec ω ⬝ᵥ (fun i => E.evec i ω)
      = (∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω * E.vsVec ω (Fin.castAdd E.m s))
        + ∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * E.vsVec ω (Fin.natAdd E.T t) := by
    intro ω
    rw [dotProduct, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [evec, mul_comm]
  have hU : ∀ ω, 2 * (√(1 + max Cmom 0) * ∑ s : Fin E.T, √(E.vsVec ω (Fin.castAdd E.m s) ^ 4))
      + 2 * (√(1 + max Cmom 0) * ∑ t : Fin E.m, √(E.vsVec ω (Fin.natAdd E.T t) ^ 4))
      = 2 * √(1 + max Cmom 0) * E.vsForm ω := by
    intro ω
    rw [← E.eucSq_vsVec, eucSq, Fin.sum_univ_add]
    simp only [sqrt_pow_four]
    ring
  calc ∫⁻ ω, ENNReal.ofReal ((E.vsVec ω ⬝ᵥ (fun i => E.evec i ω)) ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal (((∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω
          * E.vsVec ω (Fin.castAdd E.m s))
        + ∑ t : Fin E.m, E.eps (E.T + (t : ℕ) + 1) ω * E.vsVec ω (Fin.natAdd E.T t)) ^ 2) ∂P := by
        simp only [hsplit]
    _ ≤ ∫⁻ ω, ENNReal.ofReal
          (2 * (√(1 + max Cmom 0) * ∑ s : Fin E.T, √(E.vsVec ω (Fin.castAdd E.m s) ^ 4))
          + 2 * (√(1 + max Cmom 0) * ∑ t : Fin E.m, √(E.vsVec ω (Fin.natAdd E.T t) ^ 4))) ∂P :=
        key
    _ = ∫⁻ ω, ENNReal.ofReal (2 * √(1 + max Cmom 0)) * ENNReal.ofReal (E.vsForm ω) ∂P :=
        lintegral_congr fun ω => by rw [hU, ENNReal.ofReal_mul (by positivity)]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Experiment

/-- The cross term `2T T_OOS⁻² ⟨a_OOS, ε̃_OOS⟩ = o_p(1)` under (I.17). -/
theorem littleOP_superShort_cross {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {σ2 δ Cmom : ℝ} (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom)
    (hvs : Tendsto (fun n => ENNReal.ofReal (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4) *
      ∫⁻ ω, ENNReal.ofReal ((E n).vsForm ω) ∂P) atTop (𝓝 0)) :
    LittleOP P (fun n ω => 2 * (((E n).T : ℝ) / ((E n).m : ℝ) ^ 2)
      * ((E n).vsVec ω ⬝ᵥ (fun i => (E n).evec i ω))) := by
  refine LittleOP.of_lintegral_sq (fun n => ?_) ?_
  · exact (measurable_const.mul (measurable_dotProduct' (fun i =>
      ((E n).measurable_vsVec (hA n).K_meas (hA n).f_meas i).mono (hA n).H_le le_rfl)
      (fun i => (hA n).eps_meas _))).aemeasurable
  · have hb : ∀ n, ∫⁻ ω, ENNReal.ofReal ((2 * (((E n).T : ℝ) / ((E n).m : ℝ) ^ 2)
          * ((E n).vsVec ω ⬝ᵥ (fun i => (E n).evec i ω))) ^ 2) ∂P
        ≤ ENNReal.ofReal 4 * ENNReal.ofReal (2 * √(1 + max Cmom 0)) * (ENNReal.ofReal
          (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4) * ∫⁻ ω, ENNReal.ofReal ((E n).vsForm ω) ∂P) := by
      intro n
      calc ∫⁻ ω, ENNReal.ofReal ((2 * (((E n).T : ℝ) / ((E n).m : ℝ) ^ 2)
            * ((E n).vsVec ω ⬝ᵥ (fun i => (E n).evec i ω))) ^ 2) ∂P
          = ∫⁻ ω, ENNReal.ofReal (4 * (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4))
              * ENNReal.ofReal (((E n).vsVec ω ⬝ᵥ (fun i => (E n).evec i ω)) ^ 2) ∂P :=
            lintegral_congr fun ω => by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
        _ = ENNReal.ofReal (4 * (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4))
              * ∫⁻ ω, ENNReal.ofReal (((E n).vsVec ω ⬝ᵥ (fun i => (E n).evec i ω)) ^ 2) ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (4 * (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4))
              * (ENNReal.ofReal (2 * √(1 + max Cmom 0))
                * ∫⁻ ω, ENNReal.ofReal ((E n).vsForm ω) ∂P) := by
            gcongr
            exact (E n).lintegral_vsVec_dot_sq_le (hA n)
        _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            ring
    have hlim := ENNReal.Tendsto.const_mul hvs
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top :
        ENNReal.ofReal 4 * ENNReal.ofReal (2 * √(1 + max Cmom 0)) ≠ ⊤))
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb

/-- The centred quadratic form `T T_OOS⁻²(e'H_T'𝒦̂𝒦̂'H_T e − σ_ε² tr …) = o_p(1)` under (I.16),
by Lemma E.1 with `A_n = n T T_OOS⁻² H_T'𝒦̂𝒦̂'H_T`. -/
theorem littleOP_superShort_quad {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) {σ2 δ Cmom : ℝ} (hA : ∀ n, AssHomosk P (E n) σ2 δ Cmom)
    (hvq : Tendsto (fun n => ENNReal.ofReal (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4) *
      ∫⁻ ω, ENNReal.ofReal ((E n).vqTrace ω) ∂P) atTop (𝓝 0)) :
    LittleOP P (fun n ω => ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2
      * (quadForm ((E n).vqMat ω) (fun i => (E n).evec i ω) - σ2 * ((E n).vqMat ω).trace)) := by
  have hcN : ∀ n, ((((E n).T + (E n).m : ℕ)) : ℝ) = 0 →
      ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 = 0 := fun n h0 => by
    have : (E n).T + (E n).m = 0 := by exact_mod_cast h0
    have hT0 : (E n).T = 0 := by omega
    simp [hT0]
  have hQ := fun n => (hA n).quadHyp_evec
    (A := fun ω => (((((E n).T + (E n).m : ℕ)) : ℝ) * (((E n).T : ℝ) / ((E n).m : ℝ) ^ 2))
      • (E n).vqMat ω)
    (fun i j => ((E n).measurable_vqMat (hA n).K_meas i j).const_mul _)
    (fun ω => ((E n).vqMat_isSymm ω).smul _)
  refine (paper_lem_quad_conv (fun n => (E n).T + (E n).m) (fun n => (E n).evec)
    (fun n => (E n).H) _ σ2 (1 + max Cmom 0) hQ ?_).2.congr_eventually
    (Eventually.of_forall fun n ω => ?_)
  · refine hvq.congr' (Eventually.of_forall fun n => ?_)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [ENNReal.ofReal_mul (mul_self_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    by_cases h0 : ((((E n).T + (E n).m : ℕ)) : ℝ) = 0
    · rw [hcN n h0, h0]; simp only [mul_zero, zero_pow two_ne_zero, div_zero]
      have : (E n).T + (E n).m = 0 := by exact_mod_cast h0
      have hT0 : (E n).T = 0 := by omega
      simp [hT0]
    · field_simp
  · simp only [quadForm_smul, Matrix.trace_smul, smul_eq_mul]
    by_cases h0 : ((((E n).T + (E n).m : ℕ)) : ℝ) = 0
    · rw [hcN n h0, h0]; simp
    · field_simp

/-- Conditions (I.16) and (I.17) of Proposition I.1, as extended-valued expectations (lower
Lebesgue integrals of nonnegative integrands, so a non-integrable integrand is not read as
zero). -/
structure SuperShortConditions (P : Measure Ω) (E : ℕ → Experiment Ω) : Prop where
  /-- (I.16): `T² T_OOS⁻⁴ E tr[{H_T'𝒦̂𝒦̂'H_T}²] → 0`. -/
  vq : Tendsto (fun n => ENNReal.ofReal (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4) *
    ∫⁻ ω, ENNReal.ofReal ((E n).vqTrace ω) ∂P) atTop (𝓝 0)
  /-- (I.17): `T² T_OOS⁻⁴ E[(f_OOS − f̂^s)'𝒦̂𝒦̂'(𝒦̂𝒦̂' + I)𝒦̂𝒦̂'(f_OOS − f̂^s)] → 0`. -/
  vs : Tendsto (fun n => ENNReal.ofReal (((E n).T : ℝ) ^ 2 / ((E n).m : ℝ) ^ 4) *
    ∫⁻ ω, ENNReal.ofReal ((E n).vsForm ω) ∂P) atTop (𝓝 0)

/-- Proposition I.1. Under Assumption 4 (every `n`, fixed `σ_ε², δ, C`), (I.16) and (I.17):
* `σ_I²/4 = T T_OOS⁻² ‖𝒦̂'(f_OOS − f̂^s_OOS)‖²` (the definition, (I.6));
* `σ_I²/4 = T T_OOS⁻² ‖q̂_OOS‖² − σ_ε²(σ_V²/2 + (T/T_OOS) 𝓛̂) + o_p(1)`;
* `σ²_MSE = {2(T/T_OOS)σ_ε⁴ − σ_ε⁴σ_V² + 4σ_ε² T T_OOS⁻² ‖q̂_OOS‖² + 4σ_ε²(T/T_OOS)𝓑̂}
  / (1 + 𝓛̂)² + o_p(1)`.
`1 + 𝓛̂ ≥ 1`, so no division is by zero once `T_OOS > 0`.
The paper's `T, T_OOS → ∞` is not assumed: the proof does not use it, since (I.16) and (I.17)
carry the asymptotics. -/
theorem paper_super_short_estim {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hv : SuperShortConditions P E) :
    (∀ n ω, (E n).sigI2 ω / 4
      = ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (((E n).K ω)ᵀ *ᵥ (E n).gvec ω)) ∧
    LittleOP P (fun n ω => (E n).sigI2 ω / 4
      - ((E n).Qhat ω - sigEps * ((E n).sigV2 ω / 2
          + ((E n).T : ℝ) / (E n).m * ((E n).sample ω).Lhat))) ∧
    LittleOP P (fun n ω => (E n).sigMSE2 sigEps ω
      - (2 * (((E n).T : ℝ) / (E n).m) * sigEps ^ 2 - sigEps ^ 2 * (E n).sigV2 ω
          + 4 * sigEps * (E n).Qhat ω
          + 4 * sigEps * (((E n).T : ℝ) / (E n).m) * ((E n).sample ω).Bhat)
        / (1 + ((E n).sample ω).Lhat) ^ 2) := by
  have hZ : LittleOP P (fun n ω => (E n).sigI2 ω / 4
      - ((E n).Qhat ω - sigEps * ((E n).sigV2 ω / 2
          + ((E n).T : ℝ) / (E n).m * ((E n).sample ω).Lhat))) :=
    ((littleOP_superShort_cross E hA hv.vs).sub (littleOP_superShort_quad E hA hv.vq)).congr_eventually
      (Eventually.of_forall fun n ω => ((E n).superShort_eq sigEps ω).symm)
  refine ⟨fun n ω => by rw [Experiment.sigI2]; ring, hZ, ?_⟩
  refine LittleOP.of_abs_le (hZ.const_mul (4 * sigEps)) fun n ω => ?_
  have hL : 1 ≤ (1 + ((E n).sample ω).Lhat) ^ 2 := by
    have := ((E n).sample ω).Lhat_nonneg; nlinarith
  have e : (E n).sigMSE2 sigEps ω
      - (2 * (((E n).T : ℝ) / (E n).m) * sigEps ^ 2 - sigEps ^ 2 * (E n).sigV2 ω
          + 4 * sigEps * (E n).Qhat ω
          + 4 * sigEps * (((E n).T : ℝ) / (E n).m) * ((E n).sample ω).Bhat)
        / (1 + ((E n).sample ω).Lhat) ^ 2
      = 4 * sigEps * ((E n).sigI2 ω / 4 - ((E n).Qhat ω - sigEps * ((E n).sigV2 ω / 2
          + ((E n).T : ℝ) / (E n).m * ((E n).sample ω).Lhat)))
        / (1 + ((E n).sample ω).Lhat) ^ 2 := by
    rw [Experiment.sigMSE2, Experiment.sigIO2]; ring
  rw [e, abs_div, abs_of_pos (lt_of_lt_of_le one_pos hL)]
  exact div_le_self (abs_nonneg _) hL

/-! ## Theorem I.1, case (a): the pivotal variance -/

namespace Experiment
variable (E : Experiment Ω)

/-- `C = D − E_OOS[y f̂(z)]` (I.36); `D = E_OOS[y²]` is `(E.sample ω).D` and
`M = MSE_OOS(f̂(z))` is `(E.sample ω).mse`. -/
noncomputable def pivC (ω : Ω) : ℝ :=
  (E.sample ω).D - avgO (fun t => (E.sample ω).yO t * (E.sample ω).fhat t)

/-- `A₂ = D²[2 − sσ_V² − 4{1 + 𝓛̂(z)}] − 2M² + 4DM`, `s = T_OOS/T` (Appendix I.4). -/
noncomputable def pivA2 (ω : Ω) : ℝ :=
  (E.sample ω).D ^ 2 * (2 - (E.m : ℝ) / E.T * E.sigV2 ω - 4 * (1 + (E.sample ω).Lhat))
    - 2 * (E.sample ω).mse ^ 2 + 4 * (E.sample ω).D * (E.sample ω).mse

/-- `A₁ = D²(4s‖q̂_OOS‖²/T + 4M) + 4M²D − 8DMC`, `s = T_OOS/T`,
`‖q̂_OOS‖²/T := T T_OOS⁻² ‖q̂_OOS‖²` (Appendix I.4). -/
noncomputable def pivA1 (ω : Ω) : ℝ :=
  (E.sample ω).D ^ 2 * (4 * ((E.m : ℝ) / E.T) * E.Qhat ω + 4 * (E.sample ω).mse)
    + 4 * (E.sample ω).mse ^ 2 * (E.sample ω).D - 8 * (E.sample ω).D * (E.sample ω).mse * E.pivC ω

/-- `x̄ = min_{u ∈ 𝒵} MSE_OOS(f̂(u))/(1 + 𝓛̂(u))` (I.36), for a finite grid of
forecast weights `Kg u`, `u : ι` (nonempty: it contains the reporting penalty). Each ratio is
`≥ 0`, so `x̄ ≥ 0`. -/
noncomputable def xbar {ι : Type} (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) : ℝ :=
  ⨅ u, ((E.withK (Kg u)).sample ω).mse / (1 + ((E.withK (Kg u)).sample ω).Lhat)

/-- The pivotal variance `σ̂²_{R²}` (I.41), at the reporting penalty (the
weights `E.K`):
`max_{0 ≤ x ≤ x̄} max{0, A₂x² + A₁x} / ({1 + 𝓛̂(z)}² D⁴)`. The maximum of a continuous function
on a compact interval is the supremum used here. If `D = 0` the value is `0` (Lean `x/0 = 0`);
the statements treat `σ̂_{R²} = 0` as a failure event. -/
noncomputable def sigHat2 {ι : Type} (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) : ℝ :=
  (⨆ x : Set.Icc (0 : ℝ) (E.xbar Kg ω), max 0 (E.pivA2 ω * (x : ℝ) ^ 2 + E.pivA1 ω * x))
    / ((1 + (E.sample ω).Lhat) ^ 2 * (E.sample ω).D ^ 4)

/-- `σ̂_{R²} = √σ̂²_{R²}` (`σ̂²_{R²} ≥ 0`). -/
noncomputable def sigHat {ι : Type} (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (E.sigHat2 Kg ω)

end Experiment


end LimitsToLearning
