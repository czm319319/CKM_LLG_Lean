import LimitsToLearning.LowRankMoments
import LimitsToLearning.FeedbackInterfaces
import LimitsToLearning.GarchInference
import LimitsToLearning.ConfidenceBound
import LimitsToLearning.FeedbackPerturbation
import LimitsToLearning.GeneralFeedback

/-!
# Propositions G.2 and G.3: exact identities and shared helpers

The exact identities of the proof of Proposition G.2 and the helpers shared by the proofs of
Propositions G.2 and G.3. The file lies below FeedbackClt.lean in the import order, so that the
`J`-uniform leading-direction core (FeedbackCltLead.lean) can use it.
1. The exact identities `feedbackClt_pivot_diff`, `_err_diff`, `_quad_diff`, `_X3_diff`,
   `_A_diff`, `_Bhat_diff`, `_fGap_diff`, `_Ktg_eq`, `_qhat_diff`, `_yfhat_diff` (Steps 2 and 3
   of the proof of Proposition G.2), their helpers in namespace `FeedbackCltAux`, and the bounds
   `FeedbackCltAux.sigV2_le`, `sigV2_nonneg`, `sigI2_le`, `sigI2_nonneg`.
2. Namespace `FeedbackCltTc`: `withK` rewriting, the `MeasMat`/`MeasVec` measurability toolkit,
   the evaluation martingale `evalMart_littleOP`, the deterministic bounds of the leading
   directions (`lead_pivot_le`, `lead_quad_le`, `lead_X3_le`, `lead_Lhat_le`) and of the
   discarded directions, frame norms, ridge helpers, and generic real and matrix lemmas
   (`evalNoise_bigOP`, `abs_trace_mul_le_frob`, `frob_sq_eq_trace`, `abs_eucSq_sub_le`,
   `sqdiff_real`, `field_bound`, …); in the last part of the file, the discarded directions of
   the proof of Proposition G.3, which need `GeneralFeedback` (`ridgeKernel_opBound(')`,
   `varpi_littleOP`, `disc_norms`, `disc_*`), and the transfer
   `mseClt_of_feedbackCltConclusion` of the conclusion of Lemma I.1 from `f̂_⊥` to `f̂`.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ### Helpers for the identities -/

namespace FeedbackCltAux

omit mΩ in
/-- `ε'Aε = ‖Kε‖²/m` for `A = K'K/m`. -/
theorem quadForm_A {T m : ℕ} (x : Sample T m) (v : Fin T → ℝ) :
    quadForm x.A v = (1 / (m : ℝ)) * ((x.K *ᵥ v) ⬝ᵥ (x.K *ᵥ v)) := by
  rw [quadForm, Sample.A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]

omit mΩ in
/-- `x'(My) = (M'x)'y`. -/
theorem dot_mulVec_eq {p q : ℕ} (x : Fin p → ℝ) (M : Matrix (Fin p) (Fin q) ℝ) (y : Fin q → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

omit mΩ in
/-- Per kernel: `MSE − 𝓑̂ = E_OOS[η²] + 2E_OOS[eη] − 2X₃ + ε'Aε` (proof of Theorem G.1; Step 2
of the proof of Proposition G.2). -/
theorem mse_sub_Bhat_eq (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) :
    (E.sampleK K ω).mse - (E.sampleK K ω).Bhat
      = avgO (fun t => (E.sampleK K ω).eO t ^ 2)
        + 2 * avgO (fun t => (RobustPieces.g E K ω t - (K ω *ᵥ (E.sampleK K ω).eIS) t)
            * (E.sampleK K ω).eO t)
        - 2 * feedbackX3 E K ω + quadForm (E.sampleK K ω).A (E.sampleK K ω).eIS := by
  have hK : (E.sampleK K ω).K = K ω := rfl
  rw [quadForm_A, hK]
  have hX : feedbackX3 E K ω = (∑ t, RobustPieces.g E K ω t * (K ω *ᵥ (E.sampleK K ω).eIS) t)
      / E.m := by
    simp only [feedbackX3, dotProduct, hK]
  have hpt : ∀ t, ((E.sampleK K ω).yO t - (E.sampleK K ω).fhat t) ^ 2
      - ((E.sampleK K ω).fO t - (E.sampleK K ω).fs t) ^ 2
      = (E.sampleK K ω).eO t ^ 2
        + 2 * ((RobustPieces.g E K ω t - (K ω *ᵥ (E.sampleK K ω).eIS) t) * (E.sampleK K ω).eO t)
        - 2 * (RobustPieces.g E K ω t * (K ω *ᵥ (E.sampleK K ω).eIS) t)
        + (K ω *ᵥ (E.sampleK K ω).eIS) t * (K ω *ᵥ (E.sampleK K ω).eIS) t := by
    intro t
    simp only [Sample.yO, Sample.fhat, Sample.yIS, Sample.fs, Matrix.mulVec_add, Pi.add_apply,
      RobustPieces.g, hK]
    ring
  rw [hX]
  simp only [Sample.mse, Sample.Bhat, avgO, dotProduct]
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun t _ => hpt t]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end FeedbackCltAux

namespace FeedbackCltAux

variable {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω) (z : ℝ) (ω : Ω)

omit mΩ in
theorem ridgeResolvent_psiHat_transpose {T P : ℕ} (c : ℝ) (S : Matrix (Fin T) (Fin P) ℝ) :
    (ridgeResolvent c (psiHat S))ᵀ = ridgeResolvent c (psiHat S) := by
  unfold ridgeResolvent psiHat
  rw [Matrix.transpose_nonsing_inv]
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]

omit mΩ in
/-- `M_Λ⁻¹` is symmetric. -/
theorem Mlam_inv_transpose : ((F.Mlam E z ω)⁻¹)ᵀ = (F.Mlam E z ω)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, FeedbackFrame.Mlam_transpose]

omit mΩ in
theorem dot_Ups (x y : Fin J → ℝ) :
    x ⬝ᵥ (F.Ups E z ω *ᵥ y) = (1 / (E.m : ℝ)) * ((F.Gmat E z ω *ᵥ x) ⬝ᵥ (F.Gmat E z ω *ᵥ y)) := by
  simp only [FeedbackFrame.Ups, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec]
  rw [dot_mulVec_eq x, Matrix.transpose_transpose]

omit mΩ in
theorem dot_rho (x : Fin J → ℝ) :
    x ⬝ᵥ F.rho E z ω
      = (1 / (E.m : ℝ)) * ((F.Gmat E z ω *ᵥ x) ⬝ᵥ (F.Kperp E z ω *ᵥ E.epsV ω)) := by
  simp only [FeedbackFrame.rho, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rw [dot_mulVec_eq x, Matrix.transpose_transpose]
  rfl

omit mΩ in
theorem MUM_mulVec (x : Fin J → ℝ) :
    ((F.Mlam E z ω)⁻¹ * F.Ups E z ω * (F.Mlam E z ω)⁻¹) *ᵥ x
      = (F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ x)) := by
  simp only [← Matrix.mulVec_mulVec]

omit mΩ in
theorem g_Kfb (zf : Ω → ℝ) :
    RobustPieces.g E (fun ω' => F.Kfb E (zf ω') ω') ω = E.fOV ω - F.Kfb E (zf ω) ω *ᵥ E.fV ω := by
  funext t; rfl

omit mΩ in
theorem g_Kperp (zf : Ω → ℝ) :
    RobustPieces.g E (fun ω' => F.Kperp E (zf ω') ω') ω = F.gPerp E (zf ω) ω := by
  funext t; rfl

omit mΩ in
/-- `y_O` does not depend on the forecast weights (stated for abstract kernels, so that no
unification of ridge kernels is attempted). -/
theorem sampleK_yO {T₁ T₂ : ℕ} (K₁ : Ω → Matrix (Fin E.m) (Fin T₁) ℝ)
    (K₂ : Ω → Matrix (Fin E.m) (Fin T₂) ℝ) : (E.sampleK K₁ ω).yO = (E.sampleK K₂ ω).yO := rfl

omit mΩ in
/-- `Δ'x = Λ̌M_Λ⁻¹G'x/T`. -/
theorem Delta_transpose_mulVec (x : Fin E.m → ℝ) :
    (F.Delta E z ω)ᵀ *ᵥ x = (1 / (E.T : ℝ)) • (((1 - F.Hperp E z ω) * F.Lam E ω)
      *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ ((F.Gmat E z ω)ᵀ *ᵥ x))) := by
  simp only [FeedbackFrame.Delta, FeedbackFrame.Lcheck, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Mlam_inv_transpose,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit mΩ in
theorem fhat_sub_yO {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ) :
    (E.sampleK K ω).fhat - (E.sampleK K ω).yO
      = -((RobustPieces.g E K ω - K ω *ᵥ (E.sampleK K ω).eIS) + (E.sampleK K ω).eO) := by
  funext t
  simp only [Sample.fhat, Sample.yIS, Sample.yO, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, RobustPieces.g, Sample.fs]
  have hK : (E.sampleK K ω).K = K ω := rfl
  rw [hK]
  ring

end FeedbackCltAux

/-! ## Exact identities (Steps 2 and 3 of the proof of Proposition G.2) -/

/-- **Pivot difference** (Step 2 of the proof of Proposition G.2), for any two forecast-weight
kernels `K₁`, `K₂` of one experiment: with `𝖯(K) = MSE_OOS − 𝓑̂ − σ_ε²(1 + 𝓛̂)`,
`e_K = g_K − Kε` and `MSE_OOS = E_OOS[η²] + 2E_OOS[eη] + 𝓑̂ − 2X₃ + ε'Aε`,
`𝖯(K₁) − 𝖯(K₂) = 2E_OOS[(e₁ − e₂)η] + ε'(A₁ − A₂)ε − σ_ε²(𝓛̂₁ − 𝓛̂₂) − 2(X₃(K₁) − X₃(K₂))`.
Pure algebra; `sigEps` is any real.
Used in Step 2 of the proof of Proposition G.2 and Steps 3 and 4 of the proof of
Proposition G.3. -/
theorem feedbackClt_pivot_diff (E : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
    (sigEps : ℝ) (ω : Ω) :
    (E.sampleK K₁ ω).mse - (E.sampleK K₁ ω).Bhat - sigEps * (1 + (E.sampleK K₁ ω).Lhat)
      - ((E.sampleK K₂ ω).mse - (E.sampleK K₂ ω).Bhat - sigEps * (1 + (E.sampleK K₂ ω).Lhat))
    = 2 * avgO (fun t => ((RobustPieces.g E K₁ ω t - (K₁ ω *ᵥ (E.sampleK K₁ ω).eIS) t)
          - (RobustPieces.g E K₂ ω t - (K₂ ω *ᵥ (E.sampleK K₂ ω).eIS) t))
          * (E.sampleK K₁ ω).eO t)
      + quadForm ((E.sampleK K₁ ω).A - (E.sampleK K₂ ω).A) (E.sampleK K₁ ω).eIS
      - sigEps * ((E.sampleK K₁ ω).Lhat - (E.sampleK K₂ ω).Lhat)
      - 2 * (feedbackX3 E K₁ ω - feedbackX3 E K₂ ω) := by
  have h1 := FeedbackCltAux.mse_sub_Bhat_eq E K₁ ω
  have h2 := FeedbackCltAux.mse_sub_Bhat_eq E K₂ ω
  have eO : (E.sampleK K₂ ω).eO = (E.sampleK K₁ ω).eO := rfl
  have eI : (E.sampleK K₂ ω).eIS = (E.sampleK K₁ ω).eIS := rfl
  rw [eO, eI] at h2
  rw [eI]
  have hq : quadForm ((E.sampleK K₁ ω).A - (E.sampleK K₂ ω).A) (E.sampleK K₁ ω).eIS
      = quadForm (E.sampleK K₁ ω).A (E.sampleK K₁ ω).eIS
        - quadForm (E.sampleK K₂ ω).A (E.sampleK K₁ ω).eIS := by
    simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
  have ha : avgO (fun t => ((RobustPieces.g E K₁ ω t - (K₁ ω *ᵥ (E.sampleK K₁ ω).eIS) t)
          - (RobustPieces.g E K₂ ω t - (K₂ ω *ᵥ (E.sampleK K₁ ω).eIS) t)) * (E.sampleK K₁ ω).eO t)
      = avgO (fun t => (RobustPieces.g E K₁ ω t - (K₁ ω *ᵥ (E.sampleK K₁ ω).eIS) t)
          * (E.sampleK K₁ ω).eO t)
        - avgO (fun t => (RobustPieces.g E K₂ ω t - (K₂ ω *ᵥ (E.sampleK K₁ ω).eIS) t)
          * (E.sampleK K₁ ω).eO t) := by
    simp only [avgO, ← sub_div, ← Finset.sum_sub_distrib, sub_mul]
  rw [hq, ha]
  linarith

/-- **Evaluation errors** (Step 2 of the proof of Proposition G.2):
`e − e_⊥ = −G M_Λ⁻¹(ψ_f + χ)`, with `e = g − Kε` for the ridge weights `K` on `S` and
`e_⊥ = g_⊥ − K_⊥ε`. Hypotheses: `z > 0`, `U'U = I` and `(I − UU')S_t = (I − UU')Z_t` for all
`t` (the signals differ from `Z_t` only along `U`), under which `K = K_⊥ + G M_Λ⁻¹ Λ̌'/T` with
`Λ̌ = (I − H_⊥)Λ` (partitioned ridge, Step 1 of the proof of Theorem G.2).
Used in the proofs of Propositions G.2 (Step 2) and G.3. -/
theorem feedbackClt_err_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    (RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω
        - F.Kfb E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
      - (RobustPieces.g E (fun ω' => F.Kperp E (z ω') ω') ω
        - F.Kperp E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
    = -(F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω))) := by
  rw [FeedbackCltAux.g_Kfb, FeedbackCltAux.g_Kperp,
    show (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω) = E.epsV ω from rfl,
    F.g_eq_gPerp_sub E (z ω) ω hU hS hz, F.Kfb_mulVec_eps E (z ω) ω hU hS hz,
    Matrix.mulVec_add, Matrix.mulVec_add]
  abel

/-- **Quadratic form** (Step 2 of the proof of Proposition G.2):
`ε'(A − A_⊥)ε = 2ϱ'M_Λ⁻¹χ + χ'M_Λ⁻¹ΥM_Λ⁻¹χ`. Hypotheses as in `feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 2) and G.3. -/
theorem feedbackClt_quad_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    quadForm ((E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).A
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).A)
        (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω)
    = 2 * (F.rho E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω))
      + F.chi E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
        *ᵥ F.chi E (z ω) ω) := by
  have hsub : ∀ (A B : Matrix (Fin E.T) (Fin E.T) ℝ) (v : Fin E.T → ℝ),
      quadForm (A - B) v = quadForm A v - quadForm B v := by
    intro A B v
    simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
  rw [hsub, FeedbackCltAux.quadForm_A, FeedbackCltAux.quadForm_A]
  show (1 / (E.m : ℝ)) * ((F.Kfb E (z ω) ω *ᵥ E.epsV ω) ⬝ᵥ (F.Kfb E (z ω) ω *ᵥ E.epsV ω))
      - (1 / (E.m : ℝ)) * ((F.Kperp E (z ω) ω *ᵥ E.epsV ω) ⬝ᵥ (F.Kperp E (z ω) ω *ᵥ E.epsV ω))
    = _
  rw [F.Kfb_mulVec_eps E (z ω) ω hU hS hz, FeedbackCltAux.MUM_mulVec,
    FeedbackFrame.Minv_dot F E (z ω) ω (F.chi E (z ω) ω),
    dotProduct_comm (F.rho E (z ω) ω), FeedbackCltAux.dot_rho, FeedbackCltAux.dot_Ups]
  simp only [dotProduct_add, add_dotProduct]
  rw [dotProduct_comm (F.Kperp E (z ω) ω *ᵥ E.epsV ω)
    (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω))]
  ring

/-- **`X₃` difference** (Step 2 of the proof of Proposition G.2):
`X₃ − X₃^⊥ = g_⊥'G M_Λ⁻¹χ/m − ψ_f'M_Λ⁻¹ϱ − ψ_f'M_Λ⁻¹ΥM_Λ⁻¹χ`.
Hypotheses as in `feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 2) and G.3. -/
theorem feedbackClt_X3_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    feedbackX3 E (fun ω' => F.Kfb E (z ω') ω') ω - feedbackX3 E (fun ω' => F.Kperp E (z ω') ω') ω
    = (F.gPerp E (z ω) ω ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω)))
          / E.m
      - F.psiF E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.rho E (z ω) ω)
      - F.psiF E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
        *ᵥ F.chi E (z ω) ω) := by
  have hX : ∀ K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ,
      feedbackX3 E K ω = (RobustPieces.g E K ω ⬝ᵥ (K ω *ᵥ E.epsV ω)) / E.m := fun K => rfl
  rw [hX, hX, FeedbackCltAux.g_Kfb, FeedbackCltAux.g_Kperp, F.g_eq_gPerp_sub E (z ω) ω hU hS hz]
  show ((F.gPerp E (z ω) ω - F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.psiF E (z ω) ω))
        ⬝ᵥ (F.Kfb E (z ω) ω *ᵥ E.epsV ω)) / E.m
      - (F.gPerp E (z ω) ω ⬝ᵥ (F.Kperp E (z ω) ω *ᵥ E.epsV ω)) / E.m = _
  rw [F.Kfb_mulVec_eps E (z ω) ω hU hS hz, FeedbackCltAux.MUM_mulVec,
    FeedbackFrame.Minv_dot F E (z ω) ω (F.psiF E (z ω) ω) (F.rho E (z ω) ω),
    FeedbackFrame.Minv_dot F E (z ω) ω (F.psiF E (z ω) ω), FeedbackCltAux.dot_rho,
    FeedbackCltAux.dot_Ups]
  simp only [sub_dotProduct, dotProduct_add]
  ring

/-- **`A` difference** (Steps 1 and 3 of the proof of Proposition G.2):
`A − A_⊥ = (K'Δ + Δ'K_⊥)/m` with `Δ = G M_Λ⁻¹ Λ̌'/T`, `Λ̌ = (I − H_⊥)Λ`; it has rank at most
`2J`. Its trace is `𝓛̂ − 𝓛̂_⊥`, and `tr(A²) − tr(A_⊥²)` follows (`σ_V²`). Hypotheses as in
`feedbackClt_err_diff`. -/
theorem feedbackClt_A_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).A
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).A
    = (1 / (E.m : ℝ)) • ((F.Kfb E (z ω) ω)ᵀ
          * ((1 / (E.T : ℝ)) • (F.Gmat E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹
            * ((1 - F.Hperp E (z ω) ω) * F.Lam E ω)ᵀ))
        + ((1 / (E.T : ℝ)) • (F.Gmat E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹
            * ((1 - F.Hperp E (z ω) ω) * F.Lam E ω)ᵀ))ᵀ * F.Kperp E (z ω) ω) := by
  have hK := F.Kfb_eq_Kperp_add_Delta E (z ω) ω hU hS hz
  show (1 / (E.m : ℝ)) • ((F.Kfb E (z ω) ω)ᵀ * F.Kfb E (z ω) ω)
      - (1 / (E.m : ℝ)) • ((F.Kperp E (z ω) ω)ᵀ * F.Kperp E (z ω) ω)
    = (1 / (E.m : ℝ)) • ((F.Kfb E (z ω) ω)ᵀ * F.Delta E (z ω) ω
      + (F.Delta E (z ω) ω)ᵀ * F.Kperp E (z ω) ω)
  rw [← smul_sub]
  congr 1
  have h2 : F.Kperp E (z ω) ω = F.Kfb E (z ω) ω - F.Delta E (z ω) ω := by rw [hK]; abel
  rw [h2]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- **`𝓑̂` difference** (Step 3 of the proof of Proposition G.2):
`𝓑̂ − 𝓑̂_⊥ = −2ψ_f'M_Λ⁻¹G'g_⊥/m + ψ_f'M_Λ⁻¹ΥM_Λ⁻¹ψ_f`. Hypotheses as in
`feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 3) and G.3. -/
theorem feedbackClt_Bhat_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Bhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Bhat
    = -2 * (F.psiF E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹
          *ᵥ ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω))) / E.m
      + F.psiF E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
        *ᵥ F.psiF E (z ω) ω) := by
  have hB : ∀ K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ,
      (E.sampleK K ω).Bhat = (RobustPieces.g E K ω ⬝ᵥ RobustPieces.g E K ω) / E.m := by
    intro K
    simp only [Sample.Bhat, avgO, dotProduct, sq]
    rfl
  rw [hB, hB, FeedbackCltAux.g_Kfb, FeedbackCltAux.g_Kperp, F.g_eq_gPerp_sub E (z ω) ω hU hS hz,
    FeedbackCltAux.MUM_mulVec, FeedbackFrame.Minv_dot F E (z ω) ω (F.psiF E (z ω) ω),
    FeedbackFrame.Minv_dot F E (z ω) ω (F.psiF E (z ω) ω), FeedbackCltAux.dot_Ups,
    FeedbackCltAux.dot_mulVec_eq ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.psiF E (z ω) ω)
      (F.Gmat E (z ω) ω)ᵀ, Matrix.transpose_transpose]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm (F.gPerp E (z ω) ω)
    (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.psiF E (z ω) ω))]
  ring

/-- **`E_OOS[f(f − f̂^s)]` difference** (Step 3 of the proof of Proposition G.2):
`f_O'(g − g_⊥)/m = −f_O'G M_Λ⁻¹ψ_f/m`. Hypotheses as in `feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 3) and G.3. -/
theorem feedbackClt_fGap_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    avgO (fun t => E.f (E.T + (t : ℕ)) ω * RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω t)
      - avgO (fun t => E.f (E.T + (t : ℕ)) ω
          * RobustPieces.g E (fun ω' => F.Kperp E (z ω') ω') ω t)
    = -((fun t : Fin E.m => E.f (E.T + (t : ℕ)) ω)
          ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.psiF E (z ω) ω))) / E.m := by
  rw [FeedbackCltAux.g_Kfb, FeedbackCltAux.g_Kperp, F.g_eq_gPerp_sub E (z ω) ω hU hS hz]
  simp only [avgO, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div, neg_div]
  ring

/-- **`K'g` and `G'g`** (Step 3 of the proof of Proposition G.2): with `g = f_O − K f_IS`,
`K'g = K_⊥'g_⊥ − K_⊥'G M_Λ⁻¹ψ_f + Λ̌ M_Λ⁻¹ G'g/T` and `G'g/m = G'g_⊥/m − ΥM_Λ⁻¹ψ_f`
(`σ_I = 2√T‖K'g‖/m`). Hypotheses as in `feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 3, `σ_I²`) and G.3. -/
theorem feedbackClt_Ktg_eq {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    (F.Kfb E (z ω) ω)ᵀ *ᵥ RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω
      = (F.Kperp E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω
        - (F.Kperp E (z ω) ω)ᵀ *ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.psiF E (z ω) ω))
        + (1 / (E.T : ℝ)) • (((1 - F.Hperp E (z ω) ω) * F.Lam E ω) *ᵥ ((F.Mlam E (z ω) ω)⁻¹
          *ᵥ ((F.Gmat E (z ω) ω)ᵀ *ᵥ RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω))) ∧
    (1 / (E.m : ℝ)) • ((F.Gmat E (z ω) ω)ᵀ *ᵥ RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω)
      = (1 / (E.m : ℝ)) • ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω)
        - F.Ups E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.psiF E (z ω) ω) := by
  rw [FeedbackCltAux.g_Kfb, F.g_eq_gPerp_sub E (z ω) ω hU hS hz]
  refine ⟨?_, ?_⟩
  · rw [F.Kfb_eq_Kperp_add_Delta E (z ω) ω hU hS hz, Matrix.transpose_add, Matrix.add_mulVec,
      FeedbackCltAux.Delta_transpose_mulVec, Matrix.mulVec_sub]
  · rw [Matrix.mulVec_sub, smul_sub]
    simp only [FeedbackFrame.Ups, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

/-- **`q̂_OOS` difference** (Step 3 of the proof of Proposition G.2): with `q̂ = K'(f̂ − y_O)`
(Lean `Experiment.qhat`), `q̂ − q̂_⊥ = K'G M_Λ⁻¹(ψ_f + χ) − Λ̌ M_Λ⁻¹ G'(e_⊥ + η)/T`,
`e_⊥ = g_⊥ − K_⊥ε`, `η` the evaluation innovations. Hypotheses as in `feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 3, `Qhat`) and G.3. -/
theorem feedbackClt_qhat_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    (F.Kfb E (z ω) ω)ᵀ *ᵥ ((E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO)
      - (F.Kperp E (z ω) ω)ᵀ *ᵥ ((E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).yO)
    = (F.Kfb E (z ω) ω)ᵀ *ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
          *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω)))
      - (1 / (E.T : ℝ)) • (((1 - F.Hperp E (z ω) ω) * F.Lam E ω) *ᵥ ((F.Mlam E (z ω) ω)⁻¹
          *ᵥ ((F.Gmat E (z ω) ω)ᵀ *ᵥ ((F.gPerp E (z ω) ω
            - F.Kperp E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
            + fun t : Fin E.m => E.eps (E.T + (t : ℕ) + 1) ω)))) := by
  have he := sub_eq_iff_eq_add.mp (feedbackClt_err_diff F E z ω hz hU hS)
  rw [FeedbackCltAux.g_Kperp] at he
  have hx : (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO
      = -((RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω
          - F.Kfb E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
        + fun t : Fin E.m => E.eps (E.T + (t : ℕ) + 1) ω) :=
    FeedbackCltAux.fhat_sub_yO E ω _
  have hx' : (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).yO
      = -((F.gPerp E (z ω) ω - F.Kperp E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
        + fun t : Fin E.m => E.eps (E.T + (t : ℕ) + 1) ω) :=
    FeedbackCltAux.fhat_sub_yO E ω _
  rw [hx, hx', he]
  have hKd : ∀ y : Fin E.m → ℝ, (F.Kfb E (z ω) ω)ᵀ *ᵥ y
      = (F.Kperp E (z ω) ω)ᵀ *ᵥ y + (F.Delta E (z ω) ω)ᵀ *ᵥ y := by
    intro y
    rw [F.Kfb_eq_Kperp_add_Delta E (z ω) ω hU hS hz, Matrix.transpose_add, Matrix.add_mulVec]
  set w := F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω))
  set x := F.gPerp E (z ω) ω - F.Kperp E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω)
  set η : Fin E.m → ℝ := fun t => E.eps (E.T + (t : ℕ) + 1) ω
  have e1 : -(-w + x + η) = w + -(x + η) := by abel
  rw [e1, Matrix.mulVec_add, hKd (-(x + η)), ← FeedbackCltAux.Delta_transpose_mulVec]
  simp only [Matrix.mulVec_neg]
  abel

/-- **`E_OOS[y f̂]` difference** (Step 3 of the proof of Proposition G.2):
`E_OOS[y f̂] − E_OOS[y f̂_⊥] = y_O'G M_Λ⁻¹(ψ_f + χ)/m` (`f̂ − f̂_⊥ = G M_Λ⁻¹(ψ_f + χ)`).
Hypotheses as in `feedbackClt_err_diff`.
Used in the proofs of Propositions G.2 (Step 3) and G.3. -/
theorem feedbackClt_yfhat_diff {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω)
    (z : Ω → ℝ) (ω : Ω) (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    avgO (fun t => (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO t
        * (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat t)
      - avgO (fun t => (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).yO t
        * (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat t)
    = ((E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO
        ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
          *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω)))) / E.m := by
  have he := feedbackClt_err_diff F E z ω hz hU hS
  have h1 : (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO
      = -((RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω
          - F.Kfb E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
        + fun t : Fin E.m => E.eps (E.T + (t : ℕ) + 1) ω) :=
    FeedbackCltAux.fhat_sub_yO E ω _
  have hy : (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).yO
      = (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO := FeedbackCltAux.sampleK_yO E ω _ _
  have h2 : (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).yO
      = -((RobustPieces.g E (fun ω' => F.Kperp E (z ω') ω') ω
          - F.Kperp E (z ω) ω *ᵥ (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω))
        + fun t : Fin E.m => E.eps (E.T + (t : ℕ) + 1) ω) :=
    FeedbackCltAux.fhat_sub_yO E ω _
  rw [hy] at h2
  have hdiff : (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
      - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat
      = F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω)) := by
    have h12 : (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat
        = ((E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
            - (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO)
          - ((E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat
            - (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO) := by abel
    rw [h12, h1, h2]
    rw [← neg_neg (F.Gmat E (z ω) ω *ᵥ _), ← he]
    abel
  calc avgO (fun t => (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO t
          * (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat t)
        - avgO (fun t => (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).yO t
          * (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat t)
      = ((E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).yO
          ⬝ᵥ ((E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).fhat
            - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).fhat)) / E.m := by
        rw [hy]
        simp only [avgO, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]
    _ = _ := by rw [hdiff]

namespace FeedbackCltAux

/-- `σ_V² = 2T tr(A²) ≤ 2(T‖A‖_op)𝓛̂`. -/
theorem sigV2_le (E : Experiment Ω) (ω : Ω) :
    E.sigV2 ω ≤ 2 * ((E.T : ℝ) * opNorm (E.sample ω).A) * (E.sample ω).Lhat := by
  have e : E.sigV2 ω = 2 * E.T * ((E.sample ω).A * (E.sample ω).A).trace := by
    simp only [Experiment.sigV2, Sample.A, Experiment.sample, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [e, Sample.trace_A_sq]
  have h1 := (E.sample ω).frob_le
  have hT : (0 : ℝ) ≤ E.T := Nat.cast_nonneg _
  nlinarith

theorem sigV2_nonneg (E : Experiment Ω) (ω : Ω) : 0 ≤ E.sigV2 ω := by
  have e : E.sigV2 ω = 2 * E.T * ((E.sample ω).A * (E.sample ω).A).trace := by
    simp only [Experiment.sigV2, Sample.A, Experiment.sample, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [e]
  have := (E.sample ω).trace_A_sq_nonneg
  positivity

/-- `σ_I² ≤ 4(T‖A‖_op)𝓑̂` (Step 3 of the proof of Proposition G.2). -/
theorem sigI2_le (E : Experiment Ω) (ω : Ω) :
    E.sigI2 ω ≤ 4 * ((E.T : ℝ) * opNorm (E.sample ω).A) * (E.sample ω).Bhat := by
  have hK := (E.sample ω).Kt_mulVec_le (E.gvec ω)
  have hB : (E.sample ω).Bhat = eucSq (E.gvec ω) / E.m := rfl
  have hg : eucSq (E.gvec ω) = E.gvec ω ⬝ᵥ E.gvec ω := by simp [eucSq, dotProduct, sq]
  have hKg : eucSq ((E.K ω)ᵀ *ᵥ E.gvec ω)
      = ((E.sample ω).Kᵀ *ᵥ E.gvec ω) ⬝ᵥ ((E.sample ω).Kᵀ *ᵥ E.gvec ω) := by
    simp [eucSq, dotProduct, sq]; rfl
  have hA0 := opNorm_nonneg (E.sample ω).A
  have hg0 : 0 ≤ E.gvec ω ⬝ᵥ E.gvec ω := dot_self_nonneg' _
  simp only [Experiment.sigI2]
  rw [hKg, hB, hg]
  rcases Nat.eq_zero_or_pos E.m with h0 | h0
  · simp only [h0, Nat.cast_zero, zero_pow two_ne_zero, div_zero, zero_mul, mul_zero, le_refl]
  · have hm : (0 : ℝ) < E.m := by exact_mod_cast h0
    have hT : (0 : ℝ) ≤ E.T := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 4 * (E.T : ℝ) * (((E.sample ω).Kᵀ *ᵥ E.gvec ω) ⬝ᵥ ((E.sample ω).Kᵀ *ᵥ E.gvec ω))
        ≤ 4 * E.T * (E.m * opNorm (E.sample ω).A * (E.gvec ω ⬝ᵥ E.gvec ω)) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 4 * (E.T * opNorm (E.sample ω).A) * ((E.gvec ω ⬝ᵥ E.gvec ω) / E.m) * (E.m : ℝ) ^ 2 := by
          field_simp

theorem sigI2_nonneg (E : Experiment Ω) (ω : Ω) : 0 ≤ E.sigI2 ω := by
  simp only [Experiment.sigI2, eucSq]
  have : (0 : ℝ) ≤ E.T := Nat.cast_nonneg _
  positivity

end FeedbackCltAux

namespace FeedbackCltTc

/-- `withK` twice is `withK` of the last weights (definitional). -/
theorem withK_withK (E : Experiment Ω) {K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ} :
    (E.withK K₁).withK K₂ = E.withK K₂ := rfl

theorem withK_T (E : Experiment Ω) {K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ} :
    (E.withK K).T = E.T := rfl

theorem withK_m (E : Experiment Ω) {K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ} :
    (E.withK K).m = E.m := rfl

theorem withK_sample_fO (E : Experiment Ω) {K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ} (ω : Ω) :
    ((E.withK K).sample ω).fO = (E.sample ω).fO := rfl

theorem withK_sample_yO (E : Experiment Ω) {K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ} (ω : Ω) :
    ((E.withK K).sample ω).yO = (E.sample ω).yO := rfl

theorem sample_withK (F : Experiment Ω) (K : Ω → Matrix (Fin F.m) (Fin F.T) ℝ) (ω : Ω) :
    (F.withK K).sample ω = F.sampleK K ω := rfl

theorem sampleK_yO (F : Experiment Ω) (K : Ω → Matrix (Fin F.m) (Fin F.T) ℝ) (ω : Ω) :
    (F.sampleK K ω).yO = fun t : Fin F.m => F.f (F.T + (t : ℕ)) ω + F.eps (F.T + (t : ℕ) + 1) ω :=
  rfl

theorem sample_fO' (F : Experiment Ω) (ω : Ω) :
    (F.sample ω).fO = fun t : Fin F.m => F.f (F.T + (t : ℕ)) ω := rfl

theorem sample_yO' (F : Experiment Ω) (ω : Ω) :
    (F.sample ω).yO = fun t : Fin F.m => F.f (F.T + (t : ℕ)) ω + F.eps (F.T + (t : ℕ) + 1) ω :=
  rfl


/-! ## Entrywise measurability of random matrices (toolkit)

`MeasMat m A`: every entry of the random matrix `A` is `m`-measurable. Closed under the matrix
operations used by the ridge objects (products, sums, scalar multiples by measurable scalars,
transposes, inverses), so the frame objects `K_⊥, H_⊥, Λ, M_Λ⁻¹, χ, ϱ, …` are measurable as soon
as the signals, the innovations and the penalty are. -/

section MeasMatSec

/-- Every entry of the random matrix `A` is `m`-measurable. -/
def MeasMat (m : MeasurableSpace Ω) {a b : ℕ} (A : Ω → Matrix (Fin a) (Fin b) ℝ) : Prop :=
  ∀ i j, Measurable[m] fun ω => A ω i j

/-- Every coordinate of the random vector `v` is `m`-measurable. -/
def MeasVec (m : MeasurableSpace Ω) {a : ℕ} (v : Ω → Fin a → ℝ) : Prop :=
  ∀ i, Measurable[m] fun ω => v ω i

variable {m : MeasurableSpace Ω} {a b c : ℕ}

theorem MeasMat.const (A : Matrix (Fin a) (Fin b) ℝ) : MeasMat m (fun _ => A) :=
  fun _ _ => measurable_const

theorem MeasMat.mul {A : Ω → Matrix (Fin a) (Fin b) ℝ} {B : Ω → Matrix (Fin b) (Fin c) ℝ}
    (hA : MeasMat m A) (hB : MeasMat m B) : MeasMat m (fun ω => A ω * B ω) := by
  letI := m
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hB k j)

theorem MeasMat.add {A B : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasMat m A)
    (hB : MeasMat m B) : MeasMat m (fun ω => A ω + B ω) := by
  letI := m
  intro i j
  simp only [Matrix.add_apply]
  exact (hA i j).add (hB i j)

theorem MeasMat.sub {A B : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasMat m A)
    (hB : MeasMat m B) : MeasMat m (fun ω => A ω - B ω) := by
  letI := m
  intro i j
  simp only [Matrix.sub_apply]
  exact (hA i j).sub (hB i j)

theorem MeasMat.smul {r : Ω → ℝ} (hr : Measurable[m] r) {A : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hA : MeasMat m A) : MeasMat m (fun ω => r ω • A ω) := by
  letI := m
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hr.mul (hA i j)

theorem MeasMat.transpose {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasMat m A) :
    MeasMat m (fun ω => (A ω)ᵀ) := fun i j => hA j i

theorem MeasMat.inv {A : Ω → Matrix (Fin a) (Fin a) ℝ} (hA : MeasMat m A) :
    MeasMat m (fun ω => (A ω)⁻¹) := by
  letI := m
  have hinv : Measurable (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹) := by
    have : (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹) = fun B => (B.det)⁻¹ • B.adjugate := by
      funext B; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have h : Measurable fun ω => (A ω)⁻¹ := hinv.comp (Measurable.of_eval_matrix _ hA)
  exact fun i j => h.eval_matrix

theorem MeasMat.mulVec {A : Ω → Matrix (Fin a) (Fin b) ℝ} {v : Ω → Fin b → ℝ}
    (hA : MeasMat m A) (hv : MeasVec m v) : MeasVec m (fun ω => A ω *ᵥ v ω) := by
  letI := m
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hv k)

theorem MeasVec.add {v w : Ω → Fin a → ℝ} (hv : MeasVec m v) (hw : MeasVec m w) :
    MeasVec m (fun ω => v ω + w ω) := by
  letI := m
  intro i
  exact (hv i).add (hw i)

theorem MeasVec.sub {v w : Ω → Fin a → ℝ} (hv : MeasVec m v) (hw : MeasVec m w) :
    MeasVec m (fun ω => v ω - w ω) := by
  letI := m
  intro i
  exact (hv i).sub (hw i)

theorem MeasVec.smul {r : Ω → ℝ} (hr : Measurable[m] r) {v : Ω → Fin a → ℝ}
    (hv : MeasVec m v) : MeasVec m (fun ω => r ω • v ω) := by
  letI := m
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact hr.mul (hv i)

theorem MeasVec.dot {v w : Ω → Fin a → ℝ} (hv : MeasVec m v) (hw : MeasVec m w) :
    Measurable[m] (fun ω => v ω ⬝ᵥ w ω) := by
  letI := m
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun k _ => (hv k).mul (hw k)

theorem MeasVec.vnorm {v : Ω → Fin a → ℝ} (hv : MeasVec m v) :
    Measurable[m] (fun ω => LimitsToLearning.vnorm (v ω)) := by
  letI := m
  exact (hv.dot hv).sqrt

theorem MeasMat.frob {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasMat m A) :
    Measurable[m] (fun ω => LimitsToLearning.frob (A ω)) := by
  letI := m
  simp only [LimitsToLearning.frob]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hA i j).pow_const 2).sqrt

theorem MeasMat.trace {A : Ω → Matrix (Fin a) (Fin a) ℝ} (hA : MeasMat m A) :
    Measurable[m] (fun ω => (A ω).trace) := by
  letI := m
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ fun i _ => hA i i

theorem MeasMat.mono {m' : MeasurableSpace Ω} (h : m ≤ m') {A : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hA : MeasMat m A) : MeasMat m' A := fun i j => (hA i j).mono h le_rfl

theorem MeasVec.mono {m' : MeasurableSpace Ω} (h : m ≤ m') {v : Ω → Fin a → ℝ}
    (hv : MeasVec m v) : MeasVec m' v := fun i => (hv i).mono h le_rfl

/-- The training signal matrix of measurable signals. -/
theorem MeasMat.sigTrain {P : ℕ} {Sg : Ω → ℕ → Fin P → ℝ} (T : ℕ)
    (h : ∀ t i, Measurable[m] fun ω => Sg ω t i) : MeasMat m (fun ω => sigTrain (Sg ω) T) :=
  fun i j => h i j

/-- The evaluation signal matrix of measurable signals. -/
theorem MeasMat.sigEval {P : ℕ} {Sg : Ω → ℕ → Fin P → ℝ} (T m' : ℕ)
    (h : ∀ t i, Measurable[m] fun ω => Sg ω t i) :
    MeasMat m (fun ω => LimitsToLearning.sigEval (Sg ω) T m') := fun i j => by
  simp only [LimitsToLearning.sigEval, Matrix.of_apply]; exact h _ j

/-- Ridge kernels of measurable signals at a measurable penalty are measurable. -/
theorem MeasMat.ridgeKernel {P : ℕ} {Sg : Ω → ℕ → Fin P → ℝ} {z : Ω → ℝ} (T m' : ℕ)
    (h : ∀ t i, Measurable[m] fun ω => Sg ω t i) (hz : Measurable[m] z) :
    MeasMat m (fun ω => LimitsToLearning.ridgeKernel (Sg ω) (z ω) T m') := by
  have hS := MeasMat.sigTrain (m := m) T h
  have hSO := MeasMat.sigEval (m := m) T m' h
  have hΨ : MeasMat m (fun ω => psiHat (LimitsToLearning.sigTrain (Sg ω) T)) := by
    exact (hS.transpose.mul hS).smul (measurable_const (a := (1 / (T : ℝ))))
  have hQ : MeasMat m (fun ω => ridgeResolvent (z ω) (psiHat (LimitsToLearning.sigTrain (Sg ω) T))) := by
    exact ((MeasMat.const (m := m) (1 : Matrix (Fin P) (Fin P) ℝ)).smul hz |>.add hΨ).inv
  exact ((hSO.mul hQ).mul hS.transpose).smul (measurable_const (a := (1 / (T : ℝ))))

end MeasMatSec

/-! ## The evaluation martingale (Lenglart's inequality)

Used in Steps 2 and 3 of the proof of Proposition G.2 and Steps 3 and 4 of the proof of
Proposition G.3. -/

section EvalMart

variable {P : Measure Ω}

/-- **Evaluation martingale** (Lenglart's inequality, as in the proofs of Propositions G.2 and
G.3): for weights `h_t` adapted to the
evaluation filtration (`h n t` is `𝒢_{T+t}`-measurable) with
`∑_t σ²_{T+t+1} h_t²/m² →_p 0`, `E_OOS[hη] = ∑_t h_t ε_{T+t+1}/m →_p 0` (Lenglart). -/
theorem evalMart_littleOP [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (C : ℕ → Ω → ℝ) (sigLow : ℝ) (hA : ∀ n, AssHetInnov P (E n) (C n) sigLow)
    (h : ∀ n, Fin (E n).m → Ω → ℝ)
    (hh : ∀ n (t : Fin (E n).m), Measurable[(E n).G ((E n).T + (t : ℕ))] (h n t))
    (hsum : LittleOP P (fun n ω => ∑ t : Fin (E n).m,
      (E n).sig2 ((E n).T + (t : ℕ) + 1) ω * h n t ω ^ 2 / ((E n).m : ℝ) ^ 2)) :
    LittleOP P (fun n ω =>
      (∑ t : Fin (E n).m, h n t ω * (E n).eps ((E n).T + (t : ℕ) + 1) ω) / (E n).m) := by
  classical
  have hGle : ∀ n t, (E n).G t ≤ mΩ := fun n t =>
    sup_le (hA n).H_le (iSup₂_le fun i _ => measurable_iff_comap_le.1 ((hA n).eps_meas i))
  obtain ⟨ξ, hξd⟩ : ∃ ξ : ℕ → ℕ → Ω → ℝ, ξ = fun n i ω => if hi : i < (E n).m then
      h n ⟨i, hi⟩ ω / (E n).m * (E n).eps ((E n).T + i + 1) ω else 0 := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → ℕ → Ω → ℝ, V = fun n i ω => if hi : i < (E n).m then
      (h n ⟨i, hi⟩ ω / (E n).m) ^ 2 * (E n).sig2 ((E n).T + i + 1) ω else 0 := ⟨_, rfl⟩
  have heps : ∀ n i, Measurable[(E n).G ((E n).T + (i + 1))] ((E n).eps ((E n).T + i + 1)) :=
    fun n i => (E n).measurable_eps_G (by omega) (by omega)
  have hhm : ∀ n i (hi : i < (E n).m),
      Measurable[(E n).G ((E n).T + i)] (fun ω => h n ⟨i, hi⟩ ω / (E n).m) :=
    fun n i hi => (hh n ⟨i, hi⟩).div_const _
  have hξ : ∀ n i, Measurable[(E n).G ((E n).T + (i + 1))] (ξ n i) := by
    intro n i
    rw [hξd]
    by_cases hi : i < (E n).m
    · simp only [dif_pos hi]
      exact ((hhm n i hi).mono ((E n).G_mono (by omega)) le_rfl).mul (heps n i)
    · simp only [dif_neg hi]
      exact measurable_const
  have hV : ∀ n i, Measurable[(E n).G ((E n).T + i)] (V n i) := by
    intro n i
    rw [hVd]
    by_cases hi : i < (E n).m
    · simp only [dif_pos hi]
      exact ((hhm n i hi).pow_const 2).mul ((hA n).sig2_meas ((E n).T + i))
    · simp only [dif_neg hi]
      exact measurable_const
  have hV0 : ∀ n i ω, 0 ≤ V n i ω := by
    intro n i ω
    rw [hVd]
    by_cases hi : i < (E n).m
    · simp only [dif_pos hi]
      exact mul_nonneg (sq_nonneg _) ((hA n).sig2_nonneg _ ω)
    · simp only [dif_neg hi]
      exact le_rfl
  have hξV : ∀ n i, CondLE P ((E n).G ((E n).T + i)) (fun ω => ξ n i ω ^ 2) (V n i) := by
    intro n i
    rw [hξd, hVd]
    by_cases hi : i < (E n).m
    · simp only [dif_pos hi]
      exact ((CondEq.mul_left (hGle n _) ((hA n).sig2_def ((E n).T + i))
        (((hA n).eps_meas _).pow_const 2)
        (((hA n).sig2_meas _).mono (hGle n _) le_rfl) ((hhm n i hi).pow_const 2)
        (fun ω => sq_nonneg _)).condLE).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl)
    · simp only [dif_neg hi]
      intro A _
      simp
  have hmds : ∀ n i, CondMeanZeroLoc P ((E n).G ((E n).T + i)) (ξ n i) (V n i) := by
    intro n i
    by_cases hi : i < (E n).m
    · have e1 : ξ n i = fun ω => h n ⟨i, hi⟩ ω / (E n).m * (E n).eps ((E n).T + i + 1) ω := by
        funext ω
        simp only [hξd, dif_pos hi]
      rw [e1]
      refine CondMeanZeroLoc.mul_of_condLE (hGle n _) ((hA n).mds ((E n).T + i))
        ((hA n).C_meas.mono ((E n).H_le_G _) le_rfl) (hhm n i hi) ((hA n).eps_meas _)
        (hV n i) ?_
      have := hξV n i
      rwa [e1] at this
    · have e1 : ξ n i = fun _ => 0 := by
        funext ω
        simp only [hξd, dif_neg hi]
      rw [e1]
      intro M A _
      exact ⟨integrableOn_zero, by simp⟩
  have hsumV : LittleOP P (fun n ω => ∑ i ∈ Finset.range (E n).m, V n i ω) := by
    have e : (fun n ω => ∑ i ∈ Finset.range (E n).m, V n i ω) = fun n ω => ∑ t : Fin (E n).m,
        (E n).sig2 ((E n).T + (t : ℕ) + 1) ω * h n t ω ^ 2 / ((E n).m : ℝ) ^ 2 := by
      funext n ω
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [hVd, dif_pos t.isLt, Fin.eta]
      ring
    rw [e]
    exact hsum
  have key := LittleOP.of_mds_qv (fun n i => (E n).G ((E n).T + i)) (fun n i => hGle n _)
    (fun n i => (E n).G_mono (by omega)) (fun n => (E n).m) hξ hV hV0 hξV hmds hsumV
  have e : (fun n ω => ∑ i ∈ Finset.range (E n).m, ξ n i ω) = fun n ω =>
      (∑ t : Fin (E n).m, h n t ω * (E n).eps ((E n).T + (t : ℕ) + 1) ω) / (E n).m := by
    funext n ω
    rw [Finset.sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hξd, dif_pos t.isLt, Fin.eta]
    ring
  rw [e] at key
  exact key

end EvalMart

/-! ## Deterministic bounds of the leading directions (one `ω`)

Step 3 of the proof of Proposition G.3. For a feedback frame `F` with `U'U = I`,
`(I − UU')S_t = (I − UU')Z_t` and `z > 0`, the exact identities above express the differences
between `K = F.Kfb` and `K_⊥ = F.Kperp` through `χ, ϱ, ψ_f, G, M_Λ, Υ`; the lemmas below bound
them with the operator-norm inputs
`‖Υ‖ ≤ υ`, `‖Λ‖ ≤ lam`, `‖G‖ ≤ gG`, `‖K_⊥‖ ≤ kp` and `‖M_Λ⁻¹‖ ≤ 1/z`. No constant depends on
`J` except through the displayed factor `J`. -/


section LeadingDet

/-- `|a − b − c| ≤ |a| + |b| + |c|`. -/
theorem abs_sub_sub_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  have h1 := abs_sub (a - b) c
  have h2 := abs_sub a b
  linarith

/-- `|a ⬝ᵥ (M *ᵥ b)| ≤ ‖a‖ c ‖b‖` for `‖M‖_op ≤ c`. -/
theorem abs_dot_mulVec_le {r k : ℕ} (a : Fin r → ℝ) {M : Matrix (Fin r) (Fin k) ℝ} {c : ℝ}
    (hM : OpBound M c) (b : Fin k → ℝ) : |a ⬝ᵥ (M *ᵥ b)| ≤ vnorm a * c * vnorm b := by
  calc |a ⬝ᵥ (M *ᵥ b)| ≤ vnorm a * vnorm (M *ᵥ b) := abs_dot_le _ _
    _ ≤ vnorm a * (c * vnorm b) := mul_le_mul_of_nonneg_left (hM.2 b) (vnorm_nonneg _)
    _ = vnorm a * c * vnorm b := by ring

/-- A vector with no coordinates has norm `0`. -/
theorem vnorm_fin_zero (v : Fin 0 → ℝ) : vnorm v = 0 := by
  simp [vnorm, dotProduct]

/-- `‖v‖ ≤ √J ‖v‖` for `v ∈ ℝ^J` (both sides vanish when `J = 0`). -/
theorem vnorm_le_sqrt_mul {J : ℕ} (v : Fin J → ℝ) : vnorm v ≤ Real.sqrt J * vnorm v := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simp [vnorm_fin_zero]
  · have h1 : (1 : ℝ) ≤ Real.sqrt J := by
      rw [Real.one_le_sqrt]; exact_mod_cast hJ
    nlinarith [vnorm_nonneg v]

variable {p J : ℕ} (F : FeedbackFrame Ω p J) (E : Experiment Ω) (z : Ω → ℝ) (ω : Ω)

/-- `‖ψ_f‖ ≤ ι` and `‖G'g_⊥‖/m ≤ ι` (definition `ι = ‖ψ_f‖ + ‖G'g_⊥‖/m`, before
Assumption 8). -/
theorem psiF_le_iota : vnorm (F.psiF E (z ω) ω) ≤ F.iota E (z ω) ω := by
  have : 0 ≤ vnorm ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω) / E.m :=
    div_nonneg (vnorm_nonneg _) (Nat.cast_nonneg _)
  simp only [FeedbackFrame.iota]; linarith

theorem Gg_le_iota :
    vnorm ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω) / E.m ≤ F.iota E (z ω) ω := by
  have := vnorm_nonneg (F.psiF E (z ω) ω)
  simp only [FeedbackFrame.iota]; linarith

theorem iota_nonneg : 0 ≤ F.iota E (z ω) ω :=
  (vnorm_nonneg _).trans (psiF_le_iota F E z ω)

/-- The quadratic-form term of the pivot (Step 2 of the proof of Proposition G.2):
`|2ϱ'M⁻¹χ + χ'M⁻¹ΥM⁻¹χ| ≤ 2z⁻¹‖ϱ‖‖χ‖ + υz⁻²‖χ‖²`. -/
theorem lead_quad_le (hz : 0 < z ω) {υ : ℝ} (hΥ : OpBound (F.Ups E (z ω) ω) υ) :
    |2 * (F.rho E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω))
      + F.chi E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
        *ᵥ F.chi E (z ω) ω)|
      ≤ 2 / z ω * vnorm (F.rho E (z ω) ω) * vnorm (F.chi E (z ω) ω)
        + υ / z ω ^ 2 * vnorm (F.chi E (z ω) ω) ^ 2 := by
  have hM := F.Mlam_inv_opBound E (z ω) ω hz
  have hMUM : OpBound ((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
      (1 / z ω * υ * (1 / z ω)) := (hM.mul hΥ).mul hM
  have h1 := abs_dot_mulVec_le (F.rho E (z ω) ω) hM (F.chi E (z ω) ω)
  have h2 := abs_dot_mulVec_le (F.chi E (z ω) ω) hMUM (F.chi E (z ω) ω)
  calc _ ≤ |2 * (F.rho E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω))|
        + |F.chi E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω
          * (F.Mlam E (z ω) ω)⁻¹) *ᵥ F.chi E (z ω) ω)| := abs_add_le _ _
    _ ≤ 2 * (vnorm (F.rho E (z ω) ω) * (1 / z ω) * vnorm (F.chi E (z ω) ω))
        + vnorm (F.chi E (z ω) ω) * (1 / z ω * υ * (1 / z ω)) * vnorm (F.chi E (z ω) ω) := by
        rw [abs_mul, abs_two]; gcongr
    _ = _ := by ring

/-- The `X₃` term of the pivot (Step 2 of the proof of Proposition G.2):
`|g_⊥'GM⁻¹χ/m − ψ_f'M⁻¹ϱ − ψ_f'M⁻¹ΥM⁻¹χ| ≤ ι(z⁻¹(‖χ‖ + ‖ϱ‖) + υz⁻²‖χ‖)`. -/
theorem lead_X3_le (hz : 0 < z ω) {υ : ℝ} (hΥ : OpBound (F.Ups E (z ω) ω) υ) :
    |(F.gPerp E (z ω) ω ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω)))
          / E.m
      - F.psiF E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.rho E (z ω) ω)
      - F.psiF E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
        *ᵥ F.chi E (z ω) ω)|
      ≤ F.iota E (z ω) ω * (1 / z ω * (vnorm (F.chi E (z ω) ω) + vnorm (F.rho E (z ω) ω))
        + υ / z ω ^ 2 * vnorm (F.chi E (z ω) ω)) := by
  have hM := F.Mlam_inv_opBound E (z ω) ω hz
  have hMUM : OpBound ((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
      (1 / z ω * υ * (1 / z ω)) := (hM.mul hΥ).mul hM
  have hυ : 0 ≤ υ := hΥ.1
  have hι := iota_nonneg F E z ω
  have hψ := psiF_le_iota F E z ω
  have hGg := Gg_le_iota F E z ω
  have e1 : F.gPerp E (z ω) ω ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω))
      = ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω) ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h1 : |(F.gPerp E (z ω) ω ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
      *ᵥ F.chi E (z ω) ω))) / E.m|
      ≤ F.iota E (z ω) ω * (1 / z ω) * vnorm (F.chi E (z ω) ω) := by
    rw [e1, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos E.m with hm | hm
    · have hm0 : (E.m : ℝ) = 0 := by exact_mod_cast hm
      rw [hm0, div_zero]
      exact mul_nonneg (mul_nonneg hι (by positivity)) (vnorm_nonneg _)
    · have hm' : (0 : ℝ) < E.m := by exact_mod_cast hm
      rw [div_le_iff₀ hm']
      have h := abs_dot_mulVec_le ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω) hM
        (F.chi E (z ω) ω)
      have hGg' : vnorm ((F.Gmat E (z ω) ω)ᵀ *ᵥ F.gPerp E (z ω) ω) ≤ F.iota E (z ω) ω * E.m := by
        rwa [div_le_iff₀ hm'] at hGg
      exact h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hGg' (by positivity)) (vnorm_nonneg _)) (by ring))
  have h2 := abs_dot_mulVec_le (F.psiF E (z ω) ω) hM (F.rho E (z ω) ω)
  have h3 := abs_dot_mulVec_le (F.psiF E (z ω) ω) hMUM (F.chi E (z ω) ω)
  have hχ := vnorm_nonneg (F.chi E (z ω) ω)
  have hρ := vnorm_nonneg (F.rho E (z ω) ω)
  have hz' : 0 ≤ 1 / z ω := by positivity
  have h2' := h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψ hz') hρ)
  have h3' := h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψ
    (by positivity)) hχ)
  refine (abs_sub_sub_le _ _ _).trans ?_
  refine (add_le_add (add_le_add h1 h2') h3').trans (le_of_eq ?_)
  ring

/-- `L̂ − L̂_⊥ = (1/m) tr(K'K − K_⊥'K_⊥)` (`sum_mul_w_sub` with `d = 1`). -/
theorem lead_Lhat_eq :
    (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Lhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Lhat
      = F.trDiff E (z ω) ω (fun _ => 1) := by
  have h := F.sum_mul_w_sub E (z ω) ω (fun _ => 1)
  simp only [one_mul] at h
  rw [← h, Sample.Lhat_eq, Sample.Lhat_eq, ← Finset.sum_sub_distrib]
  rfl

/-- `|L̂ − L̂_⊥| ≤ J(2 lam gG kp/(zmT) + lam²gG²/(z²mT²))` (Steps 1 and 3 of the proof of
Proposition G.2). -/
theorem lead_Lhat_le (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω)
    {lam gG kp : ℝ} (hΛ : OpBound (F.Lam E ω) lam) (hG : OpBound (F.Gmat E (z ω) ω) gG)
    (hK : OpBound (F.Kperp E (z ω) ω) kp) :
    |(E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Lhat
        - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Lhat|
      ≤ J * (2 * lam * gG * kp / (z ω * E.m * E.T)
        + lam ^ 2 * gG ^ 2 / (z ω ^ 2 * E.m * E.T ^ 2)) := by
  rw [lead_Lhat_eq]
  have := F.abs_trDiff_le E (z ω) ω hU hS hz hΛ hG hK (fun _ => 1) (dmax := 1) (fun _ => by simp)
  simpa using this

set_option maxHeartbeats 1000000 in
/-- **The pivot, leading directions** (Step 2 of the proof of Proposition G.2, Step 3 of the
proof of Proposition G.3): with
`v̄ = M_Λ⁻¹(ψ_f + χ)`,
`|𝖯(K) − 𝖯(K_⊥) + 2E_OOS[(Gv̄)η]| ≤ (2z⁻¹‖ϱ‖‖χ‖ + υz⁻²‖χ‖²) + |σ_ε²|·|L̂ − L̂_⊥|
  + 2ι(z⁻¹(‖χ‖ + ‖ϱ‖) + υz⁻²‖χ‖)`; the martingale term `E_OOS[(Gv̄)η]` is kept. -/
theorem lead_pivot_le (hz : 0 < z ω) (hU : F.Uᵀ * F.U = 1)
    (hS : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (sigEps : ℝ)
    {υ : ℝ} (hΥ : OpBound (F.Ups E (z ω) ω) υ) :
    |(E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).mse
          - (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Bhat
          - sigEps * (1 + (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Lhat)
        - ((E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).mse
          - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Bhat
          - sigEps * (1 + (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Lhat))
        - 2 * avgO (fun t => -(F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
            *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω))) t * E.eps (E.T + (t : ℕ) + 1) ω)|
      ≤ (2 / z ω * vnorm (F.rho E (z ω) ω) * vnorm (F.chi E (z ω) ω)
          + υ / z ω ^ 2 * vnorm (F.chi E (z ω) ω) ^ 2)
        + |sigEps| * |(E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Lhat
            - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Lhat|
        + 2 * (F.iota E (z ω) ω * (1 / z ω * (vnorm (F.chi E (z ω) ω)
          + vnorm (F.rho E (z ω) ω)) + υ / z ω ^ 2 * vnorm (F.chi E (z ω) ω))) := by
  have hpd := feedbackClt_pivot_diff E (fun ω' => F.Kfb E (z ω') ω')
    (fun ω' => F.Kperp E (z ω') ω') sigEps ω
  have heIS : ∀ K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ,
      (E.sampleK K ω).eIS = fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω := fun _ => rfl
  have heO : ∀ K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ,
      (E.sampleK K ω).eO = fun t : Fin E.m => E.eps (E.T + (t : ℕ) + 1) ω := fun _ => rfl
  simp only [heIS, heO] at hpd
  have he := feedbackClt_err_diff F E z ω hz hU hS
  have hav : avgO (fun t => ((RobustPieces.g E (fun ω' => F.Kfb E (z ω') ω') ω t
        - (F.Kfb E (z ω) ω *ᵥ fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω) t)
        - (RobustPieces.g E (fun ω' => F.Kperp E (z ω') ω') ω t
        - (F.Kperp E (z ω) ω *ᵥ fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω) t))
          * E.eps (E.T + (t : ℕ) + 1) ω)
      = avgO (fun t => -(F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
            *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω))) t * E.eps (E.T + (t : ℕ) + 1) ω) := by
    congr 1
    funext t
    have := congrFun he t
    simp only [Pi.sub_apply, Pi.neg_apply] at this
    rw [this]
  rw [hav, feedbackClt_quad_diff F E z ω hz hU hS, feedbackClt_X3_diff F E z ω hz hU hS] at hpd
  rw [hpd]
  have h1 := lead_quad_le F E z ω hz hΥ
  have h2 := lead_X3_le F E z ω hz hΥ
  set Lq := 2 * (F.rho E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.chi E (z ω) ω))
        + F.chi E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω
          * (F.Mlam E (z ω) ω)⁻¹) *ᵥ F.chi E (z ω) ω)
  set X := (F.gPerp E (z ω) ω ⬝ᵥ (F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
          *ᵥ F.chi E (z ω) ω))) / E.m
      - F.psiF E (z ω) ω ⬝ᵥ ((F.Mlam E (z ω) ω)⁻¹ *ᵥ F.rho E (z ω) ω)
      - F.psiF E (z ω) ω ⬝ᵥ (((F.Mlam E (z ω) ω)⁻¹ * F.Ups E (z ω) ω * (F.Mlam E (z ω) ω)⁻¹)
        *ᵥ F.chi E (z ω) ω)
  set L := (E.sampleK (fun ω' => F.Kfb E (z ω') ω') ω).Lhat
      - (E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Lhat
  set A := avgO (fun t => -(F.Gmat E (z ω) ω *ᵥ ((F.Mlam E (z ω) ω)⁻¹
            *ᵥ (F.psiF E (z ω) ω + F.chi E (z ω) ω))) t * E.eps (E.T + (t : ℕ) + 1) ω)
  have e : 2 * A + Lq - sigEps * L - 2 * X - 2 * A = Lq - sigEps * L - 2 * X := by ring
  rw [e]
  calc |Lq - sigEps * L - 2 * X| ≤ |Lq| + |sigEps * L| + |2 * X| :=
        abs_sub_sub_le _ _ _
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_two]
        gcongr

end LeadingDet

/-! ## Deterministic bounds of the discarded directions (one `ω`)

Step 4 of the proof of Proposition G.3: Lemma G.2 with `(S, S_O)` the actual signals and
`(S♮, S♮_O)` those of `S^J`, for two kernel functions whose values at `ω` are the two ridge
kernels. -/

section DiscardedDet

/-- `‖I‖_op ≤ 1` for the diagonal matrix with unit entries. -/
theorem opBound_diagonal_one {n : ℕ} : OpBound (Matrix.diagonal fun _ : Fin n => (1 : ℝ)) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  simp [Matrix.diagonal_one]

/-- The evaluation-error difference of two kernels: `e₁ − e₂ = −(K₁ − K₂)y` with
`y = f + ε` the training outcomes (Step 4 of the proof of Proposition G.3: `e − e^J = −δy`). -/
theorem err_sub_eq (E : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω)
    (t : Fin E.m) :
    (RobustPieces.g E K₁ ω t - (K₁ ω *ᵥ (E.sampleK K₁ ω).eIS) t)
        - (RobustPieces.g E K₂ ω t - (K₂ ω *ᵥ (E.sampleK K₂ ω).eIS) t)
      = -((K₁ ω - K₂ ω) *ᵥ (E.sampleK K₁ ω).yIS) t := by
  simp only [RobustPieces.g, Sample.fs, Sample.yIS, Experiment.sampleK, Matrix.sub_mulVec,
    Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

/-- The quadratic-form difference: `ε'(A₁ − A₂)ε = ε'(K₁'K₁ − K₂'K₂)ε/m`. -/
theorem quad_sub_eq (E : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    quadForm ((E.sampleK K₁ ω).A - (E.sampleK K₂ ω).A) (E.sampleK K₁ ω).eIS
      = (E.sampleK K₁ ω).eIS ⬝ᵥ (((K₁ ω)ᵀ * K₁ ω - (K₂ ω)ᵀ * K₂ ω) *ᵥ (E.sampleK K₁ ω).eIS)
        / E.m := by
  simp only [quadForm, Sample.A, Experiment.sampleK, ← smul_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- The `L̂` difference: `L̂₁ − L̂₂ = tr(I(K₁'K₁ − K₂'K₂))/m`. -/
theorem Lhat_sub_eq (E : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.sampleK K₁ ω).Lhat - (E.sampleK K₂ ω).Lhat
      = (Matrix.diagonal (fun _ => (1 : ℝ))
          * ((K₁ ω)ᵀ * K₁ ω - (K₂ ω)ᵀ * K₂ ω)).trace / E.m := by
  simp only [Sample.Lhat, Sample.A, Experiment.sampleK, Matrix.diagonal_one, Matrix.one_mul,
    ← smul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  ring

/-- The `X₃` difference: `X₃(K₁) − X₃(K₂) = (g₁'K₁ε − g₂'K₂ε)/m`, `g_i = f_O − K_i f`. -/
theorem X3_sub_eq (E : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    feedbackX3 E K₁ ω - feedbackX3 E K₂ ω
      = ((E.fOV ω - K₁ ω *ᵥ E.fV ω) ⬝ᵥ (K₁ ω *ᵥ E.epsV ω)
        - (E.fOV ω - K₂ ω *ᵥ E.fV ω) ⬝ᵥ (K₂ ω *ᵥ E.epsV ω)) / E.m := by
  simp only [feedbackX3]
  rw [sub_div]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The pivot, discarded directions** (Step 4 of the proof of Proposition G.3): for kernels
`K₁ = K`, `K₂ = K♮` that
are ridge kernels at `ω` with the same `z > 0`, `δ = K − K♮` and `c = ‖δ‖_F`,
`|𝖯(K) − 𝖯(K♮) + 2E_OOS[(δy)η]| ≤ c‖ε‖(‖Kε‖ + ‖K♮ε‖)/m + |σ_ε²| c(‖K‖_F + ‖K♮‖_F)/m
  + 2c(‖g♮‖‖ε‖ + ‖f‖‖Kε‖)/m`; the martingale term `E_OOS[(δy)η]` is kept. -/
theorem disc_pivot_le (E : Experiment Ω) {P : ℕ} (Sg Sn : ℕ → Fin P → ℝ) {z : ℝ} (hz : 0 < z)
    {α αn β : ℝ} (hα : OpBound (sigTrain Sg E.T) (α * Real.sqrt E.T))
    (hαn : OpBound (sigTrain Sn E.T) (αn * Real.sqrt E.T))
    (hβ : OpBound (sigEval Sn E.T E.m) (β * Real.sqrt E.m))
    (K₁ K₂ : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω)
    (h₁ : K₁ ω = ridgeKernel Sg z E.T E.m) (h₂ : K₂ ω = ridgeKernel Sn z E.T E.m)
    (sigEps : ℝ) :
    |(E.sampleK K₁ ω).mse - (E.sampleK K₁ ω).Bhat - sigEps * (1 + (E.sampleK K₁ ω).Lhat)
        - ((E.sampleK K₂ ω).mse - (E.sampleK K₂ ω).Bhat - sigEps * (1 + (E.sampleK K₂ ω).Lhat))
        - 2 * avgO (fun t => -((K₁ ω - K₂ ω) *ᵥ (E.sampleK K₁ ω).yIS) t
            * E.eps (E.T + (t : ℕ) + 1) ω)|
      ≤ frob (K₁ ω - K₂ ω) * vnorm (E.epsV ω)
            * (vnorm (K₁ ω *ᵥ E.epsV ω) + vnorm (K₂ ω *ᵥ E.epsV ω)) / E.m
        + |sigEps| * (frob (K₁ ω - K₂ ω) * (frob (K₁ ω) + frob (K₂ ω)) / E.m)
        + 2 * (frob (K₁ ω - K₂ ω) * (vnorm (E.fOV ω - K₂ ω *ᵥ E.fV ω) * vnorm (E.epsV ω)
            + vnorm (E.fV ω) * vnorm (K₁ ω *ᵥ E.epsV ω)) / E.m) := by
  have hpert := paper_lem_feedback_perturbation (sigTrain Sg E.T) (sigTrain Sn E.T)
    (sigEval Sg E.T E.m) (sigEval Sn E.T E.m) hz hα hαn hβ
  have e1 : (1 / (E.T : ℝ)) • (sigEval Sg E.T E.m * ridgeResolvent z (psiHat (sigTrain Sg E.T))
      * (sigTrain Sg E.T)ᵀ) = K₁ ω := h₁.symm
  have e2 : (1 / (E.T : ℝ)) • (sigEval Sn E.T E.m * ridgeResolvent z (psiHat (sigTrain Sn E.T))
      * (sigTrain Sn E.T)ᵀ) = K₂ ω := h₂.symm
  rw [e1, e2] at hpert
  obtain ⟨-, p2, p3, p4⟩ := hpert
  have hδ : OpBound (K₁ ω - K₂ ω) (frob (K₁ ω - K₂ ω)) := opBound_frob _
  have q2 := p2 (fun _ => 1) 1 opBound_diagonal_one
  have q3 := p3 _ hδ (E.epsV ω)
  have q4 := p4 _ hδ (E.epsV ω) (E.fV ω) (E.fOV ω)
  rw [feedbackClt_pivot_diff E K₁ K₂ sigEps ω]
  have hav : avgO (fun t => ((RobustPieces.g E K₁ ω t - (K₁ ω *ᵥ (E.sampleK K₁ ω).eIS) t)
        - (RobustPieces.g E K₂ ω t - (K₂ ω *ᵥ (E.sampleK K₂ ω).eIS) t))
          * (E.sampleK K₁ ω).eO t)
      = avgO (fun t => -((K₁ ω - K₂ ω) *ᵥ (E.sampleK K₁ ω).yIS) t
            * E.eps (E.T + (t : ℕ) + 1) ω) := by
    unfold avgO
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    beta_reduce
    rw [err_sub_eq]
    rfl
  rw [hav, quad_sub_eq, Lhat_sub_eq, X3_sub_eq]
  have hm : (0 : ℝ) ≤ E.m := Nat.cast_nonneg _
  set A := avgO (fun t => -((K₁ ω - K₂ ω) *ᵥ (E.sampleK K₁ ω).yIS) t
            * E.eps (E.T + (t : ℕ) + 1) ω)
  set Q := (E.sampleK K₁ ω).eIS ⬝ᵥ (((K₁ ω)ᵀ * K₁ ω - (K₂ ω)ᵀ * K₂ ω)
    *ᵥ (E.sampleK K₁ ω).eIS)
  set L := (Matrix.diagonal (fun _ => (1 : ℝ)) * ((K₁ ω)ᵀ * K₁ ω - (K₂ ω)ᵀ * K₂ ω)).trace
  set X := (E.fOV ω - K₁ ω *ᵥ E.fV ω) ⬝ᵥ (K₁ ω *ᵥ E.epsV ω)
        - (E.fOV ω - K₂ ω *ᵥ E.fV ω) ⬝ᵥ (K₂ ω *ᵥ E.epsV ω)
  have hQ : |Q| ≤ frob (K₁ ω - K₂ ω) * vnorm (E.epsV ω)
      * (vnorm (K₁ ω *ᵥ E.epsV ω) + vnorm (K₂ ω *ᵥ E.epsV ω)) := q3
  have hL : |L| ≤ frob (K₁ ω - K₂ ω) * (frob (K₁ ω) + frob (K₂ ω)) := by
    rw [one_mul] at q2; exact q2
  have hX : |X| ≤ frob (K₁ ω - K₂ ω) * (vnorm (E.fOV ω - K₂ ω *ᵥ E.fV ω) * vnorm (E.epsV ω)
      + vnorm (E.fV ω) * vnorm (K₁ ω *ᵥ E.epsV ω)) := q4
  have e : 2 * A + Q / E.m - sigEps * (L / E.m) - 2 * (X / E.m) - 2 * A
      = Q / E.m - sigEps * (L / E.m) - 2 * (X / E.m) := by ring
  rw [e]
  calc |Q / E.m - sigEps * (L / E.m) - 2 * (X / E.m)|
      ≤ |Q / E.m| + |sigEps * (L / E.m)| + |2 * (X / E.m)| :=
        abs_sub_sub_le _ _ _
    _ = |Q| / E.m + |sigEps| * (|L| / E.m) + 2 * (|X| / E.m) := by
        rw [abs_div, abs_mul, abs_mul, abs_div, abs_div, abs_two, Nat.abs_cast]
    _ ≤ _ := by gcongr

end DiscardedDet

/-! ## Operator-norm helpers for frames (Step 1 of the proof of Proposition G.3) -/

section FrameNorms

/-- `‖Uv‖ = ‖v‖` for `U'U = I`. -/
theorem vnorm_mulVec_orth {P J : ℕ} {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin J → ℝ) : vnorm (U *ᵥ v) = vnorm v := by
  have h : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  rw [vnorm, vnorm, h]

/-- The coordinates `U'S_t` of a training signal matrix: `‖SU‖_op ≤ ‖S‖_op` for `U'U = I`. -/
theorem opBound_sigTrain_coord {P J : ℕ} {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1)
    {Sg : ℕ → Fin P → ℝ} {T : ℕ} {c : ℝ} (h : OpBound (sigTrain Sg T) c) :
    OpBound (sigTrain (fun t => Uᵀ *ᵥ Sg t) T) c := by
  refine ⟨h.1, fun v => ?_⟩
  have e : sigTrain (fun t => Uᵀ *ᵥ Sg t) T *ᵥ v = sigTrain Sg T *ᵥ (U *ᵥ v) := by
    funext t
    simp only [sigTrain, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← vnorm_mulVec_orth hU v]
  exact h.2 _

/-- The same for an evaluation signal matrix. -/
theorem opBound_sigEval_coord {P J : ℕ} {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1)
    {Sg : ℕ → Fin P → ℝ} {T m : ℕ} {c : ℝ} (h : OpBound (sigEval Sg T m) c) :
    OpBound (sigEval (fun t => Uᵀ *ᵥ Sg t) T m) c := by
  refine ⟨h.1, fun v => ?_⟩
  have e : sigEval (fun t => Uᵀ *ᵥ Sg t) T m *ᵥ v = sigEval Sg T m *ᵥ (U *ᵥ v) := by
    funext t
    simp only [sigEval, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← vnorm_mulVec_orth hU v]
  exact h.2 _

/-- `‖(I − UU')v‖ ≤ ‖v‖` for `U'U = I`. -/
theorem vnorm_proj_le {P J : ℕ} {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin P → ℝ) : vnorm ((1 - U * Uᵀ) *ᵥ v) ≤ vnorm v := by
  have hsym : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hUU : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hidem : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hUU]
    abel
  have h1 : ((1 - U * Uᵀ) *ᵥ v) ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) = v ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, Matrix.mulVec_mulVec, hidem,
      dotProduct_comm]
  have h2 : v ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) = v ⬝ᵥ v - (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [vnorm, vnorm]
  apply Real.sqrt_le_sqrt
  rw [h1, h2]
  linarith [dot_self_nonneg' (Uᵀ *ᵥ v)]

/-- A training signal matrix projected off `U`: `‖S(I − UU')‖_op ≤ ‖S‖_op`. -/
theorem opBound_sigEval_proj {P J : ℕ} {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1)
    {Sg : ℕ → Fin P → ℝ} {T m : ℕ} {c : ℝ} (h : OpBound (sigEval Sg T m) c) :
    OpBound (sigEval (fun t => (1 - U * Uᵀ) *ᵥ Sg t) T m) c := by
  have hsym : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine ⟨h.1, fun v => ?_⟩
  have e : sigEval (fun t => (1 - U * Uᵀ) *ᵥ Sg t) T m *ᵥ v
      = sigEval Sg T m *ᵥ ((1 - U * Uᵀ) *ᵥ v) := by
    funext t
    have := congrFun (show sigEval (fun t => (1 - U * Uᵀ)ᵀ *ᵥ Sg t) T m *ᵥ v
        = sigEval Sg T m *ᵥ ((1 - U * Uᵀ) *ᵥ v) by
      funext t
      simp only [sigEval, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum,
        Finset.sum_mul, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring) t
    rwa [hsym] at this
  rw [e]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (vnorm_proj_le hU v) h.1)

end FrameNorms

/-! ## Ridge-kernel helpers (adaptedness, operator norms) -/

section RidgeHelpers

/-- **Rows of a ridge forecast are adapted** (Step 2 of the proof of Proposition G.2; Step 4 of
the proof of Proposition G.3: "the rows of `δ` are adapted"): if the signals are adapted (`S_s`
is `G_s`-measurable), the penalty is `G_0`-measurable and `y` is `G_T`-measurable, then
`(K y)_t` is `G_{T+t}`-measurable for the ridge kernel `K` of the signals. -/
theorem ridgeKernel_mulVec_meas {G : ℕ → MeasurableSpace Ω} (hGmono : Monotone G) {P : ℕ}
    {Sg : Ω → ℕ → Fin P → ℝ} (hS : ∀ s i, Measurable[G s] fun ω => Sg ω s i)
    {z : Ω → ℝ} (hz : Measurable[G 0] z) (T m : ℕ) {y : Ω → Fin T → ℝ} (hy : MeasVec (G T) y)
    (t : Fin m) :
    Measurable[G (T + (t : ℕ))] fun ω => (ridgeKernel (Sg ω) (z ω) T m *ᵥ y ω) t := by
  have hST : MeasMat (G T) (fun ω => sigTrain (Sg ω) T) := fun s i => by
    simp only [sigTrain, Matrix.of_apply]
    exact (hS s i).mono (hGmono s.isLt.le) le_rfl
  have hzT : Measurable[G T] z := hz.mono (hGmono (Nat.zero_le T)) le_rfl
  have hQ : MeasMat (G T)
      (fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T))) :=
    ((MeasMat.const (1 : Matrix (Fin P) (Fin P) ℝ)).smul hzT |>.add
      ((hST.transpose.mul hST).smul (measurable_const (a := (1 / (T : ℝ)))))).inv
  have hw : MeasVec (G T) (fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T))
      *ᵥ ((sigTrain (Sg ω) T)ᵀ *ᵥ y ω)) := hQ.mulVec (hST.transpose.mulVec hy)
  have e : ∀ ω, (ridgeKernel (Sg ω) (z ω) T m *ᵥ y ω) t = (1 / (T : ℝ)) * ∑ i,
      Sg ω (T + (t : ℕ)) i * (ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T))
        *ᵥ ((sigTrain (Sg ω) T)ᵀ *ᵥ y ω)) i := by
    intro ω
    simp only [ridgeKernel, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply,
      smul_eq_mul]
    rfl
  have hle : G T ≤ G (T + (t : ℕ)) := hGmono (Nat.le_add_right _ _)
  rw [show (fun ω => (ridgeKernel (Sg ω) (z ω) T m *ᵥ y ω) t) = fun ω => (1 / (T : ℝ)) * ∑ i,
      Sg ω (T + (t : ℕ)) i * (ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T))
        *ᵥ ((sigTrain (Sg ω) T)ᵀ *ᵥ y ω)) i from funext e]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum (f := fun i ω => Sg ω (T + (t : ℕ)) i
      * (ridgeResolvent (z ω) (psiHat (sigTrain (Sg ω) T)) *ᵥ ((sigTrain (Sg ω) T)ᵀ *ᵥ y ω)) i)
    Finset.univ fun i _ => (hS (T + (t : ℕ)) i).mul ((hw i).mono hle le_rfl)

/-- `‖K‖_op² = m‖A‖_op`: an operator bound `a` on `A = K'K/m` gives `‖K‖_op ≤ √(m a)`. -/
theorem opBound_of_A {m T : ℕ} {K : Matrix (Fin m) (Fin T) ℝ} {a : ℝ}
    (hA : OpBound ((1 / (m : ℝ)) • (Kᵀ * K)) a) : OpBound K (Real.sqrt (m * a)) := by
  refine OpBound.of_sq (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hA.1)]
  have h1 : (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = m * (v ⬝ᵥ (((1 / (m : ℝ)) • (Kᵀ * K)) *ᵥ v)) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp [dotProduct]
    · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hm',
        one_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v (Kᵀ) (K *ᵥ v),
        Matrix.vecMul_transpose]
  rw [h1]
  have h2 := abs_dot_mulVec_le v hA v
  have h3 : v ⬝ᵥ (((1 / (m : ℝ)) • (Kᵀ * K)) *ᵥ v) ≤ a * (v ⬝ᵥ v) := by
    have := (le_abs_self _).trans h2
    rw [mul_comm (vnorm v) a, mul_assoc, ← sq, vnorm_sq] at this
    exact this
  calc (m : ℝ) * (v ⬝ᵥ (((1 / (m : ℝ)) • (Kᵀ * K)) *ᵥ v)) ≤ m * (a * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = m * a * (v ⬝ᵥ v) := by ring

end RidgeHelpers

section GenericHelpers

variable {P : Measure Ω}

/-- `E_OOS[η²] = O_p(1)` when `σ²_{t+1} ≡ σ_ε²` (conditional Markov given `𝓗`). -/
theorem evalNoise_bigOP [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {C : ℕ → Ω → ℝ}
    {sigLow sigEps : ℝ} (hA : ∀ n, AssHetInnov P (E n) (C n) sigLow)
    (hsig : ∀ n t ω, (E n).sig2 (t + 1) ω = sigEps) :
    BigOP P (fun n ω => (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2)
      / (E n).m) := by
  refine BigOP.of_condLE (m := fun n => (E n).H) (fun n => (hA n).H_le)
    (U := fun _ _ => |sigEps|)
    (fun n => (Finset.measurable_sum _ fun t _ => ((hA n).eps_meas _).pow_const 2).div_const _)
    (fun n ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    (fun n => measurable_const) (fun n => ?_) (BigOP.const' |sigEps|)
  have hGle : ∀ t, (E n).G t ≤ mΩ := fun t =>
    sup_le (hA n).H_le (iSup₂_le fun i _ => measurable_iff_comap_le.1 ((hA n).eps_meas i))
  have hone : ∀ t : Fin (E n).m, CondLE P (E n).H
      (fun ω => (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2 / (E n).m)
      (fun _ => |sigEps| / (E n).m) := by
    intro t
    have h1 := (hA n).sig2_def ((E n).T + (t : ℕ))
    have h2 : CondEq P ((E n).G ((E n).T + (t : ℕ)))
        (fun ω => (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) (fun _ => sigEps) := by
      intro A hA'
      rw [h1 A hA']
      simp only [hsig]
    have h3 := (CondEq.mul_left (hGle _) h2 (((hA n).eps_meas _).pow_const 2) measurable_const
      (measurable_const (a := 1 / ((E n).m : ℝ))) (fun _ => by positivity)).condLE.of_le
      ((E n).H_le_G _)
    refine h3.mono (fun ω => le_of_eq (by beta_reduce; ring)) (fun ω => ?_)
    show (1 : ℝ) / (E n).m * sigEps ≤ |sigEps| / (E n).m
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  have hsum := CondLE.finset_sum Finset.univ (fun t _ => hone t)
    (fun t _ => (((hA n).eps_meas _).pow_const 2).div_const _) (fun t _ => measurable_const)
    (fun t _ ω => by positivity) (fun t _ ω => by positivity)
  refine hsum.mono (fun ω => le_of_eq (Finset.sum_div _ _ _)) (fun ω => ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
  · simp [h0]
  · have : ((E n).m : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    exact le_of_eq (by field_simp)

/-- Real-variable core of the `E_OOS[f(f − f̂^s)]` comparison:
`‖f_O‖ c ‖f‖/m ≤ (cT/√m) s` when `‖f_O‖² ≤ s m`, `‖f‖² ≤ sT`, `T ≥ 1`, `m > 0`. -/
theorem fGap_real {x y c s T m : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hT : 1 ≤ T) (hm : 0 < m)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ^ 2 ≤ s * m) (hy : y ^ 2 ≤ s * T) :
    x * (c * y) / m ≤ c * T / Real.sqrt m * s := by
  have hT0 : 0 < T := by linarith
  have hsT : Real.sqrt T ≤ T := by
    have h1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
    nlinarith [Real.mul_self_sqrt hT0.le]
  have hsT0 := Real.sqrt_nonneg T
  generalize hq : Real.sqrt m = q
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 hm
  have hmq : m = q ^ 2 := by rw [← hq, Real.sq_sqrt hm.le]
  subst hmq
  have hxy2 : (x * y) ^ 2 ≤ (s * (q * Real.sqrt T)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT0.le]
    calc x ^ 2 * y ^ 2 ≤ (s * q ^ 2) * (s * T) := mul_le_mul hx hy (sq_nonneg _) (by positivity)
      _ = s ^ 2 * (q ^ 2 * T) := by ring
  have hxy : x * y ≤ s * (q * Real.sqrt T) :=
    (pow_le_pow_iff_left₀ (mul_nonneg hx0 hy0) (by positivity) two_ne_zero).1 hxy2
  rw [div_le_iff₀ (by positivity)]
  calc x * (c * y) = c * (x * y) := by ring
    _ ≤ c * (s * (q * Real.sqrt T)) := mul_le_mul_of_nonneg_left hxy hc
    _ ≤ c * (s * (q * T)) := by gcongr
    _ = c * T / q * s * q ^ 2 := by field_simp

/-- `‖K‖_F² = tr(K'K)`. -/
theorem frob_sq_eq_trace {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) :
    frob K ^ 2 = (Kᵀ * K).trace := by
  rw [frob, Real.sq_sqrt (by positivity), Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- `|tr(AB)| ≤ ‖A‖_F ‖B‖_F` (Cauchy–Schwarz on the entries). -/
theorem abs_trace_mul_le_frob {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin a) ℝ) : |(A * B).trace| ≤ frob A * frob B := by
  have htr : (A * B).trace = ∑ i, (fun k => A i k) ⬝ᵥ (fun k => B k i) := by
    simp [Matrix.trace, Matrix.mul_apply, dotProduct]
  rw [htr]
  calc |∑ i, (fun k => A i k) ⬝ᵥ (fun k => B k i)|
      ≤ ∑ i, vnorm (fun k => A i k) * vnorm (fun k => B k i) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_dot_le _ _)
    _ ≤ Real.sqrt (∑ i, vnorm (fun k => A i k) ^ 2) * Real.sqrt (∑ i, vnorm (fun k => B k i) ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        apply Real.le_sqrt_of_sq_le
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => vnorm (fun k => A i k))
          (fun i => vnorm (fun k => B k i))
        exact this
    _ = frob A * frob B := by
        congr 1
        · rw [frob]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [vnorm_sq]; simp [dotProduct, sq]
        · rw [frob, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [vnorm_sq]; simp [dotProduct, sq]

/-- Normalization identity: `c x y/m = (cT/√m)(x/√T)(y/√m)/√T` (`T, m > 0`). -/
theorem norm_id {c x y T m : ℝ} (hT : 0 < T) (hm : 0 < m) :
    c * x * y / m = c * T / Real.sqrt m * (x / Real.sqrt T) * (y / Real.sqrt m)
      / Real.sqrt T := by
  have hsT := Real.sqrt_pos.2 hT
  have hsm := Real.sqrt_pos.2 hm
  have h1 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT.le).symm
  have h2 : m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
  generalize Real.sqrt T = r at h1 hsT ⊢
  generalize Real.sqrt m = q at h2 hsm ⊢
  subst h1 h2
  field_simp

/-- `x ≤ √(sK)` gives `x/√K ≤ √s` (`K > 0`). -/
theorem div_sqrt_le_of_sq_le {x s K : ℝ} (hK : 0 < K) (hs : 0 ≤ s) (_hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ s * K) : x / Real.sqrt K ≤ Real.sqrt s := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 hK), ← Real.sqrt_mul hs]
  exact (le_abs_self x).trans (Real.abs_le_sqrt hx)

/-- Last step of a comparison: if `|d| ≤ c x y/m` with `x/√T ≤ X`, `y/√m ≤ Y`, `T ≥ 1`,
`m > 0`, then `|d| ≤ (cT/√m)(XY)`. -/
theorem field_bound {d c x y T m X Y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hT : 1 ≤ T)
    (hm : 0 < m) (hd : |d| ≤ c * x * y / m) (hX : x / Real.sqrt T ≤ X)
    (hY : y / Real.sqrt m ≤ Y) : |d| ≤ c * T / Real.sqrt m * (X * Y) := by
  have hT0 : 0 < T := by linarith
  have hsT : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  have ha : 0 ≤ c * T / Real.sqrt m := by positivity
  have hx' : 0 ≤ x / Real.sqrt T := by positivity
  have hy' : 0 ≤ y / Real.sqrt m := by positivity
  rw [norm_id hT0 hm] at hd
  refine hd.trans ?_
  calc c * T / Real.sqrt m * (x / Real.sqrt T) * (y / Real.sqrt m) / Real.sqrt T
      ≤ c * T / Real.sqrt m * (x / Real.sqrt T) * (y / Real.sqrt m) :=
        div_le_self (by positivity) hsT
    _ ≤ c * T / Real.sqrt m * (X * Y) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY hy' (hx'.trans hX)) ha

/-- `‖u‖² = eucSq u`. -/
theorem eucSq_eq_vnorm_sq {k : ℕ} (u : Fin k → ℝ) : eucSq u = vnorm u ^ 2 := by
  rw [vnorm_sq]; simp [eucSq, dotProduct, sq]

/-- `|‖u‖² − ‖v‖²| ≤ ‖u − v‖(‖u‖ + ‖v‖)`. -/
theorem abs_eucSq_sub_le {k : ℕ} (u v : Fin k → ℝ) :
    |eucSq u - eucSq v| ≤ vnorm (u - v) * (vnorm u + vnorm v) := by
  rw [eucSq_eq_vnorm_sq, eucSq_eq_vnorm_sq]
  have h1 : vnorm u ≤ vnorm (u - v) + vnorm v := by
    have := vnorm_add_le (u - v) v; rwa [sub_add_cancel] at this
  have h2 : vnorm v ≤ vnorm (u - v) + vnorm u := by
    have := vnorm_add_le (v - u) u
    rw [sub_add_cancel] at this
    have e : vnorm (v - u) = vnorm (u - v) := by
      rw [show v - u = (-1 : ℝ) • (u - v) by simp [smul_sub, sub_eq_add_neg, add_comm],
        vnorm_smul, abs_neg, abs_one, one_mul]
    linarith
  have hu := vnorm_nonneg u
  have hv := vnorm_nonneg v
  rw [show vnorm u ^ 2 - vnorm v ^ 2 = (vnorm u - vnorm v) * (vnorm u + vnorm v) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hu hv)]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (add_nonneg hu hv)

/-- Last step of the `T T_OOS⁻²`-scaled comparisons (`σ_I²`, `T T_OOS⁻²‖q̂‖²`):
`|d| ≤ κ(T/m²)cAB` with `A/√m ≤ X`, `B√T/m ≤ Y` gives `|d| ≤ (cT/√m)(κXY)`. -/
theorem sq_field_real {d c A B T m X Y κ : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : 1 ≤ T) (hm : 0 < m) (hκ : 0 ≤ κ) (hd : |d| ≤ κ * T / m ^ 2 * (c * A * B))
    (hX : A / Real.sqrt m ≤ X) (hY : B * Real.sqrt T / m ≤ Y) :
    |d| ≤ c * T / Real.sqrt m * (κ * (X * Y)) := by
  have hT0 : 0 < T := by linarith
  have hsT : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  have hsT0 : 0 < Real.sqrt T := by linarith
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hid : κ * T / m ^ 2 * (c * A * B)
      = c * T / Real.sqrt m * (κ * ((A / Real.sqrt m) * (B * Real.sqrt T / m))) / Real.sqrt T := by
    have h1 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT0.le).symm
    have h2 : m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
    generalize Real.sqrt T = r at h1 hsT0 ⊢
    generalize Real.sqrt m = q at h2 hsm ⊢
    subst h1 h2
    field_simp
  rw [hid] at hd
  refine hd.trans ?_
  have hX0 : 0 ≤ A / Real.sqrt m := by positivity
  have hY0 : 0 ≤ B * Real.sqrt T / m := by positivity
  calc c * T / Real.sqrt m * (κ * ((A / Real.sqrt m) * (B * Real.sqrt T / m))) / Real.sqrt T
      ≤ c * T / Real.sqrt m * (κ * ((A / Real.sqrt m) * (B * Real.sqrt T / m))) :=
        div_le_self (by positivity) hsT
    _ ≤ c * T / Real.sqrt m * (κ * (X * Y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hX hY hY0 (hX0.trans hX)) hκ) (by positivity)


/-- Real-variable core of the `σ_I²` and `T T_OOS⁻²‖q̂‖²` comparisons: if
`x ≤ c(g₁ + κ₂√m/√T·h)` and `y ≤ κ₁√m/√T·g₁ + κ₂√m/√T·g₂` with `g_i ≤ G_i√m`, `h ≤ H√T`,
`T ≥ 1`, then `k(T/m²)·x·y ≤ (cT/√m)·k(G₁ + κ₂H)(κ₁G₁ + κ₂G₂)`. -/
theorem sqdiff_real {c x y g₁ g₂ h G₁ G₂ H κ₁ κ₂ k T m : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hT : 1 ≤ T) (hm : 0 < m) (hg₁0 : 0 ≤ g₁) (hg₂0 : 0 ≤ g₂)
    (hh0 : 0 ≤ h) (hx0 : 0 ≤ x)
    (hx : x ≤ c * (g₁ + κ₂ * Real.sqrt m / Real.sqrt T * h))
    (hy : y ≤ κ₁ * Real.sqrt m / Real.sqrt T * g₁ + κ₂ * Real.sqrt m / Real.sqrt T * g₂)
    (hg₁ : g₁ ≤ G₁ * Real.sqrt m) (hg₂ : g₂ ≤ G₂ * Real.sqrt m) (hH : h ≤ H * Real.sqrt T) :
    k * T / m ^ 2 * (x * y) ≤ c * T / Real.sqrt m * (k * ((G₁ + κ₂ * H) * (κ₁ * G₁ + κ₂ * G₂))) := by
  have hT0 : 0 < T := by linarith
  have hsT1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  have hG₁ : 0 ≤ G₁ := by
    have := hg₁0.trans hg₁; exact nonneg_of_mul_nonneg_left this (Real.sqrt_pos.2 hm)
  have hG₂ : 0 ≤ G₂ := by
    have := hg₂0.trans hg₂; exact nonneg_of_mul_nonneg_left this (Real.sqrt_pos.2 hm)
  have hH0 : 0 ≤ H := by
    have := hh0.trans hH; exact nonneg_of_mul_nonneg_left this (by linarith)
  have hT2 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT0.le).symm
  have hm2 : m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  generalize Real.sqrt T = r at hT2 hsT1 hx hy hH ⊢
  generalize Real.sqrt m = q at hm2 hsm hx hy hg₁ hg₂ ⊢
  subst hT2 hm2
  have hr0 : 0 < r := by linarith
  have hy0 : 0 ≤ y ∨ y < 0 := le_or_gt 0 y
  -- bound `x` and `y`
  have hx' : x ≤ c * q * (G₁ + κ₂ * H) := by
    calc x ≤ c * (g₁ + κ₂ * q / r * h) := hx
      _ ≤ c * (G₁ * q + κ₂ * q / r * (H * r)) := by gcongr
      _ = c * q * (G₁ + κ₂ * H) := by field_simp
  have hy' : y ≤ q * q / r * (κ₁ * G₁ + κ₂ * G₂) := by
    calc y ≤ κ₁ * q / r * g₁ + κ₂ * q / r * g₂ := hy
      _ ≤ κ₁ * q / r * (G₁ * q) + κ₂ * q / r * (G₂ * q) := by gcongr
      _ = q * q / r * (κ₁ * G₁ + κ₂ * G₂) := by field_simp
  rcases hy0 with hy0 | hy0
  · calc k * (r * r) / (q * q) ^ 2 * (x * y)
        ≤ k * (r * r) / (q * q) ^ 2 * ((c * q * (G₁ + κ₂ * H)) * (q * q / r * (κ₁ * G₁ + κ₂ * G₂))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hx' hy' hy0 (by positivity)) (by positivity)
      _ = c * (r * r) / q * (k * ((G₁ + κ₂ * H) * (κ₁ * G₁ + κ₂ * G₂))) / r := by
          field_simp
      _ ≤ c * (r * r) / q * (k * ((G₁ + κ₂ * H) * (κ₁ * G₁ + κ₂ * G₂))) :=
          div_le_self (by positivity) hsT1
  · have : k * (r * r) / (q * q) ^ 2 * (x * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hx0 hy0.le)
    exact this.trans (by positivity)

/-- `|a + b + c + d| ≤ |a| + |b| + |c| + |d|`. -/
theorem abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

/-- Real-variable core of the `σ_V²` comparison. -/
theorem sigV2_real {c F₁ F₂ κ₁ κ₂ Φ₁ Φ₂ T m : ℝ} (hc : 0 ≤ c) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hT : 1 ≤ T) (hm : 0 < m) (hF₁0 : 0 ≤ F₁) (hF₂0 : 0 ≤ F₂)
    (hF₁ : F₁ ≤ Φ₁ * Real.sqrt m) (hF₂ : F₂ ≤ Φ₂ * Real.sqrt m) :
    2 * T / m ^ 2 * (c * ((κ₁ * Real.sqrt m / Real.sqrt T) + (κ₂ * Real.sqrt m / Real.sqrt T))
      * ((κ₁ * Real.sqrt m / Real.sqrt T) * F₁ + (κ₂ * Real.sqrt m / Real.sqrt T) * F₂))
    ≤ c * T / Real.sqrt m * (2 * ((κ₁ + κ₂) * (κ₁ * Φ₁ + κ₂ * Φ₂))) := by
  have hT0 : 0 < T := by linarith
  have hsT1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  have hT2 : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT0.le).symm
  have hm2 : m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  generalize Real.sqrt T = r at hT2 hsT1 ⊢
  generalize Real.sqrt m = q at hm2 hsm hF₁ hF₂ ⊢
  subst hT2 hm2
  have hr0 : 0 < r := by linarith
  calc 2 * (r * r) / (q * q) ^ 2 * (c * (κ₁ * q / r + κ₂ * q / r)
        * (κ₁ * q / r * F₁ + κ₂ * q / r * F₂))
      ≤ 2 * (r * r) / (q * q) ^ 2 * (c * (κ₁ * q / r + κ₂ * q / r)
        * (κ₁ * q / r * (Φ₁ * q) + κ₂ * q / r * (Φ₂ * q))) := by gcongr
    _ = c * (r * r) / q * (2 * ((κ₁ + κ₂) * (κ₁ * Φ₁ + κ₂ * Φ₂))) / (r * r) := by
        field_simp
    _ ≤ c * (r * r) / q * (2 * ((κ₁ + κ₂) * (κ₁ * Φ₁ + κ₂ * Φ₂))) := by
        have hΦ₁ : 0 ≤ Φ₁ := nonneg_of_mul_nonneg_left (hF₁0.trans hF₁) hsm
        have hΦ₂ : 0 ≤ Φ₂ := nonneg_of_mul_nonneg_left (hF₂0.trans hF₂) hsm
        exact div_le_self (by positivity) (by nlinarith)

/-- Real-variable core of the `𝓛̂` comparison: `c F/m ≤ (cT/√m)(k√p)` when
`F ≤ k√m√P/√T`, `P/T ≤ p`, `T ≥ 1`, `m > 0`. -/
theorem Lhat_real {c F k Pd p T m : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (_hP : 0 ≤ Pd) (hT : 1 ≤ T)
    (hm : 0 < m) (hF : F ≤ k * Real.sqrt m * Real.sqrt Pd / Real.sqrt T) (hp : Pd / T ≤ p) :
    c * F / m ≤ c * T / Real.sqrt m * (k * Real.sqrt p) := by
  have hT0 : 0 < T := by linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  have hPT : Real.sqrt Pd / Real.sqrt T ≤ Real.sqrt p := by
    rw [← Real.sqrt_div' _ hT0.le]
    exact Real.sqrt_le_sqrt hp
  have hp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  generalize hq : Real.sqrt m = q at hF ⊢
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 hm
  have hmq : m = q ^ 2 := by rw [← hq, Real.sq_sqrt hm.le]
  subst hmq
  rw [div_le_iff₀ (by positivity)]
  calc c * F ≤ c * (k * q * Real.sqrt Pd / Real.sqrt T) := mul_le_mul_of_nonneg_left hF hc
    _ = c * k * q * (Real.sqrt Pd / Real.sqrt T) := by ring
    _ ≤ c * k * q * (T * Real.sqrt p) := by
        gcongr
        exact hPT.trans (le_mul_of_one_le_left hp0 hT)
    _ = c * T / q * (k * Real.sqrt p) * q ^ 2 := by field_simp

/-- `1/√z = O_p(1)` under `GeneralHypRatio`. -/
theorem inv_sqrt_z_bigOP {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) : BigOP P (fun n ω => 1 / Real.sqrt (z n ω)) := by
  refine BigOP.of_abs_le' hG.z_inv.sqrt fun n ω => le_of_eq ?_
  rw [Real.sqrt_div' 1 (hG.z_pos n ω).le, Real.sqrt_one]

end GenericHelpers

end FeedbackCltTc

/-! ## Helpers of the discarded directions (need `GeneralFeedback`) -/

namespace FeedbackCltTc

section RidgeOpBound

/-- `‖K‖_op ≤ s_O/(2√(zT))` for ridge weights with `‖S_O‖_op ≤ s_O` (from
`ridgeKernel_A_bounds`: `‖A‖_op ≤ s_O²/(4zmT)`). -/
theorem ridgeKernel_opBound {P : ℕ} (Sg : ℕ → Fin P → ℝ) {z so : ℝ} (hz : 0 < z) (T m : ℕ)
    (hSO : OpBound (sigEval Sg T m) so) :
    OpBound (ridgeKernel Sg z T m) (Real.sqrt (m * (so ^ 2 / (4 * z * m * T)))) :=
  opBound_of_A (ridgeKernel_A_bounds Sg hz T m hSO).1

/-- `‖K‖_op ≤ (s/√z)√m/√T` for ridge weights with `‖S_O‖_op ≤ s√m`, `s ≥ 0`, `z > 0`. -/
theorem ridgeKernel_opBound' {Pd : ℕ} (Sg : ℕ → Fin Pd → ℝ) {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s)
    (T m : ℕ) (hSO : OpBound (sigEval Sg T m) (s * Real.sqrt m)) :
    OpBound (ridgeKernel Sg z T m) (s / Real.sqrt z * Real.sqrt m / Real.sqrt T) := by
  refine (ridgeKernel_opBound Sg hz T m hSO).mono ?_
  have hR : 0 ≤ s / Real.sqrt z * Real.sqrt m / Real.sqrt T := by positivity
  rw [← Real.sqrt_sq hR]
  apply Real.sqrt_le_sqrt
  rcases Nat.eq_zero_or_pos T with hT | hT
  · simp [hT]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : (m : ℝ) * ((s * Real.sqrt m) ^ 2 / (4 * z * m * T)) = (1 / 4) * (s ^ 2 / z * m / T) := by
    rw [mul_pow, Real.sq_sqrt hm'.le]
    field_simp
    try ring
  have hR2 : (s / Real.sqrt z * Real.sqrt m / Real.sqrt T) ^ 2 = s ^ 2 / z * m / T := by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hm'.le, Real.sq_sqrt hT'.le]
  rw [hL, hR2]
  have : 0 ≤ s ^ 2 / z * m / T := by positivity
  linarith

end RidgeOpBound


/-! ## The discarded directions: operator norms of `S^J`

Steps 1 and 4 of the proof of Proposition G.3. -/

section DiscardedPivot

/-- `‖UU'v‖ ≤ ‖v‖` for `U'U = I`. -/
theorem vnorm_UUt_le {P J : ℕ} {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin P → ℝ) : vnorm ((U * Uᵀ) *ᵥ v) ≤ vnorm v := by
  rw [← Matrix.mulVec_mulVec, vnorm_mulVec_orth hU]
  have h2 : v ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) = v ⬝ᵥ v - (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : 0 ≤ v ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) := by
    have hsym : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hUU : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have hidem : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hUU]
      abel
    have : ((1 - U * Uᵀ) *ᵥ v) ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) = v ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, Matrix.mulVec_mulVec,
        hidem, dotProduct_comm]
    rw [← this]
    exact dot_self_nonneg' _
  rw [vnorm, vnorm]
  exact Real.sqrt_le_sqrt (by linarith)

/-- A training (evaluation) signal matrix with rows `M F_t`: `‖F M'‖_op ≤ ‖F‖_op` if `M` is a
contraction (`‖Mᵀv‖ ≤ ‖v‖`). -/
theorem opBound_sigTrain_map {P : ℕ} {M : Matrix (Fin P) (Fin P) ℝ}
    (hM : ∀ v, vnorm (Mᵀ *ᵥ v) ≤ vnorm v) {Sg : ℕ → Fin P → ℝ} {T : ℕ} {c : ℝ}
    (h : OpBound (sigTrain Sg T) c) : OpBound (sigTrain (fun t => M *ᵥ Sg t) T) c := by
  refine ⟨h.1, fun v => ?_⟩
  have e : sigTrain (fun t => M *ᵥ Sg t) T *ᵥ v = sigTrain Sg T *ᵥ (Mᵀ *ᵥ v) := by
    funext t
    simp only [sigTrain, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (hM v) h.1)

theorem opBound_sigEval_map {P : ℕ} {M : Matrix (Fin P) (Fin P) ℝ}
    (hM : ∀ v, vnorm (Mᵀ *ᵥ v) ≤ vnorm v) {Sg : ℕ → Fin P → ℝ} {T m : ℕ} {c : ℝ}
    (h : OpBound (sigEval Sg T m) c) : OpBound (sigEval (fun t => M *ᵥ Sg t) T m) c := by
  refine ⟨h.1, fun v => ?_⟩
  have e : sigEval (fun t => M *ᵥ Sg t) T m *ᵥ v = sigEval Sg T m *ᵥ (Mᵀ *ᵥ v) := by
    funext t
    simp only [sigEval, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (hM v) h.1)

/-- `S^J = Z + F Π_J`: `‖S^J‖_op ≤ ‖Z‖_op + ‖F‖_op` (training rows). -/
theorem opBound_sigTrain_sigJ {P : ℕ} (D : GeneralDesign Ω P) (E : Experiment Ω) {J : ℕ}
    {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {a b : ℝ}
    (hZ : OpBound (sigTrain (fun t => D.Z t ω) E.T) a)
    (hF : OpBound (sigTrain (fun t => D.feed E t ω) E.T) b) :
    OpBound (sigTrain (fun t => D.sigJ E U t ω) E.T) (a + b) := by
  have hsym : (U * Uᵀ)ᵀ = U * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP : OpBound (sigTrain (fun t => (U * Uᵀ) *ᵥ D.feed E t ω) E.T) b :=
    opBound_sigTrain_map (fun v => by rw [hsym]; exact vnorm_UUt_le hU v) hF
  have e : sigTrain (fun t => D.sigJ E U t ω) E.T
      = sigTrain (fun t => D.Z t ω) E.T + sigTrain (fun t => (U * Uᵀ) *ᵥ D.feed E t ω) E.T := by
    ext t i
    simp [sigTrain, GeneralDesign.sigJ]
  rw [e]
  exact hZ.add hP

/-- The same for the evaluation rows. -/
theorem opBound_sigEval_sigJ {P : ℕ} (D : GeneralDesign Ω P) (E : Experiment Ω) {J : ℕ}
    {U : Matrix (Fin P) (Fin J) ℝ} (hU : Uᵀ * U = 1) (ω : Ω) {a b : ℝ}
    (hZ : OpBound (sigEval (fun t => D.Z t ω) E.T E.m) a)
    (hF : OpBound (sigEval (fun t => D.feed E t ω) E.T E.m) b) :
    OpBound (sigEval (fun t => D.sigJ E U t ω) E.T E.m) (a + b) := by
  have hsym : (U * Uᵀ)ᵀ = U * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP : OpBound (sigEval (fun t => (U * Uᵀ) *ᵥ D.feed E t ω) E.T E.m) b :=
    opBound_sigEval_map (fun v => by rw [hsym]; exact vnorm_UUt_le hU v) hF
  have e : sigEval (fun t => D.sigJ E U t ω) E.T E.m
      = sigEval (fun t => D.Z t ω) E.T E.m
        + sigEval (fun t => (U * Uᵀ) *ᵥ D.feed E t ω) E.T E.m := by
    ext t i
    simp [sigEval, GeneralDesign.sigJ]
  rw [e]
  exact hZ.add hP

end DiscardedPivot

/-! ## The discarded directions are small: `√T ϖ = o_p(1)`

Step 4 of the proof of Proposition G.3. -/

section Varpi

/-- `S_t − S^J_t = ∑_{j<t} ε_{t−j}(I − UU')φ_j` (Step 3 of the proof of Theorem G.3:
`𝒩 = F(I − Π_J)`). -/
theorem sig_sub_sigJ {P : ℕ} (D : GeneralDesign Ω P) (E : Experiment Ω) {J : ℕ}
    (U : Matrix (Fin P) (Fin J) ℝ) (t : ℕ) (ω : Ω) :
    D.sig E t ω - D.sigJ E U t ω
      = ∑ j ∈ Finset.range t, E.eps (t - j) ω • ((1 - U * Uᵀ) *ᵥ D.φ j) := by
  simp only [GeneralDesign.sig, GeneralDesign.sigJ, GeneralDesign.feed, Matrix.mulVec_sum,
    Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub, Finset.sum_sub_distrib]
  abel

/-- A causal convolution applied to the innovations: for `a + t ≤ c`,
`(causalConv θ a r c ε)_t = ∑_{j < a+t} θ_j ε_{a+t−j}` (innovation `ε_{s+1}` in column `s`). -/
theorem causalConv_mulVec_apply (θ : ℕ → ℝ) (x : ℕ → ℝ) (a r c : ℕ) (t : Fin r)
    (ht : a + (t : ℕ) ≤ c) :
    (causalConv θ a r c *ᵥ fun s : Fin c => x ((s : ℕ) + 1)) t
      = ∑ j ∈ Finset.range (a + (t : ℕ)), θ j * x (a + (t : ℕ) - j) := by
  simp only [causalConv, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun s => if s < a + (t : ℕ) then
      θ (a + (t : ℕ) - 1 - s) * x (s + 1) else 0) c,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.range c).filter (· < a + (t : ℕ)) = Finset.range (a + (t : ℕ)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, ← Finset.sum_range_reflect (fun j => θ j * x (a + (t : ℕ) - j)) (a + (t : ℕ))]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have e : a + (t : ℕ) - (a + (t : ℕ) - 1 - s) = s + 1 := by omega
  simp only [e]

/-- Conditional second moment of a matrix of causal responses to the innovations (Step 3 of the
proof of Theorem G.3: `E[‖𝒩‖_F² | 𝓗_Z] ≤ C_Z^{1/2} T τ_J²`): if
`N_{t,p} = ∑_{j < a+t} ε_{a+t−j} θ_{j,p}` for the `r` rows `t` (dates `a + t`), and
`∑_{k < a+r} ‖θ_k‖² ≤ B`, then `E[‖N‖_F² | 𝓗] ≤ C^{1/2} r B`. -/
theorem condLE_frob_resp {P : Measure Ω} [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ}
    {sigLow : ℝ} (h : AssHetInnov P E C sigLow) {Pd : ℕ} (θ : ℕ → Fin Pd → ℝ) (a r : ℕ)
    (N : Ω → Matrix (Fin r) (Fin Pd) ℝ)
    (hN : ∀ ω (t : Fin r) p, N ω t p
      = ∑ j ∈ Finset.range (a + (t : ℕ)), θ j p * E.eps (a + (t : ℕ) - j) ω)
    {B : ℝ} (hB : ∑ k ∈ Finset.range (a + r), ∑ p, θ k p ^ 2 ≤ B) :
    CondLE P E.H (fun ω => frob (N ω) ^ 2) (fun ω => Real.sqrt (C ω) * (r * B)) := by
  let M : Fin Pd → Matrix (Fin r) (Fin (a + r)) ℝ := fun p => causalConv (fun k => θ k p) a r (a + r)
  have hcol : ∀ ω (t : Fin r) p, N ω t p
      = (M p *ᵥ fun s : Fin (a + r) => E.eps (0 + (s : ℕ) + 1) ω) t := by
    intro ω t p
    rw [hN]
    have := causalConv_mulVec_apply (fun k => θ k p) (fun s => E.eps s ω) a r (a + r) t
      (by omega)
    simp only [zero_add]
    exact this.symm
  have hfrob : ∀ ω, frob (N ω) ^ 2
      = ∑ p, vnorm (M p *ᵥ fun s : Fin (a + r) => E.eps (0 + (s : ℕ) + 1) ω) ^ 2 := by
    intro ω
    rw [frob, Real.sq_sqrt (by positivity), Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [vnorm_sq]
    simp only [dotProduct, hcol, sq]
  have hp : ∀ p ∈ (Finset.univ : Finset (Fin Pd)), CondLE P E.H
      (fun ω => vnorm (M p *ᵥ fun s : Fin (a + r) => E.eps (0 + (s : ℕ) + 1) ω) ^ 2)
      (fun ω => Real.sqrt (C ω) * frob (M p) ^ 2) := fun p _ =>
    condLE_mulVec_eps_sq h 0 (fun _ => M p) (fun _ _ => measurable_const)
  have hepsV : MeasVec mΩ (fun ω (s : Fin (a + r)) => E.eps (0 + (s : ℕ) + 1) ω) :=
    fun s => h.eps_meas _
  have hsum := CondLE.finset_sum Finset.univ hp
    (fun p _ => ((MeasMat.const (m := mΩ) (M p)).mulVec hepsV).vnorm.pow_const 2)
    (fun p _ => (h.C_meas.mono h.H_le le_rfl).sqrt.mul measurable_const)
    (fun p _ ω => sq_nonneg _)
    (fun p _ ω => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  refine hsum.mono (fun ω => le_of_eq (hfrob ω)) (fun ω => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc ∑ p, frob (M p) ^ 2 ≤ ∑ p, r * ∑ k ∈ Finset.range (a + r), θ k p ^ 2 :=
        Finset.sum_le_sum fun p _ => causalConv_frob_sq_le (fun k => θ k p) a r (a + r)
    _ = r * ∑ k ∈ Finset.range (a + r), ∑ p, θ k p ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ r * B := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

/-- `∑_{k<K} ‖(I − UU')φ_k‖² ≤ τ_J²` (partial sums of the series defining `τ_J`). -/
theorem sum_proj_sq_le_tau_sq {P J : ℕ} (D : GeneralDesign Ω P) (U : Matrix (Fin P) (Fin J) ℝ)
    (hU : Uᵀ * U = 1) (hφ : Summable fun j => vnorm (D.φ j) ^ 2) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ p, ((1 - U * Uᵀ) *ᵥ D.φ k) p ^ 2 ≤ D.tau U ^ 2 := by
  have hs : Summable fun j => vnorm ((1 - U * Uᵀ) *ᵥ D.φ j) ^ 2 :=
    hφ.of_nonneg_of_le (fun j => sq_nonneg _) fun j =>
      pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_proj_le hU _) 2
  have e : ∀ k, ∑ p, ((1 - U * Uᵀ) *ᵥ D.φ k) p ^ 2 = vnorm ((1 - U * Uᵀ) *ᵥ D.φ k) ^ 2 :=
    fun k => by rw [vnorm_sq]; simp [dotProduct, sq]
  simp only [e]
  rw [GeneralDesign.tau, Real.sq_sqrt (tsum_nonneg fun j => sq_nonneg _)]
  exact hs.sum_le_tsum _ fun j _ => sq_nonneg _

/-- **`√T ϖ = o_p(1)`** (Step 4 of the proof of Proposition G.3: `E[ϖ² | 𝓗_Z] ≤ cσ_ε²τ_J²` and
`√Tτ_J → 0`), for any orthonormal frames `U_n` (`J_n` columns) of a general design under
`GeneralHypRatio`. -/
theorem varpi_littleOP {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) {J : ℕ → ℕ}
    (U : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ) (hU : ∀ n, (U n)ᵀ * U n = 1)
    (hτ : Tendsto (fun n => Real.sqrt (E n).T * (D n).tau (U n)) atTop (𝓝 0)) :
    LittleOP P (fun n ω => Real.sqrt (E n).T * (D n).varpi (E n) (U n) ω) := by
  have hHle : ∀ n, (E n).H ≤ mΩ := fun n => (hG.innov n).H_le
  -- coordinatewise form of `𝒩 = S − S^J`
  have hdiff : ∀ n t ω (p : Fin (Pd n)), (D n).sig (E n) t ω p - (D n).sigJ (E n) (U n) t ω p
      = ∑ j ∈ Finset.range t, ((1 - U n * (U n)ᵀ) *ᵥ (D n).φ j) p * (E n).eps (t - j) ω := by
    intro n t ω p
    have := congrFun (sig_sub_sigJ (D n) (E n) (U n) t ω) p
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let NT : (n : ℕ) → Ω → Matrix (Fin (E n).T) (Fin (Pd n)) ℝ := fun n ω =>
    sigTrain (fun t => (D n).sig (E n) t ω) (E n).T
      - sigTrain (fun t => (D n).sigJ (E n) (U n) t ω) (E n).T
  let NO : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (Pd n)) ℝ := fun n ω =>
    sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m
      - sigEval (fun t => (D n).sigJ (E n) (U n) t ω) (E n).T (E n).m
  have hNT : ∀ n ω (t : Fin (E n).T) p, NT n ω t p = ∑ j ∈ Finset.range (0 + (t : ℕ)),
      ((1 - U n * (U n)ᵀ) *ᵥ (D n).φ j) p * (E n).eps (0 + (t : ℕ) - j) ω := by
    intro n ω t p
    simp only [NT, Matrix.sub_apply, sigTrain, Matrix.of_apply, zero_add]
    exact hdiff n t ω p
  have hNO : ∀ n ω (t : Fin (E n).m) p, NO n ω t p = ∑ j ∈ Finset.range ((E n).T + (t : ℕ)),
      ((1 - U n * (U n)ᵀ) *ᵥ (D n).φ j) p * (E n).eps ((E n).T + (t : ℕ) - j) ω := by
    intro n ω t p
    simp only [NO, Matrix.sub_apply, sigEval, Matrix.of_apply]
    exact hdiff n _ ω p
  have hB : ∀ n K, ∑ k ∈ Finset.range K, ∑ p, ((1 - U n * (U n)ᵀ) *ᵥ (D n).φ k) p ^ 2
      ≤ (D n).tau (U n) ^ 2 := fun n K =>
    sum_proj_sq_le_tau_sq (D n) (U n) (hU n) (hG.φ_summable n) K
  have hcT : ∀ n, CondLE P (E n).H (fun ω => frob (NT n ω) ^ 2)
      (fun ω => Real.sqrt (C n ω) * ((E n).T * (D n).tau (U n) ^ 2)) := fun n =>
    condLE_frob_resp (hG.innov n) (fun k => (1 - U n * (U n)ᵀ) *ᵥ (D n).φ k) 0 (E n).T (NT n)
      (hNT n) (hB n _)
  have hcO : ∀ n, CondLE P (E n).H (fun ω => frob (NO n ω) ^ 2)
      (fun ω => Real.sqrt (C n ω) * ((E n).m * (D n).tau (U n) ^ 2)) := fun n =>
    condLE_frob_resp (hG.innov n) (fun k => (1 - U n * (U n)ᵀ) *ᵥ (D n).φ k) (E n).T (E n).m
      (NO n) (hNO n) (hB n _)
  -- measurability
  have hmeasT : ∀ n, Measurable fun ω => frob (NT n ω) := fun n => by
    refine MeasMat.frob (m := mΩ) fun t p => ?_
    simp only [hNT]
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((hG.innov n).eps_meas _)
  have hmeasO : ∀ n, Measurable fun ω => frob (NO n ω) := fun n => by
    refine MeasMat.frob (m := mΩ) fun t p => ?_
    simp only [hNO]
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((hG.innov n).eps_meas _)
  -- `T τ² → 0` and `√C = O_p(1)`
  have hτ2 : Tendsto (fun n => ((E n).T : ℝ) * (D n).tau (U n) ^ 2) atTop (𝓝 0) := by
    have := hτ.pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr fun n => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsC : BigOP P (fun n ω => Real.sqrt (C n ω)) := hG.C_bigOP.sqrt
  have hV : LittleOP P (fun n ω => Real.sqrt (C n ω) * ((E n).T * (D n).tau (U n) ^ 2)) := by
    have := (LittleOP.of_tendsto_const (P := P) hτ2).mul_bigOP hsC
    have e : (fun n ω => Real.sqrt (C n ω) * ((E n).T * (D n).tau (U n) ^ 2))
        = (fun n (_ : Ω) => ((E n).T : ℝ) * (D n).tau (U n) ^ 2) * fun n ω => Real.sqrt (C n ω) := by
      funext n ω; simp only [Pi.mul_apply]; ring
    rw [e]; exact this
  have hVm : ∀ n, Measurable[(E n).H]
      (fun ω => Real.sqrt (C n ω) * ((E n).T * (D n).tau (U n) ^ 2)) := fun n =>
    (hG.innov n).C_meas.sqrt.mul_const _
  -- the training part
  have h1 : LittleOP P (fun n ω => frob (NT n ω)) :=
    LittleOP.of_condLE_sq (m := fun n => (E n).H) hHle hmeasT hVm hcT hV
  -- the evaluation part, scaled by `√(T/m)`
  have hcO' : ∀ n, CondLE P (E n).H
      (fun ω => (Real.sqrt (E n).T * frob (NO n ω) / Real.sqrt (E n).m) ^ 2)
      (fun ω => Real.sqrt (C n ω) * ((E n).T * (D n).tau (U n) ^ 2)) := by
    intro n
    have hw := CondLE.mul_left (P := P) (hHle n) (hcO n) ((hmeasO n).pow_const 2)
      ((hG.innov n).C_meas.sqrt.mul_const _ |>.mono (hHle n) le_rfl)
      (measurable_const (a := ((E n).T : ℝ) / (E n).m))
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine hw.mono (fun ω => le_of_eq ?_) (fun ω => ?_)
    · beta_reduce
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    · beta_reduce
      rcases Nat.eq_zero_or_pos (E n).m with hm0 | hm0
      · simp only [hm0, Nat.cast_zero, div_zero, zero_mul, mul_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      · have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm0
        have hc : ((E n).T : ℝ) / (E n).m * (E n).m = (E n).T := div_mul_cancel₀ _ hm'.ne'
        refine le_of_eq ?_
        calc ((E n).T : ℝ) / (E n).m * (Real.sqrt (C n ω) * ((E n).m * (D n).tau (U n) ^ 2))
            = Real.sqrt (C n ω) * (((E n).T : ℝ) / (E n).m * (E n).m * (D n).tau (U n) ^ 2) := by
              ring
          _ = _ := by rw [hc]
  have hmeasO' : ∀ n, Measurable fun ω =>
      Real.sqrt (E n).T * frob (NO n ω) / Real.sqrt (E n).m := fun n =>
    (measurable_const.mul (hmeasO n)).div_const _
  have h2 : LittleOP P (fun n ω => Real.sqrt (E n).T * frob (NO n ω) / Real.sqrt (E n).m) :=
    LittleOP.of_condLE_sq (m := fun n => (E n).H) hHle hmeasO' hVm hcO' hV
  -- `√T ϖ = ‖𝒩‖_F + √T‖𝒩_O‖_F/√m` (both sides `0`-compatible when `T = 0`)
  refine LittleOP.of_abs_le (h1.add h2) fun n ω => ?_
  have hϖ : Real.sqrt (E n).T * (D n).varpi (E n) (U n) ω
      ≤ frob (NT n ω) + Real.sqrt (E n).T * frob (NO n ω) / Real.sqrt (E n).m := by
    show Real.sqrt (E n).T * (frob (NT n ω) / Real.sqrt (E n).T
      + frob (NO n ω) / Real.sqrt (E n).m) ≤ _
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq (by ring))
    rcases Nat.eq_zero_or_pos (E n).T with hT | hT
    · simp only [hT, Nat.cast_zero, Real.sqrt_zero, zero_mul]
      exact Real.sqrt_nonneg _
    · have hs : 0 < Real.sqrt (E n).T := Real.sqrt_pos.2 (by exact_mod_cast hT)
      rw [mul_div_assoc', mul_div_right_comm, div_self hs.ne', one_mul]
  have h0 : 0 ≤ Real.sqrt (E n).T * (D n).varpi (E n) (U n) ω :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [abs_of_nonneg h0, Pi.add_apply]
  exact hϖ.trans (le_abs_self _)

end Varpi
/-! ## The discarded directions: the eight comparisons (Step 4 of the proof of Proposition G.3)

Throughout, `K = Ka n ω` is the ridge kernel of the actual signals `S` and `K^J = KJ n ω` that of
`S^J = Z + FΠ_J`, both at the penalty `z = zg u n ω`; `δ = K − K^J` and
`a = ‖δ‖_F T/√m`. Lemma G.2 and Step 1 give `a ≤ W·√Tϖ` with `W = O_p(1)`,
so `a = o_p(1)` (`disc_a_littleOP`); every comparison is then `a` times `O_p(1)` factors. -/

section DiscardedStep

variable {P : Measure Ω}

/-- The bounds of Step 1 of the proof of Theorem G.3 (`general_step1_norms_of_bounded_ratio`) in
the form used below (`s₀ = |sb| ≥ 0`). -/
theorem disc_norms [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) {J : ℕ → ℕ}
    (U : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ) (hU : ∀ n, (U n)ᵀ * U n = 1) :
    ∃ s₀ : ℕ → Ω → ℝ, BigOP P s₀ ∧ ∀ n ω, 0 ≤ s₀ n ω
      ∧ OpBound (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T)
          (s₀ n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
          (s₀ n ω * Real.sqrt (E n).m)
      ∧ OpBound (sigTrain (fun t => (D n).sigJ (E n) (U n) t ω) (E n).T)
          (2 * s₀ n ω * Real.sqrt (E n).T)
      ∧ OpBound (sigEval (fun t => (D n).sigJ (E n) (U n) t ω) (E n).T (E n).m)
          (2 * s₀ n ω * Real.sqrt (E n).m)
      ∧ vnorm ((E n).fV ω) ^ 2 ≤ s₀ n ω * (E n).T
      ∧ vnorm ((E n).epsV ω) ^ 2 ≤ s₀ n ω * (E n).T
      ∧ vnorm ((E n).fOV ω) ^ 2 ≤ s₀ n ω * (E n).m := by
  obtain ⟨sb, hsb, hb⟩ := general_step1_norms_of_bounded_ratio hG
  refine ⟨fun n ω => |sb n ω|, hsb.abs, fun n ω => ?_⟩
  obtain ⟨hS, hSO, hF, hFO, hZ, hZO, hf2, he2, ha, -, -⟩ := hb n ω
  have mono : ∀ {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℝ} (x : ℝ), OpBound M (sb n ω * x) →
      0 ≤ x → OpBound M (|sb n ω| * x) := fun x h hx =>
    h.mono (mul_le_mul_of_nonneg_right (le_abs_self _) hx)
  have hs := Real.sqrt_nonneg ((E n).T : ℝ)
  have hsm := Real.sqrt_nonneg ((E n).m : ℝ)
  refine ⟨abs_nonneg _, mono _ hS hs, mono _ hSO hsm, ?_, ?_, ?_, ?_, ?_⟩
  · have := opBound_sigTrain_sigJ (D n) (E n) (hU n) ω (mono _ hZ hs) (mono _ hF hs)
    exact this.mono (le_of_eq (by ring))
  · have := opBound_sigEval_sigJ (D n) (E n) (hU n) ω (mono _ hZO hsm) (mono _ hFO hsm)
    exact this.mono (le_of_eq (by ring))
  · exact hf2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
  · exact he2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
  · -- `‖f_O‖² = m · E_OOS[f²] ≤ m sb`
    have e : vnorm ((E n).fOV ω) ^ 2 = (E n).m * ((E n).sample ω).a := by
      rw [vnorm_sq]
      simp only [Sample.a, avgO, Experiment.fOV, Experiment.sample, dotProduct, sq]
      rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
      · simp [h0]
      · field_simp
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_abs_self _)) (Nat.cast_nonneg _)

/-- **`a = ‖K − K^J‖_F T/√m = o_p(1)`** (Step 4 of the proof of Proposition G.3: the first
bound of Lemma G.2 with `(S♮, S♮_O) = (S^J, S^J_O)`, `α = s₀`, `α♮ = β = 2s₀`, and
`√Tϖ = o_p(1)`). -/
theorem disc_a_littleOP [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω => frob (((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
      - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) * (E n).T
        / Real.sqrt (E n).m) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have hzi : BigOP P (fun n ω => 1 / zg u n ω) := hG.z_inv
  have hzs : BigOP P (fun n ω => 1 / Real.sqrt (zg u n ω)) := by
    refine BigOP.of_abs_le' hzi.sqrt fun n ω => le_of_eq ?_
    rw [Real.sqrt_div' 1 (hG.z_pos n ω).le, Real.sqrt_one]
  -- `W = 1/(2√z) + β/z + (α + α♮)β/(2z√z)` with `α = s₀`, `α♮ = β = 2s₀`
  set W : ℕ → Ω → ℝ := fun n ω => 1 / (2 * Real.sqrt (zg u n ω)) + 2 * s₀ n ω / zg u n ω
      + (s₀ n ω + 2 * s₀ n ω) * (2 * s₀ n ω) / (2 * (zg u n ω * Real.sqrt (zg u n ω)))
    with hWd
  have hW : BigOP P W := by
    have h1 : BigOP P (fun n ω => 1 / (2 * Real.sqrt (zg u n ω))) :=
      BigOP.of_abs_le' (hzs.mul' (BigOP.const' (1 / 2))) fun n ω => le_of_eq (by
        congr 1; field_simp)
    have h2 : BigOP P (fun n ω => 2 * s₀ n ω / zg u n ω) :=
      BigOP.of_abs_le' ((hs₀.mul' hzi).mul' (BigOP.const' 2)) fun n ω => le_of_eq (by
        congr 1; field_simp)
    have h3 : BigOP P (fun n ω => (s₀ n ω + 2 * s₀ n ω) * (2 * s₀ n ω)
        / (2 * (zg u n ω * Real.sqrt (zg u n ω)))) :=
      BigOP.of_abs_le' ((((hs₀.mul' hs₀).mul' hzi).mul' hzs).mul' (BigOP.const' 3))
        fun n ω => le_of_eq (by congr 1; field_simp; ring)
    exact (h1.add' h2).add' h3
  have hv := varpi_littleOP hG UJ hA.frame hA.tau_rate
  refine LittleOP.of_abs_le (LittleOP.Bmul hW hv) fun n ω => ?_
  obtain ⟨h0, hS, -, hSJ, hSJO, -, -, -⟩ := hb n ω
  have hz := hG.z_pos n ω
  have hW0 : 0 ≤ W n ω := by
    simp only [hWd]
    have := Real.sqrt_pos.2 hz
    positivity
  have hv0 : 0 ≤ (D n).varpi (E n) (UJ n) ω := by
    simp only [GeneralDesign.varpi]
    exact add_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  set c := frob (((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
      - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) with hcd
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)),
    abs_of_nonneg (mul_nonneg hW0 (mul_nonneg (Real.sqrt_nonneg _) hv0))]
  rcases Nat.eq_zero_or_pos (E n).T with hT0 | hT0
  · simp only [hT0, Nat.cast_zero, mul_zero, zero_div]
    exact mul_nonneg hW0 (mul_nonneg (Real.sqrt_nonneg _) hv0)
  rcases Nat.eq_zero_or_pos (E n).m with hm0 | hm0
  · simp only [hm0, Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact mul_nonneg hW0 (mul_nonneg (Real.sqrt_nonneg _) hv0)
  have hT : (0 : ℝ) < (E n).T := by exact_mod_cast hT0
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm0
  have hsT : 0 < Real.sqrt (E n).T := Real.sqrt_pos.2 hT
  have hsm : 0 < Real.sqrt (E n).m := Real.sqrt_pos.2 hm
  -- the first bound of Lemma G.2
  have hp := (paper_lem_feedback_perturbation
    (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T)
    (sigTrain (fun t => (D n).sigJ (E n) (UJ n) t ω) (E n).T)
    (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
    (sigEval (fun t => (D n).sigJ (E n) (UJ n) t ω) (E n).T (E n).m) hz
    (α := s₀ n ω) (αn := 2 * s₀ n ω) (β := 2 * s₀ n ω) hS hSJ hSJO).1
  have hc : c ≤ Real.sqrt ((E n).m / (E n).T) * W n ω * (D n).varpi (E n) (UJ n) ω := hp
  rw [Real.sqrt_div' _ hT.le] at hc
  rw [div_le_iff₀ hsm]
  calc c * (E n).T ≤ Real.sqrt (E n).m / Real.sqrt (E n).T * W n ω
        * (D n).varpi (E n) (UJ n) ω * (E n).T :=
        mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = W n ω * (Real.sqrt (E n).T * (D n).varpi (E n) (UJ n) ω) * Real.sqrt (E n).m := by
        generalize hx : Real.sqrt ((E n).T : ℝ) = x at *
        have hx2 : ((E n).T : ℝ) = x ^ 2 := by rw [← hx, Real.sq_sqrt hT.le]
        rw [hx2]
        field_simp

/-- The `E_OOS[f(f − f̂^s)]` difference of two kernels: `−f_O'(K₁ − K₂)f/m`. -/
theorem fGap_sub_eq (F : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin F.m) (Fin F.T) ℝ) (ω : Ω) :
    avgO (fun t => (F.sampleK K₂ ω).fO t * ((F.sampleK K₁ ω).fO t - (F.sampleK K₁ ω).fs t))
      - avgO (fun t => (F.sampleK K₂ ω).fO t * ((F.sampleK K₂ ω).fO t - (F.sampleK K₂ ω).fs t))
    = -((fun t : Fin F.m => F.f (F.T + (t : ℕ)) ω)
        ⬝ᵥ ((K₁ ω - K₂ ω) *ᵥ fun s : Fin F.T => F.f s ω)) / F.m := by
  simp only [avgO, Experiment.sampleK, Sample.fs, Matrix.sub_mulVec, dotProduct, Pi.sub_apply]
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **`E_OOS[f(f − f̂^s)]`, discarded directions**: the difference between `f̂` and
`f̂^J` is `o_p(1)` (Step 4 of the proof of Proposition G.3: `g − g^J = −δf`). -/
theorem disc_fGap [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      avgO (fun t => ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).fO t
        * (((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).fO t
          - ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
            ω).fs t))
      - avgO (fun t => ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).fO t
        * (((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).fO t
          - ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
            ω).fs t))) := by
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms (hA.general u) UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  refine LittleOP.of_abs_le_ev (ha.mulB hs₀) ?_
  filter_upwards [(hA.general u).T_tendsto.eventually_ge_atTop 1] with n hT
  intro ω
  rw [fGap_sub_eq]
  beta_reduce
  obtain ⟨h0, -, -, -, -, hf2, -, hfO2⟩ := hb n ω
  set δ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
    - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hδ
  have hc0 : 0 ≤ frob δ := Real.sqrt_nonneg _
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _))
    (Real.sqrt_nonneg _)) h0)]
  rcases Nat.eq_zero_or_pos (E n).m with hm0 | hm0
  · have : ((E n).m : ℝ) = 0 := by exact_mod_cast hm0
    rw [this, div_zero, abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) h0
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm0
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
  have hdot : |(E n).fOV ω ⬝ᵥ (δ *ᵥ (E n).fV ω)|
      ≤ vnorm ((E n).fOV ω) * (frob δ * vnorm ((E n).fV ω)) :=
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left ((opBound_frob δ).2 _) (vnorm_nonneg _))
  rw [abs_div, abs_neg, Nat.abs_cast]
  change |(E n).fOV ω ⬝ᵥ (δ *ᵥ (E n).fV ω)| / (E n).m ≤ _
  calc |(E n).fOV ω ⬝ᵥ (δ *ᵥ (E n).fV ω)| / (E n).m
      ≤ vnorm ((E n).fOV ω) * (frob δ * vnorm ((E n).fV ω)) / (E n).m :=
        div_le_div_of_nonneg_right hdot hm.le
    _ ≤ _ := fGap_real hc0 h0 hT' hm (vnorm_nonneg _) (vnorm_nonneg _) hfO2 hf2

/-- `‖K‖_F ≤ (s/√z)√m√P/√T` for ridge weights with `‖S_O‖_op ≤ s√m` (from the trace bound of
`ridgeKernel_A_bounds`). -/
theorem frob_ridgeKernel_le {Pd : ℕ} (Sg : ℕ → Fin Pd → ℝ) {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s)
    (T m : ℕ) (hSO : OpBound (sigEval Sg T m) (s * Real.sqrt m)) :
    frob (ridgeKernel Sg z T m) ≤ s / Real.sqrt z * Real.sqrt m * Real.sqrt Pd / Real.sqrt T := by
  have htr := (ridgeKernel_A_bounds Sg hz T m hSO).2
  have hR : 0 ≤ s / Real.sqrt z * Real.sqrt m * Real.sqrt Pd / Real.sqrt T := by positivity
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp [ridgeKernel, frob]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp [frob]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set K := ridgeKernel Sg z T m
  have h1 : (Kᵀ * K).trace = m * ((1 / (m : ℝ)) • (Kᵀ * K)).trace := by
    rw [Matrix.trace_smul, smul_eq_mul]
    field_simp
  have h2 : (Kᵀ * K).trace ≤ (1 / 4) * (s ^ 2 / z * m * Pd / T) := by
    rw [h1]
    calc (m : ℝ) * ((1 / (m : ℝ)) • (Kᵀ * K)).trace
        ≤ m * ((s * Real.sqrt m) ^ 2 * Pd / (4 * z * m * T)) :=
          mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)
      _ = (1 / 4) * (s ^ 2 / z * m * Pd / T) := by
          rw [mul_pow, Real.sq_sqrt hm'.le]
          field_simp
  have hx : 0 ≤ s ^ 2 / z * m * Pd / T := by positivity
  have hR2 : (s / Real.sqrt z * Real.sqrt m * Real.sqrt Pd / Real.sqrt T) ^ 2
      = s ^ 2 / z * m * Pd / T := by
    rw [div_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hm'.le,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hT'.le]
  have h3 : frob K ^ 2 ≤ (s / Real.sqrt z * Real.sqrt m * Real.sqrt Pd / Real.sqrt T) ^ 2 := by
    rw [frob_sq_eq_trace, hR2]
    linarith
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hR two_ne_zero).1 h3

/-- **`𝓛̂`, discarded directions**: `𝓛̂(f̂) − 𝓛̂(f̂^J) = o_p(1)` (Step 4 of the proof of
Proposition G.3; trace bound of Lemma G.2). -/
theorem disc_Lhat [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).Lhat
      - ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).Lhat) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  obtain ⟨p, hp⟩ := hG.PT
  have hzs := inv_sqrt_z_bigOP hG
  have hQ : BigOP P (fun n ω => (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
      * Real.sqrt p) :=
    BigOP.of_abs_le' ((hs₀.mul' hzs).mul' (BigOP.const' (3 * Real.sqrt p))) fun n ω =>
      le_of_eq (by congr 1; ring)
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [hG.T_tendsto.eventually_ge_atTop 1, hp] with n hT hpn
  intro ω
  obtain ⟨h0, hS, hSO, hSJ, hSJO, -, -, -⟩ := hb n ω
  have hz := hG.z_pos n ω
  rw [Lhat_sub_eq]
  beta_reduce
  obtain ⟨-, p2, -, -⟩ := paper_lem_feedback_perturbation
    (sigTrain (fun t => (D n).sig (E n) t ω) (E n).T)
    (sigTrain (fun t => (D n).sigJ (E n) (UJ n) t ω) (E n).T)
    (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)
    (sigEval (fun t => (D n).sigJ (E n) (UJ n) t ω) (E n).T (E n).m) hz hS hSJ hSJO
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  have q2 : |(Matrix.diagonal (fun _ => (1 : ℝ)) * (K₁ᵀ * K₁ - K₂ᵀ * K₂)).trace|
      ≤ 1 * frob (K₁ - K₂) * (frob K₁ + frob K₂) := p2 (fun _ => 1) 1 opBound_diagonal_one
  have hF1 : frob K₁ ≤ s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m * Real.sqrt (Pd n)
      / Real.sqrt (E n).T := frob_ridgeKernel_le _ hz h0 _ _ hSO
  have hF2 : frob K₂ ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      * Real.sqrt (Pd n) / Real.sqrt (E n).T :=
    frob_ridgeKernel_le _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
  have hc0 : 0 ≤ frob (K₁ - K₂) := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
      * Real.sqrt p := by positivity
  rw [abs_div, Nat.abs_cast, abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc0
    (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hQ0)]
  rcases Nat.eq_zero_or_pos (E n).m with hm0 | hm0
  · have : ((E n).m : ℝ) = 0 := by exact_mod_cast hm0
    rw [this, div_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hQ0
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm0
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
  calc |(Matrix.diagonal (fun _ => (1 : ℝ)) * (K₁ᵀ * K₁ - K₂ᵀ * K₂)).trace| / (E n).m
      ≤ frob (K₁ - K₂) * (frob K₁ + frob K₂) / (E n).m :=
        div_le_div_of_nonneg_right (by linarith) hm.le
    _ ≤ _ := Lhat_real hc0 (by positivity) (Nat.cast_nonneg _) hT' hm
        (le_of_le_of_eq (add_le_add hF1 hF2) (by ring)) hpn

/-- The `𝓑̂` difference of two kernels: `𝓑̂₁ − 𝓑̂₂ = −(δf)'(g₁ + g₂)/m`, `δ = K₁ − K₂`,
`g_i = f_O − K_i f`. -/
theorem Bhat_sub_eq (F : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin F.m) (Fin F.T) ℝ) (ω : Ω) :
    (F.sampleK K₁ ω).Bhat - (F.sampleK K₂ ω).Bhat
      = -(((K₁ ω - K₂ ω) *ᵥ fun s : Fin F.T => F.f s ω)
          ⬝ᵥ (((fun t : Fin F.m => F.f (F.T + (t : ℕ)) ω) - K₁ ω *ᵥ fun s : Fin F.T => F.f s ω)
          + ((fun t : Fin F.m => F.f (F.T + (t : ℕ)) ω) - K₂ ω *ᵥ fun s : Fin F.T => F.f s ω)))
        / F.m := by
  simp only [Sample.Bhat, avgO, Experiment.sampleK, Sample.fs, Matrix.sub_mulVec, dotProduct,
    Pi.sub_apply, Pi.add_apply]
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The `E_OOS[y f̂]` difference of two kernels: `y_O'(K₁ − K₂)y/m`. -/
theorem yfhat_sub_eq (F : Experiment Ω) (K₁ K₂ : Ω → Matrix (Fin F.m) (Fin F.T) ℝ) (ω : Ω) :
    avgO (fun t => (F.sampleK K₁ ω).yO t * (F.sampleK K₁ ω).fhat t)
      - avgO (fun t => (F.sampleK K₂ ω).yO t * (F.sampleK K₂ ω).fhat t)
      = ((F.sampleK K₁ ω).yO ⬝ᵥ ((K₁ ω - K₂ ω) *ᵥ (F.sampleK K₁ ω).yIS)) / F.m := by
  simp only [avgO, Experiment.sampleK, Sample.fhat, Sample.yO, Sample.yIS, Matrix.sub_mulVec,
    dotProduct, Pi.sub_apply, Pi.add_apply]
  rw [div_sub_div_same, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **`𝓑̂`, discarded directions**: `𝓑̂(f̂) − 𝓑̂(f̂^J) = o_p(1)` (Step 4 of the proof of
Proposition G.3: `g − g^J = −δf`). -/
theorem disc_Bhat [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).Bhat
      - ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).Bhat) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  have hzs := inv_sqrt_z_bigOP hG
  have hss : BigOP P (fun n ω => Real.sqrt (s₀ n ω)) := hs₀.sqrt
  have hQ : BigOP P (fun n ω => Real.sqrt (s₀ n ω) * (2 * (Real.sqrt (s₀ n ω)
      + (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
        * Real.sqrt (s₀ n ω) / 2))) := by
    refine BigOP.of_abs_le' (hss.mul' ((hss.add' ((hs₀.mul' hzs).mul' hss |>.mul'
      (BigOP.const' (3 / 2)))).mul' (BigOP.const' 2))) fun n ω => le_of_eq ?_
    congr 1
    ring
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [hG.T_tendsto.eventually_ge_atTop 1] with n hT
  intro ω
  obtain ⟨h0, -, hSO, -, hSJO, hf2, -, hfO2⟩ := hb n ω
  have hz := hG.z_pos n ω
  rw [Bhat_sub_eq]
  beta_reduce
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  set f : Fin (E n).T → ℝ := fun s => (E n).f s ω with hf
  set fO : Fin (E n).m → ℝ := fun t => (E n).f ((E n).T + (t : ℕ)) ω with hfO
  have hc0 : 0 ≤ frob (K₁ - K₂) := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Real.sqrt (s₀ n ω) * (2 * (Real.sqrt (s₀ n ω)
      + (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
        * Real.sqrt (s₀ n ω) / 2)) := by positivity
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _))
    (Real.sqrt_nonneg _)) hQ0)]
  rcases Nat.eq_zero_or_pos (E n).m with hm0 | hm0
  · have : ((E n).m : ℝ) = 0 := by exact_mod_cast hm0
    rw [this, div_zero, abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hQ0
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm0
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < (E n).T := by linarith
  have hk1 : OpBound K₁ (s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) := ridgeKernel_opBound' _ hz h0 _ _ hSO
  have hk2 : OpBound K₂ (2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) :=
    ridgeKernel_opBound' _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
  have hfn : vnorm f / Real.sqrt (E n).T ≤ Real.sqrt (s₀ n ω) :=
    div_sqrt_le_of_sq_le hT0 h0 (vnorm_nonneg _) hf2
  have hfOn : vnorm fO / Real.sqrt (E n).m ≤ Real.sqrt (s₀ n ω) :=
    div_sqrt_le_of_sq_le hm h0 (vnorm_nonneg _) hfO2
  -- `‖g_i‖/√m ≤ √s₀ + (s_i/√z)√s₀`
  have hg : ∀ (K : Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (si : ℝ), 0 ≤ si →
      OpBound K (si / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T) →
      vnorm (fO - K *ᵥ f) / Real.sqrt (E n).m
        ≤ Real.sqrt (s₀ n ω) + si / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω) := by
    intro K si hsi hK
    have hsm := Real.sqrt_pos.2 hm
    have hsT := Real.sqrt_pos.2 hT0
    rw [div_le_iff₀ hsm]
    have h1 := vnorm_sub_le' fO (K *ᵥ f)
    have h2 := hK.2 f
    have h3 : vnorm fO ≤ Real.sqrt (s₀ n ω) * Real.sqrt (E n).m := by
      rwa [div_le_iff₀ hsm] at hfOn
    have h4 : vnorm f ≤ Real.sqrt (s₀ n ω) * Real.sqrt (E n).T := by
      rwa [div_le_iff₀ hsT] at hfn
    have h5 : si / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm f
        ≤ si / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω) * Real.sqrt (E n).m := by
      calc si / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm f
          ≤ si / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T
            * (Real.sqrt (s₀ n ω) * Real.sqrt (E n).T) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = si / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω) * Real.sqrt (E n).m := by
            field_simp
    nlinarith
  have hd : |-(((K₁ - K₂) *ᵥ f) ⬝ᵥ ((fO - K₁ *ᵥ f) + (fO - K₂ *ᵥ f))) / (E n).m|
      ≤ frob (K₁ - K₂) * vnorm f * (vnorm (fO - K₁ *ᵥ f) + vnorm (fO - K₂ *ᵥ f)) / (E n).m := by
    rw [abs_div, abs_neg, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ hm.le
    refine (abs_dot_le _ _).trans ?_
    exact mul_le_mul ((opBound_frob _).2 f) (vnorm_add_le _ _) (vnorm_nonneg _)
      (mul_nonneg hc0 (vnorm_nonneg _))
  refine field_bound (X := Real.sqrt (s₀ n ω)) (Y := 2 * (Real.sqrt (s₀ n ω)
      + (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
        * Real.sqrt (s₀ n ω) / 2)) hc0 (vnorm_nonneg _)
    (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) hT' hm hd hfn ?_
  rw [add_div]
  refine (add_le_add (hg K₁ (s₀ n ω) h0 hk1) (hg K₂ (2 * s₀ n ω) (by positivity) hk2)).trans
    (le_of_eq ?_)
  ring

/-- **`E_OOS[y f̂]`, discarded directions**: the difference is `y_O'δy/m = o_p(1)`. -/
theorem disc_yfhat [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      avgO (fun t => ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).yO t
        * ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).fhat t)
      - avgO (fun t => ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).yO t
        * ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
          ω).fhat t)) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  have hη := evalNoise_bigOP (P := P) hG.innov hA.sig2_const
  set dη : ℕ → Ω → ℝ := fun n ω =>
    (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m with hdη
  have hss : BigOP P (fun n ω => Real.sqrt (s₀ n ω)) := hs₀.sqrt
  have hQ : BigOP P (fun n ω => 2 * Real.sqrt (s₀ n ω)
      * (Real.sqrt (s₀ n ω) + Real.sqrt (dη n ω))) :=
    BigOP.of_abs_le' ((hss.mul' (BigOP.const' 2)).mul' (hss.add' hη.sqrt)) fun n ω =>
      le_of_eq (by congr 1; ring)
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [hG.T_tendsto.eventually_ge_atTop 1] with n hT
  intro ω
  obtain ⟨h0, -, -, -, -, hf2, he2, hfO2⟩ := hb n ω
  rw [yfhat_sub_eq]
  beta_reduce
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  have hc0 : 0 ≤ frob (K₁ - K₂) := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ 2 * Real.sqrt (s₀ n ω) * (Real.sqrt (s₀ n ω) + Real.sqrt (dη n ω)) := by
    positivity
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _))
    (Real.sqrt_nonneg _)) hQ0)]
  rcases Nat.eq_zero_or_pos (E n).m with hm0 | hm0
  · have : ((E n).m : ℝ) = 0 := by exact_mod_cast hm0
    rw [this, div_zero, abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hQ0
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm0
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < (E n).T := by linarith
  -- `‖y‖/√T ≤ 2√s₀`
  have hy : vnorm ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
      ω).yIS / Real.sqrt (E n).T ≤ 2 * Real.sqrt (s₀ n ω) := by
    have h1 : vnorm ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
        (zg u n ω') ω') ω).yIS ≤ vnorm ((E n).fV ω) + vnorm ((E n).epsV ω) := vnorm_add_le _ _
    have h2 := div_sqrt_le_of_sq_le hT0 h0 (vnorm_nonneg _) hf2
    have h3 := div_sqrt_le_of_sq_le hT0 h0 (vnorm_nonneg _) he2
    calc _ ≤ (vnorm ((E n).fV ω) + vnorm ((E n).epsV ω)) / Real.sqrt (E n).T :=
          div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = vnorm ((E n).fV ω) / Real.sqrt (E n).T + vnorm ((E n).epsV ω) / Real.sqrt (E n).T :=
          add_div _ _ _
      _ ≤ 2 * Real.sqrt (s₀ n ω) := by linarith
  -- `‖y_O‖/√m ≤ √s₀ + √dη`
  have hyO : vnorm ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
      ω).yO / Real.sqrt (E n).m ≤ Real.sqrt (s₀ n ω) + Real.sqrt (dη n ω) := by
    have h1 : vnorm ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
        (zg u n ω') ω') ω).yO ≤ vnorm ((E n).fOV ω)
          + vnorm (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω) :=
      vnorm_add_le _ _
    have h2 := div_sqrt_le_of_sq_le hm h0 (vnorm_nonneg _) hfO2
    have hd0 : 0 ≤ dη n ω := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm.le
    have h3 : vnorm (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω)
        / Real.sqrt (E n).m ≤ Real.sqrt (dη n ω) := by
      refine div_sqrt_le_of_sq_le hm hd0 (vnorm_nonneg _) (le_of_eq ?_)
      rw [vnorm_sq, hdη]
      simp only [dotProduct, sq]
      field_simp
    calc _ ≤ (vnorm ((E n).fOV ω)
          + vnorm (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω))
            / Real.sqrt (E n).m := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add h2 h3
  have hd : |((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
        ω).yO ⬝ᵥ ((K₁ - K₂) *ᵥ ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).yIS) / (E n).m|
      ≤ frob (K₁ - K₂) * vnorm ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).yIS
        * vnorm ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
          (zg u n ω') ω') ω).yO / (E n).m := by
    rw [abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ((abs_dot_le _ _).trans ?_) hm.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((opBound_frob _).2 _) (vnorm_nonneg _)
  exact field_bound hc0 (vnorm_nonneg _) (vnorm_nonneg _) hT' hm hd hy hyO

/-- Pivot normalization: `√T(c x y/m) = (cT/√m)(x/√T)(y/√m)` (`T, m > 0`). -/
theorem norm_id_piv {c x y T m : ℝ} (hT : 0 < T) (hm : 0 < m) :
    Real.sqrt T * (c * x * y / m) = c * T / Real.sqrt m * (x / Real.sqrt T) * (y / Real.sqrt m) := by
  rw [norm_id hT hm]
  have := Real.sqrt_pos.2 hT
  field_simp

/-- The signals are adapted: `S_s` is `𝒢_s`-measurable (`Z` is `𝓗_Z`-measurable and the
feedback uses `ε_1, …, ε_s`). -/
theorem sig_adapted {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) (n s : ℕ) (i : Fin (Pd n)) :
    Measurable[(E n).G s] fun ω => (D n).sig (E n) s ω i := by
  simp only [GeneralDesign.sig, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ((hG.Z_meas n s i).mono ((E n).H_le_G s) le_rfl).add
    (Finset.measurable_sum _ fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  exact ((E n).measurable_eps_G (by omega) (by omega)).mul_const _

/-- The signals of `S^J` are adapted. -/
theorem sigJ_adapted {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) (n : ℕ) {J : ℕ} (U : Matrix (Fin (Pd n)) (Fin J) ℝ)
    (s : ℕ) (i : Fin (Pd n)) :
    Measurable[(E n).G s] fun ω => (D n).sigJ (E n) U s ω i := by
  have hfeed : MeasVec ((E n).G s) (fun ω => (D n).feed (E n) s ω) := by
    intro k
    have e : (fun ω => (D n).feed (E n) s ω k)
        = fun ω => ∑ j ∈ Finset.range s, (E n).eps (s - j) ω * (D n).φ j k := by
      funext ω
      simp only [GeneralDesign.feed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    refine Finset.measurable_sum _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    exact ((E n).measurable_eps_G (by omega) (by omega)).mul_const _
  have hZ : MeasVec ((E n).G s) (fun ω => (D n).Z s ω) := fun k =>
    (hG.Z_meas n s k).mono ((E n).H_le_G s) le_rfl
  exact ((hZ.add ((MeasMat.const (U * Uᵀ)).mulVec hfeed)) i)

/-- `T, m ≥ 1` eventually under `GeneralHypRatio`. -/
theorem Tm_pos_eventually {P : Measure Ω} {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hG : GeneralHypRatio P E D z C sigLow) : ∀ᶠ n in atTop, 1 ≤ (E n).T ∧ 1 ≤ (E n).m := by
  obtain ⟨c, hc, hr⟩ := hG.ratio
  filter_upwards [hG.T_tendsto.eventually_ge_atTop 1, hr] with n hT hn
  refine ⟨hT, Nat.one_le_iff_ne_zero.2 fun hm => ?_⟩
  rw [hm, Nat.cast_zero, zero_div] at hn
  linarith

/-- **The evaluation martingale of the discarded directions** (Step 4 of the proof of
Proposition G.3): with
`δ = K − K^J` and `y` the training outcomes, `√T·2E_OOS[(δy)η] = o_p(1)` (Lenglart; rows of
`δ` adapted, conditional variance `≤ σ_ε²‖δ‖²‖y‖²/m²`). -/
theorem disc_mart [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω => Real.sqrt ((E n).T : ℝ) * (2 * avgO (fun t =>
      -((((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
          - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)
        *ᵥ ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
          ω).yIS) t * (E n).eps ((E n).T + (t : ℕ) + 1) ω))) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  set h : ∀ n, Fin (E n).m → Ω → ℝ := fun n t ω => -(2 * Real.sqrt ((E n).T : ℝ))
    * ((((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
        - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)
      *ᵥ ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
        ω).yIS) t with hhd
  have hGm : ∀ n, Monotone (E n).G := fun n _ _ hst => (E n).G_mono hst
  have hy : ∀ n, MeasVec ((E n).G (E n).T) (fun ω =>
      ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).yIS) :=
    fun n s => (((hG.innov n).f_meas s).mono ((E n).H_le_G _) le_rfl).add
      ((E n).measurable_eps_G (by omega) (by omega))
  have hzG : ∀ n, Measurable[(E n).G 0] (zg u n) := fun n =>
    (hG.z_meas n).mono ((E n).H_le_G 0) le_rfl
  have hh : ∀ n (t : Fin (E n).m), Measurable[(E n).G ((E n).T + (t : ℕ))] (h n t) := by
    intro n t
    simp only [hhd, Matrix.sub_mulVec, Pi.sub_apply]
    refine measurable_const.mul (Measurable.sub ?_ ?_)
    · exact ridgeKernel_mulVec_meas (hGm n) (Sg := fun ω s => (D n).sig (E n) s ω)
        (sig_adapted hG n) (hzG n) _ _ (hy n) t
    · exact ridgeKernel_mulVec_meas (hGm n) (Sg := fun ω s => (D n).sigJ (E n) (UJ n) s ω)
        (sigJ_adapted hG n (UJ n)) (hzG n) _ _ (hy n) t
  have hsum : LittleOP P (fun n ω => ∑ t : Fin (E n).m,
      (E n).sig2 ((E n).T + (t : ℕ) + 1) ω * h n t ω ^ 2 / ((E n).m : ℝ) ^ 2) := by
    have hQ : BigOP P (fun n ω => frob (((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
        - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω) * (E n).T / Real.sqrt (E n).m
          * (16 * |sigEps| * s₀ n ω)) :=
      ha.bigOP.mul' (BigOP.of_abs_le' (hs₀.mul' (BigOP.const' (16 * |sigEps|))) fun n ω =>
        le_of_eq (by congr 1; ring))
    refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
    filter_upwards [Tm_pos_eventually hG] with n hTm
    intro ω
    obtain ⟨hT, hm1⟩ := hTm
    obtain ⟨h0, -, -, -, -, hf2, he2, -⟩ := hb n ω
    have hsig : ∀ t : Fin (E n).m, (E n).sig2 ((E n).T + (t : ℕ) + 1) ω = sigEps := fun t =>
      hA.sig2_const n _ ω
    simp only [hsig]
    set δ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
      - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hδ
    set y := ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
      ω).yIS with hyd
    set c := frob δ with hcd
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hm : (1 : ℝ) ≤ (E n).m := by exact_mod_cast hm1
    have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
    have e1 : ∑ t : Fin (E n).m, sigEps * h n t ω ^ 2 / ((E n).m : ℝ) ^ 2
        = sigEps * (4 * (E n).T) * ((δ *ᵥ y) ⬝ᵥ (δ *ᵥ y)) / ((E n).m : ℝ) ^ 2 := by
      simp only [hhd, dotProduct]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [e1]
    have hy2 : vnorm y ^ 2 ≤ 4 * s₀ n ω * (E n).T := by
      have h1 : vnorm y ≤ vnorm ((E n).fV ω) + vnorm ((E n).epsV ω) := vnorm_add_le _ _
      have h2 : (vnorm ((E n).fV ω) + vnorm ((E n).epsV ω)) ^ 2
          ≤ 2 * (vnorm ((E n).fV ω) ^ 2 + vnorm ((E n).epsV ω) ^ 2) := by
        nlinarith [sq_nonneg (vnorm ((E n).fV ω) - vnorm ((E n).epsV ω))]
      calc vnorm y ^ 2 ≤ (vnorm ((E n).fV ω) + vnorm ((E n).epsV ω)) ^ 2 :=
            pow_le_pow_left₀ (vnorm_nonneg _) h1 2
        _ ≤ 4 * s₀ n ω * (E n).T := by linarith
    have hv : (δ *ᵥ y) ⬝ᵥ (δ *ᵥ y) ≤ c ^ 2 * (4 * s₀ n ω * (E n).T) := by
      rw [← vnorm_sq]
      calc vnorm (δ *ᵥ y) ^ 2 ≤ (c * vnorm y) ^ 2 :=
            pow_le_pow_left₀ (vnorm_nonneg _) ((opBound_frob δ).2 y) 2
        _ = c ^ 2 * vnorm y ^ 2 := by ring
        _ ≤ c ^ 2 * (4 * s₀ n ω * (E n).T) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg c)
    have hX0 : 0 ≤ (δ *ᵥ y) ⬝ᵥ (δ *ᵥ y) := dot_self_nonneg' _
    have hm0 : (0 : ℝ) < (E n).m := by linarith
    have hT0 : (0 : ℝ) < (E n).T := by linarith
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (E n).T),
      abs_of_nonneg hX0, abs_of_pos (by positivity : (0 : ℝ) < ((E n).m : ℝ) ^ 2)]
    have hR : 0 ≤ c * (E n).T / Real.sqrt (E n).m * (c * (E n).T / Real.sqrt (E n).m
        * (16 * |sigEps| * s₀ n ω)) := by positivity
    rw [abs_of_nonneg hR]
    generalize hq : Real.sqrt ((E n).m : ℝ) = q at hR ⊢
    have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 hm0
    have hmq : ((E n).m : ℝ) = q ^ 2 := by rw [← hq, Real.sq_sqrt hm0.le]
    rw [hmq] at hm ⊢
    have hq1 : 1 ≤ q ^ 2 := hm
    calc |sigEps| * (4 * (E n).T) * ((δ *ᵥ y) ⬝ᵥ (δ *ᵥ y)) / (q ^ 2) ^ 2
        ≤ |sigEps| * (4 * (E n).T) * (c ^ 2 * (4 * s₀ n ω * (E n).T)) / (q ^ 2) ^ 2 := by
          gcongr
      _ ≤ |sigEps| * (4 * (E n).T) * (c ^ 2 * (4 * s₀ n ω * (E n).T)) / q ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
      _ = c * (E n).T / q * (c * (E n).T / q * (16 * |sigEps| * s₀ n ω)) := by
          field_simp
          ring
  have key := evalMart_littleOP E C sigLow hG.innov h hh hsum
  refine LittleOP.congr_eventually key (Eventually.of_forall fun n ω => ?_)
  simp only [hhd, avgO]
  rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The pivot, discarded directions, without the martingale** (Step 4 of the proof of
Proposition G.3):
`√T(𝖯(f̂) − 𝖯(f̂^J) − 2E_OOS[−(δy)η]) = o_p(1)`. -/
theorem disc_pivot_rest [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω => Real.sqrt ((E n).T : ℝ) *
      (((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n)
            (zg u n ω') ω') ω).Lhat)
        - (((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω).mse
          - ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
            ω).Bhat
          - sigEps * (1 + ((E n).sampleK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n)
            (zg u n ω') ω') ω).Lhat))
        - 2 * avgO (fun t => -((((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω
            - ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω)
          *ᵥ ((E n).sampleK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
            ω).yIS) t * (E n).eps ((E n).T + (t : ℕ) + 1) ω))) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  have hzs := inv_sqrt_z_bigOP hG
  obtain ⟨p, hp⟩ := hG.PT
  have hss : BigOP P (fun n ω => Real.sqrt (s₀ n ω)) := hs₀.sqrt
  set Q : ℕ → Ω → ℝ := fun n ω => Real.sqrt (s₀ n ω) * ((s₀ n ω / Real.sqrt (zg u n ω)
      + 2 * s₀ n ω / Real.sqrt (zg u n ω)) * Real.sqrt (s₀ n ω))
    + |sigEps| * ((s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
      * Real.sqrt p)
    + 2 * (Real.sqrt (s₀ n ω) * (Real.sqrt (s₀ n ω)
        + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω))
      + Real.sqrt (s₀ n ω) * (s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω))) with hQd
  have hQ : BigOP P Q := by
    have h3 : BigOP P (fun n ω => s₀ n ω / Real.sqrt (zg u n ω)) :=
      BigOP.of_abs_le' (hs₀.mul' hzs) fun n ω => le_of_eq (by congr 1; ring)
    have h3' : BigOP P (fun n ω => 2 * s₀ n ω / Real.sqrt (zg u n ω)) :=
      BigOP.of_abs_le' (h3.mul' (BigOP.const' 2)) fun n ω => le_of_eq (by congr 1; ring)
    exact ((hss.mul' ((h3.add' h3').mul' hss)).add' ((BigOP.const' |sigEps|).mul'
      ((h3.add' h3').mul' (BigOP.const' (Real.sqrt p))))).add'
      ((BigOP.const' 2).mul' ((hss.mul' (hss.add' (h3'.mul' hss))).add'
        (hss.mul' (h3.mul' hss))))
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [Tm_pos_eventually hG, hp] with n hTm hpn
  intro ω
  obtain ⟨hT1, hm1⟩ := hTm
  obtain ⟨h0, hS, hSO, hSJ, hSJO, hf2, he2, hfO2⟩ := hb n ω
  have hz := hG.z_pos n ω
  have hpl := disc_pivot_le (E n) (fun t => (D n).sig (E n) t ω)
    (fun t => (D n).sigJ (E n) (UJ n) t ω) hz hS hSJ hSJO
    (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')
    (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω') ω rfl rfl sigEps
  beta_reduce at hpl
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  set c := frob (K₁ - K₂) with hcd
  set e := vnorm ((E n).epsV ω) with hed
  set f := vnorm ((E n).fV ω) with hfd
  set d1 := vnorm (K₁ *ᵥ (E n).epsV ω) with hd1
  set d2 := vnorm (K₂ *ᵥ (E n).epsV ω) with hd2
  set g := vnorm ((E n).fOV ω - K₂ *ᵥ (E n).fV ω) with hgd
  set F1 := frob K₁ with hF1d
  set F2 := frob K₂ with hF2d
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have he0 : 0 ≤ e := vnorm_nonneg _
  have hf0 : 0 ≤ f := vnorm_nonneg _
  have hd10 : 0 ≤ d1 := vnorm_nonneg _
  have hd20 : 0 ≤ d2 := vnorm_nonneg _
  have hg0 : 0 ≤ g := vnorm_nonneg _
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm1
  have hT0 : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT1
  have hsT : 0 < Real.sqrt (E n).T := Real.sqrt_pos.2 hT0
  have hsT1 : 1 ≤ Real.sqrt (E n).T := Real.one_le_sqrt.2 hT'
  have hsm : 0 < Real.sqrt (E n).m := Real.sqrt_pos.2 hm
  have hsz : 0 < Real.sqrt (zg u n ω) := Real.sqrt_pos.2 hz
  -- factor bounds
  have hk1 : OpBound K₁ (s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) := ridgeKernel_opBound' _ hz h0 _ _ hSO
  have hk2 : OpBound K₂ (2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) :=
    ridgeKernel_opBound' _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
  have hen : e / Real.sqrt (E n).T ≤ Real.sqrt (s₀ n ω) :=
    div_sqrt_le_of_sq_le hT0 h0 he0 he2
  have hfn : f / Real.sqrt (E n).T ≤ Real.sqrt (s₀ n ω) :=
    div_sqrt_le_of_sq_le hT0 h0 hf0 hf2
  have hfOn : vnorm ((E n).fOV ω) / Real.sqrt (E n).m ≤ Real.sqrt (s₀ n ω) :=
    div_sqrt_le_of_sq_le hm h0 (vnorm_nonneg _) hfO2
  have hKx : ∀ (K : Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (si x : ℝ) (v : Fin (E n).T → ℝ),
      0 ≤ si → OpBound K (si / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T) →
      vnorm v / Real.sqrt (E n).T ≤ x →
      vnorm (K *ᵥ v) / Real.sqrt (E n).m ≤ si / Real.sqrt (zg u n ω) * x := by
    intro K si x v hsi hK hv
    rw [div_le_iff₀ hsm]
    calc vnorm (K *ᵥ v) ≤ si / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T
          * vnorm v := hK.2 v
      _ = si / Real.sqrt (zg u n ω) * (vnorm v / Real.sqrt (E n).T) * Real.sqrt (E n).m := by
          field_simp
      _ ≤ si / Real.sqrt (zg u n ω) * x * Real.sqrt (E n).m := by gcongr
  have hd1n : d1 / Real.sqrt (E n).m ≤ s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω) :=
    hKx K₁ _ _ _ h0 hk1 hen
  have hd2n : d2 / Real.sqrt (E n).m
      ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω) :=
    hKx K₂ _ _ _ (by positivity) hk2 hen
  have hgn : g / Real.sqrt (E n).m
      ≤ Real.sqrt (s₀ n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω) := by
    have h1 := vnorm_sub_le' ((E n).fOV ω) (K₂ *ᵥ (E n).fV ω)
    have h2 := hKx K₂ _ _ _ (by positivity) hk2 hfn
    calc g / Real.sqrt (E n).m
        ≤ (vnorm ((E n).fOV ω) + vnorm (K₂ *ᵥ (E n).fV ω)) / Real.sqrt (E n).m :=
          div_le_div_of_nonneg_right h1 hsm.le
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add hfOn h2
  have hFn : (F1 + F2) / Real.sqrt (E n).m
      ≤ (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω)) * Real.sqrt p := by
    have h1 : F1 ≤ s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m * Real.sqrt (Pd n)
        / Real.sqrt (E n).T := frob_ridgeKernel_le _ hz h0 _ _ hSO
    have h2 : F2 ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m * Real.sqrt (Pd n)
        / Real.sqrt (E n).T :=
      frob_ridgeKernel_le _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
    have hPT : Real.sqrt (Pd n) / Real.sqrt (E n).T ≤ Real.sqrt p := by
      rw [← Real.sqrt_div' _ hT0.le]
      exact Real.sqrt_le_sqrt hpn
    rw [div_le_iff₀ hsm]
    calc F1 + F2 ≤ (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω))
          * (Real.sqrt (Pd n) / Real.sqrt (E n).T) * Real.sqrt (E n).m := by
          refine (add_le_add h1 h2).trans (le_of_eq ?_)
          field_simp
      _ ≤ _ := by gcongr
  -- the identity `√T · R = a · (bracket)`
  have hid : Real.sqrt (E n).T * (c * e * (d1 + d2) / (E n).m
        + |sigEps| * (c * (F1 + F2) / (E n).m) + 2 * (c * (g * e + f * d1) / (E n).m))
      = c * (E n).T / Real.sqrt (E n).m * ((e / Real.sqrt (E n).T) * ((d1 + d2) / Real.sqrt (E n).m)
        + |sigEps| * ((1 / Real.sqrt (E n).T) * ((F1 + F2) / Real.sqrt (E n).m))
        + 2 * ((e / Real.sqrt (E n).T) * (g / Real.sqrt (E n).m)
          + (f / Real.sqrt (E n).T) * (d1 / Real.sqrt (E n).m))) := by
    have h1 : ((E n).T : ℝ) = Real.sqrt (E n).T * Real.sqrt (E n).T :=
      (Real.mul_self_sqrt hT0.le).symm
    have h2 : ((E n).m : ℝ) = Real.sqrt (E n).m * Real.sqrt (E n).m :=
      (Real.mul_self_sqrt hm.le).symm
    generalize Real.sqrt ((E n).T : ℝ) = r at h1 hsT ⊢
    generalize Real.sqrt ((E n).m : ℝ) = q at h2 hsm ⊢
    rw [h1, h2]
    field_simp
  have hbr : (e / Real.sqrt (E n).T) * ((d1 + d2) / Real.sqrt (E n).m)
        + |sigEps| * ((1 / Real.sqrt (E n).T) * ((F1 + F2) / Real.sqrt (E n).m))
        + 2 * ((e / Real.sqrt (E n).T) * (g / Real.sqrt (E n).m)
          + (f / Real.sqrt (E n).T) * (d1 / Real.sqrt (E n).m)) ≤ Q n ω := by
    have hen0 : 0 ≤ e / Real.sqrt (E n).T := by positivity
    have hfn0 : 0 ≤ f / Real.sqrt (E n).T := by positivity
    have h1T : 1 / Real.sqrt (E n).T ≤ 1 := by rw [div_le_one hsT]; exact hsT1
    have hFn0 : 0 ≤ (F1 + F2) / Real.sqrt (E n).m :=
      div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsm.le
    have hdd : (d1 + d2) / Real.sqrt (E n).m ≤ (s₀ n ω / Real.sqrt (zg u n ω)
        + 2 * s₀ n ω / Real.sqrt (zg u n ω)) * Real.sqrt (s₀ n ω) := by
      rw [add_div]; linarith
    have hs0 := Real.sqrt_nonneg (s₀ n ω)
    have b1 : (e / Real.sqrt (E n).T) * ((d1 + d2) / Real.sqrt (E n).m)
        ≤ Real.sqrt (s₀ n ω) * ((s₀ n ω / Real.sqrt (zg u n ω)
          + 2 * s₀ n ω / Real.sqrt (zg u n ω)) * Real.sqrt (s₀ n ω)) :=
      mul_le_mul hen hdd (div_nonneg (add_nonneg hd10 hd20) hsm.le) hs0
    have b2 : (1 / Real.sqrt (E n).T) * ((F1 + F2) / Real.sqrt (E n).m)
        ≤ (s₀ n ω / Real.sqrt (zg u n ω) + 2 * s₀ n ω / Real.sqrt (zg u n ω)) * Real.sqrt p :=
      (mul_le_of_le_one_left hFn0 h1T).trans hFn
    have b3 : (e / Real.sqrt (E n).T) * (g / Real.sqrt (E n).m)
        ≤ Real.sqrt (s₀ n ω) * (Real.sqrt (s₀ n ω)
          + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω)) :=
      mul_le_mul hen hgn (div_nonneg hg0 hsm.le) hs0
    have b4 : (f / Real.sqrt (E n).T) * (d1 / Real.sqrt (E n).m)
        ≤ Real.sqrt (s₀ n ω) * (s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω)) :=
      mul_le_mul hfn hd1n (div_nonneg hd10 hsm.le) hs0
    have b2' := mul_le_mul_of_nonneg_left b2 (abs_nonneg sigEps)
    simp only [hQd]
    linarith
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hpl (Real.sqrt_nonneg _)).trans ?_
  rw [hid]
  refine le_trans ?_ (le_abs_self _)
  exact mul_le_mul_of_nonneg_left hbr (by positivity)

/-- **`σ_V²`, discarded directions** (Step 4 of the proof of Proposition G.3:
`T|tr(A²) − tr(A^{J2})| ≤ T‖A − A^J‖_F(‖A‖_F + ‖A^J‖_F)`). -/
theorem disc_sigV2 [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      ((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sigV2 ω
      - ((E n).withK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sigV2
        ω) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  have hzs := inv_sqrt_z_bigOP hG
  obtain ⟨p, hp⟩ := hG.PT
  have hk1 : BigOP P (fun n ω => s₀ n ω / Real.sqrt (zg u n ω)) :=
    BigOP.of_abs_le' (hs₀.mul' hzs) fun n ω => le_of_eq (by congr 1; ring)
  have hk2 : BigOP P (fun n ω => 2 * s₀ n ω / Real.sqrt (zg u n ω)) :=
    BigOP.of_abs_le' (hk1.mul' (BigOP.const' 2)) fun n ω => le_of_eq (by congr 1; ring)
  have hQ := (BigOP.const' 2).mul' ((hk1.add' hk2).mul'
    ((hk1.mul' (hk1.mul' (BigOP.const' (Real.sqrt p)))).add'
      (hk2.mul' (hk2.mul' (BigOP.const' (Real.sqrt p))))))
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [Tm_pos_eventually hG, hp] with n hTm hpn
  intro ω
  obtain ⟨hT1, hm1⟩ := hTm
  obtain ⟨h0, -, hSO, -, hSJO, -, -, -⟩ := hb n ω
  have hz := hG.z_pos n ω
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  show |2 * ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * (K₁ᵀ * K₁ * (K₁ᵀ * K₁)).trace
      - 2 * ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * (K₂ᵀ * K₂ * (K₂ᵀ * K₂)).trace| ≤ _
  rw [← mul_sub]
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm1
  have hT0 : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT1
  have hsT : 0 < Real.sqrt (E n).T := Real.sqrt_pos.2 hT0
  have hsz : 0 < Real.sqrt (zg u n ω) := Real.sqrt_pos.2 hz
  set c := frob (K₁ - K₂) with hcd
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hκ₁ : 0 ≤ s₀ n ω / Real.sqrt (zg u n ω) := by positivity
  have hκ₂ : 0 ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) := by positivity
  have hk1' : OpBound K₁ (s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) := ridgeKernel_opBound' _ hz h0 _ _ hSO
  have hk2' : OpBound K₂ (2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) :=
    ridgeKernel_opBound' _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
  have hPT : Real.sqrt (Pd n) / Real.sqrt (E n).T ≤ Real.sqrt p := by
    rw [← Real.sqrt_div' _ hT0.le]
    exact Real.sqrt_le_sqrt hpn
  have hF : ∀ (K : Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (κ : ℝ), 0 ≤ κ →
      frob K ≤ κ * Real.sqrt (E n).m * Real.sqrt (Pd n) / Real.sqrt (E n).T →
      frob K ≤ κ * Real.sqrt p * Real.sqrt (E n).m := by
    intro K κ hκ h
    calc frob K ≤ κ * Real.sqrt (E n).m * Real.sqrt (Pd n) / Real.sqrt (E n).T := h
      _ = κ * Real.sqrt (E n).m * (Real.sqrt (Pd n) / Real.sqrt (E n).T) := by ring
      _ ≤ κ * Real.sqrt (E n).m * Real.sqrt p :=
          mul_le_mul_of_nonneg_left hPT (by positivity)
      _ = κ * Real.sqrt p * Real.sqrt (E n).m := by ring
  have hF1 := hF K₁ _ hκ₁ (frob_ridgeKernel_le _ hz h0 _ _ hSO)
  have hF2 := hF K₂ _ hκ₂
    (frob_ridgeKernel_le _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring))))
  -- trace algebra
  have hΔ : K₁ᵀ * (K₁ - K₂) + (K₁ - K₂)ᵀ * K₂ = K₁ᵀ * K₁ - K₂ᵀ * K₂ := by
    rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]
    abel
  have hX : K₁ᵀ * K₁ * (K₁ᵀ * K₁) - K₂ᵀ * K₂ * (K₂ᵀ * K₂)
      = K₁ᵀ * (K₁ - K₂) * (K₁ᵀ * K₁) + (K₁ - K₂)ᵀ * K₂ * (K₁ᵀ * K₁)
        + (K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂)) + (K₂ᵀ * K₂) * ((K₁ - K₂)ᵀ * K₂) := by
    calc K₁ᵀ * K₁ * (K₁ᵀ * K₁) - K₂ᵀ * K₂ * (K₂ᵀ * K₂)
        = (K₁ᵀ * K₁ - K₂ᵀ * K₂) * (K₁ᵀ * K₁) + (K₂ᵀ * K₂) * (K₁ᵀ * K₁ - K₂ᵀ * K₂) := by
          rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = (K₁ᵀ * (K₁ - K₂) + (K₁ - K₂)ᵀ * K₂) * (K₁ᵀ * K₁)
          + (K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂) + (K₁ - K₂)ᵀ * K₂) := by rw [hΔ]
      _ = _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
  have htr : (K₁ᵀ * K₁ * (K₁ᵀ * K₁)).trace - (K₂ᵀ * K₂ * (K₂ᵀ * K₂)).trace
      = (K₁ᵀ * (K₁ - K₂) * (K₁ᵀ * K₁)).trace + ((K₁ - K₂)ᵀ * K₂ * (K₁ᵀ * K₁)).trace
        + ((K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂))).trace + ((K₂ᵀ * K₂) * ((K₁ - K₂)ᵀ * K₂)).trace := by
    rw [← Matrix.trace_sub, hX, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  rw [htr]
  set k₁ := s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T with hk₁d
  set k₂ := 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T with hk₂d
  have hk₁0 : 0 ≤ k₁ := hk1'.1
  have hk₂0 : 0 ≤ k₂ := hk2'.1
  have hA1 : frob (K₁ᵀ * (K₁ - K₂)) ≤ k₁ * c := frob_mul_le_left hk1'.transpose _
  have hB1 : frob ((K₁ - K₂)ᵀ * K₂) ≤ c * k₂ := by
    have := frob_mul_le_right (K₁ - K₂)ᵀ hk2'
    rwa [frob_transpose] at this
  have hX1 : frob (K₁ᵀ * K₁) ≤ k₁ * frob K₁ := frob_mul_le_left hk1'.transpose _
  have hX2 : frob (K₂ᵀ * K₂) ≤ k₂ * frob K₂ := frob_mul_le_left hk2'.transpose _
  have t1 := abs_trace_mul_le_frob (K₁ᵀ * (K₁ - K₂)) (K₁ᵀ * K₁)
  have t2 := abs_trace_mul_le_frob ((K₁ - K₂)ᵀ * K₂) (K₁ᵀ * K₁)
  have t3 := abs_trace_mul_le_frob (K₂ᵀ * K₂) (K₁ᵀ * (K₁ - K₂))
  have t4 := abs_trace_mul_le_frob (K₂ᵀ * K₂) ((K₁ - K₂)ᵀ * K₂)
  have f0 : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), 0 ≤ frob M := fun M => Real.sqrt_nonneg _
  have hsum : |(K₁ᵀ * (K₁ - K₂) * (K₁ᵀ * K₁)).trace + ((K₁ - K₂)ᵀ * K₂ * (K₁ᵀ * K₁)).trace
        + ((K₂ᵀ * K₂) * (K₁ᵀ * (K₁ - K₂))).trace + ((K₂ᵀ * K₂) * ((K₁ - K₂)ᵀ * K₂)).trace|
      ≤ c * (k₁ + k₂) * (k₁ * frob K₁ + k₂ * frob K₂) := by
    refine (abs_add4_le _ _ _ _).trans ?_
    have e1 := t1.trans (mul_le_mul hA1 hX1 (f0 _) (by positivity))
    have e2 := t2.trans (mul_le_mul hB1 hX1 (f0 _) (by positivity))
    have e3 := t3.trans (mul_le_mul hX2 hA1 (f0 _) (mul_nonneg hk₂0 (f0 _)))
    have e4 := t4.trans (mul_le_mul hX2 hB1 (f0 _) (mul_nonneg hk₂0 (f0 _)))
    nlinarith [e1, e2, e3, e4]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (E n).T / ((E n).m : ℝ) ^ 2)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [abs_of_nonneg (by positivity)]
  exact sigV2_real hc0 hκ₁ hκ₂ hT' hm (f0 _) (f0 _) hF1 hF2

/-- **`T T_OOS⁻²‖q̂_OOS‖²`, discarded directions** (Step 4 of the proof of Proposition G.3:
`q̂ − q̂^J = δ'(Ky − y_O) + K^J'δy`). -/
theorem disc_Qhat [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      ((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).Qhat ω
      - ((E n).withK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).Qhat
        ω) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  have hzs := inv_sqrt_z_bigOP hG
  have hη := evalNoise_bigOP (P := P) hG.innov hA.sig2_const
  have hss : BigOP P (fun n ω => Real.sqrt (s₀ n ω)) := hs₀.sqrt
  have hsη := hη.sqrt
  have hk1 : BigOP P (fun n ω => s₀ n ω / Real.sqrt (zg u n ω)) :=
    BigOP.of_abs_le' (hs₀.mul' hzs) fun n ω => le_of_eq (by congr 1; ring)
  have hk2 : BigOP P (fun n ω => 2 * s₀ n ω / Real.sqrt (zg u n ω)) :=
    BigOP.of_abs_le' (hk1.mul' (BigOP.const' 2)) fun n ω => le_of_eq (by congr 1; ring)
  -- `G_i = 2κ_i√s₀ + √s₀ + √dη`, `H = 2√s₀`
  have hG1 := ((BigOP.const' 2).mul' (hk1.mul' hss)).add' (hss.add' hsη)
  have hG2 := ((BigOP.const' 2).mul' (hk2.mul' hss)).add' (hss.add' hsη)
  have hQ := (BigOP.const' 1).mul' ((hG1.add' (hk2.mul' ((BigOP.const' 2).mul' hss))).mul'
    ((hk1.mul' hG1).add' (hk2.mul' hG2)))
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [Tm_pos_eventually hG] with n hTm
  intro ω
  obtain ⟨hT1, hm1⟩ := hTm
  obtain ⟨h0, -, hSO, -, hSJO, hf2, he2, hfO2⟩ := hb n ω
  have hz := hG.z_pos n ω
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  set y : Fin (E n).T → ℝ := fun s => (E n).f s ω + (E n).eps ((s : ℕ) + 1) ω with hyd
  set yO : Fin (E n).m → ℝ :=
    fun t => (E n).f ((E n).T + (t : ℕ)) ω + (E n).eps ((E n).T + (t : ℕ) + 1) ω with hyOd
  show |((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (K₁ᵀ *ᵥ (K₁ *ᵥ y - yO))
      - ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (K₂ᵀ *ᵥ (K₂ *ᵥ y - yO))| ≤ _
  rw [← mul_sub]
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm1
  have hT0 : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT1
  have hsT : 0 < Real.sqrt (E n).T := Real.sqrt_pos.2 hT0
  have hsm : 0 < Real.sqrt (E n).m := Real.sqrt_pos.2 hm
  have hsz : 0 < Real.sqrt (zg u n ω) := Real.sqrt_pos.2 hz
  set c := frob (K₁ - K₂) with hcd
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hκ₁ : 0 ≤ s₀ n ω / Real.sqrt (zg u n ω) := by positivity
  have hκ₂ : 0 ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) := by positivity
  have hk1' : OpBound K₁ (s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) := ridgeKernel_opBound' _ hz h0 _ _ hSO
  have hk2' : OpBound K₂ (2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
      / Real.sqrt (E n).T) :=
    ridgeKernel_opBound' _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
  set dη := (∑ t : Fin (E n).m, (E n).eps ((E n).T + (t : ℕ) + 1) ω ^ 2) / (E n).m with hdηd
  have hd0 : 0 ≤ dη := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm.le
  -- `‖y‖ ≤ 2√s₀√T`, `‖y_O‖ ≤ (√s₀ + √dη)√m`
  have hyle : vnorm y ≤ 2 * Real.sqrt (s₀ n ω) * Real.sqrt (E n).T := by
    have h1 : vnorm y ≤ vnorm ((E n).fV ω) + vnorm ((E n).epsV ω) := vnorm_add_le _ _
    have h2 := div_sqrt_le_of_sq_le hT0 h0 (vnorm_nonneg _) hf2
    have h3 := div_sqrt_le_of_sq_le hT0 h0 (vnorm_nonneg _) he2
    rw [div_le_iff₀ hsT] at h2 h3
    linarith
  have hyOle : vnorm yO ≤ (Real.sqrt (s₀ n ω) + Real.sqrt dη) * Real.sqrt (E n).m := by
    have h1 : vnorm yO ≤ vnorm ((E n).fOV ω)
        + vnorm (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω) := vnorm_add_le _ _
    have h2 := div_sqrt_le_of_sq_le hm h0 (vnorm_nonneg _) hfO2
    have h3 : vnorm (fun t : Fin (E n).m => (E n).eps ((E n).T + (t : ℕ) + 1) ω)
        / Real.sqrt (E n).m ≤ Real.sqrt dη := by
      refine div_sqrt_le_of_sq_le hm hd0 (vnorm_nonneg _) (le_of_eq ?_)
      rw [vnorm_sq, hdηd]
      simp only [dotProduct, sq]
      field_simp
    rw [div_le_iff₀ hsm] at h2 h3
    linarith
  have hgle : ∀ (K : Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (κ : ℝ), 0 ≤ κ →
      OpBound K (κ * Real.sqrt (E n).m / Real.sqrt (E n).T) →
      vnorm (K *ᵥ y - yO)
        ≤ (2 * (κ * Real.sqrt (s₀ n ω)) + (Real.sqrt (s₀ n ω) + Real.sqrt dη))
          * Real.sqrt (E n).m := by
    intro K κ hκ hK
    calc vnorm (K *ᵥ y - yO) ≤ vnorm (K *ᵥ y) + vnorm yO := vnorm_sub_le' _ _
      _ ≤ κ * Real.sqrt (E n).m / Real.sqrt (E n).T * (2 * Real.sqrt (s₀ n ω) * Real.sqrt (E n).T)
          + (Real.sqrt (s₀ n ω) + Real.sqrt dη) * Real.sqrt (E n).m :=
          add_le_add ((hK.2 y).trans (mul_le_mul_of_nonneg_left hyle hK.1)) hyOle
      _ = _ := by field_simp
  have hu : vnorm (K₁ᵀ *ᵥ (K₁ *ᵥ y - yO) - K₂ᵀ *ᵥ (K₂ *ᵥ y - yO))
      ≤ c * (vnorm (K₁ *ᵥ y - yO) + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m
        / Real.sqrt (E n).T * vnorm y) := by
    have e : K₁ᵀ *ᵥ (K₁ *ᵥ y - yO) - K₂ᵀ *ᵥ (K₂ *ᵥ y - yO)
        = (K₁ - K₂)ᵀ *ᵥ (K₁ *ᵥ y - yO) + K₂ᵀ *ᵥ ((K₁ - K₂) *ᵥ y) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]
      abel
    rw [e]
    refine (vnorm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ((opBound_frob _).transpose.2 _) ?_
    calc vnorm (K₂ᵀ *ᵥ ((K₁ - K₂) *ᵥ y))
        ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T
          * vnorm ((K₁ - K₂) *ᵥ y) := hk2'.transpose.2 _
      _ ≤ 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T
          * (c * vnorm y) := mul_le_mul_of_nonneg_left ((opBound_frob _).2 y) hk2'.1
      _ = _ := by ring
  have hsum : vnorm (K₁ᵀ *ᵥ (K₁ *ᵥ y - yO)) + vnorm (K₂ᵀ *ᵥ (K₂ *ᵥ y - yO))
      ≤ s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T
          * vnorm (K₁ *ᵥ y - yO)
        + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (E n).m / Real.sqrt (E n).T
          * vnorm (K₂ *ᵥ y - yO) :=
    add_le_add (hk1'.transpose.2 _) (hk2'.transpose.2 _)
  have hd : |((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * (eucSq (K₁ᵀ *ᵥ (K₁ *ᵥ y - yO))
      - eucSq (K₂ᵀ *ᵥ (K₂ *ᵥ y - yO)))|
      ≤ 1 * (E n).T / ((E n).m : ℝ) ^ 2 * (vnorm (K₁ᵀ *ᵥ (K₁ *ᵥ y - yO) - K₂ᵀ *ᵥ (K₂ *ᵥ y - yO))
        * (vnorm (K₁ᵀ *ᵥ (K₁ *ᵥ y - yO)) + vnorm (K₂ᵀ *ᵥ (K₂ *ᵥ y - yO)))) := by
    rw [one_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (E n).T / ((E n).m : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (abs_eucSq_sub_le _ _) (by positivity)
  refine hd.trans ?_
  rw [abs_of_nonneg (by positivity)]
  exact sqdiff_real hc0 zero_le_one hκ₁ hκ₂ hT' hm (vnorm_nonneg _) (vnorm_nonneg _)
    (vnorm_nonneg _) (vnorm_nonneg _) hu hsum (hgle K₁ _ hκ₁ hk1') (hgle K₂ _ hκ₂ hk2')
    (by linarith [hyle] : vnorm y ≤ 2 * Real.sqrt (s₀ n ω) * Real.sqrt (E n).T)

/-- **`σ_I²`, discarded directions** (Step 4 of the proof of Proposition G.3:
`K'g − K^J'g^J = δ'g − K^J'δf`). -/
theorem disc_sigI2 [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) {ι : Type} (zg : ι → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (sigLow sigEps : ℝ) (J : ℕ → ℕ) (UJ : (n : ℕ) → Matrix (Fin (Pd n)) (Fin (J n)) ℝ)
    (hA : AssFeedbackCltTc P E D zg C sigLow sigEps J UJ) (u : ι) :
    LittleOP P (fun n ω =>
      ((E n).withK (fun ω' => ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sigI2 ω
      - ((E n).withK (fun ω' => ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω') ω')).sigI2
        ω) := by
  have hG := hA.general u
  obtain ⟨s₀, hs₀, hb⟩ := disc_norms hG UJ hA.frame
  have ha := disc_a_littleOP E D zg C sigLow sigEps J UJ hA u
  have hzs := inv_sqrt_z_bigOP hG
  have hss : BigOP P (fun n ω => Real.sqrt (s₀ n ω)) := hs₀.sqrt
  have hk1 : BigOP P (fun n ω => s₀ n ω / Real.sqrt (zg u n ω)) :=
    BigOP.of_abs_le' (hs₀.mul' hzs) fun n ω => le_of_eq (by congr 1; ring)
  have hk2 : BigOP P (fun n ω => 2 * s₀ n ω / Real.sqrt (zg u n ω)) :=
    BigOP.of_abs_le' (hk1.mul' (BigOP.const' 2)) fun n ω => le_of_eq (by congr 1; ring)
  have hG1 := hss.add' (hk1.mul' hss)
  have hG2 := hss.add' (hk2.mul' hss)
  have hQ : BigOP P (fun n ω => 4 * (((Real.sqrt (s₀ n ω)
      + s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω))
      + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω))
    * (s₀ n ω / Real.sqrt (zg u n ω) * (Real.sqrt (s₀ n ω)
        + s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω))
      + 2 * s₀ n ω / Real.sqrt (zg u n ω) * (Real.sqrt (s₀ n ω)
        + 2 * s₀ n ω / Real.sqrt (zg u n ω) * Real.sqrt (s₀ n ω))))) :=
    (BigOP.const' 4).mul' ((hG1.add' (hk2.mul' hss)).mul' ((hk1.mul' hG1).add' (hk2.mul' hG2)))
  refine LittleOP.of_abs_le_ev (ha.mulB hQ) ?_
  filter_upwards [Tm_pos_eventually hG] with n hTm
  intro ω
  obtain ⟨hT1, hm1⟩ := hTm
  obtain ⟨h0, -, hSO, -, hSJO, hf2, -, hfO2⟩ := hb n ω
  have hz := hG.z_pos n ω
  set K₁ := ((D n).frame (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₁
  set K₂ := ((D n).frameJ (E n) (UJ n)).Kfb (E n) (zg u n ω) ω with hK₂
  set f : Fin (E n).T → ℝ := fun s => (E n).f s ω with hfd
  set fO : Fin (E n).m → ℝ := fun t => (E n).f ((E n).T + (t : ℕ)) ω with hfOd
  show |4 * ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (K₁ᵀ *ᵥ (fO - K₁ *ᵥ f))
      - 4 * ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * eucSq (K₂ᵀ *ᵥ (fO - K₂ *ᵥ f))| ≤ _
  rw [← mul_sub]
  have hm : (0 : ℝ) < (E n).m := by exact_mod_cast hm1
  have hT0 : (0 : ℝ) < (E n).T := by exact_mod_cast hT1
  have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT1
  have hsT : 0 < Real.sqrt (E n).T := Real.sqrt_pos.2 hT0
  have hsm : 0 < Real.sqrt (E n).m := Real.sqrt_pos.2 hm
  have hsz : 0 < Real.sqrt (zg u n ω) := Real.sqrt_pos.2 hz
  set c := frob (K₁ - K₂) with hcd
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set κ₁ := s₀ n ω / Real.sqrt (zg u n ω) with hκ₁d
  set κ₂ := 2 * s₀ n ω / Real.sqrt (zg u n ω) with hκ₂d
  have hκ₁ : 0 ≤ κ₁ := by positivity
  have hκ₂ : 0 ≤ κ₂ := by positivity
  have hk1' : OpBound K₁ (κ₁ * Real.sqrt (E n).m / Real.sqrt (E n).T) :=
    ridgeKernel_opBound' _ hz h0 _ _ hSO
  have hk2' : OpBound K₂ (κ₂ * Real.sqrt (E n).m / Real.sqrt (E n).T) :=
    ridgeKernel_opBound' _ hz (by positivity) _ _ (hSJO.mono (le_of_eq (by ring)))
  have hfle : vnorm f ≤ Real.sqrt (s₀ n ω) * Real.sqrt (E n).T := by
    have := div_sqrt_le_of_sq_le hT0 h0 (vnorm_nonneg _) hf2
    rwa [div_le_iff₀ hsT] at this
  have hfOle : vnorm fO ≤ Real.sqrt (s₀ n ω) * Real.sqrt (E n).m := by
    have := div_sqrt_le_of_sq_le hm h0 (vnorm_nonneg _) hfO2
    rwa [div_le_iff₀ hsm] at this
  have hgle : ∀ (K : Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (κ : ℝ), 0 ≤ κ →
      OpBound K (κ * Real.sqrt (E n).m / Real.sqrt (E n).T) →
      vnorm (fO - K *ᵥ f) ≤ (Real.sqrt (s₀ n ω) + κ * Real.sqrt (s₀ n ω)) * Real.sqrt (E n).m := by
    intro K κ hκ hK
    calc vnorm (fO - K *ᵥ f) ≤ vnorm fO + vnorm (K *ᵥ f) := vnorm_sub_le' _ _
      _ ≤ Real.sqrt (s₀ n ω) * Real.sqrt (E n).m
          + κ * Real.sqrt (E n).m / Real.sqrt (E n).T * (Real.sqrt (s₀ n ω) * Real.sqrt (E n).T) :=
          add_le_add hfOle ((hK.2 f).trans (mul_le_mul_of_nonneg_left hfle hK.1))
      _ = (Real.sqrt (s₀ n ω) + κ * Real.sqrt (s₀ n ω)) * Real.sqrt (E n).m := by field_simp
  have hu : vnorm (K₁ᵀ *ᵥ (fO - K₁ *ᵥ f) - K₂ᵀ *ᵥ (fO - K₂ *ᵥ f))
      ≤ c * (vnorm (fO - K₁ *ᵥ f) + κ₂ * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm f) := by
    have e : K₁ᵀ *ᵥ (fO - K₁ *ᵥ f) - K₂ᵀ *ᵥ (fO - K₂ *ᵥ f)
        = (K₁ - K₂)ᵀ *ᵥ (fO - K₁ *ᵥ f) + (-1 : ℝ) • (K₂ᵀ *ᵥ ((K₁ - K₂) *ᵥ f)) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, neg_smul, one_smul]
      abel
    rw [e]
    refine (vnorm_add_le _ _).trans ?_
    rw [vnorm_smul, abs_neg, abs_one, one_mul, mul_add]
    refine add_le_add ((opBound_frob _).transpose.2 _) ?_
    calc vnorm (K₂ᵀ *ᵥ ((K₁ - K₂) *ᵥ f))
        ≤ κ₂ * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm ((K₁ - K₂) *ᵥ f) := hk2'.transpose.2 _
      _ ≤ κ₂ * Real.sqrt (E n).m / Real.sqrt (E n).T * (c * vnorm f) :=
          mul_le_mul_of_nonneg_left ((opBound_frob _).2 f) hk2'.1
      _ = c * (κ₂ * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm f) := by ring
  have hsum : vnorm (K₁ᵀ *ᵥ (fO - K₁ *ᵥ f)) + vnorm (K₂ᵀ *ᵥ (fO - K₂ *ᵥ f))
      ≤ κ₁ * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm (fO - K₁ *ᵥ f)
        + κ₂ * Real.sqrt (E n).m / Real.sqrt (E n).T * vnorm (fO - K₂ *ᵥ f) :=
    add_le_add (hk1'.transpose.2 _) (hk2'.transpose.2 _)
  have hd : |4 * ((E n).T : ℝ) / ((E n).m : ℝ) ^ 2 * (eucSq (K₁ᵀ *ᵥ (fO - K₁ *ᵥ f))
      - eucSq (K₂ᵀ *ᵥ (fO - K₂ *ᵥ f)))|
      ≤ 4 * (E n).T / ((E n).m : ℝ) ^ 2 * (vnorm (K₁ᵀ *ᵥ (fO - K₁ *ᵥ f) - K₂ᵀ *ᵥ (fO - K₂ *ᵥ f))
        * (vnorm (K₁ᵀ *ᵥ (fO - K₁ *ᵥ f)) + vnorm (K₂ᵀ *ᵥ (fO - K₂ *ᵥ f)))) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (E n).T / ((E n).m : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (abs_eucSq_sub_le _ _) (by positivity)
  refine hd.trans ?_
  rw [abs_of_nonneg (by positivity)]
  exact sqdiff_real hc0 (by norm_num) hκ₁ hκ₂ hT' hm (vnorm_nonneg _) (vnorm_nonneg _)
    (vnorm_nonneg _) (vnorm_nonneg _) hu hsum (hgle K₁ κ₁ hκ₁ hk1') (hgle K₂ κ₂ hκ₂ hk2') hfle

end DiscardedStep


/-! ## The conclusion of Lemma I.1 for `f̂` from the comparison with `f̂_⊥`

The last sentence of the proofs of Propositions G.2 and G.3. -/

section MseTransfer

/-- Convergence in distribution to a probability measure on `ℝ` gives `O_p(1)` (tightness,
portmanteau for the closed sets `{|x| ≥ M}`). -/
theorem bigOP_of_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : TendstoInDistribution X atTop id (fun _ => P) μ) : BigOP P X := by
  intro ε hε
  have hmono : Antitone fun M : ℕ => {x : ℝ | (M : ℝ) ≤ |x|} := fun a b hab x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact le_trans (by exact_mod_cast hab) hx
  have hInter : (⋂ M : ℕ, {x : ℝ | (M : ℝ) ≤ |x|}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt |x|
    exact ⟨M, hM⟩
  have hlim : Tendsto (fun M : ℕ => μ {x : ℝ | (M : ℝ) ≤ |x|}) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ)
      (fun M => (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet)
      hmono ⟨0, measure_ne_top _ _⟩
    rwa [hInter, measure_empty] at this
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
  refine ⟨(M : ℝ), ?_⟩
  have hclosed : IsClosed {x : ℝ | (M : ℝ) ≤ |x|} := isClosed_le continuous_const continuous_abs
  have key := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hclosed
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at key
  have hlt : limsup (fun n => (P.map (X n)) {x : ℝ | (M : ℝ) ≤ |x|}) atTop
      < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt key (hM.trans ?_)
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨half_lt_self hε, hε⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  rw [Measure.map_apply₀ (h.forall_aemeasurable n) hclosed.measurableSet.nullMeasurableSet] at hn
  exact (measure_mono (s := {ω | (M : ℝ) < |X n ω|}) (t := X n ⁻¹' {x : ℝ | (M : ℝ) ≤ |x|})
    fun ω hω => show (M : ℝ) ≤ |X n ω| from le_of_lt hω).trans hn.le


/-- Real-variable core of the transfer: with `a ≥ c²`, `b ≥ c²/2`,
`|q/√b − p/√a| ≤ |p/√a|·√2|b − a|/c² + √2|q − p|/c`. -/
theorem abs_div_sqrt_sub_le {a b c p q : ℝ} (hc : 0 < c) (ha : c ^ 2 ≤ a) (hb : c ^ 2 / 2 ≤ b) :
    |q / Real.sqrt b - p / Real.sqrt a|
      ≤ |p / Real.sqrt a| * (Real.sqrt 2 * |b - a| / c ^ 2) + Real.sqrt 2 * |q - p| / c := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  set sa := Real.sqrt a with hsa
  set sb := Real.sqrt b with hsb
  have hsa0 : 0 < sa := Real.sqrt_pos.2 ha0
  have hsb0 : 0 < sb := Real.sqrt_pos.2 hb0
  have hsa2 : sa ^ 2 = a := Real.sq_sqrt ha0.le
  have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb0.le
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs20 : 0 < Real.sqrt 2 := by positivity
  have hsac : c ≤ sa := by
    rw [hsa, show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq hc.le).symm]
    exact Real.sqrt_le_sqrt ha
  -- `√2 sb ≥ c`
  have hsbc : c ≤ Real.sqrt 2 * sb := by
    have h1 : c ^ 2 ≤ (Real.sqrt 2 * sb) ^ 2 := by rw [mul_pow, hs2, hsb2]; linarith
    nlinarith [mul_pos hs20 hsb0]
  have e : q / sb - p / sa = (q - p) / sb + p / sa * ((sa - sb) / sb) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    -- `|sa − sb|/sb ≤ √2|b − a|/c²`
    have hab : |b - a| = |sa - sb| * (sa + sb) := by
      rw [← hsa2, ← hsb2, show sb ^ 2 - sa ^ 2 = -((sa - sb) * (sa + sb)) by ring, abs_neg,
        abs_mul, abs_of_pos (by linarith : 0 < sa + sb)]
    rw [abs_div, abs_of_pos hsb0, hab, div_le_div_iff₀ hsb0 (by positivity)]
    have hd := abs_nonneg (sa - sb)
    -- |d| c² ≤ √2 |d| (sa + sb) sb  since  c² ≤ sa · (√2 sb)
    have hk : c ^ 2 ≤ (sa + sb) * (Real.sqrt 2 * sb) := by
      have : c * c ≤ sa * (Real.sqrt 2 * sb) := mul_le_mul hsac hsbc hc.le hsa0.le
      nlinarith [mul_pos hsb0 (mul_pos hs20 hsb0)]
    nlinarith [mul_le_mul_of_nonneg_left hk hd]
  · rw [abs_div, abs_of_pos hsb0, div_le_iff₀ hsb0]
    have h3 : Real.sqrt 2 * |q - p| / c * sb = |q - p| * (Real.sqrt 2 * sb / c) := by ring
    rw [h3]
    have h4 : 1 ≤ Real.sqrt 2 * sb / c := by rw [le_div_iff₀ hc]; linarith
    nlinarith [abs_nonneg (q - p)]

/-- The Lemma I.1 statistic in pivot form (`σ_MSE` as in (I.5)): with
`N = 2(T/T_OOS)σ_ε⁴ + σ_ε⁴σ_V² + σ_ε²σ_I² + σ_ε²σ_{I,OOS}²` (`σ²_MSE = N/(1 + 𝓛̂)²`) and
`𝖯 = MSE − 𝓑̂ − σ_ε²(1 + 𝓛̂)`, the statistic `√T/σ_MSE·((MSE − 𝓑̂)/(1 + 𝓛̂) − σ_ε²)` is
`√T 𝖯/√N` (both `0` when `N = 0`). -/
theorem mseStat_eq (F : Experiment Ω) (s : ℝ) (ω : Ω) :
    Real.sqrt (F.T : ℝ) / F.sigMSE s ω
        * (((F.sample ω).mse - (F.sample ω).Bhat) / (1 + (F.sample ω).Lhat) - s)
      = Real.sqrt F.T * ((F.sample ω).mse - (F.sample ω).Bhat - s * (1 + (F.sample ω).Lhat))
        / Real.sqrt (2 * ((F.T : ℝ) / F.m) * s ^ 2 + s ^ 2 * F.sigV2 ω + s * F.sigI2 ω
          + s * F.sigIO2 s ω) := by
  have hL : 0 < 1 + (F.sample ω).Lhat := by linarith [(F.sample ω).Lhat_nonneg]
  simp only [Experiment.sigMSE, Experiment.sigMSE2]
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le]
  set N := Real.sqrt (2 * ((F.T : ℝ) / F.m) * s ^ 2 + s ^ 2 * F.sigV2 ω + s * F.sigI2 ω
    + s * F.sigIO2 s ω)
  rcases eq_or_ne N 0 with h | h
  · rw [h]; simp
  · field_simp

/-- **The conclusion of Lemma I.1 for `f̂` from the comparison with `f̂_⊥`** (last sentence of
the proofs of Propositions G.2 and G.3: divide the display by
`1 + 𝓛̂ = (1 + 𝓛̂_⊥)(1 + o_p(1))` and use `σ_MSE − σ_MSE,⊥ = o_p(1)`, with `σ_MSE,⊥` bounded
away from zero): if the conclusion of Lemma I.1 holds for `E n` (`f̂_⊥`), `σ_MSE` of `E n` is
bounded away from zero in probability, `T/T_OOS = O(1)`, and the comparison
`FeedbackCltConclusion` holds between `E n` and the weights `Kf n` (`f̂`), then the conclusion
of Lemma I.1 holds for `f̂` (its statistic a.e.-measurable). -/
theorem mseClt_of_feedbackCltConclusion {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Experiment Ω} {Kf : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ}
    {s : ℝ}
    (hX : TendstoInDistribution (fun n ω => Real.sqrt ((E n).T : ℝ) / (E n).sigMSE s ω
        * ((((E n).sample ω).mse - ((E n).sample ω).Bhat) / (1 + ((E n).sample ω).Lhat) - s))
      atTop id (fun _ => P) (gaussianReal 0 1))
    (hnd : AwayFromZeroInProb P (fun n ω => (E n).sigMSE s ω))
    (hTm : BigO1 (fun n => ((E n).T : ℝ) / (E n).m))
    (hfb : FeedbackCltConclusion P E Kf s)
    (hYm : ∀ n, AEMeasurable (fun ω => Real.sqrt ((E n).T : ℝ)
        / ((E n).withK (Kf n)).sigMSE s ω
        * (((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat)
          / (1 + (((E n).withK (Kf n)).sample ω).Lhat) - s)) P) :
    TendstoInDistribution (fun n ω => Real.sqrt ((E n).T : ℝ) / ((E n).withK (Kf n)).sigMSE s ω
        * (((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat)
          / (1 + (((E n).withK (Kf n)).sample ω).Lhat) - s))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  -- the two statistics and the `N`'s
  set X : ℕ → Ω → ℝ := fun n ω => Real.sqrt ((E n).T : ℝ) / (E n).sigMSE s ω
      * ((((E n).sample ω).mse - ((E n).sample ω).Bhat) / (1 + ((E n).sample ω).Lhat) - s)
    with hXd
  set Y : ℕ → Ω → ℝ := fun n ω => Real.sqrt ((E n).T : ℝ) / ((E n).withK (Kf n)).sigMSE s ω
      * (((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat)
        / (1 + (((E n).withK (Kf n)).sample ω).Lhat) - s) with hYd
  set Na : ℕ → Ω → ℝ := fun n ω => 2 * (((E n).T : ℝ) / (E n).m) * s ^ 2
      + s ^ 2 * (E n).sigV2 ω + s * (E n).sigI2 ω + s * (E n).sigIO2 s ω with hNa
  set Nb : ℕ → Ω → ℝ := fun n ω => 2 * (((E n).T : ℝ) / (E n).m) * s ^ 2
      + s ^ 2 * ((E n).withK (Kf n)).sigV2 ω + s * ((E n).withK (Kf n)).sigI2 ω
      + s * ((E n).withK (Kf n)).sigIO2 s ω with hNb
  -- `N_b − N_a = o_p(1)`
  have hΔ : LittleOP P (fun n ω => Nb n ω - Na n ω) := by
    have hIO : LittleOP P (fun n ω => ((E n).withK (Kf n)).sigIO2 s ω - (E n).sigIO2 s ω) := by
      have h1 := (hfb.Bhat.add (hfb.Lhat.mul_bigOP (BigOP.const' (P := P) s))).mul_bigOP
        (BigOP.of_bigO1 (P := P) hTm)
      refine LittleOP.of_abs_le (h1.mul_bigOP (BigOP.const' (P := P) 4)) fun n ω => le_of_eq ?_
      congr 1
      simp only [Experiment.sigIO2, Pi.add_apply, Pi.mul_apply, withK_T, withK_m]
      ring
    have h := ((hfb.sigV2.mul_bigOP (BigOP.const' (P := P) (s ^ 2))).add
      (hfb.sigI2.mul_bigOP (BigOP.const' (P := P) s))).add (hIO.mul_bigOP (BigOP.const' (P := P) s))
    refine LittleOP.of_abs_le h fun n ω => le_of_eq ?_
    congr 1
    simp only [hNa, hNb, Pi.add_apply, Pi.mul_apply]
    ring
  -- `σ_MSE,⊥ ≥ c` with probability `→ 1`
  obtain ⟨c, hc, hcP⟩ := hnd
  -- the comparison off `B n = {σ_⊥ < c} ∪ {c²/2 ≤ |N_b − N_a|}`
  have hΔ' := hΔ (c ^ 2 / 2) (by positivity)
  have hB : Tendsto (fun n => P ({ω | (E n).sigMSE s ω < c}
      ∪ {ω | c ^ 2 / 2 ≤ |Nb n ω - Na n ω|})) atTop (𝓝 0) := by
    have h := hcP.add hΔ'
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => measure_union_le _ _
  have hXb : BigOP P X := bigOP_of_tendstoInDistribution hX
  have hdiff : LittleOP P (fun n ω => Y n ω - X n ω) := by
    refine LittleOP.of_abs_le_off (Y := fun n ω => |X n ω| * (Real.sqrt 2 * |Nb n ω - Na n ω|
        / c ^ 2) + Real.sqrt 2 * |Real.sqrt ((E n).T : ℝ)
          * (((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat
            - s * (1 + (((E n).withK (Kf n)).sample ω).Lhat))
          - (((E n).sample ω).mse - ((E n).sample ω).Bhat - s * (1 + ((E n).sample ω).Lhat)))|
          / c) ?_ hB ?_
    · have hk1 : (0 : ℝ) < Real.sqrt 2 / c ^ 2 := by positivity
      have hk2 : (0 : ℝ) < Real.sqrt 2 / c := by positivity
      have h1' : LittleOP P (fun n ω => Real.sqrt 2 * |Nb n ω - Na n ω| / c ^ 2) := by
        refine LittleOP.of_abs_le (hΔ.mul_bigOP (BigOP.const' (P := P) (Real.sqrt 2 / c ^ 2)))
          fun n ω => ?_
        simp only [Pi.mul_apply]
        rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos hk1]
        exact le_of_eq (by ring)
      have h1 : LittleOP P (fun n ω => |X n ω| * (Real.sqrt 2 * |Nb n ω - Na n ω| / c ^ 2)) :=
        LittleOP.Bmul hXb.abs h1'
      have h2 : LittleOP P (fun n ω => Real.sqrt 2 * |Real.sqrt ((E n).T : ℝ)
          * (((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat
            - s * (1 + (((E n).withK (Kf n)).sample ω).Lhat))
          - (((E n).sample ω).mse - ((E n).sample ω).Bhat - s * (1 + ((E n).sample ω).Lhat)))|
          / c) := by
        refine LittleOP.of_abs_le (hfb.pivot.mul_bigOP (BigOP.const' (P := P) (Real.sqrt 2 / c)))
          fun n ω => ?_
        simp only [Pi.mul_apply]
        have hm : ∀ x : ℝ, |x * (Real.sqrt 2 / c)| = |x| * (Real.sqrt 2 / c) := fun x => by
          rw [abs_mul, abs_of_pos hk2]
        rw [abs_of_nonneg (by positivity), hm]
        exact le_of_eq (by ring)
      exact h1.add' h2
    · intro n ω hω
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_le] at hω
      obtain ⟨hσ, hd⟩ := hω
      have hL0 : 0 ≤ ((E n).sample ω).Lhat := ((E n).sample ω).Lhat_nonneg
      -- `N_a ≥ σ_⊥²(1 + 𝓛̂_⊥)² ≥ c²`
      have hNa : c ^ 2 ≤ Na n ω := by
        have h1 : c ^ 2 ≤ (E n).sigMSE2 s ω := (Real.le_sqrt' hc).1 hσ
        have h2 : (E n).sigMSE2 s ω = Na n ω / (1 + ((E n).sample ω).Lhat) ^ 2 := rfl
        rw [h2, le_div_iff₀ (by positivity)] at h1
        nlinarith [sq_nonneg (((E n).sample ω).Lhat), mul_nonneg (sq_nonneg c) hL0]
      have hNb : c ^ 2 / 2 ≤ Nb n ω := by
        have := neg_abs_le (Nb n ω - Na n ω)
        linarith
      have hXe : X n ω = Real.sqrt ((E n).T : ℝ) * (((E n).sample ω).mse - ((E n).sample ω).Bhat
          - s * (1 + ((E n).sample ω).Lhat)) / Real.sqrt (Na n ω) := mseStat_eq (E n) s ω
      have hYe : Y n ω = Real.sqrt ((E n).T : ℝ)
          * ((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat
            - s * (1 + (((E n).withK (Kf n)).sample ω).Lhat)) / Real.sqrt (Nb n ω) :=
        mseStat_eq ((E n).withK (Kf n)) s ω
      have key := abs_div_sqrt_sub_le (p := Real.sqrt ((E n).T : ℝ) * (((E n).sample ω).mse
          - ((E n).sample ω).Bhat - s * (1 + ((E n).sample ω).Lhat)))
        (q := Real.sqrt ((E n).T : ℝ)
          * ((((E n).withK (Kf n)).sample ω).mse - (((E n).withK (Kf n)).sample ω).Bhat
            - s * (1 + (((E n).withK (Kf n)).sample ω).Lhat))) hc hNa hNb
      rw [← mul_sub, ← hXe, ← hYe] at key
      exact key.trans (le_abs_self _)
  -- Slutsky
  have hD : TendstoInMeasure P (Y - X) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine (hdiff ε hε).congr fun n => ?_
    congr 1
    ext ω
    simp [Real.dist_eq]
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y id hX hD hYm

/-- The Lemma I.1 statistic is measurable when the weights, `f` and `ε` are. -/
theorem measurable_mseStat (F : Experiment Ω) (hK : MeasMat mΩ F.K)
    (hf : ∀ t, Measurable (F.f t)) (he : ∀ t, Measurable (F.eps t)) (s : ℝ) :
    Measurable (fun ω => Real.sqrt (F.T : ℝ) / F.sigMSE s ω
      * (((F.sample ω).mse - (F.sample ω).Bhat) / (1 + (F.sample ω).Lhat) - s)) := by
  have hyIS : MeasVec mΩ (fun ω => (F.sample ω).yIS) := fun i =>
    (hf (i : ℕ)).add (he ((i : ℕ) + 1))
  have hfIS : MeasVec mΩ (fun ω => (F.sample ω).fIS) := fun i => hf (i : ℕ)
  have hyO : MeasVec mΩ (fun ω => (F.sample ω).yO) := fun i =>
    (hf (F.T + (i : ℕ))).add (he (F.T + (i : ℕ) + 1))
  have hfO : MeasVec mΩ (fun ω => (F.sample ω).fO) := fun i => hf (F.T + (i : ℕ))
  have hfhat : MeasVec mΩ (fun ω => (F.sample ω).fhat) := hK.mulVec hyIS
  have hfs : MeasVec mΩ (fun ω => (F.sample ω).fs) := hK.mulVec hfIS
  have hmse : Measurable fun ω => (F.sample ω).mse := by
    simp only [Sample.mse, avgO]
    exact (Finset.measurable_sum _ fun t _ => ((hyO t).sub (hfhat t)).pow_const 2).div_const _
  have hB : Measurable fun ω => (F.sample ω).Bhat := by
    simp only [Sample.Bhat, avgO]
    exact (Finset.measurable_sum _ fun t _ => ((hfO t).sub (hfs t)).pow_const 2).div_const _
  have hKK : MeasMat mΩ (fun ω => (F.K ω)ᵀ * F.K ω) := hK.transpose.mul hK
  have hL : Measurable fun ω => (F.sample ω).Lhat :=
    (hKK.smul (measurable_const (a := (1 / (F.m : ℝ))))).trace
  have hV : Measurable fun ω => F.sigV2 ω := by
    simp only [Experiment.sigV2]
    exact measurable_const.mul (hKK.mul hKK).trace
  have hg : MeasVec mΩ (fun ω => F.gvec ω) := hfO.sub hfs
  have hI : Measurable fun ω => F.sigI2 ω :=
    (measurable_const (a := 4 * (F.T : ℝ) / (F.m : ℝ) ^ 2)).mul
      (Finset.measurable_sum (f := fun t ω => ((F.K ω)ᵀ *ᵥ F.gvec ω) t ^ 2) Finset.univ
        fun t _ => ((hK.transpose.mulVec hg) t).pow_const 2)
  have hIO : Measurable fun ω => F.sigIO2 s ω := by
    simp only [Experiment.sigIO2]
    exact measurable_const.mul (hB.add (measurable_const.mul hL))
  have hσ : Measurable fun ω => F.sigMSE s ω := by
    simp only [Experiment.sigMSE, Experiment.sigMSE2]
    exact ((((measurable_const.add (measurable_const.mul hV)).add (measurable_const.mul hI)).add
      (measurable_const.mul hIO)).div ((measurable_const.add hL).pow_const 2)).sqrt
  exact (measurable_const.div hσ).mul
    (((hmse.sub hB).div (measurable_const.add hL)).sub measurable_const)

end MseTransfer


end FeedbackCltTc

end LimitsToLearning
