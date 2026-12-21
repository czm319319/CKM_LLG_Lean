import LimitsToLearning.FeedbackSetup

/-!
# Theorem G.2, deterministic part: partitioned ridge and the expansion of `Ξ`

The matrix identities and bounds of Steps 1, 3 and 5 of the proof of Theorem G.2, used in the
proofs of Theorems G.2 and G.3 and Propositions G.2 and G.3.

Everything here is deterministic: one feedback frame `F = (Z, S, U, Θ)` (FeedbackSetup.lean),
one experiment `E` (only its `f`, `ε`, `σ²`, `T`, `m` are used), one penalty `z : ℝ` and one
`ω`. The frame objects `K_⊥, H_⊥, A_⊥, Λ, Λ_O, M_Λ, ψ_f, G, Υ, γ_H, γ_A, χ, ϱ, g_⊥` are those
of FeedbackSetup.lean. The two structural hypotheses of the partitioned ridge are
* `hU : U'U = I` (orthonormal feedback directions), and
* `hperp : (I − UU')S_t = (I − UU')Z_t` for every `t` (the signals differ from the exogenous
  signals only along `U`: (G.3) for the lowrank design, and `S^J = Z + FΠ_J`
  for the general design at `J` directions, as in Step 2 of the proof of Theorem G.3).

**Quantitative form.** No `O_p` appears here. Operator norms of rectangular
matrices enter as `OpBound` hypotheses with explicit constants (`lam ≥ ‖Λ‖_op`,
`gG ≥ ‖G‖_op`, `kp ≥ ‖K_⊥‖_op`), and `J` appears only as a displayed factor (the rank bound
`|tr(XY)| ≤ J‖X‖‖Y‖`). `x / 0 = 0` in Lean, and every bound below is also true when `T = 0` or
`m = 0`.

Contents.
* Step 1 (partitioned ridge): `Kfb_eq_Kperp_add_Delta` (`K = K_⊥ + Δ`,
  `Δ = G M_Λ⁻¹ Λ̌'/T`, `Λ̌ = (I − H_⊥)Λ`), `Hperp_quad_bounds` (`0 ⪯ I − H_⊥ ⪯ I`),
  `Mlam_quad_ge` (`M_Λ ⪰ zI`), `Mlam_isUnit_det`, `Mlam_inv_opBound` (`‖M_Λ⁻¹‖ ≤ 1/z`),
  `Lcheck_frob_le`, `Lcheck_opBound`.
* Step 3 (expansion of `Ξ`): `Kfb_mulVec_eps` (`Kε = K_⊥ε + GM⁻¹χ`),
  `g_eq_gPerp_sub` (`g = g_⊥ − GM⁻¹ψ_f`), `sum_mul_w_sub` (diagonal sums of `K'K − K_⊥'K_⊥`),
  `xiFb_eq` (`Ξ = Ξ^⊥ − 2ψ_f'M⁻¹ϱ + R + 2T₁ + T₂`), `abs_xiRem_le` (`|R| ≤ 2z⁻¹(…)‖χ‖`),
  `abs_trDiff_le` (the two trace bounds with the factor `J`), `epsAeps_le`, `Bhat_le`.
* Norm bounds (Step 3 of the proof of Theorem G.2, Step 2 of the proof of Theorem G.3, Step 1
  of the proof of Proposition G.2): `chi_vnorm_le`, `psiF_vnorm_le`, `rho_vnorm_le`,
  `Kperp_opBound`, `Kfb_opBound`, `A_sub_Aperp_opBound`, `opBound_frob`.
* Step 5: `Hperp_entry_le` (`|(H_⊥)_rs| ≤ 1`), `Aperp_entry_le`
  (`|(A_⊥)_rs| ≤ (w_r + w_s)/2`), and the Cauchy–Schwarz bounds `gammaH_vnorm_le`,
  `gammaA_vnorm_le` (Step 2 of the proof of Theorem G.3: `‖γ_H‖ ≤ v̄θ₂(tr H_⊥²/T)^{1/2}`,
  `‖γ_A‖ ≤ v̄θ₂(T tr A_⊥²)^{1/2}`).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## Data vectors of an experiment -/

namespace Experiment

/-- Training innovations `ε = (ε_1, …, ε_T)'` (row `s` carries `ε_{s+1}`). -/
def epsV (E : Experiment Ω) (ω : Ω) : Fin E.T → ℝ := fun s => E.eps ((s : ℕ) + 1) ω

/-- Training conditional means `f = (f_0, …, f_{T−1})'`. -/
def fV (E : Experiment Ω) (ω : Ω) : Fin E.T → ℝ := fun s => E.f s ω

/-- Evaluation conditional means `f_O = (f_T, …, f_{T+m−1})'`. -/
def fOV (E : Experiment Ω) (ω : Ω) : Fin E.m → ℝ := fun t => E.f (E.T + (t : ℕ)) ω

end Experiment

/-! ## A general operator-norm bound -/

/-- `‖M‖_op ≤ ‖M‖_F`; Frobenius bounds on `Λ`, `G` give `OpBound`s. -/
theorem opBound_frob {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : OpBound M (frob M) := by
  refine OpBound.of_sq (Real.sqrt_nonneg _) fun v => ?_
  rw [frob, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (M i j)), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
  simpa [Matrix.mulVec, dotProduct, sq] using h

/-! ## Private helpers (generic matrix algebra for the partitioned ridge) -/

section LowRankHelpers

/-- A square matrix with `v'Mv ≥ z v'v`, `z > 0`, is invertible. -/
private lemma isUnit_det_of_quad_ge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {z : ℝ} (hz : 0 < z)
    (h : ∀ v, z * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := h v
  rw [hAv, dotProduct_zero] at h1
  have h2 := dot_self_nonneg' v
  have hvv : v ⬝ᵥ v = 0 := by nlinarith
  exact hv (dotProduct_self_eq_zero.mp hvv)

/-- `v'Mv ≥ z v'v`, `z > 0` gives `‖M⁻¹‖ ≤ 1/z`. -/
private lemma opBound_inv_of_quad_ge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {z : ℝ} (hz : 0 < z)
    (h : ∀ v, z * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : OpBound M⁻¹ (1 / z) := by
  have hM := isUnit_det_of_quad_ge M hz h
  refine ⟨by positivity, fun w => ?_⟩
  set v := M⁻¹ *ᵥ w with hv
  have hw : M *ᵥ v = w := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  have h1 := h v
  rw [hw, ← vnorm_sq] at h1
  have h2 : v ⬝ᵥ w ≤ vnorm v * vnorm w := le_trans (le_abs_self _) (abs_dot_le _ _)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hz]
  rcases (vnorm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact vnorm_nonneg w
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

private lemma reg_transpose {k p : ℕ} (M : Matrix (Fin k) (Fin p) ℝ) (z c : ℝ) :
    (z • (1 : Matrix (Fin p) (Fin p) ℝ) + c • (Mᵀ * M))ᵀ = z • 1 + c • (Mᵀ * M) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The ridge hat matrix is symmetric. -/
private lemma ridgeHatM_transpose {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) (z : ℝ) :
    (ridgeHatM z X)ᵀ = ridgeHatM z X := by
  have hQ : (ridgeResolvent z (psiHat X))ᵀ = ridgeResolvent z (psiHat X) := by
    rw [ridgeResolvent, psiHat, Matrix.transpose_nonsing_inv, reg_transpose]
  rw [ridgeHatM, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ, Matrix.mul_assoc]

private lemma one_sub_ridgeHatM_transpose {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) (z : ℝ) :
    (1 - ridgeHatM z X)ᵀ = 1 - ridgeHatM z X := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, ridgeHatM_transpose]

/-- `‖I − H‖ ≤ 1` for the ridge hat matrix, `z > 0`. -/
theorem opBound_one_sub_ridgeHatM {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) {z : ℝ}
    (hz : 0 < z) : OpBound (1 - ridgeHatM z X) 1 := by
  rw [one_sub_ridgeHatM X hz]
  have hXX : X * Xᵀ = (Xᵀ)ᵀ * Xᵀ := by rw [Matrix.transpose_transpose]
  rw [hXX]
  set W := z • (1 : Matrix (Fin T) (Fin T) ℝ) + (1 / (T : ℝ)) • ((Xᵀ)ᵀ * Xᵀ) with hW
  have hWd : IsUnit W.det := isUnit_det_reg Xᵀ hz (by positivity)
  refine OpBound.of_sq zero_le_one fun v => ?_
  set y := W⁻¹ *ᵥ v with hy
  have hv : v = W *ᵥ y := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hWd, Matrix.one_mulVec]
  have hc : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  rw [Matrix.smul_mulVec, ← hy, hv, hW, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  set u := Xᵀ *ᵥ y
  have hyu : y ⬝ᵥ ((Xᵀ)ᵀ *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hu := dot_self_nonneg' u
  have hw := dot_self_nonneg' ((Xᵀ)ᵀ *ᵥ u)
  have hyy := dot_self_nonneg' y
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hyu, dotProduct_comm ((Xᵀ)ᵀ *ᵥ u) y, hyu]
  nlinarith [mul_nonneg hc hu, mul_nonneg (mul_nonneg hc hc) hw, mul_nonneg hz.le (mul_nonneg hc hu)]

/-- `M = zI + c L'(I − H)L` satisfies `v'Mv ≥ z v'v` (`c ≥ 0`, `z > 0`). -/
private lemma quad_ge_Mlam_form {T P J : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    (L : Matrix (Fin T) (Fin J) ℝ) {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (v : Fin J → ℝ) :
    z * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((z • (1 : Matrix (Fin J) (Fin J) ℝ)
      + c • (Lᵀ * (1 - ridgeHatM z X) * L)) *ᵥ v) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  have := (ridgeHatM_quad_bounds X hz (L *ᵥ v)).1
  nlinarith [mul_nonneg hc this]

/-- **Partitioned ridge, matrix form** (Step 1 of the proof of Theorem G.2). With `S = X + LU'`,
`S_O = X_O + L_OU'`, `U'U = I`, `XU = 0`, `X_OU = 0`: the ridge kernel of `(S, S_O)` is
`K_⊥ + (1/T) G M⁻¹ ((I − H_⊥)L)'`. Route: multiply both sides on the right by
`W = zI + SS'/T` (push-through), using `SS' = XX' + LL'`, `S_OS' = X_OX' + L_OL'`,
`(I − H_⊥)W = zI + (I − H_⊥)LL'/T` and `L'(I − H_⊥)W = M L'`. -/
private lemma partitioned_ridge_core {T m P J : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    (XO : Matrix (Fin m) (Fin P) ℝ) (L : Matrix (Fin T) (Fin J) ℝ)
    (LO : Matrix (Fin m) (Fin J) ℝ) (U : Matrix (Fin P) (Fin J) ℝ) (hU : Uᵀ * U = 1)
    (hXU : X * U = 0) (hXOU : XO * U = 0) {z : ℝ} (hz : 0 < z) :
    (1 / (T : ℝ)) • ((XO + LO * Uᵀ) * ridgeResolvent z (psiHat (X + L * Uᵀ)) * (X + L * Uᵀ)ᵀ)
      = (1 / (T : ℝ)) • (XO * ridgeResolvent z (psiHat X) * Xᵀ)
        + (1 / (T : ℝ)) • ((LO - (1 / (T : ℝ)) • (XO * ridgeResolvent z (psiHat X) * Xᵀ) * L)
            * (z • (1 : Matrix (Fin J) (Fin J) ℝ)
              + (1 / (T : ℝ)) • (Lᵀ * (1 - ridgeHatM z X) * L))⁻¹
            * ((1 - ridgeHatM z X) * L)ᵀ) := by
  set c : ℝ := 1 / (T : ℝ) with hcdef
  have hc : 0 ≤ c := by positivity
  set S := X + L * Uᵀ with hS
  set SO := XO + LO * Uᵀ with hSO
  set A := z • (1 : Matrix (Fin P) (Fin P) ℝ) + c • (Sᵀ * S) with hA
  have hQ : ridgeResolvent z (psiHat S) = A⁻¹ := rfl
  have hAd : IsUnit A.det := isUnit_det_reg S hz hc
  set W := z • (1 : Matrix (Fin T) (Fin T) ℝ) + c • (S * Sᵀ) with hW
  have hWd : IsUnit W.det := by
    have := isUnit_det_reg Sᵀ hz hc
    rwa [Matrix.transpose_transpose] at this
  set Ap := z • (1 : Matrix (Fin P) (Fin P) ℝ) + c • (Xᵀ * X) with hAp
  have hQp : ridgeResolvent z (psiHat X) = Ap⁻¹ := rfl
  have hApd : IsUnit Ap.det := isUnit_det_reg X hz hc
  set Wp := z • (1 : Matrix (Fin T) (Fin T) ℝ) + c • (X * Xᵀ) with hWp
  have hWpd : IsUnit Wp.det := by
    have := isUnit_det_reg Xᵀ hz hc
    rwa [Matrix.transpose_transpose] at this
  set H := ridgeHatM z X with hH
  have h1H : 1 - H = z • Wp⁻¹ := one_sub_ridgeHatM X hz
  have hHt : (1 - H)ᵀ = 1 - H := one_sub_ridgeHatM_transpose X z
  set M := z • (1 : Matrix (Fin J) (Fin J) ℝ) + c • (Lᵀ * (1 - H) * L) with hM
  have hMd : IsUnit M.det := isUnit_det_of_quad_ge M hz (quad_ge_Mlam_form X L hz hc)
  set Kp := c • (XO * Ap⁻¹ * Xᵀ) with hKp
  rw [hQ, hQp]
  -- (a) push-through: `A⁻¹ S' = S' W⁻¹`
  have hSW : Sᵀ * W = A * Sᵀ := by
    rw [hW, hA]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have hpush : A⁻¹ * Sᵀ = Sᵀ * W⁻¹ := by
    calc A⁻¹ * Sᵀ = A⁻¹ * (Sᵀ * W) * W⁻¹ := by
          rw [Matrix.mul_assoc A⁻¹ (Sᵀ * W), Matrix.mul_assoc Sᵀ W,
            Matrix.mul_nonsing_inv W hWd, Matrix.mul_one]
      _ = Sᵀ * W⁻¹ := by
          rw [hSW, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAd, Matrix.one_mul]
  -- (b), (c) cross products
  have hUX : Uᵀ * Xᵀ = 0 := by rw [← Matrix.transpose_mul, hXU, Matrix.transpose_zero]
  have hSt : Sᵀ = Xᵀ + U * Lᵀ := by
    rw [hS, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSS : S * Sᵀ = X * Xᵀ + L * Lᵀ := by
    rw [hSt, hS, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc X U,
      hXU, Matrix.zero_mul, Matrix.mul_assoc L, hUX, Matrix.mul_zero, Matrix.mul_assoc L,
      ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    abel
  have hSOS : SO * Sᵀ = XO * Xᵀ + LO * Lᵀ := by
    rw [hSt, hSO, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc XO U,
      hXOU, Matrix.zero_mul, Matrix.mul_assoc LO, hUX, Matrix.mul_zero, Matrix.mul_assoc LO,
      ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    abel
  have hWdec : W = Wp + c • (L * Lᵀ) := by
    rw [hW, hSS, hWp, smul_add, add_assoc]
  -- (e) `K_⊥ Wp = c X_O X'`
  have hXW : Xᵀ * Wp = Ap * Xᵀ := by
    rw [hWp, hAp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have hKW : Kp * Wp = c • (XO * Xᵀ) := by
    rw [hKp, Matrix.smul_mul, Matrix.mul_assoc, hXW, ← Matrix.mul_assoc, Matrix.mul_assoc XO,
      Matrix.nonsing_inv_mul Ap hApd, Matrix.mul_one]
  -- (f), (h)
  have hHW : (1 - H) * W = z • 1 + c • ((1 - H) * L * Lᵀ) := by
    rw [hWdec, Matrix.mul_add, Matrix.mul_smul, h1H, Matrix.smul_mul,
      Matrix.nonsing_inv_mul Wp hWpd, Matrix.mul_assoc]
  have hLW : ((1 - H) * L)ᵀ * W = M * Lᵀ := by
    rw [Matrix.transpose_mul, hHt, Matrix.mul_assoc, hHW, hM]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  -- main identity: `R W = c S_O S'`
  set R := Kp + c • ((LO - Kp * L) * M⁻¹ * ((1 - H) * L)ᵀ) with hR
  have hRW : R * W = c • (SO * Sᵀ) := by
    have e1 : Kp * W = c • (XO * Xᵀ) + c • (Kp * L * Lᵀ) := by
      rw [hWdec, Matrix.mul_add, hKW, Matrix.mul_smul, Matrix.mul_assoc Kp]
    have e2 : (LO - Kp * L) * M⁻¹ * ((1 - H) * L)ᵀ * W = LO * Lᵀ - Kp * L * Lᵀ := by
      rw [Matrix.mul_assoc, hLW, ← Matrix.mul_assoc, Matrix.mul_assoc _ M⁻¹,
        Matrix.nonsing_inv_mul M hMd, Matrix.mul_one, Matrix.sub_mul]
    rw [hR, Matrix.add_mul, e1,
      Matrix.smul_mul c ((LO - Kp * L) * M⁻¹ * ((1 - H) * L)ᵀ) W, e2, hSOS, smul_sub, smul_add]
    abel
  calc c • (SO * A⁻¹ * Sᵀ) = c • (SO * Sᵀ) * W⁻¹ := by
        rw [Matrix.mul_assoc, hpush, ← Matrix.mul_assoc, Matrix.smul_mul]
    _ = R * W * W⁻¹ := by rw [hRW]
    _ = R := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv W hWd, Matrix.mul_one]

private lemma proj_perp_U {P J : ℕ} (U : Matrix (Fin P) (Fin J) ℝ) (hU : Uᵀ * U = 1) :
    (1 - U * Uᵀ)ᵀ * U = 0 := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]

/-- `v'Hv` for `v = e_r + b e_s`. -/
private lemma quad_single_two {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n) (b : ℝ) :
    (Pi.single r 1 + Pi.single s b) ⬝ᵥ (H *ᵥ (Pi.single r 1 + Pi.single s b))
      = H r r + b * H r s + b * H s r + b * b * H s s := by
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, Pi.add_apply,
    Matrix.mulVec, dotProduct_single]
  ring

/-- Entries of a symmetric positive semidefinite matrix: `|H_rs| ≤ (H_rr + H_ss)/2`. -/
private lemma abs_entry_le_of_psd {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hsym : Hᵀ = H)
    (hpsd : ∀ v, 0 ≤ v ⬝ᵥ (H *ᵥ v)) (r s : Fin n) : |H r s| ≤ (H r r + H s s) / 2 := by
  have hsr : H s r = H r s := by
    have := congrArg (fun M => M s r) hsym
    simp only [Matrix.transpose_apply] at this
    exact this.symm
  have h1 := hpsd (Pi.single r 1 + Pi.single s 1)
  have h2 := hpsd (Pi.single r 1 + Pi.single s (-1))
  rw [quad_single_two, hsr] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith

/-- `‖diag(d)‖ ≤ c` when `|d_i| ≤ c`. -/
private lemma opBound_diagonal {n : ℕ} (d : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, |d i| ≤ c) : OpBound (Matrix.diagonal d) c := by
  refine OpBound.of_sq hc fun v => ?_
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : d i ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  nlinarith [mul_self_nonneg (v i)]

/-- `‖∑ a_s v_s‖ ≤ (∑ a_s²)^{1/2} (∑ ‖v_s‖²)^{1/2}`. -/
private lemma vnorm_wsum_le {T J : ℕ} (a : Fin T → ℝ) (v : Fin T → Fin J → ℝ) :
    vnorm (∑ s, a s • v s)
      ≤ Real.sqrt (∑ s, a s ^ 2) * Real.sqrt (∑ s, vnorm (v s) ^ 2) := by
  refine (vnorm_sum_le _ _).trans ?_
  simp only [vnorm_smul]
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => |a s|) (fun s => vnorm (v s))
  simpa only [sq_abs] using this

/-- Cauchy–Schwarz bound for the cross-leverage sums (Step 2 of the proof of Theorem G.3):
`‖∑_s a_s ∑_{r>s} B_rs Θ_{r−s−1}‖ ≤ (∑ a_s²)^{1/2} (∑_{k<T} ‖Θ_k‖²)^{1/2} ‖B‖_F`. -/
private lemma vnorm_cross_le {T J : ℕ} (B : Matrix (Fin T) (Fin T) ℝ) (a : Fin T → ℝ)
    (Θ : ℕ → Fin J → ℝ) :
    vnorm (∑ s : Fin T, a s •
        ∑ r ∈ Finset.univ.filter (s < ·), B r s • Θ ((r : ℕ) - (s : ℕ) - 1))
      ≤ Real.sqrt (∑ s, a s ^ 2) * Real.sqrt (∑ k ∈ Finset.range T, vnorm (Θ k) ^ 2)
        * frob B := by
  set θ2 := ∑ k ∈ Finset.range T, vnorm (Θ k) ^ 2 with hθ2
  have hθ : 0 ≤ θ2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hin : ∀ s : Fin T,
      vnorm (∑ r ∈ Finset.univ.filter (s < ·), B r s • Θ ((r : ℕ) - (s : ℕ) - 1))
        ≤ Real.sqrt (∑ r, B r s ^ 2) * Real.sqrt θ2 := by
    intro s
    refine (vnorm_sum_le _ _).trans ?_
    simp only [vnorm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      simp only [sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _
    · apply Real.sqrt_le_sqrt
      rw [hθ2, ← Finset.sum_image (f := fun k => vnorm (Θ k) ^ 2)
        (g := fun r : Fin T => (r : ℕ) - (s : ℕ) - 1)]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
        intro k hk
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        obtain ⟨r, _, rfl⟩ := hk
        have := r.isLt
        simp only [Finset.mem_range]
        omega
      · intro r1 h1 r2 h2 heq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
        simp only at heq
        ext
        omega
  refine (vnorm_wsum_le a _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hF : frob B = Real.sqrt (∑ s, ∑ r, B r s ^ 2) := by
    rw [frob, Finset.sum_comm]
  rw [hF, ← Real.sqrt_mul hθ]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := hin s
  have h0 := vnorm_nonneg (∑ r ∈ Finset.univ.filter (s < ·), B r s • Θ ((r : ℕ) - (s : ℕ) - 1))
  calc vnorm (∑ r ∈ Finset.univ.filter (s < ·), B r s • Θ ((r : ℕ) - (s : ℕ) - 1)) ^ 2
      ≤ (Real.sqrt (∑ r, B r s ^ 2) * Real.sqrt θ2) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = θ2 * ∑ r, B r s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hθ,
          mul_comm]

/-- `Ξ` of a fixed kernel in vector form: `Ξ = 2∑ f_sε_{s+1}w_s + ∑ ε²_{s+1}w_s − ‖Kε‖²/m
+ 2 g'Kε/m` (the diagonal of `X₂` moved to the second sum). -/
private lemma feedbackXi_const (E : Experiment Ω) (ω : Ω) (K : Matrix (Fin E.m) (Fin E.T) ℝ) :
    feedbackXi E (fun _ => K) ω
      = 2 * ∑ s : Fin E.T, E.f s ω * E.eps ((s : ℕ) + 1) ω * (E.sampleK (fun _ => K) ω).w s
        + ∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω ^ 2 * (E.sampleK (fun _ => K) ω).w s
        - 1 / (E.m : ℝ) * ((K *ᵥ E.epsV ω) ⬝ᵥ (K *ᵥ E.epsV ω))
        + 2 / (E.m : ℝ) * ((E.fOV ω - K *ᵥ E.fV ω) ⬝ᵥ (K *ᵥ E.epsV ω)) := by
  rw [feedbackXi_eq]
  have hAK : (E.sampleK (fun _ => K) ω).A = (1 / (E.m : ℝ)) • (Kᵀ * K) := rfl
  have hX1 : feedbackX1 E (fun _ => K) ω
      = ∑ s : Fin E.T, E.f s ω * E.eps ((s : ℕ) + 1) ω * (E.sampleK (fun _ => K) ω).w s := by
    simp only [feedbackX1]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hX3 : feedbackX3 E (fun _ => K) ω
      = 1 / (E.m : ℝ) * ((E.fOV ω - K *ᵥ E.fV ω) ⬝ᵥ (K *ᵥ E.epsV ω)) := by
    rw [feedbackX3, div_eq_inv_mul, one_div]
    rfl
  have h1 : ∑ s : Fin E.T, ∑ r : Fin E.T, (E.sampleK (fun _ => K) ω).A s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω
      = 1 / (E.m : ℝ) * ((K *ᵥ E.epsV ω) ⬝ᵥ (K *ᵥ E.epsV ω)) := by
    have h2 : ∑ s : Fin E.T, ∑ r : Fin E.T, (E.sampleK (fun _ => K) ω).A s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω
        = E.epsV ω ⬝ᵥ ((E.sampleK (fun _ => K) ω).A *ᵥ E.epsV ω) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Experiment.epsV]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h2, hAK, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hX2 : feedbackX2 E (fun _ => K) ω
      = 1 / (E.m : ℝ) * ((K *ᵥ E.epsV ω) ⬝ᵥ (K *ᵥ E.epsV ω))
        - ∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω ^ 2 * (E.sampleK (fun _ => K) ω).w s := by
    rw [← h1, ← Finset.sum_sub_distrib]
    simp only [feedbackX2]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hite : ∀ r : Fin E.T,
        (if s ≠ r then (E.sampleK (fun _ => K) ω).A s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω else 0)
          = (E.sampleK (fun _ => K) ω).A s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω
            - if s = r then (E.sampleK (fun _ => K) ω).A s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω else 0 := by
      intro r
      by_cases h : s = r <;> simp [h]
    rw [Finset.sum_congr rfl fun r _ => hite r, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Sample.w]
    ring
  rw [hX1, hX2, hX3]
  ring

/-- `Ξ` at `ω` depends on the kernel function only through its value at `ω`. -/
private lemma feedbackXi_apply (E : Experiment Ω) {T' : ℕ} (K : Ω → Matrix (Fin E.m) (Fin T') ℝ)
    (ω : Ω) : feedbackXi E K ω = feedbackXi E (fun _ => K ω) ω := rfl

end LowRankHelpers

namespace FeedbackFrame

variable {P J : ℕ} (F : FeedbackFrame Ω P J) (E : Experiment Ω) (z : ℝ) (ω : Ω)

/-! ## Objects of the expansion -/

/-- `Λ̌ = (I − H_⊥)Λ` (Step 1 of the proof of Theorem G.2). -/
noncomputable def Lcheck : Matrix (Fin E.T) (Fin J) ℝ := (1 - F.Hperp E z ω) * F.Lam E ω

/-- `Δ = G M_Λ⁻¹ Λ̌'/T` (Step 1 of the proof of Theorem G.2): the part of the ridge weights
carried by the feedback coordinates. -/
noncomputable def Delta : Matrix (Fin E.m) (Fin E.T) ℝ :=
  (1 / (E.T : ℝ)) • (F.Gmat E z ω * (F.Mlam E z ω)⁻¹ * (F.Lcheck E z ω)ᵀ)

/-- The feedback term `Ξ` of (G.1) for the actual ridge weights `K = Kfb`. For a
kernel function `ω ↦ Kfb (z ω) ω` this is `feedbackXi` (`feedbackXi_Kfb`). -/
noncomputable def xiFb : ℝ := feedbackXi E (fun _ => F.Kfb E z ω) ω

/-- `Ξ^⊥`: the feedback term (G.1) computed from `K_⊥` (Step 3 of the proof of
Theorem G.2). -/
noncomputable def xiPerp : ℝ := feedbackXi E (fun _ => F.Kperp E z ω) ω

/-- `(1/m) tr(D (K'K − K_⊥'K_⊥))` for `D = diag(d)` (Step 3 of the proof of Theorem G.2). With
`d_s = f_s ε_{s+1}`, `ε²_{s+1}`, `f_s²`, `1` this is `X₁ − X₁^⊥`, the diagonal part of
`X₂^⊥ − X₂ + ‖Kε‖²/m − ‖K_⊥ε‖²/m`, `q − q_⊥`, `L̂ − L̂_⊥` (`sum_mul_w_sub`). -/
noncomputable def trDiff (d : Fin E.T → ℝ) : ℝ :=
  (1 / (E.m : ℝ)) *
    (Matrix.diagonal d * ((F.Kfb E z ω)ᵀ * F.Kfb E z ω - (F.Kperp E z ω)ᵀ * F.Kperp E z ω)).trace

/-- The remainder `R` of Step 3 of the proof of Theorem G.2, exactly:
`R = −2ϱ'M⁻¹χ − χ'M⁻¹ΥM⁻¹χ + (2/m) g_⊥'GM⁻¹χ − 2ψ_f'M⁻¹ΥM⁻¹χ`. -/
noncomputable def xiRem : ℝ :=
  -2 * (F.rho E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))
    - F.chi E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))
    + 2 / (E.m : ℝ) * (F.gPerp E z ω ⬝ᵥ (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))
    - 2 * (F.psiF E z ω ⬝ᵥ
        ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))))

/-- The feedback term of the kernel function `ω ↦ Kfb (z ω) ω` at `ω` is `xiFb` (definitional;
bridges `feedbackXi` statements and the frame form used here: both sides unfold to the same
term, but `rfl` times out on the ridge kernels, so the proof unfolds `RobustPieces` by hand). -/
theorem feedbackXi_Kfb (zf : Ω → ℝ) :
    feedbackXi E (fun ω' => F.Kfb E (zf ω') ω') ω = F.xiFb E (zf ω) ω := by
  exact feedbackXi_apply E _ ω

/-- The same for `K_⊥`. -/
theorem feedbackXi_Kperp (zf : Ω → ℝ) :
    feedbackXi E (fun ω' => F.Kperp E (zf ω') ω') ω = F.xiPerp E (zf ω) ω := by
  exact feedbackXi_apply E _ ω

/-! ### Private frame helpers -/

/-- Training matrix of `(I − UU')Z_t`. -/
private def Xp : Matrix (Fin E.T) (Fin P) ℝ := sigTrain (fun t => F.Zperp t ω) E.T

/-- Evaluation matrix of `(I − UU')Z_t`. -/
private def XpO : Matrix (Fin E.m) (Fin P) ℝ := sigEval (fun t => F.Zperp t ω) E.T E.m

private lemma Kfb_def : F.Kfb E z ω = (1 / (E.T : ℝ)) • (sigEval (fun t => F.S t ω) E.T E.m
    * ridgeResolvent z (psiHat (sigTrain (fun t => F.S t ω) E.T))
    * (sigTrain (fun t => F.S t ω) E.T)ᵀ) := rfl

private lemma Kperp_def : F.Kperp E z ω = (1 / (E.T : ℝ)) • (XpO F E ω
    * ridgeResolvent z (psiHat (Xp F E ω)) * (Xp F E ω)ᵀ) := rfl

private lemma Hperp_def : F.Hperp E z ω = ridgeHatM z (Xp F E ω) := rfl

private lemma Xp_mul_U (hU : F.Uᵀ * F.U = 1) : Xp F E ω * F.U = 0 := by
  have h : Xp F E ω = sigTrain (fun t => F.Z t ω) E.T * (1 - F.U * F.Uᵀ)ᵀ := by
    ext s i
    simp only [Xp, sigTrain, Zperp, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, Matrix.mul_assoc, proj_perp_U F.U hU, Matrix.mul_zero]

private lemma XpO_mul_U (hU : F.Uᵀ * F.U = 1) : XpO F E ω * F.U = 0 := by
  have h : XpO F E ω = sigEval (fun t => F.Z t ω) E.T E.m * (1 - F.U * F.Uᵀ)ᵀ := by
    ext s i
    simp only [XpO, sigEval, Zperp, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, Matrix.mul_assoc, proj_perp_U F.U hU, Matrix.mul_zero]

private lemma S_decomp
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (t : ℕ) :
    F.S t ω = F.Zperp t ω + F.U *ᵥ F.coord t ω := by
  rw [Zperp, ← hperp t, coord, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

private lemma sigTrain_S_eq
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    sigTrain (fun t => F.S t ω) E.T = Xp F E ω + F.Lam E ω * F.Uᵀ := by
  ext s i
  simp only [sigTrain, Matrix.of_apply, Matrix.add_apply, Xp, Lam, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [S_decomp F ω hperp]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma sigEval_S_eq
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) :
    sigEval (fun t => F.S t ω) E.T E.m = XpO F E ω + F.LamO E ω * F.Uᵀ := by
  ext s i
  simp only [sigEval, Matrix.of_apply, Matrix.add_apply, XpO, LamO, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [S_decomp F ω hperp]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `‖I − H_⊥‖_op ≤ 1`. -/
theorem one_sub_Hperp_opBound (hz : 0 < z) : OpBound (1 - F.Hperp E z ω) 1 :=
  opBound_one_sub_ridgeHatM (Xp F E ω) hz

omit mΩ in
theorem Hperp_transpose : (F.Hperp E z ω)ᵀ = F.Hperp E z ω :=
  ridgeHatM_transpose (Xp F E ω) z

omit mΩ in
theorem Mlam_transpose : (F.Mlam E z ω)ᵀ = F.Mlam E z ω := by
  rw [Mlam, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_sub, Matrix.transpose_one, Hperp_transpose, Matrix.mul_assoc]

omit mΩ in
theorem Minv_dot (x y : Fin J → ℝ) :
    x ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ y) = ((F.Mlam E z ω)⁻¹ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
    Mlam_transpose]

private lemma Ups_dot (x y : Fin J → ℝ) :
    x ⬝ᵥ (F.Ups E z ω *ᵥ y)
      = 1 / (E.m : ℝ) * ((F.Gmat E z ω *ᵥ x) ⬝ᵥ (F.Gmat E z ω *ᵥ y)) := by
  rw [Ups, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

private lemma rho_dot (x : Fin J → ℝ) :
    F.rho E z ω ⬝ᵥ x
      = 1 / (E.m : ℝ) * ((F.Kperp E z ω *ᵥ E.epsV ω) ⬝ᵥ (F.Gmat E z ω *ᵥ x)) := by
  rw [rho, smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (F.Kperp E z ω *ᵥ E.epsV ω), ← Matrix.mulVec_transpose]
  rfl

private lemma Delta_mulVec (v : Fin E.T → ℝ) :
    F.Delta E z ω *ᵥ v = F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ
      ((1 / (E.T : ℝ)) • (((F.Lam E ω)ᵀ * (1 - F.Hperp E z ω)) *ᵥ v))) := by
  rw [Delta, Lcheck, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Hperp_transpose]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ## Step 1 of the proof of Theorem G.2: partitioned ridge -/

/-- **Partitioned ridge** (Step 1 of the proof of Theorem G.2): `K = K_⊥ + Δ`,
`Δ = GM_Λ⁻¹Λ̌'/T`. The paper minimizes over the coefficients on `X_⊥` after an orthogonal
rotation; the Lean proof (`partitioned_ridge_core`) verifies the identity after multiplying both
sides on the right by `zI + SS'/T`, with no block inverses. Applied to the frame of `S^J` in
the proof of Theorem G.3. -/
theorem Kfb_eq_Kperp_add_Delta (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z) :
    F.Kfb E z ω = F.Kperp E z ω + F.Delta E z ω := by
  have h := partitioned_ridge_core (Xp F E ω) (XpO F E ω) (F.Lam E ω) (F.LamO E ω) F.U hU
    (Xp_mul_U F E ω hU) (XpO_mul_U F E ω hU) hz
  rw [← sigTrain_S_eq F E ω hperp, ← sigEval_S_eq F E ω hperp] at h
  rw [Kfb_def, h]
  simp only [Delta, Gmat, Mlam, Lcheck, Kperp_def, Hperp_def]

/-- `0 ⪯ I − H_⊥ ⪯ I` (the eigenvalues of `H_⊥` lie in `[0, 1)`, Step 1 of the proof of
Theorem G.2). It gives `‖𝚯'(I − H_⊥)‖_F ≤ ‖𝚯‖_F`. -/
theorem Hperp_quad_bounds (hz : 0 < z) (v : Fin E.T → ℝ) :
    0 ≤ v ⬝ᵥ ((1 - F.Hperp E z ω) *ᵥ v) ∧ v ⬝ᵥ ((1 - F.Hperp E z ω) *ᵥ v) ≤ v ⬝ᵥ v := by
  exact ridgeHatM_quad_bounds (Xp F E ω) hz v

/-- `M_Λ ⪰ zI_J` (Step 1 of the proof of Theorem G.2). -/
theorem Mlam_quad_ge (hz : 0 < z) (v : Fin J → ℝ) :
    z * (v ⬝ᵥ v) ≤ v ⬝ᵥ (F.Mlam E z ω *ᵥ v) := by
  exact quad_ge_Mlam_form (Xp F E ω) (F.Lam E ω) hz (by positivity) v

/-- `M_Λ` is invertible for `z > 0`. -/
theorem Mlam_isUnit_det (hz : 0 < z) : IsUnit (F.Mlam E z ω).det := by
  exact isUnit_det_of_quad_ge _ hz (F.Mlam_quad_ge E z ω hz)

/-- `‖M_Λ⁻¹‖_op ≤ 1/z` (Step 1 of the proof of Theorem G.2). -/
theorem Mlam_inv_opBound (hz : 0 < z) : OpBound (F.Mlam E z ω)⁻¹ (1 / z) := by
  exact opBound_inv_of_quad_ge _ hz (F.Mlam_quad_ge E z ω hz)

/-- `‖Λ̌‖_F ≤ ‖Λ‖_F` (Step 1 of the proof of Theorem G.2). -/
theorem Lcheck_frob_le (hz : 0 < z) : frob (F.Lcheck E z ω) ≤ frob (F.Lam E ω) := by
  have h := frob_mul_le_left (one_sub_Hperp_opBound F E z ω hz) (F.Lam E ω)
  rw [one_mul] at h
  exact h

/-- `‖Λ̌‖_op ≤ ‖Λ‖_op`. -/
theorem Lcheck_opBound (hz : 0 < z) {lam : ℝ} (hΛ : OpBound (F.Lam E ω) lam) :
    OpBound (F.Lcheck E z ω) lam := by
  have h := (one_sub_Hperp_opBound F E z ω hz).mul hΛ
  rw [one_mul] at h
  exact h

/-! ## Step 3 of the proof of Theorem G.2: the expansion of `Ξ` -/

/-- `Kε = K_⊥ε + G M_Λ⁻¹ χ`. Also used in Step 2 of the proof of Proposition G.2. -/
theorem Kfb_mulVec_eps (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z) :
    F.Kfb E z ω *ᵥ E.epsV ω
      = F.Kperp E z ω *ᵥ E.epsV ω + F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω) := by
  rw [F.Kfb_eq_Kperp_add_Delta E z ω hU hperp hz, Matrix.add_mulVec, Delta_mulVec]
  rfl

/-- `g = f_O − Kf = g_⊥ − G M_Λ⁻¹ ψ_f`. Also used in the proof of Proposition G.2. -/
theorem g_eq_gPerp_sub (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z) :
    E.fOV ω - F.Kfb E z ω *ᵥ E.fV ω
      = F.gPerp E z ω - F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.psiF E z ω) := by
  rw [F.Kfb_eq_Kperp_add_Delta E z ω hU hperp hz, Matrix.add_mulVec, Delta_mulVec,
    sub_add_eq_sub_sub]
  rfl

/-- Diagonal sums: `∑_s d_s (w_s − w_s^⊥) = (1/m) tr(diag(d)(K'K − K_⊥'K_⊥))`, where `w`, `w^⊥`
are the diagonals of `A = K'K/m`, `A_⊥`. With `d = fε, ε², f², 1`: `X₁ − X₁^⊥`,
`∑(w − w^⊥)ε²`, `q − q_⊥`, `L̂ − L̂_⊥`. No hypothesis. -/
theorem sum_mul_w_sub (d : Fin E.T → ℝ) :
    ∑ s, d s * ((E.sampleK (fun _ => F.Kfb E z ω) ω).w s
        - (E.sampleK (fun _ => F.Kperp E z ω) ω).w s) = F.trDiff E z ω d := by
  simp only [trDiff, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.sub_apply, Sample.w,
    Sample.A, Experiment.sampleK, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Expansion of `Ξ`** (Step 3 of the proof of Theorem G.2), exact:
`Ξ = Ξ^⊥ − 2ψ_f'M_Λ⁻¹ϱ + R + 2T₁ + T₂` with `R = xiRem` and the trace terms
`T₁ = (1/m)tr(diag(f_sε_{s+1})(K'K − K_⊥'K_⊥))`, `T₂ = (1/m)tr(diag(ε²_{s+1})(K'K − K_⊥'K_⊥))`
(the paper's `o_p(1)` terms; bounded by `abs_trDiff_le`). Gives (G.5), and `Ξ^J` in the proof
of Theorem G.3. -/
theorem xiFb_eq (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z) :
    F.xiFb E z ω = F.xiPerp E z ω
      - 2 * (F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.rho E z ω)) + F.xiRem E z ω
      + 2 * F.trDiff E z ω (fun s => E.f s ω * E.eps ((s : ℕ) + 1) ω)
      + F.trDiff E z ω (fun s => E.eps ((s : ℕ) + 1) ω ^ 2) := by
  have hK := F.Kfb_mulVec_eps E z ω hU hperp hz
  have hg := F.g_eq_gPerp_sub E z ω hU hperp hz
  have hgp : E.fOV ω - F.Kperp E z ω *ᵥ E.fV ω = F.gPerp E z ω := rfl
  have hs : ∀ d : Fin E.T → ℝ, ∑ s, d s * (E.sampleK (fun _ => F.Kfb E z ω) ω).w s
      = F.trDiff E z ω d + ∑ s, d s * (E.sampleK (fun _ => F.Kperp E z ω) ω).w s := by
    intro d
    rw [← F.sum_mul_w_sub E z ω d, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [xiFb, xiPerp, feedbackXi_const, feedbackXi_const, hK, hg, hgp,
    hs (fun s => E.f s ω * E.eps ((s : ℕ) + 1) ω), hs (fun s => E.eps ((s : ℕ) + 1) ω ^ 2)]
  have F1 := rho_dot F E z ω ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)
  have F2 : F.chi E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))
      = 1 / (E.m : ℝ) * ((F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))
        ⬝ᵥ (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))) := by
    rw [Minv_dot, Ups_dot]
  have F3 : F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.rho E z ω)
      = 1 / (E.m : ℝ) * ((F.Kperp E z ω *ᵥ E.epsV ω)
        ⬝ᵥ (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.psiF E z ω))) := by
    rw [Minv_dot, dotProduct_comm, rho_dot]
  have F4 : F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))
      = 1 / (E.m : ℝ) * ((F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.psiF E z ω))
        ⬝ᵥ (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))) := by
    rw [Minv_dot, Ups_dot]
  rw [xiRem, F1, F2, F3, F4]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]
  rw [dotProduct_comm (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))
      (F.Kperp E z ω *ᵥ E.epsV ω),
    dotProduct_comm (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.psiF E z ω))
      (F.Kperp E z ω *ᵥ E.epsV ω)]
  ring

/-- **Bound on `R`** (Step 3 of the proof of Theorem G.2), with `‖G‖_op ≤ gG` and
`‖Υ‖_op ≤ u`:
`|R| ≤ 2z⁻¹(‖ϱ‖ + z⁻¹u(‖χ‖ + ‖ψ_f‖) + ‖g_⊥‖ gG/m)‖χ‖`; here `‖g_⊥‖/√m = B̂_⊥^{1/2}`, and
`gG = ‖G‖_F` gives the paper's display. The proof of Theorem G.3 uses `gG = ‖G‖_op`, which
gives `|R| ≤ C̄‖χ‖` with `C̄` free of `J`. -/
theorem abs_xiRem_le (hz : 0 < z) {u gG : ℝ} (hΥ : OpBound (F.Ups E z ω) u)
    (hG : OpBound (F.Gmat E z ω) gG) :
    |F.xiRem E z ω| ≤ 2 / z * (vnorm (F.rho E z ω)
        + u / z * (vnorm (F.chi E z ω) + vnorm (F.psiF E z ω))
        + vnorm (F.gPerp E z ω) * gG / E.m) * vnorm (F.chi E z ω) := by
  have hMi := F.Mlam_inv_opBound E z ω hz
  have hu : 0 ≤ u := hΥ.1
  have hg0 : 0 ≤ gG := hG.1
  have hiz : 0 ≤ 1 / z := by positivity
  have hv : vnorm ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω) ≤ 1 / z * vnorm (F.chi E z ω) := hMi.2 _
  have hw : vnorm ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))
      ≤ 1 / z * (u * (1 / z * vnorm (F.chi E z ω))) :=
    (hMi.2 _).trans (mul_le_mul_of_nonneg_left
      ((hΥ.2 _).trans (mul_le_mul_of_nonneg_left hv hu)) hiz)
  have t1 := (abs_dot_le (F.rho E z ω) ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)).trans
    (mul_le_mul_of_nonneg_left hv (vnorm_nonneg _))
  have t2 := (abs_dot_le (F.chi E z ω)
    ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))).trans
    (mul_le_mul_of_nonneg_left hw (vnorm_nonneg _))
  have t3 := (abs_dot_le (F.gPerp E z ω)
    (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))).trans
    (mul_le_mul_of_nonneg_left ((hG.2 _).trans (mul_le_mul_of_nonneg_left hv hg0))
      (vnorm_nonneg _))
  have t4 := (abs_dot_le (F.psiF E z ω)
    ((F.Mlam E z ω)⁻¹ *ᵥ (F.Ups E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω)))).trans
    (mul_le_mul_of_nonneg_left hw (vnorm_nonneg _))
  obtain ⟨t1l, t1r⟩ := abs_le.mp t1
  obtain ⟨t2l, t2r⟩ := abs_le.mp t2
  obtain ⟨t3l, t3r⟩ := abs_le.mp t3
  obtain ⟨t4l, t4r⟩ := abs_le.mp t4
  have hm : 0 ≤ 2 / (E.m : ℝ) := by positivity
  have c1 := mul_le_mul_of_nonneg_left t3r hm
  have c2 := mul_le_mul_of_nonneg_left t3l hm
  have hb2 : 0 ≤ vnorm (F.chi E z ω) * (1 / z * (u * (1 / z * vnorm (F.chi E z ω)))) :=
    mul_nonneg (vnorm_nonneg _) (mul_nonneg hiz (mul_nonneg hu
      (mul_nonneg hiz (vnorm_nonneg _))))
  have hR : 2 / z * (vnorm (F.rho E z ω)
        + u / z * (vnorm (F.chi E z ω) + vnorm (F.psiF E z ω))
        + vnorm (F.gPerp E z ω) * gG / E.m) * vnorm (F.chi E z ω)
      = 2 * (vnorm (F.rho E z ω) * (1 / z * vnorm (F.chi E z ω)))
        + 2 * (vnorm (F.chi E z ω) * (1 / z * (u * (1 / z * vnorm (F.chi E z ω)))))
        + 2 / (E.m : ℝ) * (vnorm (F.gPerp E z ω) * (gG * (1 / z * vnorm (F.chi E z ω))))
        + 2 * (vnorm (F.psiF E z ω) * (1 / z * (u * (1 / z * vnorm (F.chi E z ω))))) := by
    ring
  rw [hR, xiRem, abs_le]
  constructor <;> linarith

/-- **Trace terms** (Step 3 of the proof of Theorem G.2): for `D = diag(d)` with `|d_s| ≤ dmax`,
`‖Λ‖_op ≤ lam`, `‖G‖_op ≤ gG`, `‖K_⊥‖_op ≤ kp` (`kp² = m‖A_⊥‖_op` by `Kperp_opBound`),
`|(1/m)tr(D(K'K − K_⊥'K_⊥))| ≤ J·dmax·(2 lam gG kp/(z m T) + lam² gG²/(z² m T²))`.
The factor `J` is the rank bound `|tr(XY)| ≤ J‖X‖‖Y‖` for `J × J` products (`abs_trace_mul_le`).
The case `d = 1` bounds `|L̂ − L̂_⊥|`. -/
theorem abs_trDiff_le (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z)
    {lam gG kp dmax : ℝ} (hΛ : OpBound (F.Lam E ω) lam) (hG : OpBound (F.Gmat E z ω) gG)
    (hK : OpBound (F.Kperp E z ω) kp) (d : Fin E.T → ℝ) (hd : ∀ s, |d s| ≤ dmax) :
    |F.trDiff E z ω d| ≤ J * dmax * (2 * lam * gG * kp / (z * E.m * E.T)
      + lam ^ 2 * gG ^ 2 / (z ^ 2 * E.m * E.T ^ 2)) := by
  rcases Nat.eq_zero_or_pos E.T with hT | hT
  · have : IsEmpty (Fin E.T) := by rw [hT]; infer_instance
    have h0 : F.trDiff E z ω d = 0 := by simp [trDiff, Matrix.trace]
    rw [h0, abs_zero, hT]
    simp
  have hdmax : 0 ≤ dmax := (abs_nonneg _).trans (hd ⟨0, hT⟩)
  have hD : OpBound (Matrix.diagonal d) dmax := opBound_diagonal d hdmax hd
  have hMi : OpBound (F.Mlam E z ω)⁻¹ (1 / z) := F.Mlam_inv_opBound E z ω hz
  have hLc : OpBound (F.Lcheck E z ω) lam := F.Lcheck_opBound E z ω hz hΛ
  have hΔ : F.Delta E z ω
      = (1 / (E.T : ℝ)) • (F.Gmat E z ω * (F.Mlam E z ω)⁻¹ * (F.Lcheck E z ω)ᵀ) := rfl
  have hsplit : (F.Kfb E z ω)ᵀ * F.Kfb E z ω - (F.Kperp E z ω)ᵀ * F.Kperp E z ω
      = (F.Kperp E z ω)ᵀ * F.Delta E z ω + (F.Delta E z ω)ᵀ * F.Kperp E z ω
        + (F.Delta E z ω)ᵀ * F.Delta E z ω := by
    rw [F.Kfb_eq_Kperp_add_Delta E z ω hU hperp hz, Matrix.transpose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  have e1 : (Matrix.diagonal d * ((F.Kperp E z ω)ᵀ * F.Delta E z ω)).trace
      = 1 / (E.T : ℝ) * (((F.Mlam E z ω)⁻¹ * (F.Lcheck E z ω)ᵀ)
        * (Matrix.diagonal d * (F.Kperp E z ω)ᵀ * F.Gmat E z ω)).trace := by
    rw [Matrix.trace_mul_comm ((F.Mlam E z ω)⁻¹ * (F.Lcheck E z ω)ᵀ), hΔ]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc]
  have e2 : (Matrix.diagonal d * ((F.Delta E z ω)ᵀ * F.Kperp E z ω)).trace
      = 1 / (E.T : ℝ) * (((F.Gmat E z ω)ᵀ * F.Kperp E z ω * Matrix.diagonal d)
        * (F.Lcheck E z ω * ((F.Mlam E z ω)⁻¹)ᵀ)).trace := by
    rw [Matrix.trace_mul_comm (Matrix.diagonal d),
      Matrix.trace_mul_comm ((F.Gmat E z ω)ᵀ * F.Kperp E z ω * Matrix.diagonal d), hΔ]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have e3 : (Matrix.diagonal d * ((F.Delta E z ω)ᵀ * F.Delta E z ω)).trace
      = 1 / (E.T : ℝ) * (1 / (E.T : ℝ) * ((((F.Mlam E z ω)⁻¹)ᵀ * (F.Gmat E z ω)ᵀ * F.Gmat E z ω
        * (F.Mlam E z ω)⁻¹ * (F.Lcheck E z ω)ᵀ) * (Matrix.diagonal d * F.Lcheck E z ω)).trace) := by
    rw [Matrix.trace_mul_comm (((F.Mlam E z ω)⁻¹)ᵀ * (F.Gmat E z ω)ᵀ * F.Gmat E z ω
        * (F.Mlam E z ω)⁻¹ * (F.Lcheck E z ω)ᵀ), hΔ]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have b1 := abs_trace_mul_le (hMi.mul hLc.transpose) ((hD.mul hK.transpose).mul hG)
  have b2 := abs_trace_mul_le ((hG.transpose.mul hK).mul hD) (hLc.mul hMi.transpose)
  have b3 := abs_trace_mul_le ((((hMi.transpose.mul hG.transpose).mul hG).mul hMi).mul
    hLc.transpose) (hD.mul hLc)
  rw [trDiff, hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, e1, e2,
    e3]
  have hc : 0 ≤ 1 / (E.T : ℝ) := by positivity
  have hm : 0 ≤ 1 / (E.m : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hm]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) hm) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left b1 hc) (mul_le_mul_of_nonneg_left b2 hc))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b3 hc) hc)) hm) (le_of_eq ?_)
  ring

/-- `ε'Aε ≤ 2ε'A_⊥ε + 2z⁻²‖Υ‖‖χ‖²` (Step 3 of the proof of Theorem G.2), in the form
`‖Kε‖²/m ≤ 2‖K_⊥ε‖²/m + 2 gG²‖χ‖²/(z² m)` with `‖G‖_op ≤ gG`. Used to verify the hypotheses
of Theorem G.1. -/
theorem epsAeps_le (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z)
    {gG : ℝ} (hG : OpBound (F.Gmat E z ω) gG) :
    vnorm (F.Kfb E z ω *ᵥ E.epsV ω) ^ 2 / E.m
      ≤ 2 * vnorm (F.Kperp E z ω *ᵥ E.epsV ω) ^ 2 / E.m
        + 2 * gG ^ 2 * vnorm (F.chi E z ω) ^ 2 / (z ^ 2 * E.m) := by
  have hMi := F.Mlam_inv_opBound E z ω hz
  rw [F.Kfb_mulVec_eps E z ω hU hperp hz]
  have h1 := vnorm_add_le (F.Kperp E z ω *ᵥ E.epsV ω)
    (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))
  have h2 : vnorm (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.chi E z ω))
      ≤ gG * (1 / z * vnorm (F.chi E z ω)) :=
    (hG.2 _).trans (mul_le_mul_of_nonneg_left (hMi.2 _) hG.1)
  have hc : 0 ≤ gG * (1 / z * vnorm (F.chi E z ω)) :=
    mul_nonneg hG.1 (mul_nonneg (by positivity) (vnorm_nonneg _))
  have hx := pow_le_pow_left₀ (vnorm_nonneg _) (h1.trans (add_le_add le_rfl h2)) 2
  have ha := vnorm_nonneg (F.Kperp E z ω *ᵥ E.epsV ω)
  have hsq : (vnorm (F.Kperp E z ω *ᵥ E.epsV ω) + gG * (1 / z * vnorm (F.chi E z ω))) ^ 2
      ≤ 2 * vnorm (F.Kperp E z ω *ᵥ E.epsV ω) ^ 2
        + 2 * gG ^ 2 * vnorm (F.chi E z ω) ^ 2 / z ^ 2 := by
    have : 2 * gG ^ 2 * vnorm (F.chi E z ω) ^ 2 / z ^ 2
        = 2 * (gG * (1 / z * vnorm (F.chi E z ω))) ^ 2 := by
      ring
    rw [this]
    nlinarith [sq_nonneg (vnorm (F.Kperp E z ω *ᵥ E.epsV ω) - gG * (1 / z * vnorm (F.chi E z ω)))]
  have heq : 2 * vnorm (F.Kperp E z ω *ᵥ E.epsV ω) ^ 2 / E.m
        + 2 * gG ^ 2 * vnorm (F.chi E z ω) ^ 2 / (z ^ 2 * E.m)
      = (2 * vnorm (F.Kperp E z ω *ᵥ E.epsV ω) ^ 2
        + 2 * gG ^ 2 * vnorm (F.chi E z ω) ^ 2 / z ^ 2) / E.m := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right (hx.trans hsq) (Nat.cast_nonneg _)

/-- `B̂ ≤ 2B̂_⊥ + 2z⁻²‖Υ‖‖ψ_f‖²` (Step 3 of the proof of Theorem G.2), in the form
`‖g‖²/m ≤ 2‖g_⊥‖²/m + 2 gG²‖ψ_f‖²/(z² m)`. -/
theorem Bhat_le (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z)
    {gG : ℝ} (hG : OpBound (F.Gmat E z ω) gG) :
    vnorm (E.fOV ω - F.Kfb E z ω *ᵥ E.fV ω) ^ 2 / E.m
      ≤ 2 * vnorm (F.gPerp E z ω) ^ 2 / E.m
        + 2 * gG ^ 2 * vnorm (F.psiF E z ω) ^ 2 / (z ^ 2 * E.m) := by
  have hMi := F.Mlam_inv_opBound E z ω hz
  rw [F.g_eq_gPerp_sub E z ω hU hperp hz]
  have h1 := vnorm_sub_le' (F.gPerp E z ω) (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.psiF E z ω))
  have h2 : vnorm (F.Gmat E z ω *ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.psiF E z ω))
      ≤ gG * (1 / z * vnorm (F.psiF E z ω)) :=
    (hG.2 _).trans (mul_le_mul_of_nonneg_left (hMi.2 _) hG.1)
  have hx := pow_le_pow_left₀ (vnorm_nonneg _) (h1.trans (add_le_add le_rfl h2)) 2
  have hsq : (vnorm (F.gPerp E z ω) + gG * (1 / z * vnorm (F.psiF E z ω))) ^ 2
      ≤ 2 * vnorm (F.gPerp E z ω) ^ 2 + 2 * gG ^ 2 * vnorm (F.psiF E z ω) ^ 2 / z ^ 2 := by
    have : 2 * gG ^ 2 * vnorm (F.psiF E z ω) ^ 2 / z ^ 2
        = 2 * (gG * (1 / z * vnorm (F.psiF E z ω))) ^ 2 := by
      ring
    rw [this]
    nlinarith [sq_nonneg (vnorm (F.gPerp E z ω) - gG * (1 / z * vnorm (F.psiF E z ω)))]
  have heq : 2 * vnorm (F.gPerp E z ω) ^ 2 / E.m
        + 2 * gG ^ 2 * vnorm (F.psiF E z ω) ^ 2 / (z ^ 2 * E.m)
      = (2 * vnorm (F.gPerp E z ω) ^ 2 + 2 * gG ^ 2 * vnorm (F.psiF E z ω) ^ 2 / z ^ 2) / E.m := by
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (hx.trans hsq) (Nat.cast_nonneg _)

/-! ## Norm bounds

Step 3 of the proof of Theorem G.2, Step 2 of the proof of Theorem G.3 (operator-norm forms) and
Step 1 of the proof of Proposition G.2. -/

/-- `‖χ‖ ≤ ‖Λ‖_op‖ε‖/T`. -/
theorem chi_vnorm_le (hz : 0 < z) {lam : ℝ} (hΛ : OpBound (F.Lam E ω) lam) :
    vnorm (F.chi E z ω) ≤ lam * vnorm (E.epsV ω) / E.T := by
  have h := (hΛ.transpose.mul (one_sub_Hperp_opBound F E z ω hz)).2 (E.epsV ω)
  rw [chi, vnorm_smul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  ring

/-- `‖ψ_f‖ ≤ ‖Λ‖_op‖f‖/T`. -/
theorem psiF_vnorm_le (hz : 0 < z) {lam : ℝ} (hΛ : OpBound (F.Lam E ω) lam) :
    vnorm (F.psiF E z ω) ≤ lam * vnorm (E.fV ω) / E.T := by
  have h := (hΛ.transpose.mul (one_sub_Hperp_opBound F E z ω hz)).2 (E.fV ω)
  rw [psiF, vnorm_smul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  ring

/-- `‖ϱ‖ ≤ ‖G‖_op‖K_⊥ε‖/m`. No hypothesis on `z`. -/
theorem rho_vnorm_le {gG : ℝ} (hG : OpBound (F.Gmat E z ω) gG) :
    vnorm (F.rho E z ω) ≤ gG * vnorm (F.Kperp E z ω *ᵥ E.epsV ω) / E.m := by
  have h := hG.transpose.2 (F.Kperp E z ω *ᵥ E.epsV ω)
  rw [rho, vnorm_smul, abs_of_nonneg (by positivity), ← Matrix.mulVec_mulVec]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  ring

/-- `‖K_⊥‖_op² = m‖A_⊥‖_op` (Step 1 of the proof of Proposition G.2):
`‖K_⊥‖_op ≤ (m‖A_⊥‖_op)^{1/2}`. No hypothesis. -/
theorem Kperp_opBound :
    OpBound (F.Kperp E z ω) (Real.sqrt (E.m * opNorm (F.Aperp E z ω))) := by
  have hm : (0 : ℝ) ≤ E.m := Nat.cast_nonneg _
  have hn := opNorm_nonneg (F.Aperp E z ω)
  refine OpBound.of_sq (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (mul_nonneg hm hn)]
  rcases Nat.eq_zero_or_pos E.m with h0 | h0
  · have : IsEmpty (Fin E.m) := by rw [h0]; infer_instance
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hm hn) (dot_self_nonneg' v)
  · have hmpos : (0 : ℝ) < E.m := by exact_mod_cast h0
    have h1 : (F.Kperp E z ω *ᵥ v) ⬝ᵥ (F.Kperp E z ω *ᵥ v)
        = E.m * (v ⬝ᵥ (F.Aperp E z ω *ᵥ v)) := by
      rw [Aperp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
      field_simp
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_opNorm _ v) hm

/-- `‖Δ‖_op ≤ ‖G‖_op‖Λ‖_op/(zT)`. -/
private lemma Delta_opBound (hz : 0 < z) {lam gG : ℝ} (hΛ : OpBound (F.Lam E ω) lam)
    (hG : OpBound (F.Gmat E z ω) gG) : OpBound (F.Delta E z ω) (gG * lam / (z * E.T)) := by
  have h := ((hG.mul (F.Mlam_inv_opBound E z ω hz)).mul
    (F.Lcheck_opBound E z ω hz hΛ).transpose).smul (1 / (E.T : ℝ))
  refine h.mono (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]
  ring

/-- `‖K‖_op ≤ ‖K_⊥‖_op + ‖G‖_op‖Λ‖_op/(zT)` (Step 1 of the proof of Proposition G.2:
`‖Δ‖_op ≤ ‖G‖‖Λ‖/(zT)`). -/
theorem Kfb_opBound (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z)
    {lam gG kp : ℝ} (hΛ : OpBound (F.Lam E ω) lam) (hG : OpBound (F.Gmat E z ω) gG)
    (hK : OpBound (F.Kperp E z ω) kp) :
    OpBound (F.Kfb E z ω) (kp + gG * lam / (z * E.T)) := by
  rw [F.Kfb_eq_Kperp_add_Delta E z ω hU hperp hz]
  exact hK.add (Delta_opBound F E z ω hz hΛ hG)

/-- `A − A_⊥ = (K'Δ + Δ'K_⊥)/m`, so `‖A − A_⊥‖_op ≤ (2kp + δ)δ/m` with `δ = gG·lam/(zT)`
(Step 1 of the proof of Proposition G.2), which gives `‖A − A_⊥‖_op = O_p(1/m)`. -/
theorem A_sub_Aperp_opBound (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z)
    {lam gG kp : ℝ} (hΛ : OpBound (F.Lam E ω) lam) (hG : OpBound (F.Gmat E z ω) gG)
    (hK : OpBound (F.Kperp E z ω) kp) :
    OpBound ((1 / (E.m : ℝ)) • ((F.Kfb E z ω)ᵀ * F.Kfb E z ω) - F.Aperp E z ω)
      ((2 * kp + gG * lam / (z * E.T)) * (gG * lam / (z * E.T)) / E.m) := by
  have hD := Delta_opBound F E z ω hz hΛ hG
  have hKf := F.Kfb_opBound E z ω hU hperp hz hΛ hG hK
  have heq : (1 / (E.m : ℝ)) • ((F.Kfb E z ω)ᵀ * F.Kfb E z ω) - F.Aperp E z ω
      = (1 / (E.m : ℝ)) • ((F.Kfb E z ω)ᵀ * F.Delta E z ω
        + (F.Delta E z ω)ᵀ * F.Kperp E z ω) := by
    rw [Aperp, ← smul_sub, F.Kfb_eq_Kperp_add_Delta E z ω hU hperp hz, Matrix.transpose_add]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [heq]
  refine (((hKf.transpose.mul hD).add (hD.transpose.mul hK)).smul _).mono (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]
  ring

/-! ## Step 5 of the proof of Theorem G.2: entry bounds and cross-leverage bounds -/

/-- `|(H_⊥)_rs| ≤ 1`; it gives `‖γ_H‖ = O_p(1)` in part (ii) of Theorem G.2. -/
theorem Hperp_entry_le (hz : 0 < z) (r s : Fin E.T) : |F.Hperp E z ω r s| ≤ 1 := by
  have hsym := Hperp_transpose F E z ω
  have hq := F.Hperp_quad_bounds E z ω hz
  have hpsd : ∀ v, 0 ≤ v ⬝ᵥ (F.Hperp E z ω *ᵥ v) := by
    intro v
    have := (hq v).2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at this
    linarith
  have hdiag : ∀ r, F.Hperp E z ω r r ≤ 1 := by
    intro r
    have := (hq (Pi.single r 1 + Pi.single r 0)).1
    rw [quad_single_two] at this
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, mul_zero, zero_mul, add_zero] at this
    linarith
  have h := abs_entry_le_of_psd _ hsym hpsd r s
  have := hdiag r
  have := hdiag s
  linarith

/-- `|(A_⊥)_rs| ≤ (w_r^⊥ + w_s^⊥)/2`. No hypothesis (`A_⊥` is a Gram matrix). It gives
`‖γ_A‖ = O_p(1)` in part (ii) of Theorem G.2. -/
theorem Aperp_entry_le (r s : Fin E.T) :
    |F.Aperp E z ω r s| ≤ (F.Aperp E z ω r r + F.Aperp E z ω s s) / 2 := by
  have hsym : (F.Aperp E z ω)ᵀ = F.Aperp E z ω := by
    rw [Aperp, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpsd : ∀ v, 0 ≤ v ⬝ᵥ (F.Aperp E z ω *ᵥ v) := by
    intro v
    rw [Aperp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
    exact mul_nonneg (by positivity) (dot_self_nonneg' _)
  exact abs_entry_le_of_psd _ hsym hpsd r s

/-- Cauchy–Schwarz bound on `γ_H` (Step 2 of the proof of Theorem G.3):
`‖γ_H‖ ≤ T⁻¹ (∑_s σ⁴_{s+1})^{1/2} (∑_{k<T} ‖Θ_k‖²)^{1/2} ‖H_⊥‖_F`, i.e.
`‖γ_H‖ ≤ v̄ θ₂ (tr(H_⊥²)/T)^{1/2}` with `v̄² = T⁻¹∑σ⁴`. No hypothesis. Free of `J`. -/
theorem gammaH_vnorm_le :
    vnorm (F.gammaH E z ω) ≤ (1 / (E.T : ℝ))
      * Real.sqrt (∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω ^ 2)
      * Real.sqrt (∑ k ∈ Finset.range E.T, vnorm (F.Θ k) ^ 2) * frob (F.Hperp E z ω) := by
  have h := vnorm_cross_le (F.Hperp E z ω) (fun s => E.sig2 ((s : ℕ) + 1) ω) F.Θ
  rw [gammaH, vnorm_smul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  ring

/-- Cauchy–Schwarz bound on `γ_A` (Step 2 of the proof of Theorem G.3):
`‖γ_A‖ ≤ (∑_s σ⁴_{s+1})^{1/2} (∑_{k<T} ‖Θ_k‖²)^{1/2} ‖A_⊥‖_F`, i.e.
`‖γ_A‖ ≤ v̄ θ₂ (T tr(A_⊥²))^{1/2}`. No hypothesis. Free of `J`. -/
theorem gammaA_vnorm_le :
    vnorm (F.gammaA E z ω) ≤ Real.sqrt (∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω ^ 2)
      * Real.sqrt (∑ k ∈ Finset.range E.T, vnorm (F.Θ k) ^ 2) * frob (F.Aperp E z ω) := by
  exact vnorm_cross_le (F.Aperp E z ω) (fun s => E.sig2 ((s : ℕ) + 1) ω) F.Θ

end FeedbackFrame

end LimitsToLearning
