import LimitsToLearning.MatrixBounds
import LimitsToLearning.RidgeConditions

/-!
# Lemma G.2: perturbation bounds for ridge weights

Lemma G.2 (Appendix G), a deterministic statement (`paper_lem_feedback_perturbation`). The ridge
weights (12) with penalty `z` computed from training and evaluation signals `(S, S_O)` are
`K = S_O (zI + S'S/T)⁻¹ S'/T`, written as the body of `ridgeKernel` (RidgeConditions.lean):
`(1/T) • (S_O * ridgeResolvent z (psiHat S) * Sᵀ)`; `ridgeKernel Sg z T m` is this matrix for
`S = sigTrain Sg T`, `S_O = sigEval Sg T m`. The paper's operator norms `α = ‖S‖/√T`,
`α♮ = ‖S♮‖/√T`, `β = ‖S♮_O‖/√m`, `‖D‖_op` and `‖δ‖_op` enter as `OpBound` hypotheses; the bounds
are monotone in them, so this is the paper's statement with each norm replaced by any upper
bound. The penalty is positive, `z > 0`, as in the ridge regression (12).
-/

namespace LimitsToLearning

open Matrix

/-! ### Helpers -/

section PerturbationHelpers

/-- Cauchy–Schwarz for the Frobenius inner product: `|∑ᵢⱼ X_ij Y_ij| ≤ ‖X‖_F ‖Y‖_F`. -/
theorem abs_frobInner_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    |∑ i, ∑ j, X i j * Y i j| ≤ frob X * frob Y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
    (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at h
  rw [frob, frob, ← Real.sqrt_mul (frob_sum_nonneg X), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- `|tr(X'Y)| ≤ ‖X‖_F ‖Y‖_F`. -/
theorem abs_trace_transpose_mul_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    |(Xᵀ * Y).trace| ≤ frob X * frob Y := by
  have e : (Xᵀ * Y).trace = ∑ i, ∑ j, X i j * Y i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [e]
  exact abs_frobInner_le X Y

/-- Triangle inequality for the Frobenius norm. -/
theorem frob_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frob (A + B) ≤ frob A + frob B := by
  have hA := frob_nonneg A
  have hB := frob_nonneg B
  have hAB := (le_abs_self _).trans (abs_frobInner_le A B)
  have e : ∑ i, ∑ j, (A + B) i j ^ 2
      = ∑ i, ∑ j, A i j ^ 2 + 2 * ∑ i, ∑ j, A i j * B i j + ∑ i, ∑ j, B i j ^ 2 := by
    simp only [Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [frob, ← Real.sqrt_sq (add_nonneg hA hB)]
  refine Real.sqrt_le_sqrt ?_
  rw [e, add_sq, frob_sq, frob_sq]
  nlinarith

/-- `‖cM‖_F = |c| ‖M‖_F`. -/
theorem frob_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    frob (c • M) = |c| * frob M := by
  have e : ∑ i, ∑ j, (c • M) i j ^ 2 = c ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [frob, frob, e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `‖A − B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem frob_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frob (A - B) ≤ frob A + frob B := by
  have := frob_add_le A ((-1 : ℝ) • B)
  rwa [frob_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at this

/-- The perturbation formula of the proof of Lemma G.2: with `Q = (zI + S'S/T)⁻¹`, `Q♮` likewise,
`𝒩 = S − S♮`, `𝒩_O = S_O − S♮_O`,
`δ = 𝒩_O Q S'/T + S♮_O Q 𝒩'/T − S♮_O Q 𝒩' S Q♮ S♮'/T² − S♮_O Q S♮' 𝒩 Q♮ S♮'/T²`. -/
private lemma ridge_delta_eq {T m P : ℕ} (S Sn : Matrix (Fin T) (Fin P) ℝ)
    (SO SOn : Matrix (Fin m) (Fin P) ℝ) {z : ℝ} (hz : 0 < z) :
    (1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
        - (1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)
      = (1 / (T : ℝ)) • ((SO - SOn) * (ridgeResolvent z (psiHat S) * Sᵀ))
        + (1 / (T : ℝ)) • ((SOn * ridgeResolvent z (psiHat S)) * (S - Sn)ᵀ)
        - (1 / (T : ℝ)) ^ 2 • ((SOn * ridgeResolvent z (psiHat S)) * (S - Sn)ᵀ
            * (S * (ridgeResolvent z (psiHat Sn) * Snᵀ)))
        - (1 / (T : ℝ)) ^ 2 • ((SOn * (ridgeResolvent z (psiHat S) * Snᵀ)) * (S - Sn)
            * (ridgeResolvent z (psiHat Sn) * Snᵀ)) := by
  set Q := ridgeResolvent z (psiHat S) with hQ
  set Qn := ridgeResolvent z (psiHat Sn) with hQn
  set A := z • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Sᵀ * S) with hA
  set An := z • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Snᵀ * Sn) with hAn
  have hQA : Q = A⁻¹ := rfl
  have hQAn : Qn = An⁻¹ := rfl
  have hAd : IsUnit A.det := isUnit_det_reg S hz (by positivity)
  have hAnd : IsUnit An.det := isUnit_det_reg Sn hz (by positivity)
  -- `Q − Q♮ = Q (A♮ − A) Q♮ = −Q(𝒩'S + S♮'𝒩)Q♮/T`
  have hres : Q - Qn = -((1 / (T : ℝ)) • (Q * ((S - Sn)ᵀ * S + Snᵀ * (S - Sn)) * Qn)) := by
    have h1 : Q - Qn = Q * (An - A) * Qn := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hQA, hQAn, Matrix.mul_assoc A⁻¹ An,
        Matrix.mul_nonsing_inv An hAnd, Matrix.mul_one, Matrix.nonsing_inv_mul A hAd,
        Matrix.one_mul]
    have h2 : An - A = -((1 / (T : ℝ)) • ((S - Sn)ᵀ * S + Snᵀ * (S - Sn))) := by
      rw [hA, hAn, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      simp only [smul_sub, smul_add]
      abel
    rw [h1, h2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  have e1 : SO * Q * Sᵀ - SOn * Qn * Snᵀ
      = (SO - SOn) * (Q * Sᵀ) + (SOn * Q) * (S - Sn)ᵀ + SOn * (Q - Qn) * Snᵀ := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [← smul_sub, e1, hres]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, smul_add, smul_neg, smul_smul, Matrix.mul_assoc, Matrix.transpose_sub,
    Matrix.sub_mul, Matrix.mul_sub, smul_sub, sq]
  abel

end PerturbationHelpers

/-- Lemma G.2, all four bounds. Let `K`, `K♮` be the ridge weights with the same penalty `z > 0`
from `(S, S_O)` and `(S♮, S♮_O)`, `𝒩 = S − S♮`, `𝒩_O = S_O − S♮_O`, `δ = K − K♮`,
`ϖ = ‖𝒩‖_F/√T + ‖𝒩_O‖_F/√m`, and let `α, α♮, β` bound `‖S‖/√T`, `‖S♮‖/√T`, `‖S♮_O‖/√m`. Then
1. `‖δ‖_F ≤ √(m/T) (1/(2√z) + β/z + (α + α♮)β/(2z^{3/2})) ϖ`;
2. for diagonal `D` with `‖D‖_op ≤ c_D`: `|tr(D(K'K − K♮'K♮))| ≤ c_D ‖δ‖_F (‖K‖_F + ‖K♮‖_F)`;
3. if `‖δ‖_op ≤ c`, then for `ε ∈ ℝ^T`: `|ε'(K'K − K♮'K♮)ε| ≤ c ‖ε‖ (‖Kε‖ + ‖K♮ε‖)`;
4. if `‖δ‖_op ≤ c`, then for `ε, f ∈ ℝ^T`, `f_O ∈ ℝ^m`, `g = f_O − Kf`, `g♮ = f_O − K♮f`:
   `|g'Kε − g♮'K♮ε| ≤ c (‖g♮‖ ‖ε‖ + ‖f‖ ‖Kε‖)`. -/
theorem paper_lem_feedback_perturbation {T m P : ℕ} (S Sn : Matrix (Fin T) (Fin P) ℝ)
    (SO SOn : Matrix (Fin m) (Fin P) ℝ) {z : ℝ} (hz : 0 < z) {α αn β : ℝ}
    (hα : OpBound S (α * Real.sqrt T)) (hαn : OpBound Sn (αn * Real.sqrt T))
    (hβ : OpBound SOn (β * Real.sqrt m)) :
    frob ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
        - (1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ))
      ≤ Real.sqrt ((m : ℝ) / T)
        * (1 / (2 * Real.sqrt z) + β / z + (α + αn) * β / (2 * (z * Real.sqrt z)))
        * (frob (S - Sn) / Real.sqrt T + frob (SO - SOn) / Real.sqrt m) ∧
    (∀ (d : Fin T → ℝ) (cD : ℝ), OpBound (Matrix.diagonal d) cD →
      |(Matrix.diagonal d
          * (((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ))ᵀ
              * ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ))
            - ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ))ᵀ
              * ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)))).trace|
        ≤ cD * frob ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
              - (1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ))
          * (frob ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ))
            + frob ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)))) ∧
    (∀ c : ℝ, OpBound ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
        - (1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)) c →
      ∀ ε : Fin T → ℝ,
        |ε ⬝ᵥ ((((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ))ᵀ
              * ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ))
            - ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ))ᵀ
              * ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ))) *ᵥ ε)|
          ≤ c * vnorm ε
            * (vnorm (((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)) *ᵥ ε)
              + vnorm (((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)) *ᵥ ε))) ∧
    (∀ c : ℝ, OpBound ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
        - (1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)) c →
      ∀ (ε f : Fin T → ℝ) (fO : Fin m → ℝ),
        |(fO - ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)) *ᵥ f)
              ⬝ᵥ (((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)) *ᵥ ε)
            - (fO - ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)) *ᵥ f)
              ⬝ᵥ (((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)) *ᵥ ε)|
          ≤ c * (vnorm (fO - ((1 / (T : ℝ)) • (SOn * ridgeResolvent z (psiHat Sn) * Snᵀ)) *ᵥ f)
                * vnorm ε
              + vnorm f * vnorm (((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)) *ᵥ ε))) := by
  set Q := ridgeResolvent z (psiHat S) with hQd
  set Qn := ridgeResolvent z (psiHat Sn) with hQnd
  set K := (1 / (T : ℝ)) • (SO * Q * Sᵀ) with hK
  set Kn := (1 / (T : ℝ)) • (SOn * Qn * Snᵀ) with hKn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the Frobenius bound on `δ`
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT
      simp [hK, hKn, frob]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp [frob]
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have ht := Real.sqrt_pos.2 hT'
    have hs := Real.sqrt_pos.2 hm'
    have hr := Real.sqrt_pos.2 hz
    have hα0 : 0 ≤ α := (mul_nonneg_iff_of_pos_right ht).1 hα.1
    have hαn0 : 0 ≤ αn := (mul_nonneg_iff_of_pos_right ht).1 hαn.1
    have hβ0 : 0 ≤ β := (mul_nonneg_iff_of_pos_right hs).1 hβ.1
    rw [hK, hKn, hQd, hQnd, ridge_delta_eq S Sn SO SOn hz]
    rw [← hQd, ← hQnd]
    have hQ := resolvent_opBound S hz
    have hQS := resolvent_mul_transpose_opBound S hz
    have hQnSn := resolvent_mul_transpose_opBound Sn hz
    rw [← hQd] at hQ hQS
    rw [← hQnd] at hQnSn
    have hTi : 0 < 1 / (T : ℝ) := by positivity
    have b1 : frob ((1 / (T : ℝ)) • ((SO - SOn) * (Q * Sᵀ)))
        ≤ 1 / (T : ℝ) * (frob (SO - SOn) * Real.sqrt (T / (4 * z))) := by
      rw [frob_smul, abs_of_pos hTi]
      exact mul_le_mul_of_nonneg_left (frob_mul_le_right _ hQS) hTi.le
    have b2 : frob ((1 / (T : ℝ)) • ((SOn * Q) * (S - Sn)ᵀ))
        ≤ 1 / (T : ℝ) * ((β * Real.sqrt m * (1 / z)) * frob (S - Sn)) := by
      rw [frob_smul, abs_of_pos hTi, ← frob_transpose (S - Sn)]
      exact mul_le_mul_of_nonneg_left (frob_mul_le_left (hβ.mul hQ) _) hTi.le
    have b3 : frob ((1 / (T : ℝ)) ^ 2 • ((SOn * Q) * (S - Sn)ᵀ * (S * (Qn * Snᵀ))))
        ≤ (1 / (T : ℝ)) ^ 2 * (((β * Real.sqrt m * (1 / z)) * frob (S - Sn))
          * (α * Real.sqrt T * Real.sqrt (T / (4 * z)))) := by
      rw [frob_smul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((frob_mul_le_right _ (hα.mul hQnSn)).trans ?_)
        (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (hα.mul hQnSn).1
      rw [← frob_transpose (S - Sn)]
      exact frob_mul_le_left (hβ.mul hQ) _
    have b4 : frob ((1 / (T : ℝ)) ^ 2 • ((SOn * (Q * Snᵀ)) * (S - Sn) * (Qn * Snᵀ)))
        ≤ (1 / (T : ℝ)) ^ 2 * (((β * Real.sqrt m * (1 / z * (αn * Real.sqrt T)))
          * frob (S - Sn)) * Real.sqrt (T / (4 * z))) := by
      rw [frob_smul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((frob_mul_le_right _ hQnSn).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (frob_mul_le_left (hβ.mul (hQ.mul hαn.transpose)) _) hQnSn.1
    have htri : ∀ X1 X2 X3 X4 : Matrix (Fin m) (Fin T) ℝ,
        frob (X1 + X2 - X3 - X4) ≤ frob X1 + frob X2 + frob X3 + frob X4 := by
      intro X1 X2 X3 X4
      calc frob (X1 + X2 - X3 - X4) ≤ frob (X1 + X2 - X3) + frob X4 := frob_sub_le _ _
        _ ≤ frob (X1 + X2) + frob X3 + frob X4 := by gcongr; exact frob_sub_le _ _
        _ ≤ frob X1 + frob X2 + frob X3 + frob X4 := by gcongr; exact frob_add_le _ _
    refine (htri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans ?_)
    -- arithmetic with `t = √T`, `s = √m`, `r = √z`
    have hs4 : Real.sqrt (T / (4 * z)) = Real.sqrt T / (2 * Real.sqrt z) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hmT : Real.sqrt ((m : ℝ) / T) = Real.sqrt m / Real.sqrt T := Real.sqrt_div' _ hT'.le
    rw [hs4, hmT]
    have hT2 : Real.sqrt (T : ℝ) ^ 2 = T := Real.sq_sqrt hT'.le
    have hz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
    have hN0 := frob_nonneg (S - Sn)
    have hNO0 := frob_nonneg (SO - SOn)
    generalize frob (S - Sn) = fN at hN0 ⊢
    generalize frob (SO - SOn) = fNO at hNO0 ⊢
    generalize Real.sqrt (T : ℝ) = t at ht hT2 ⊢
    generalize Real.sqrt (m : ℝ) = s at hs ⊢
    generalize Real.sqrt z = r at hr hz2 ⊢
    simp only [← hT2, ← hz2]
    rw [← sub_nonneg]
    have key : s / t * (1 / (2 * r) + β / r ^ 2 + (α + αn) * β / (2 * (r ^ 2 * r)))
          * (fN / t + fNO / s)
        - (1 / t ^ 2 * (fNO * (t / (2 * r))) + 1 / t ^ 2 * (β * s * (1 / r ^ 2) * fN)
          + (1 / t ^ 2) ^ 2 * (β * s * (1 / r ^ 2) * fN * (α * t * (t / (2 * r))))
          + (1 / t ^ 2) ^ 2 * (β * s * (1 / r ^ 2 * (αn * t)) * fN * (t / (2 * r))))
        = s / t * (1 / (2 * r) * (fN / t)
          + (β / r ^ 2 + (α + αn) * β / (2 * (r ^ 2 * r))) * (fNO / s)) := by
      field_simp
      ring
    rw [key]
    positivity
  · -- `|tr(D(K'K − K♮'K♮))| ≤ ‖D‖ ‖δ‖_F (‖K‖_F + ‖K♮‖_F)`
    intro d cD hD
    have e : Kᵀ * K - Knᵀ * Kn = Kᵀ * (K - Kn) + (K - Kn)ᵀ * Kn := by
      rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]
      abel
    rw [e, Matrix.mul_add, Matrix.trace_add]
    have t1 : (Matrix.diagonal d * (Kᵀ * (K - Kn))).trace
        = (Kᵀ * ((K - Kn) * Matrix.diagonal d)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have t2 : (Matrix.diagonal d * ((K - Kn)ᵀ * Kn)).trace
        = ((K - Kn)ᵀ * (Kn * Matrix.diagonal d)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [t1, t2]
    have a1 := abs_trace_transpose_mul_le K ((K - Kn) * Matrix.diagonal d)
    have a2 := abs_trace_transpose_mul_le (K - Kn) (Kn * Matrix.diagonal d)
    have f1 := frob_mul_le_right (K - Kn) hD
    have f2 := frob_mul_le_right Kn hD
    calc |(Kᵀ * ((K - Kn) * Matrix.diagonal d)).trace
          + ((K - Kn)ᵀ * (Kn * Matrix.diagonal d)).trace|
        ≤ |(Kᵀ * ((K - Kn) * Matrix.diagonal d)).trace|
          + |((K - Kn)ᵀ * (Kn * Matrix.diagonal d)).trace| := abs_add_le _ _
      _ ≤ frob K * (frob (K - Kn) * cD) + frob (K - Kn) * (frob Kn * cD) :=
          add_le_add (a1.trans (mul_le_mul_of_nonneg_left f1 (frob_nonneg _)))
            (a2.trans (mul_le_mul_of_nonneg_left f2 (frob_nonneg _)))
      _ = cD * frob (K - Kn) * (frob K + frob Kn) := by ring
  · -- `|ε'(K'K − K♮'K♮)ε| ≤ ‖δ‖ ‖ε‖ (‖Kε‖ + ‖K♮ε‖)`
    intro c hc ε
    have e : ε ⬝ᵥ ((Kᵀ * K - Knᵀ * Kn) *ᵥ ε)
        = (K *ᵥ ε + Kn *ᵥ ε) ⬝ᵥ ((K - Kn) *ᵥ ε) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec ε Kᵀ, Matrix.dotProduct_mulVec ε Knᵀ, Matrix.vecMul_transpose,
        Matrix.vecMul_transpose, Matrix.sub_mulVec]
      simp only [add_dotProduct, dotProduct_sub, dotProduct_comm (Kn *ᵥ ε) (K *ᵥ ε)]
      ring
    rw [e]
    calc |(K *ᵥ ε + Kn *ᵥ ε) ⬝ᵥ ((K - Kn) *ᵥ ε)|
        ≤ vnorm (K *ᵥ ε + Kn *ᵥ ε) * vnorm ((K - Kn) *ᵥ ε) := abs_dot_le _ _
      _ ≤ (vnorm (K *ᵥ ε) + vnorm (Kn *ᵥ ε)) * (c * vnorm ε) :=
          mul_le_mul (vnorm_add_le _ _) (hc.2 ε) (vnorm_nonneg _)
            (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
      _ = c * vnorm ε * (vnorm (K *ᵥ ε) + vnorm (Kn *ᵥ ε)) := by ring
  · -- `|g'Kε − g♮'K♮ε| ≤ ‖δ‖ (‖g♮‖ ‖ε‖ + ‖f‖ ‖Kε‖)`, `g = g♮ − δf`
    intro c hc ε f fO
    have e : (fO - K *ᵥ f) ⬝ᵥ (K *ᵥ ε) - (fO - Kn *ᵥ f) ⬝ᵥ (Kn *ᵥ ε)
        = (fO - Kn *ᵥ f) ⬝ᵥ ((K - Kn) *ᵥ ε) - ((K - Kn) *ᵥ f) ⬝ᵥ (K *ᵥ ε) := by
      simp only [Matrix.sub_mulVec, sub_dotProduct, dotProduct_sub]
      ring
    rw [e]
    have hab : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
      have := abs_add_le a (-b)
      rwa [abs_neg, ← sub_eq_add_neg] at this
    calc |(fO - Kn *ᵥ f) ⬝ᵥ ((K - Kn) *ᵥ ε) - ((K - Kn) *ᵥ f) ⬝ᵥ (K *ᵥ ε)|
        ≤ |(fO - Kn *ᵥ f) ⬝ᵥ ((K - Kn) *ᵥ ε)| + |((K - Kn) *ᵥ f) ⬝ᵥ (K *ᵥ ε)| := hab _ _
      _ ≤ vnorm (fO - Kn *ᵥ f) * (c * vnorm ε) + (c * vnorm f) * vnorm (K *ᵥ ε) :=
          add_le_add ((abs_dot_le _ _).trans
              (mul_le_mul_of_nonneg_left (hc.2 ε) (vnorm_nonneg _)))
            ((abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right (hc.2 f) (vnorm_nonneg _)))
      _ = c * (vnorm (fO - Kn *ᵥ f) * vnorm ε + vnorm f * vnorm (K *ᵥ ε)) := by ring

end LimitsToLearning
