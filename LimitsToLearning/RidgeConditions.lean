import LimitsToLearning.Setup
import LimitsToLearning.ExcessVolatility
import LimitsToLearning.LLG

/-!
# Lemma A.1: ridge regularity

Proves Lemma A.1 (`paper_lem_ridge_primitive_conditions`): the moment conditions (A.5) imply
the asymptotic conditions (A.4) for ridge regression.

The ridge kernel (12) built from a signal path `S_τ ∈ ℝ^P`: training row `τ < T`
uses `S_τ`, evaluation row `t` (date `T + t`) uses `S_{T+t}`, and
`𝒦̂ = S_OOS (zI + Ψ̂)⁻¹ S'/T` with `Ψ̂ = S'S/T` (13) and
`Ψ̂_OOS = E_OOS[SS'] = S_OOS'S_OOS/T_OOS`. `‖·‖` is the ℓ² operator norm `opNorm` of
the square `P × P` matrices `Ψ̂`, `Ψ̂_OOS`; no norm of a non-square matrix is used.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

/-- Training signal matrix `S` (`T × P`); row `τ` is `S_τ'`. -/
def sigTrain {P : ℕ} (Sg : ℕ → Fin P → ℝ) (T : ℕ) : Matrix (Fin T) (Fin P) ℝ :=
  Matrix.of fun τ i => Sg τ i

/-- Evaluation signal matrix `S_OOS` (`T_OOS × P`); row `t` is `S_{T+t}'`. -/
def sigEval {P : ℕ} (Sg : ℕ → Fin P → ℝ) (T m : ℕ) : Matrix (Fin m) (Fin P) ℝ :=
  Matrix.of fun t i => Sg (T + t) i

/-- Ridge kernel (12): row `t` is `𝒦(S_{T+t}, S) = S_{T+t}'(zI + Ψ̂)⁻¹ S'/T`. -/
noncomputable def ridgeKernel {P : ℕ} (Sg : ℕ → Fin P → ℝ) (z : ℝ) (T m : ℕ) :
    Matrix (Fin m) (Fin T) ℝ :=
  (1 / (T : ℝ)) • (sigEval Sg T m * ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)


section RidgeAux

/-! ## Deterministic matrix bounds (no rank or spectral arguments)

`|v|² = v ⬝ᵥ v`. For an `n × p` matrix `M`, `M'M = n Ψ̂_M` gives `|My|² ≤ n ‖Ψ̂_M‖ |y|²` and
`|M'f|² ≤ n ‖Ψ̂_M‖ |f|²`; positive semidefiniteness of `Ψ̂` gives
`z₀² |(zI + Ψ̂)⁻¹u|² ≤ |u|²`. -/

variable {p : ℕ}

private lemma rdot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma rdot_sq_le {n : ℕ} (v w : Fin n → ℝ) : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simpa [dotProduct, sq] using this

private lemma gram_eq {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) : Mᵀ * M = (n : ℝ) • psiHat M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i j; simp [Matrix.mul_apply]
  · rw [psiHat, smul_smul, mul_one_div_cancel (by positivity), one_smul]

private lemma dot_mulVec_self {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (y : Fin p → ℝ) :
    (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = (n : ℝ) * (y ⬝ᵥ (psiHat M *ᵥ y)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.mulVec_mulVec, gram_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma psiHat_psd {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ) :
    0 ≤ x ⬝ᵥ (psiHat M *ᵥ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [psiHat]
  · have h := dot_mulVec_self M x
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h0 := rdot_self_nonneg (M *ᵥ x)
    by_contra hc
    nlinarith [not_le.mp hc]

private lemma mulVec_sq_le {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (y : Fin p → ℝ) :
    (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ n * opNorm (psiHat M) * (y ⬝ᵥ y) := by
  rw [dot_mulVec_self, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_opNorm _ _) (Nat.cast_nonneg n)

private lemma transpose_mulVec_sq_le {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (f : Fin n → ℝ) :
    (Mᵀ *ᵥ f) ⬝ᵥ (Mᵀ *ᵥ f) ≤ n * opNorm (psiHat M) * (f ⬝ᵥ f) := by
  set w := Mᵀ *ᵥ f with hw
  have h1 : w ⬝ᵥ w = f ⬝ᵥ (M *ᵥ w) := by
    rw [hw, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hff := rdot_self_nonneg f
  have h4 : (w ⬝ᵥ w) * (w ⬝ᵥ w) ≤ (n * opNorm (psiHat M) * (f ⬝ᵥ f)) * (w ⬝ᵥ w) := by
    calc (w ⬝ᵥ w) * (w ⬝ᵥ w) = (f ⬝ᵥ (M *ᵥ w)) ^ 2 := by rw [← h1]; ring
      _ ≤ (f ⬝ᵥ f) * ((M *ᵥ w) ⬝ᵥ (M *ᵥ w)) := rdot_sq_le _ _
      _ ≤ (f ⬝ᵥ f) * (n * opNorm (psiHat M) * (w ⬝ᵥ w)) :=
          mul_le_mul_of_nonneg_left (mulVec_sq_le M w) hff
      _ = _ := by ring
  rcases (rdot_self_nonneg w).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (opNorm_nonneg _)) hff
  · exact le_of_mul_le_mul_right h4 h

/-- `z₀² |(zI + Ψ̂)⁻¹u|² ≤ |u|²`, from `z|x|² ≤ x'(zI + Ψ̂)x = x'u ≤ |x||u|`. -/
lemma resolvent_sq_le {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀)
    (hz : z₀ ≤ z) (u : Fin p → ℝ) :
    z₀ ^ 2 * ((ridgeResolvent z (psiHat M) *ᵥ u) ⬝ᵥ (ridgeResolvent z (psiHat M) *ᵥ u))
      ≤ u ⬝ᵥ u := by
  set A := z • (1 : Matrix (Fin p) (Fin p) ℝ) + psiHat M with hA
  have hz0 : 0 < z := hz₀.trans_le hz
  have hquad : ∀ x, z * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := fun x => by
    rw [hA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith [psiHat_psd M x]
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hquad v
    rw [hAv, dotProduct_zero] at h1
    have hv0 := rdot_self_nonneg v
    have hvv : v ⬝ᵥ v = 0 := le_antisymm (by nlinarith) hv0
    exact hv (dotProduct_self_eq_zero.mp hvv)
  set x := ridgeResolvent z (psiHat M) *ᵥ u with hx
  have hAx : A *ᵥ x = u := by
    rw [hx, ridgeResolvent, ← hA, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mulVec]
  have h1 := hquad x
  rw [hAx] at h1
  have h2 := rdot_sq_le x u
  rcases (rdot_self_nonneg x).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact rdot_self_nonneg u
  · have h3 : z ^ 2 * (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
      have : (z * (x ⬝ᵥ x)) ^ 2 ≤ (x ⬝ᵥ u) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have h4 : z ^ 2 * (x ⬝ᵥ x) ≤ u ⬝ᵥ u := le_of_mul_le_mul_right h3 h
    have h5 : z₀ ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hz₀.le hz 2
    nlinarith

/-- `|Av|² ≤ ‖A‖² |v|²`. -/
private lemma mulVec_sq_le_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ opNorm A ^ 2 * (v ⬝ᵥ v) := by
  have hn : ∀ w : Fin n → ℝ,
      w ⬝ᵥ w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ ^ 2 := fun w => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [dotProduct, sq]
  rw [hn, hn, ← Matrix.toEuclideanCLM_toLp, opNorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2

/-- `tr(B²) ≤ ‖B‖_F²`. -/
private lemma trace_mul_self_le_frob {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (B * B).trace ≤ ∑ i, ∑ j, B i j ^ 2 := by
  have h : ∀ i j, B i j * B j i ≤ B i j ^ 2 / 2 + B j i ^ 2 / 2 := fun i j => by
    nlinarith [sq_nonneg (B i j - B j i)]
  calc (B * B).trace = ∑ i, ∑ j, B i j * B j i := by simp [Matrix.trace, Matrix.mul_apply]
    _ ≤ ∑ i, ∑ j, (B i j ^ 2 / 2 + B j i ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ∑ i, ∑ j, B i j ^ 2 / 2 + ∑ i, ∑ j, B j i ^ 2 / 2 := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, B i j ^ 2 := by
        rw [Finset.sum_comm (f := fun i j => B j i ^ 2 / 2), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; simp

/-- `‖B‖_F² = ∑_j |B e_j|²`. -/
private lemma frob_eq_sum_col {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, B i j ^ 2 = ∑ j, (B *ᵥ Pi.single j 1) ⬝ᵥ (B *ᵥ Pi.single j 1) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, sq]

end RidgeAux

section RidgeKernel

/-! ## Bounds for the ridge kernel `𝒦̂ = S_OOS R S'/T`, `R = (zI + Ψ̂)⁻¹` -/

variable {p : ℕ}

lemma resolvent_transpose {n : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (z : ℝ) :
    (ridgeResolvent z (psiHat M))ᵀ = ridgeResolvent z (psiHat M) := by
  have hΨt : (psiHat M)ᵀ = psiHat M := by
    simp [psiHat, Matrix.transpose_smul, Matrix.transpose_mul]
  rw [ridgeResolvent, Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hΨt]

/-- `z₀² |𝒦̂ f|² ≤ m ‖Ψ̂‖ ‖Ψ̂_OOS‖ |f|²/T` (the kernel bound in the proof of Lemma A.1,
applied to `f_IS`). -/
lemma kernel_mulVec_sq_le (Sg : ℕ → Fin p → ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z)
    {T m : ℕ} (hT : 0 < T) (f : Fin T → ℝ) :
    z₀ ^ 2 * ((ridgeKernel Sg z T m *ᵥ f) ⬝ᵥ (ridgeKernel Sg z T m *ᵥ f))
      ≤ m * (opNorm (psiHat (sigTrain Sg T)) * opNorm (psiHat (sigEval Sg T m)))
        * ((f ⬝ᵥ f) / T) := by
  set S := sigTrain Sg T
  set SO := sigEval Sg T m
  set R := ridgeResolvent z (psiHat S)
  have hK : ridgeKernel Sg z T m *ᵥ f = (1 / (T : ℝ)) • (SO *ᵥ (R *ᵥ (Sᵀ *ᵥ f))) := by
    simp only [ridgeKernel, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]; rfl
  rw [hK, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mulVec_sq_le SO (R *ᵥ (Sᵀ *ᵥ f))
  have h2 := resolvent_sq_le S hz₀ hz (Sᵀ *ᵥ f)
  have h3 := transpose_mulVec_sq_le S f
  have hO := opNorm_nonneg (psiHat SO)
  have hI := opNorm_nonneg (psiHat S)
  have hmO : 0 ≤ (m : ℝ) * opNorm (psiHat SO) := mul_nonneg (Nat.cast_nonneg m) hO
  have h4 : z₀ ^ 2 * ((SO *ᵥ (R *ᵥ (Sᵀ *ᵥ f))) ⬝ᵥ (SO *ᵥ (R *ᵥ (Sᵀ *ᵥ f))))
      ≤ m * opNorm (psiHat SO) * (T * opNorm (psiHat S) * (f ⬝ᵥ f)) :=
    calc _ ≤ z₀ ^ 2 * (m * opNorm (psiHat SO) * ((R *ᵥ (Sᵀ *ᵥ f)) ⬝ᵥ (R *ᵥ (Sᵀ *ᵥ f)))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = m * opNorm (psiHat SO) * (z₀ ^ 2 * ((R *ᵥ (Sᵀ *ᵥ f)) ⬝ᵥ (R *ᵥ (Sᵀ *ᵥ f)))) := by ring
      _ ≤ m * opNorm (psiHat SO) * ((Sᵀ *ᵥ f) ⬝ᵥ (Sᵀ *ᵥ f)) := mul_le_mul_of_nonneg_left h2 hmO
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hmO
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  calc _ = (1 / (T : ℝ)) ^ 2 * (z₀ ^ 2 * ((SO *ᵥ (R *ᵥ (Sᵀ *ᵥ f))) ⬝ᵥ (SO *ᵥ (R *ᵥ (Sᵀ *ᵥ f))))) := by
        ring
    _ ≤ (1 / (T : ℝ)) ^ 2 * (m * opNorm (psiHat SO) * (T * opNorm (psiHat S) * (f ⬝ᵥ f))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- `z₀² |𝒦̂'g|² ≤ m ‖Ψ̂‖ ‖Ψ̂_OOS‖ |g|²/T`. -/
lemma kernel_transpose_mulVec_sq_le (Sg : ℕ → Fin p → ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀)
    (hz : z₀ ≤ z) {T m : ℕ} (hT : 0 < T) (g : Fin m → ℝ) :
    z₀ ^ 2 * (((ridgeKernel Sg z T m)ᵀ *ᵥ g) ⬝ᵥ ((ridgeKernel Sg z T m)ᵀ *ᵥ g))
      ≤ m * (opNorm (psiHat (sigTrain Sg T)) * opNorm (psiHat (sigEval Sg T m)))
        * ((g ⬝ᵥ g) / T) := by
  set S := sigTrain Sg T
  set SO := sigEval Sg T m
  set R := ridgeResolvent z (psiHat S)
  have hRt : Rᵀ = R := resolvent_transpose S z
  have hK : (ridgeKernel Sg z T m)ᵀ *ᵥ g = (1 / (T : ℝ)) • (S *ᵥ (R *ᵥ (SOᵀ *ᵥ g))) := by
    simp only [ridgeKernel, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [show (ridgeResolvent z (psiHat (sigTrain Sg T)))ᵀ = R from hRt]
  rw [hK, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mulVec_sq_le S (R *ᵥ (SOᵀ *ᵥ g))
  have h2 := resolvent_sq_le S hz₀ hz (SOᵀ *ᵥ g)
  have h3 := transpose_mulVec_sq_le SO g
  have hO := opNorm_nonneg (psiHat SO)
  have hI := opNorm_nonneg (psiHat S)
  have hTI : 0 ≤ (T : ℝ) * opNorm (psiHat S) := mul_nonneg (Nat.cast_nonneg T) hI
  have h4 : z₀ ^ 2 * ((S *ᵥ (R *ᵥ (SOᵀ *ᵥ g))) ⬝ᵥ (S *ᵥ (R *ᵥ (SOᵀ *ᵥ g))))
      ≤ T * opNorm (psiHat S) * (m * opNorm (psiHat SO) * (g ⬝ᵥ g)) :=
    calc _ ≤ z₀ ^ 2 * (T * opNorm (psiHat S) * ((R *ᵥ (SOᵀ *ᵥ g)) ⬝ᵥ (R *ᵥ (SOᵀ *ᵥ g)))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = T * opNorm (psiHat S) * (z₀ ^ 2 * ((R *ᵥ (SOᵀ *ᵥ g)) ⬝ᵥ (R *ᵥ (SOᵀ *ᵥ g)))) := by ring
      _ ≤ T * opNorm (psiHat S) * ((SOᵀ *ᵥ g) ⬝ᵥ (SOᵀ *ᵥ g)) := mul_le_mul_of_nonneg_left h2 hTI
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hTI
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  calc _ = (1 / (T : ℝ)) ^ 2 * (z₀ ^ 2 * ((S *ᵥ (R *ᵥ (SOᵀ *ᵥ g))) ⬝ᵥ (S *ᵥ (R *ᵥ (SOᵀ *ᵥ g))))) := by
        ring
    _ ≤ (1 / (T : ℝ)) ^ 2 * (T * opNorm (psiHat S) * (m * opNorm (psiHat SO) * (g ⬝ᵥ g))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- `tr((𝒦̂'𝒦̂)²) ≤ (m/T)² P ‖Ψ̂‖² ‖Ψ̂_OOS‖² / z₀⁴` (last step of the proof of Lemma A.1), via
`tr((𝒦̂'𝒦̂)²) = (m/T)² tr(B²)`, `B = RΨ̂_OOS RΨ̂`, and `tr(B²) ≤ ‖B‖_F² = ∑_j |Be_j|²`. -/
lemma kernel_trace_le (Sg : ℕ → Fin p → ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z)
    {T m : ℕ} (hT : 0 < T) :
    z₀ ^ 4 * ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m
        * ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m)).trace
      ≤ ((m : ℝ) / T) ^ 2 * p
        * (opNorm (psiHat (sigTrain Sg T)) ^ 2 * opNorm (psiHat (sigEval Sg T m)) ^ 2) := by
  set S := sigTrain Sg T
  set SO := sigEval Sg T m
  set Ψ := psiHat S
  set ΨO := psiHat SO
  set R := ridgeResolvent z Ψ
  have hRt : Rᵀ = R := resolvent_transpose S z
  set X := R * ΨO * R with hX
  have hKK : (ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m
      = ((1 / (T : ℝ)) ^ 2 * m) • (S * X * Sᵀ) := by
    simp only [ridgeKernel, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (ridgeResolvent z (psiHat (sigTrain Sg T)))ᵀ = R from hRt]
    rw [show S * (R * SOᵀ) * (SO * R * Sᵀ) = S * (R * (SOᵀ * SO) * R) * Sᵀ by
      simp only [Matrix.mul_assoc]]
    rw [gram_eq SO]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX]
    congr 1; ring
  have hQ : (S * X * Sᵀ * (S * X * Sᵀ)).trace = (T : ℝ) ^ 2 * ((X * Ψ) * (X * Ψ)).trace := by
    rw [show S * X * Sᵀ * (S * X * Sᵀ) = S * (X * Sᵀ * S * X * Sᵀ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show X * Sᵀ * S * X * Sᵀ * S = X * (Sᵀ * S) * X * (Sᵀ * S) by simp only [Matrix.mul_assoc],
      gram_eq S]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc]
    ring
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have htr : ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m
        * ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m)).trace
      = ((m : ℝ) / T) ^ 2 * ((X * Ψ) * (X * Ψ)).trace := by
    rw [hKK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, hQ]
    field_simp
  -- column bound `z₀⁴ |Bv|² ≤ ‖Ψ̂_OOS‖² ‖Ψ̂‖² |v|²`
  have hcol : ∀ v : Fin p → ℝ, z₀ ^ 4 * (((X * Ψ) *ᵥ v) ⬝ᵥ ((X * Ψ) *ᵥ v))
      ≤ opNorm ΨO ^ 2 * opNorm Ψ ^ 2 * (v ⬝ᵥ v) := fun v => by
    have hB : (X * Ψ) *ᵥ v = R *ᵥ (ΨO *ᵥ (R *ᵥ (Ψ *ᵥ v))) := by
      simp only [hX, ← Matrix.mulVec_mulVec]
    rw [hB]
    have h1 := resolvent_sq_le S hz₀ hz (ΨO *ᵥ (R *ᵥ (Ψ *ᵥ v)))
    have h2 := mulVec_sq_le_opNorm ΨO (R *ᵥ (Ψ *ᵥ v))
    have h3 := resolvent_sq_le S hz₀ hz (Ψ *ᵥ v)
    have h4 := mulVec_sq_le_opNorm Ψ v
    have hz2 : 0 ≤ z₀ ^ 2 := sq_nonneg _
    calc z₀ ^ 4 * ((R *ᵥ (ΨO *ᵥ (R *ᵥ (Ψ *ᵥ v)))) ⬝ᵥ (R *ᵥ (ΨO *ᵥ (R *ᵥ (Ψ *ᵥ v)))))
        = z₀ ^ 2 * (z₀ ^ 2 * ((R *ᵥ (ΨO *ᵥ (R *ᵥ (Ψ *ᵥ v)))) ⬝ᵥ (R *ᵥ (ΨO *ᵥ (R *ᵥ (Ψ *ᵥ v)))))) := by
          ring
      _ ≤ z₀ ^ 2 * (opNorm ΨO ^ 2 * ((R *ᵥ (Ψ *ᵥ v)) ⬝ᵥ (R *ᵥ (Ψ *ᵥ v)))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hz2
      _ = opNorm ΨO ^ 2 * (z₀ ^ 2 * ((R *ᵥ (Ψ *ᵥ v)) ⬝ᵥ (R *ᵥ (Ψ *ᵥ v)))) := by ring
      _ ≤ opNorm ΨO ^ 2 * (opNorm Ψ ^ 2 * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg _)
      _ = _ := by ring
  have hfrob : z₀ ^ 4 * ∑ i, ∑ j, (X * Ψ) i j ^ 2 ≤ p * (opNorm Ψ ^ 2 * opNorm ΨO ^ 2) := by
    rw [frob_eq_sum_col, Finset.mul_sum]
    calc ∑ j, z₀ ^ 4 * (((X * Ψ) *ᵥ Pi.single j 1) ⬝ᵥ ((X * Ψ) *ᵥ Pi.single j 1))
        ≤ ∑ _j : Fin p, opNorm Ψ ^ 2 * opNorm ΨO ^ 2 := by
          refine Finset.sum_le_sum fun j _ => (hcol _).trans_eq ?_
          simp [dotProduct, Pi.single_apply]; ring
      _ = _ := by simp
  rw [htr]
  calc z₀ ^ 4 * (((m : ℝ) / T) ^ 2 * ((X * Ψ) * (X * Ψ)).trace)
      = ((m : ℝ) / T) ^ 2 * (z₀ ^ 4 * ((X * Ψ) * (X * Ψ)).trace) := by ring
    _ ≤ ((m : ℝ) / T) ^ 2 * (z₀ ^ 4 * ∑ i, ∑ j, (X * Ψ) i j ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (trace_mul_self_le_frob _) (by positivity)) (by positivity)
    _ ≤ ((m : ℝ) / T) ^ 2 * (p * (opNorm Ψ ^ 2 * opNorm ΨO ^ 2)) :=
        mul_le_mul_of_nonneg_left hfrob (by positivity)
    _ = _ := by ring

end RidgeKernel

section RidgePointwise

/-! ## Pointwise bounds for the three integrands of (A.4) -/

variable {p : ℕ}

/-- `‖Ψ̂‖² ‖Ψ̂_OOS‖²`, the integrand of the first moment condition. -/
private noncomputable def rY2 {p : ℕ} (Sg : ℕ → Fin p → ℝ) (T m : ℕ) : ℝ :=
  opNorm (psiHat (sigTrain Sg T)) ^ 2 * opNorm (psiHat (sigEval Sg T m)) ^ 2

/-- `E_OOS[f²] + ‖Ψ̂‖ ‖Ψ̂_OOS‖ E_TR[f²]`, the bracket of the second moment condition. -/
private noncomputable def rX {p : ℕ} (Sg : ℕ → Fin p → ℝ) (T m : ℕ) (fIS : Fin T → ℝ)
    (fO : Fin m → ℝ) : ℝ :=
  avgO (fun t => fO t ^ 2) + opNorm (psiHat (sigTrain Sg T)) * opNorm (psiHat (sigEval Sg T m))
    * ((∑ s, fIS s ^ 2) / T)

/-- `|g|² ≤ 2 T_OOS (1 + z₀⁻²) {E_OOS f² + ‖Ψ̂‖‖Ψ̂_OOS‖ E_TR f²}`. -/
private lemma ridge_bias_le (Sg : ℕ → Fin p → ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z)
    {T m : ℕ} (hT : 0 < T) (hm : 0 < m) {K : Matrix (Fin m) (Fin T) ℝ}
    (hK : K = ridgeKernel Sg z T m) (fIS : Fin T → ℝ) (fO : Fin m → ℝ) :
    ∑ t, (fO t - (K *ᵥ fIS) t) ^ 2 ≤ 2 * m * (1 + 1 / z₀ ^ 2) * rX Sg T m fIS fO := by
  subst hK
  unfold rX
  have hk := kernel_mulVec_sq_le Sg hz₀ hz (m := m) hT fIS
  set Y := opNorm (psiHat (sigTrain Sg T)) * opNorm (psiHat (sigEval Sg T m))
  have hY : 0 ≤ Y := mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)
  have hff : fIS ⬝ᵥ fIS = ∑ s, fIS s ^ 2 := by simp [dotProduct, sq]
  set v := ridgeKernel Sg z T m *ᵥ fIS
  have hvv : v ⬝ᵥ v = ∑ t, v t ^ 2 := by simp [dotProduct, sq]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have ha : (m : ℝ) * avgO (fun t => fO t ^ 2) = ∑ t, fO t ^ 2 := by
    simp only [avgO]; field_simp
  set tr := (∑ s, fIS s ^ 2) / (T : ℝ) with htr_def
  have htr : 0 ≤ tr := by positivity
  have ha0 : 0 ≤ avgO (fun t => fO t ^ 2) := by simp only [avgO]; positivity
  have hsplit : ∑ t, (fO t - v t) ^ 2 ≤ 2 * ∑ t, fO t ^ 2 + 2 * ∑ t, v t ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (fO t + v t)]
  rw [hvv, hff] at hk
  have hz2 : 0 < z₀ ^ 2 := by positivity
  have hv : ∑ t, v t ^ 2 ≤ m * Y * tr * (1 / z₀ ^ 2) := by
    rw [mul_one_div, le_div_iff₀ hz2]; linarith
  have h1z : 0 ≤ 1 / z₀ ^ 2 := by positivity
  have hYt : 0 ≤ (m : ℝ) * (Y * tr) := by positivity
  calc _ ≤ 2 * ∑ t, fO t ^ 2 + 2 * ∑ t, v t ^ 2 := hsplit
    _ ≤ 2 * (m * avgO (fun t => fO t ^ 2)) + 2 * (m * Y * tr * (1 / z₀ ^ 2)) := by
        rw [ha]; linarith
    _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hm'.le ha0) h1z, mul_nonneg hYt h1z]

/-- `T_OOS⁻² |𝒦̂'g|² ≤ (1 + z₀⁻²) z₀⁻² T⁻¹ (‖Ψ̂‖²‖Ψ̂_OOS‖² + X²)`, `X` the bracket of
(A.5). -/
private lemma ridge_interaction_le (Sg : ℕ → Fin p → ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z)
    {T m : ℕ} (hT : 0 < T) (hm : 0 < m) {K : Matrix (Fin m) (Fin T) ℝ}
    (hK : K = ridgeKernel Sg z T m) (fIS : Fin T → ℝ) (fO : Fin m → ℝ) :
    1 / (m : ℝ) ^ 2 * ∑ j, (∑ t, (fO t - (K *ᵥ fIS) t) * K t j) ^ 2
      ≤ (1 + 1 / z₀ ^ 2) / z₀ ^ 2 * (1 / T) * (rY2 Sg T m + rX Sg T m fIS fO ^ 2) := by
  have hb := ridge_bias_le Sg hz₀ hz hT hm hK fIS fO
  unfold rX at hb
  unfold rY2 rX
  have hg : ∑ t, (fO t - (K *ᵥ fIS) t) ^ 2 = (fO - K *ᵥ fIS) ⬝ᵥ (fO - K *ᵥ fIS) := by
    simp [dotProduct, sq]
  have hh : ∑ j, (∑ t, (fO t - (K *ᵥ fIS) t) * K t j) ^ 2
      = (Kᵀ *ᵥ (fO - K *ᵥ fIS)) ⬝ᵥ (Kᵀ *ᵥ (fO - K *ᵥ fIS)) := by
    simp only [dotProduct, sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (Kᵀ *ᵥ (fO - K *ᵥ fIS)) j = ∑ t, (fO t - (K *ᵥ fIS) t) * K t j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [e]
  rw [hh]
  rw [hg] at hb
  subst hK
  set g := fO - ridgeKernel Sg z T m *ᵥ fIS
  have hk := kernel_transpose_mulVec_sq_le Sg hz₀ hz hT g
  set Y := opNorm (psiHat (sigTrain Sg T)) * opNorm (psiHat (sigEval Sg T m)) with hYdef
  set X := avgO (fun t => fO t ^ 2) + Y * ((∑ s, fIS s ^ 2) / T)
  set c := 1 + 1 / z₀ ^ 2
  have hY : 0 ≤ Y := mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 0 ≤ c := by positivity
  have hmY : 0 ≤ (m : ℝ) * Y := by positivity
  have h1 : z₀ ^ 2 * ((ridgeKernel Sg z T m)ᵀ *ᵥ g ⬝ᵥ (ridgeKernel Sg z T m)ᵀ *ᵥ g)
      ≤ m * Y * (2 * m * c * X / T) :=
    hk.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hT'.le) hmY)
  have hY2 : opNorm (psiHat (sigTrain Sg T)) ^ 2 * opNorm (psiHat (sigEval Sg T m)) ^ 2
      = Y ^ 2 := by rw [hYdef, mul_pow]
  rw [hY2]
  have h2 : 2 * (Y * X) ≤ Y ^ 2 + X ^ 2 := by nlinarith [sq_nonneg (Y - X)]
  calc 1 / (m : ℝ) ^ 2 * ((ridgeKernel Sg z T m)ᵀ *ᵥ g ⬝ᵥ (ridgeKernel Sg z T m)ᵀ *ᵥ g)
      = 1 / ((m : ℝ) ^ 2 * z₀ ^ 2) *
          (z₀ ^ 2 * ((ridgeKernel Sg z T m)ᵀ *ᵥ g ⬝ᵥ (ridgeKernel Sg z T m)ᵀ *ᵥ g)) := by
        field_simp
    _ ≤ 1 / ((m : ℝ) ^ 2 * z₀ ^ 2) * (m * Y * (2 * m * c * X / T)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c / z₀ ^ 2 * (1 / T) * (2 * (Y * X)) := by field_simp
    _ ≤ c / z₀ ^ 2 * (1 / T) * (Y ^ 2 + X ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `T_OOS⁻² tr((𝒦̂'𝒦̂)²) ≤ (P/T) T⁻¹ z₀⁻⁴ ‖Ψ̂‖²‖Ψ̂_OOS‖²`. -/
private lemma ridge_trace_le (Sg : ℕ → Fin p → ℝ) {z z₀ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z)
    {T m : ℕ} (hT : 0 < T) (hm : 0 < m) {K : Matrix (Fin m) (Fin T) ℝ}
    (hK : K = ridgeKernel Sg z T m) :
    1 / (m : ℝ) ^ 2 * (Kᵀ * K * (Kᵀ * K)).trace
      ≤ (p : ℝ) / T * (1 / T) / z₀ ^ 4 * rY2 Sg T m := by
  subst hK
  unfold rY2
  have h := kernel_trace_le Sg hz₀ hz (m := m) hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  calc _ = 1 / ((m : ℝ) ^ 2 * z₀ ^ 4) * (z₀ ^ 4 * ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m
        * ((ridgeKernel Sg z T m)ᵀ * ridgeKernel Sg z T m)).trace) := by field_simp
    _ ≤ 1 / ((m : ℝ) ^ 2 * z₀ ^ 4) * (((m : ℝ) / T) ^ 2 * p
        * (opNorm (psiHat (sigTrain Sg T)) ^ 2 * opNorm (psiHat (sigEval Sg T m)) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

end RidgePointwise

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
private lemma measurable_opNorm_psiHat {m : MeasurableSpace Ω} {n q : ℕ}
    {M : Ω → Matrix (Fin n) (Fin q) ℝ} (hM : ∀ i j, Measurable (fun ω => M ω i j)) :
    Measurable (fun ω => opNorm (psiHat (M ω))) := by
  have h1 : Continuous fun A : Matrix (Fin q) (Fin q) ℝ => opNorm A := by
    let L : Matrix (Fin q) (Fin q) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
      { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℝ) A
        map_add' := map_add _
        map_smul' := map_smul _ }
    unfold opNorm
    exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
  have hc : Continuous fun A : Matrix (Fin n) (Fin q) ℝ => opNorm (psiHat A) := by
    have h2 : Continuous fun A : Matrix (Fin n) (Fin q) ℝ => Aᵀ * A :=
      continuous_id.matrix_transpose.matrix_mul continuous_id
    have h3 : Continuous fun A : Matrix (Fin n) (Fin q) ℝ => (1 / (n : ℝ)) • (Aᵀ * A) :=
      h2.const_smul (1 / (n : ℝ))
    exact h1.comp h3
  exact hc.measurable.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hM i j)

private lemma lintegral_ofReal_le {k : ℝ} {h G : Ω → ℝ} (hk : 0 ≤ k) (hle : ∀ ω, k * h ω ≤ G ω) :
    ENNReal.ofReal k * ∫⁻ ω, ENNReal.ofReal (h ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (G ω) ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal (hle ω)

private lemma lintegral_ofReal_const_mul {c : ℝ} (hc : 0 ≤ c) (G : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (c * G ω) ∂P = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (G ω) ∂P := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma tendsto_of_le_ofReal {a : ℕ → ENNReal} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, a n ≤ ENNReal.ofReal (b n)) : Tendsto a atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) h

/-- Lemma A.1: consider ridge experiments, `(E n).K = 𝒦̂` built from signals
`S_τ ∈ ℝ^{p_n}` with penalty `z_n ≥ z₀ > 0`. If `p_n/T = O(1)`, `T, T_OOS → ∞`, and (A.5)
* `E[‖Ψ̂‖² ‖Ψ̂_OOS‖²] = O(1)`,
* `E[{E_OOS[f²] + ‖Ψ̂‖ ‖Ψ̂_OOS‖ E_TR[f²]}²] = O(1)`,
then the three conditions (A.4) hold (`LlgConditions`), for
every real `sigEps`. Expectations are `lintegral`s; `O(1)` means eventually bounded by a finite
constant. The trace condition does not involve `sigEps`; the other two carry the factor
`ENNReal.ofReal (sigEps / m²)`, which is `0` for `sigEps ≤ 0`, so for such values they hold
trivially. The statement corresponds to the paper's for `sigEps = σ_ε² ≥ 0`; the paper's
variance is positive.

The penalty may be random (any function with `z_n ≥ z₀` pointwise), which generalizes
the paper's fixed `z`. Measurability of the signals is assumed; the proof uses it to split the
expectation in the second condition (`lintegral_add_left`). Measurability of the penalty and of
`f` is not needed. -/
theorem paper_lem_ridge_primitive_conditions [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (p : ℕ → ℕ) (Sg : (n : ℕ) → ℕ → Ω → Fin (p n) → ℝ) (z : ℕ → Ω → ℝ) (z₀ sigEps : ℝ)
    (hz₀ : 0 < z₀) (hz : ∀ n ω, z₀ ≤ z n ω)
    (hSg_meas : ∀ n τ i, Measurable (fun ω => Sg n τ ω i))
    (hK : ∀ n ω, (E n).K ω = ridgeKernel (fun τ => Sg n τ ω) (z n ω) (E n).T (E n).m)
    (hpT : BigO1 (fun n => (p n : ℝ) / ((E n).T : ℝ)))
    (hT : Tendsto (fun n => (E n).T) atTop atTop)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hmom1 : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∫⁻ ω, ENNReal.ofReal (opNorm (psiHat (sigTrain (fun τ => Sg n τ ω) (E n).T)) ^ 2
        * opNorm (psiHat (sigEval (fun τ => Sg n τ ω) (E n).T (E n).m)) ^ 2) ∂P
        ≤ ENNReal.ofReal C)
    (hmom2 : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∫⁻ ω, ENNReal.ofReal ((((E n).sample ω).a
        + opNorm (psiHat (sigTrain (fun τ => Sg n τ ω) (E n).T))
          * opNorm (psiHat (sigEval (fun τ => Sg n τ ω) (E n).T (E n).m))
          * ((∑ s : Fin (E n).T, (E n).f s ω ^ 2) / ((E n).T : ℝ))) ^ 2) ∂P
        ≤ ENNReal.ofReal C) :
    LlgConditions P E sigEps := by
  obtain ⟨C1, hC1⟩ := hmom1
  obtain ⟨C2, hC2⟩ := hmom2
  obtain ⟨Cp, hCp⟩ := hpT
  set c : ℝ := 1 + 1 / z₀ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hD1 : 0 ≤ max C1 0 := le_max_right _ _
  have hD2 : 0 ≤ max C2 0 := le_max_right _ _
  have hCp0 : 0 ≤ max Cp 0 := le_max_right _ _
  have hTinv : Tendsto (fun n => 1 / ((E n).T : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hT
  have hminv : Tendsto (fun n => 1 / ((E n).m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hm
  have hT1 : ∀ᶠ n in atTop, 0 < (E n).T := hT.eventually_gt_atTop 0
  have hm1 : ∀ᶠ n in atTop, 0 < (E n).m := hm.eventually_gt_atTop 0
  -- the two moment bounds, in the notation `rY2`, `rX`
  have hC1' : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (rY2 (fun τ => Sg n τ ω) (E n).T (E n).m) ∂P
      ≤ ENNReal.ofReal (max C1 0) :=
    hC1.mono fun n h => h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hC2' : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (rX (fun τ => Sg n τ ω) (E n).T (E n).m
      (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω) ^ 2) ∂P
      ≤ ENNReal.ofReal (max C2 0) :=
    hC2.mono fun n h => h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- `‖Ψ̂‖²‖Ψ̂_OOS‖²` is measurable (used to split the lintegral in the second condition)
  have hY2m : ∀ n, Measurable fun ω =>
      ENNReal.ofReal (rY2 (fun τ => Sg n τ ω) (E n).T (E n).m) := fun n =>
    (((measurable_opNorm_psiHat fun i j => hSg_meas n i j).pow_const 2).mul
      ((measurable_opNorm_psiHat fun i j => hSg_meas n ((E n).T + i) j).pow_const 2)).ennreal_ofReal
  have hsig0 : sigEps ≤ 0 → ∀ n, ENNReal.ofReal (sigEps / ((E n).m : ℝ) ^ 2) = 0 :=
    fun hs n => ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · -- trace condition, rate `(P/T)/T`
    refine tendsto_of_le_ofReal
      (b := fun n => max Cp 0 / z₀ ^ 4 * max C1 0 * (1 / ((E n).T : ℝ)))
      (by simpa using hTinv.const_mul (max Cp 0 / z₀ ^ 4 * max C1 0)) ?_
    filter_upwards [hT1, hm1, hC1', hCp] with n hTn hmn hC1n hCpn
    have hk : 0 ≤ max Cp 0 / z₀ ^ 4 * (1 / ((E n).T : ℝ)) := by positivity
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (max Cp 0 / z₀ ^ 4 * (1 / ((E n).T : ℝ))
          * rY2 (fun τ => Sg n τ ω) (E n).T (E n).m) ∂P := by
          refine lintegral_ofReal_le (by positivity) fun ω => ?_
          refine (ridge_trace_le _ hz₀ (hz n ω) hTn hmn (hK n ω)).trans ?_
          have hY : 0 ≤ rY2 (fun τ => Sg n τ ω) (E n).T (E n).m := by unfold rY2; positivity
          refine mul_le_mul_of_nonneg_right ?_ hY
          have hpT : (p n : ℝ) / (E n).T ≤ max Cp 0 :=
            (le_abs_self _).trans (hCpn.trans (le_max_left _ _))
          have h4 : (0 : ℝ) ≤ 1 / (E n).T / z₀ ^ 4 := by positivity
          calc (p n : ℝ) / (E n).T * (1 / (E n).T) / z₀ ^ 4
              = (p n : ℝ) / (E n).T * (1 / (E n).T / z₀ ^ 4) := by ring
            _ ≤ max Cp 0 * (1 / (E n).T / z₀ ^ 4) := mul_le_mul_of_nonneg_right hpT h4
            _ = _ := by ring
      _ = ENNReal.ofReal (max Cp 0 / z₀ ^ 4 * (1 / ((E n).T : ℝ)))
          * ∫⁻ ω, ENNReal.ofReal (rY2 (fun τ => Sg n τ ω) (E n).T (E n).m) ∂P :=
          lintegral_ofReal_const_mul hk _
      _ ≤ ENNReal.ofReal (max Cp 0 / z₀ ^ 4 * (1 / ((E n).T : ℝ)))
          * ENNReal.ofReal (max C1 0) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hk]; congr 1; ring
  · -- interaction condition, rate `1/T`
    rcases le_or_gt sigEps 0 with hs | hs
    · simp only [hsig0 hs, zero_mul]; exact tendsto_const_nhds
    refine tendsto_of_le_ofReal
      (b := fun n => sigEps * c / z₀ ^ 2 * (max C1 0 + max C2 0) * (1 / ((E n).T : ℝ)))
      (by simpa using hTinv.const_mul (sigEps * c / z₀ ^ 2 * (max C1 0 + max C2 0))) ?_
    filter_upwards [hT1, hm1, hC1', hC2'] with n hTn hmn hC1n hC2n
    have hk : 0 ≤ sigEps * c / z₀ ^ 2 * (1 / ((E n).T : ℝ)) := by positivity
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (sigEps * c / z₀ ^ 2 * (1 / ((E n).T : ℝ))
          * (rY2 (fun τ => Sg n τ ω) (E n).T (E n).m + rX (fun τ => Sg n τ ω) (E n).T (E n).m
            (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω) ^ 2)) ∂P := by
          refine lintegral_ofReal_le (by positivity) fun ω => ?_
          have h := ridge_interaction_le _ hz₀ (hz n ω) hTn hmn (hK n ω)
            (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω)
          have key : ∀ S R : ℝ, 1 / ((E n).m : ℝ) ^ 2 * S ≤ R →
              sigEps / ((E n).m : ℝ) ^ 2 * S ≤ sigEps * R := fun S R hSR => by
            rw [div_eq_mul_one_div, mul_assoc]; exact mul_le_mul_of_nonneg_left hSR hs.le
          exact (key _ _ h).trans_eq (by ring)
      _ = ENNReal.ofReal (sigEps * c / z₀ ^ 2 * (1 / ((E n).T : ℝ)))
          * (∫⁻ ω, ENNReal.ofReal (rY2 (fun τ => Sg n τ ω) (E n).T (E n).m) ∂P
            + ∫⁻ ω, ENNReal.ofReal (rX (fun τ => Sg n τ ω) (E n).T (E n).m
              (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω) ^ 2) ∂P) := by
          rw [lintegral_ofReal_const_mul hk, ← lintegral_add_left (hY2m n)]
          congr 1
          refine lintegral_congr fun ω => ENNReal.ofReal_add ?_ (sq_nonneg _)
          unfold rY2; positivity
      _ ≤ ENNReal.ofReal (sigEps * c / z₀ ^ 2 * (1 / ((E n).T : ℝ)))
          * (ENNReal.ofReal (max C1 0) + ENNReal.ofReal (max C2 0)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add hD1 hD2, ← ENNReal.ofReal_mul hk]; congr 1; ring
  · -- bias condition, rate `1/T_OOS`
    rcases le_or_gt sigEps 0 with hs | hs
    · simp only [hsig0 hs, zero_mul]; exact tendsto_const_nhds
    refine tendsto_of_le_ofReal
      (b := fun n => 2 * sigEps * c * (1 + max C2 0) * (1 / ((E n).m : ℝ)))
      (by simpa using hminv.const_mul (2 * sigEps * c * (1 + max C2 0))) ?_
    filter_upwards [hT1, hm1, hC2'] with n hTn hmn hC2n
    have hk : 0 ≤ 2 * sigEps * c * (1 / ((E n).m : ℝ)) := by positivity
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hmn
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * sigEps * c * (1 / ((E n).m : ℝ))
          * (1 + rX (fun τ => Sg n τ ω) (E n).T (E n).m
            (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω) ^ 2)) ∂P := by
          refine lintegral_ofReal_le (by positivity) fun ω => ?_
          have h := ridge_bias_le _ hz₀ (hz n ω) hTn hmn (hK n ω)
            (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω)
          set X := rX (fun τ => Sg n τ ω) (E n).T (E n).m
            (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω)
          have hX : X ≤ 1 + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
          calc sigEps / ((E n).m : ℝ) ^ 2 * _
              ≤ sigEps / ((E n).m : ℝ) ^ 2 * (2 * (E n).m * c * X) :=
                mul_le_mul_of_nonneg_left h (by positivity)
            _ = 2 * sigEps * c * (1 / ((E n).m : ℝ)) * X := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hX hk
      _ = ENNReal.ofReal (2 * sigEps * c * (1 / ((E n).m : ℝ)))
          * (1 + ∫⁻ ω, ENNReal.ofReal (rX (fun τ => Sg n τ ω) (E n).T (E n).m
              (fun s => (E n).f s ω) (fun t => (E n).f ((E n).T + t) ω) ^ 2) ∂P) := by
          rw [lintegral_ofReal_const_mul hk]
          congr 1
          simp_rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
          rw [lintegral_add_left measurable_const]
          simp
      _ ≤ ENNReal.ofReal (2 * sigEps * c * (1 / ((E n).m : ℝ)))
          * (1 + ENNReal.ofReal (max C2 0)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hD2,
            ← ENNReal.ofReal_mul hk]
          congr 1; ring

end LimitsToLearning
