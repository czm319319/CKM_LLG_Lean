import LimitsToLearning.ExcessVolatility
import LimitsToLearning.RidgeConditions

/-!
# Vector and matrix norms for the feedback results

Deterministic norm bounds used in Appendix G. The operator norm `opNorm` of Sample.lean is
defined for square matrices only; for rectangular matrices, operator-norm bounds are stated as a
predicate in dot-product form:

* `vnorm v = √(v ⬝ᵥ v)` is the Euclidean norm of `v : Fin n → ℝ` (the default `‖·‖` on
  `Fin n → ℝ` is the sup norm and is never used here);
* `frob M = √(∑ᵢ ∑ⱼ M i j ²)` is the Frobenius norm of a rectangular matrix;
* `OpBound M c` says `‖M‖_op ≤ c`: `0 ≤ c` and `‖M v‖ ≤ c ‖v‖` for every `v`.

The ridge objects are those of ExcessVolatility.lean: `psiHat S = S'S/T`,
`ridgeResolvent z Ψ = (zI + Ψ)⁻¹`.
-/

namespace LimitsToLearning

open Matrix

/-- Euclidean norm `‖v‖ = √(v ⬝ᵥ v)`. -/
noncomputable def vnorm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Frobenius norm `‖M‖_F = √(∑ᵢ ∑ⱼ M_ij²)` of a rectangular matrix. -/
noncomputable def frob {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, M i j ^ 2)

/-- `‖M‖_op ≤ c` for a rectangular matrix, in dot-product form: `c ≥ 0` and
`‖M v‖ ≤ c ‖v‖` for every `v` (Euclidean norms). -/
def OpBound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ v : Fin n → ℝ, vnorm (M *ᵥ v) ≤ c * vnorm v

/-- The training hat matrix of ridge regression on the rows of `X` (`T × P`):
`H = X (zI + X'X/T)⁻¹ X' / T`. -/
noncomputable def ridgeHatM {T P : ℕ} (z : ℝ) (X : Matrix (Fin T) (Fin P) ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  (1 / (T : ℝ)) • (X * ridgeResolvent z (psiHat X) * Xᵀ)

/-! ### Helpers (vectors, regularized Gram matrices) -/

section MatrixHelpers

/-- `0 ≤ v ⬝ᵥ v`. -/
theorem dot_self_nonneg' {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `0 ≤ ‖v‖`. -/
theorem vnorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

/-- `‖v‖² = v ⬝ᵥ v`. -/
theorem vnorm_sq {n : ℕ} (v : Fin n → ℝ) : vnorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dot_self_nonneg' v)

private lemma vnorm_eq_norm {n : ℕ} (v : Fin n → ℝ) :
    vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [vnorm, EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

/-- Triangle inequality for `vnorm`. -/
theorem vnorm_add_le {n : ℕ} (v w : Fin n → ℝ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  rw [vnorm_eq_norm, vnorm_eq_norm, vnorm_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

/-- `‖rv‖ = |r| ‖v‖`. -/
theorem vnorm_smul {n : ℕ} (r : ℝ) (v : Fin n → ℝ) : vnorm (r • v) = |r| * vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Cauchy–Schwarz: `|v ⬝ᵥ w| ≤ ‖v‖ ‖w‖`. -/
theorem abs_dot_le {n : ℕ} (v w : Fin n → ℝ) : |v ⬝ᵥ w| ≤ vnorm v * vnorm w := by
  rw [vnorm, vnorm, ← Real.sqrt_mul (dot_self_nonneg' v)]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simpa [dotProduct, sq] using this

/-- `‖Mv‖² ≤ c² ‖v‖²` from `‖M‖ ≤ c`. -/
theorem OpBound.sq_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (h : OpBound M c)
    (v : Fin n → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v) := by
  rw [← vnorm_sq, ← vnorm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nonneg _) (h.2 v) 2

/-- `‖M‖ ≤ c` from `‖Mv‖² ≤ c² ‖v‖²` for all `v`, `c ≥ 0`. -/
theorem OpBound.of_sq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) : OpBound M c := by
  refine ⟨hc, fun v => ?_⟩
  rw [vnorm, vnorm, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt (h v)

/-- `‖rM‖ ≤ |r| c`. -/
theorem OpBound.smul {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (h : OpBound M c)
    (r : ℝ) : OpBound (r • M) (|r| * c) := by
  refine ⟨mul_nonneg (abs_nonneg r) h.1, fun v => ?_⟩
  rw [Matrix.smul_mulVec, vnorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 v) (abs_nonneg r)

/-- `‖0‖ ≤ c` for `c ≥ 0`. -/
theorem OpBound.zero {m n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    OpBound (0 : Matrix (Fin m) (Fin n) ℝ) c :=
  ⟨hc, fun v => by simp [vnorm, Matrix.zero_mulVec]; exact mul_nonneg hc (vnorm_nonneg v)⟩

/-- Quadratic form of a regularized Gram matrix: `x'(zI + cM'M)x = z|x|² + c|Mx|²`. -/
theorem quad_reg {k p : ℕ} (M : Matrix (Fin k) (Fin p) ℝ) (z c : ℝ) (x : Fin p → ℝ) :
    x ⬝ᵥ ((z • (1 : Matrix (Fin p) (Fin p) ℝ) + c • (Mᵀ * M)) *ᵥ x)
      = z * (x ⬝ᵥ x) + c * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, smul_eq_mul, smul_eq_mul]

/-- `zI + cM'M` is invertible for `z > 0`, `c ≥ 0`. -/
theorem isUnit_det_reg {k p : ℕ} (M : Matrix (Fin k) (Fin p) ℝ) {z c : ℝ} (hz : 0 < z)
    (hc : 0 ≤ c) : IsUnit (z • (1 : Matrix (Fin p) (Fin p) ℝ) + c • (Mᵀ * M)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := quad_reg M z c v
  rw [hAv, dotProduct_zero] at h1
  have h2 := dot_self_nonneg' v
  have h3 := dot_self_nonneg' (M *ᵥ v)
  have hvv : v ⬝ᵥ v = 0 := by nlinarith [mul_nonneg hc h3]
  exact hv (dotProduct_self_eq_zero.mp hvv)

/-- The ridge resolvent unfolds to the inverse of a regularized Gram matrix. -/
private lemma ridgeResolvent_eq {T P : ℕ} (S : Matrix (Fin T) (Fin P) ℝ) (z : ℝ) :
    ridgeResolvent z (psiHat S)
      = (z • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Sᵀ * S))⁻¹ := rfl

/-- `‖M‖_F² = ∑ⱼ |column j|²`. -/
private lemma frob_sq_eq_cols {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i, ∑ j, M i j ^ 2 = ∑ j, (fun i => M i j) ⬝ᵥ (fun i => M i j) := by
  rw [Finset.sum_comm]
  simp [dotProduct, sq]

/-- `0 ≤ ∑ᵢ ∑ⱼ M_ij²`. -/
theorem frob_sum_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖M'‖_F = ‖M‖_F`. -/
theorem frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : frob Mᵀ = frob M := by
  rw [frob, frob, Finset.sum_comm]
  rfl

/-- `frob M ≥ 0`. -/
theorem frob_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frob M := Real.sqrt_nonneg _

/-- `frob M ² = ∑ᵢⱼ M_ij²`. -/
theorem frob_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : frob M ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
  Real.sq_sqrt (frob_sum_nonneg M)

/-- `‖v‖² = ∑ᵢ vᵢ²`. -/
theorem vnorm_sq_eq_sum {n : ℕ} (v : Fin n → ℝ) : vnorm v ^ 2 = ∑ i, v i ^ 2 := by
  rw [vnorm_sq]; simp only [dotProduct, sq]

/-- `|vᵢ| ≤ ‖v‖`. -/
theorem abs_apply_le_vnorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ vnorm v := by
  rw [vnorm, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- `‖−v‖ = ‖v‖`. -/
theorem vnorm_neg' {n : ℕ} (v : Fin n → ℝ) : vnorm (-v) = vnorm v := by
  simp only [vnorm, neg_dotProduct, dotProduct_neg, neg_neg]

/-- `‖v − w‖ ≤ ‖v‖ + ‖w‖`. -/
theorem vnorm_sub_le' {n : ℕ} (v w : Fin n → ℝ) : vnorm (v - w) ≤ vnorm v + vnorm w := by
  rw [sub_eq_add_neg, ← vnorm_neg' w]
  exact vnorm_add_le _ _

/-- `‖∑ⱼ vⱼ‖ ≤ ∑ⱼ ‖vⱼ‖`. -/
theorem vnorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℝ) :
    vnorm (∑ j ∈ s, v j) ≤ ∑ j ∈ s, vnorm (v j) :=
  Finset.le_sum_of_subadditive vnorm (by simp [vnorm]) vnorm_add_le s v

/-- `‖M‖ ≤ √n √‖Ψ̂_M‖` for an `n × p` matrix (`M'M = nΨ̂_M`). -/
theorem opBound_of_psiHat {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    OpBound M (Real.sqrt n * Real.sqrt (opNorm (psiHat M))) := by
  refine OpBound.of_sq (by positivity) fun v => ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (opNorm_nonneg _)]
  have e2 : v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have e : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (n : ℝ) * (v ⬝ᵥ (psiHat M *ᵥ v)) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [dotProduct]
    · rw [psiHat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        mul_one_div_cancel (Nat.cast_ne_zero.2 hn.ne'), one_mul, ← Matrix.mulVec_mulVec, e2]
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_opNorm _ _) (Nat.cast_nonneg _)

end MatrixHelpers

/-! ### Basic calculus of `OpBound` -/

/-- `‖M‖ ≤ c ≤ c'` gives `‖M‖ ≤ c'`. -/
theorem OpBound.mono {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c c' : ℝ} (h : OpBound M c)
    (hc : c ≤ c') : OpBound M c' := by
  exact ⟨h.1.trans hc, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hc (vnorm_nonneg v))⟩

/-- `‖AB‖ ≤ ‖A‖ ‖B‖`. Used, e.g., for `‖QS♮'‖ ≤ α♮√T/z` in the proof of Lemma G.2. -/
theorem OpBound.mul {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin k) ℝ}
    {a b : ℝ} (hA : OpBound A a) (hB : OpBound B b) : OpBound (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc vnorm (A *ᵥ (B *ᵥ v)) ≤ a * vnorm (B *ᵥ v) := hA.2 _
    _ ≤ a * (b * vnorm v) := mul_le_mul_of_nonneg_left (hB.2 v) hA.1
    _ = a * b * vnorm v := by ring

/-- `‖M'‖ = ‖M‖`. Used for the bounds on `K'`, `G'`, `S'`. -/
theorem OpBound.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (h : OpBound M c) :
    OpBound Mᵀ c := by
  refine ⟨h.1, fun w => ?_⟩
  set u := Mᵀ *ᵥ w with hu
  have h1 : u ⬝ᵥ u = (M *ᵥ u) ⬝ᵥ w := by
    conv_lhs => rw [hu]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : vnorm u ^ 2 ≤ c * vnorm u * vnorm w := by
    rw [vnorm_sq, h1]
    calc (M *ᵥ u) ⬝ᵥ w ≤ |(M *ᵥ u) ⬝ᵥ w| := le_abs_self _
      _ ≤ vnorm (M *ᵥ u) * vnorm w := abs_dot_le _ _
      _ ≤ c * vnorm u * vnorm w := mul_le_mul_of_nonneg_right (h.2 u) (vnorm_nonneg w)
  rcases (vnorm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg h.1 (vnorm_nonneg w)
  · have : vnorm u * vnorm u ≤ (c * vnorm w) * vnorm u := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- `‖A + B‖ ≤ ‖A‖ + ‖B‖`. Used, e.g., in the proofs of Theorem G.3 and
Propositions G.2 and G.3. -/
theorem OpBound.add {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} (hA : OpBound A a)
    (hB : OpBound B b) : OpBound (A + B) (a + b) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [Matrix.add_mulVec, add_mul]
  exact (vnorm_add_le _ _).trans (add_le_add (hA.2 v) (hB.2 v))

/-! ### Frobenius and trace bounds -/

/-- `‖XY‖_F ≤ ‖X‖_op ‖Y‖_F`.
Used for the four Frobenius bounds in the proof of Lemma G.2 and in the proofs of Theorems G.2
and G.3. -/
theorem frob_mul_le_left {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {a : ℝ} (hX : OpBound X a)
    (Y : Matrix (Fin n) (Fin k) ℝ) : frob (X * Y) ≤ a * frob Y := by
  have hcol : ∀ j, (fun i => (X * Y) i j) = X *ᵥ (fun l => Y l j) := fun j => by
    funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ i, ∑ j, (X * Y) i j ^ 2 ≤ a ^ 2 * ∑ i, ∑ j, Y i j ^ 2 := by
    rw [frob_sq_eq_cols, frob_sq_eq_cols, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hcol j]
    exact hX.sq_le _
  rw [frob, frob, ← Real.sqrt_sq hX.1, ← Real.sqrt_mul (sq_nonneg a)]
  exact Real.sqrt_le_sqrt hsum

/-- `‖XY‖_F ≤ ‖X‖_F ‖Y‖_op`. Used in the proofs of Lemma G.2 and Theorems G.2 and G.3. -/
theorem frob_mul_le_right {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {Y : Matrix (Fin n) (Fin k) ℝ} {b : ℝ} (hY : OpBound Y b) : frob (X * Y) ≤ frob X * b := by
  rw [← frob_transpose (X * Y), Matrix.transpose_mul, mul_comm, ← frob_transpose X]
  exact frob_mul_le_left hY.transpose Xᵀ

/-- `|tr(XY)| ≤ J ‖X‖_op ‖Y‖_op` for `X ∈ ℝ^{J×n}`, `Y ∈ ℝ^{n×J}` (`XY` has rank `≤ J`).
Used for the trace terms that carry the factor `J` in the proof of Theorem G.2, and through it
in the proofs of Theorem G.3 and Propositions G.2 and G.3 (e.g. for `|L̂ − L̂_⊥|`). -/
theorem abs_trace_mul_le {J n : ℕ} {X : Matrix (Fin J) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin J) ℝ}
    {a b : ℝ} (hX : OpBound X a) (hY : OpBound Y b) : |(X * Y).trace| ≤ J * a * b := by
  have htr : (X * Y).trace = ∑ i, (Xᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Y *ᵥ Pi.single i 1) := by
    simp [Matrix.trace, Matrix.mul_apply, dotProduct]
  have he : ∀ i : Fin J, vnorm (Pi.single i (1 : ℝ) : Fin J → ℝ) = 1 := fun i => by
    simp [vnorm, dotProduct, Pi.single_apply]
  rw [htr]
  calc |∑ i, (Xᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Y *ᵥ Pi.single i 1)|
      ≤ ∑ i, |(Xᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Y *ᵥ Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin J, a * b := by
        refine Finset.sum_le_sum fun i _ => (abs_dot_le _ _).trans ?_
        have h1 := hX.transpose.2 (Pi.single i 1)
        have h2 := hY.2 (Pi.single i 1)
        rw [he] at h1 h2
        exact mul_le_mul (by simpa using h1) (by simpa using h2) (vnorm_nonneg _) hX.1
    _ = J * a * b := by simp [Finset.sum_const, mul_assoc]

/-! ### Ridge resolvent bounds -/

/-- `‖Q‖ ≤ 1/z` for `Q = (zI + S'S/T)⁻¹`, `z > 0`.
Used, e.g., in the proofs of Lemma G.2, Theorem G.3 and Lemma G.3. -/
theorem resolvent_opBound {T P : ℕ} (S : Matrix (Fin T) (Fin P) ℝ) {z : ℝ} (hz : 0 < z) :
    OpBound (ridgeResolvent z (psiHat S)) (1 / z) := by
  refine OpBound.of_sq (by positivity) fun u => ?_
  have h := resolvent_sq_le S hz le_rfl u
  have hz2 : 0 < z ^ 2 := by positivity
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ hz2]
  linarith

/-- `‖QS'‖² ≤ T/(4z)` for `Q = (zI + S'S/T)⁻¹`, `z > 0` (spectral-free proof:
`(zI + Ψ)² − 4zΨ = (Ψ − zI)² ⪰ 0`).
Used in the proofs of Lemma G.2, Theorem G.3 (`‖A‖ ≤ ‖S̃_O‖²/(4zmT)`) and Lemma G.3. -/
theorem resolvent_mul_transpose_opBound {T P : ℕ} (S : Matrix (Fin T) (Fin P) ℝ) {z : ℝ}
    (hz : 0 < z) :
    OpBound (ridgeResolvent z (psiHat S) * Sᵀ) (Real.sqrt (T / (4 * z))) := by
  refine OpBound.of_sq (Real.sqrt_nonneg _) fun w => ?_
  rw [Real.sq_sqrt (by positivity)]
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin P) (Fin P) ℝ,
      A = z • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Sᵀ * S) := ⟨_, rfl⟩
  have hdet : IsUnit A.det := hA ▸ isUnit_det_reg S hz (by positivity)
  rw [ridgeResolvent_eq, ← hA]
  set x := (A⁻¹ * Sᵀ) *ᵥ w with hx
  have hAx : A *ᵥ x = Sᵀ *ᵥ w := by
    rw [hx, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mul]
  have hq := quad_reg S z (1 / (T : ℝ)) x
  rw [← hA, hAx, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hq
  have hcs : (S *ᵥ x) ⬝ᵥ w ≤ vnorm (S *ᵥ x) * vnorm w := (le_abs_self _).trans (abs_dot_le _ _)
  rw [← vnorm_sq (S *ᵥ x)] at hq
  rw [← vnorm_sq w]
  have hxx := dot_self_nonneg' x
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    have h0 : (S *ᵥ x) ⬝ᵥ w = 0 := by simp [dotProduct]
    simp only [Nat.cast_zero, div_zero, zero_div, zero_mul, add_zero, h0] at hq ⊢
    nlinarith
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    set s := vnorm (S *ᵥ x)
    set n := vnorm w
    have e : (T : ℝ) * (1 / T * s ^ 2) = s ^ 2 := by field_simp
    have h1 : (T : ℝ) * (z * (x ⬝ᵥ x)) + s ^ 2 ≤ T * (s * n) := by
      have := mul_le_mul_of_nonneg_left (hq ▸ hcs) hT'.le
      nlinarith
    have h2 : (T : ℝ) * (4 * z * (x ⬝ᵥ x)) ≤ T * (T * n ^ 2) := by
      nlinarith [sq_nonneg ((T : ℝ) * n - 2 * s)]
    have h3 := le_of_mul_le_mul_left h2 hT'
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- Push-through identity `I − H = z (zI + XX'/T)⁻¹` for the ridge hat matrix
`H = X(zI + X'X/T)⁻¹X'/T`, `z > 0`.
Used in the proofs of Theorem G.2 (`0 ⪯ I − H_⊥ ⪯ I`) and Propositions G.2 and G.3. -/
theorem one_sub_ridgeHatM {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) {z : ℝ} (hz : 0 < z) :
    1 - ridgeHatM z X = z • (z • (1 : Matrix (Fin T) (Fin T) ℝ) + (1 / (T : ℝ)) • (X * Xᵀ))⁻¹ := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin P) (Fin P) ℝ,
      A = z • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Xᵀ * X) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin T) (Fin T) ℝ,
      B = z • (1 : Matrix (Fin T) (Fin T) ℝ) + (1 / (T : ℝ)) • (X * Xᵀ) := ⟨_, rfl⟩
  have hAd : IsUnit A.det := hA ▸ isUnit_det_reg X hz (by positivity)
  have hBd : IsUnit B.det := by
    have := isUnit_det_reg Xᵀ hz (c := 1 / (T : ℝ)) (by positivity)
    rwa [Matrix.transpose_transpose, ← hB] at this
  rw [ridgeHatM, ridgeResolvent_eq, ← hA, ← hB]
  have hBX : B * X = X * A := by
    rw [hA, hB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  have hXA : X * A⁻¹ = B⁻¹ * X := by
    calc X * A⁻¹ = B⁻¹ * (B * X) * A⁻¹ := by
          rw [← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul B hBd, Matrix.one_mul]
      _ = B⁻¹ * (X * A) * A⁻¹ := by rw [hBX]
      _ = B⁻¹ * X := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAd, Matrix.mul_one]
  have h1 : B⁻¹ * B = z • B⁻¹ + (1 / (T : ℝ)) • (B⁻¹ * (X * Xᵀ)) := by
    conv_lhs => arg 2; rw [hB]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.nonsing_inv_mul B hBd] at h1
  rw [hXA, Matrix.mul_assoc, h1]
  abel

/-- `0 ⪯ I − H ⪯ I` for the ridge hat matrix, `z > 0`, as quadratic forms.
Used in the proofs of Theorems G.2 and G.3 (`M_Λ ⪰ zI`, `|(H_⊥)_rs| ≤ 1`) and Propositions G.2
and G.3. -/
theorem ridgeHatM_quad_bounds {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) {z : ℝ} (hz : 0 < z)
    (v : Fin T → ℝ) :
    0 ≤ v ⬝ᵥ ((1 - ridgeHatM z X) *ᵥ v) ∧ v ⬝ᵥ ((1 - ridgeHatM z X) *ᵥ v) ≤ v ⬝ᵥ v := by
  rw [one_sub_ridgeHatM X hz]
  have hXX : X * Xᵀ = (Xᵀ)ᵀ * Xᵀ := by rw [Matrix.transpose_transpose]
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin T) (Fin T) ℝ, G = (1 / (T : ℝ)) • ((Xᵀ)ᵀ * Xᵀ) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin T) (Fin T) ℝ, B = z • (1 : Matrix (Fin T) (Fin T) ℝ) + G :=
    ⟨_, rfl⟩
  have hBd : IsUnit B.det := by
    rw [hB, hG]; exact isUnit_det_reg Xᵀ hz (by positivity)
  rw [hXX, ← hG, ← hB]
  set y := B⁻¹ *ᵥ v with hy
  have hv : v = B *ᵥ y := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBd, Matrix.one_mulVec]
  have hBy : B *ᵥ y = z • y + G *ᵥ y := by
    rw [hB, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hg : 0 ≤ y ⬝ᵥ (G *ᵥ y) := by
    have h := quad_reg Xᵀ 0 (1 / (T : ℝ)) y
    rw [zero_smul, zero_add, ← hG, zero_mul, zero_add] at h
    rw [h]
    exact mul_nonneg (by positivity) (dot_self_nonneg' _)
  have hvv : v ⬝ᵥ v = z ^ 2 * (y ⬝ᵥ y) + 2 * z * (y ⬝ᵥ (G *ᵥ y)) + (G *ᵥ y) ⬝ᵥ (G *ᵥ y) := by
    rw [hv, hBy]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (G *ᵥ y) y]
    ring
  have hvy : v ⬝ᵥ y = z * (y ⬝ᵥ y) + y ⬝ᵥ (G *ᵥ y) := by
    rw [hv, hBy]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (G *ᵥ y) y]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hvy, hvv]
  have hyy := dot_self_nonneg' y
  have hGG := dot_self_nonneg' (G *ᵥ y)
  constructor
  · positivity
  · nlinarith [mul_nonneg hz.le hg]

/-- Lipschitz bound in the penalty, used in the proof of Lemma G.3: with
`K(z) = S_O (zI + S'S/T)⁻¹ S'/T`, for `0 < z₀ ≤ z, z'` and `‖S_O‖ ≤ c`,
`‖K(z) − K(z')‖ ≤ |z − z'| c / (2 z₀^{3/2} √T)`. -/
theorem ridgeKernelM_sub_opBound {T m P : ℕ} (S : Matrix (Fin T) (Fin P) ℝ)
    (SO : Matrix (Fin m) (Fin P) ℝ) {z z' z₀ c : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) (hz' : z₀ ≤ z')
    (hSO : OpBound SO c) :
    OpBound ((1 / (T : ℝ)) • (SO * ridgeResolvent z (psiHat S) * Sᵀ)
        - (1 / (T : ℝ)) • (SO * ridgeResolvent z' (psiHat S) * Sᵀ))
      (|z - z'| * c / (2 * z₀ * Real.sqrt z₀ * Real.sqrt T)) := by
  have hc := hSO.1
  have hbd : 0 ≤ |z - z'| * c / (2 * z₀ * Real.sqrt z₀ * Real.sqrt T) := by
    have := Real.sqrt_nonneg z₀; have := Real.sqrt_nonneg (T : ℝ)
    exact div_nonneg (mul_nonneg (abs_nonneg _) hc) (by positivity)
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    have h0 : (1 / ((0 : ℕ) : ℝ)) = 0 := by simp
    rw [h0, zero_smul, zero_smul, sub_self]
    exact OpBound.zero hbd
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hz0 : 0 < z := hz₀.trans_le hz
  have hz0' : 0 < z' := hz₀.trans_le hz'
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin P) (Fin P) ℝ,
      A = z • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Sᵀ * S) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin P) (Fin P) ℝ,
      A' = z' • (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (T : ℝ)) • (Sᵀ * S) := ⟨_, rfl⟩
  have hAd : IsUnit A.det := hA ▸ isUnit_det_reg S hz0 (by positivity)
  have hA'd : IsUnit A'.det := hA' ▸ isUnit_det_reg S hz0' (by positivity)
  have hb1 := (resolvent_opBound S hz0).mono (one_div_le_one_div_of_le hz₀ hz)
  have hb2 := (resolvent_mul_transpose_opBound S hz0').mono
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hT'.le (by positivity) (by linarith)) :
      Real.sqrt (T / (4 * z')) ≤ Real.sqrt (T / (4 * z₀)))
  rw [ridgeResolvent_eq, ← hA] at hb1
  rw [ridgeResolvent_eq, ← hA'] at hb2
  rw [ridgeResolvent_eq, ridgeResolvent_eq, ← hA, ← hA']
  have hAA : A' = A + (z' - z) • (1 : Matrix (Fin P) (Fin P) ℝ) := by
    rw [hA, hA', sub_smul]; abel
  have hres : A⁻¹ - A'⁻¹ = (z' - z) • (A⁻¹ * A'⁻¹) := by
    calc A⁻¹ - A'⁻¹ = A⁻¹ * A' * A'⁻¹ - A⁻¹ * A * A'⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A' hA'd, Matrix.mul_one,
            Matrix.nonsing_inv_mul A hAd, Matrix.one_mul]
      _ = A⁻¹ * (A' - A) * A'⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (z' - z) • (A⁻¹ * A'⁻¹) := by
          rw [hAA, add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hdiff : (1 / (T : ℝ)) • (SO * A⁻¹ * Sᵀ) - (1 / (T : ℝ)) • (SO * A'⁻¹ * Sᵀ)
      = (1 / (T : ℝ) * (z' - z)) • (SO * A⁻¹ * (A'⁻¹ * Sᵀ)) := by
    rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, hres, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc SO, Matrix.mul_assoc SO, Matrix.mul_assoc]
  rw [hdiff]
  refine (((hSO.mul hb1).mul hb2).smul _).mono (le_of_eq ?_)
  have hs4 : Real.sqrt (T / (4 * z₀)) = Real.sqrt T / (2 * Real.sqrt z₀) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsT : Real.sqrt (T : ℝ) ^ 2 = T := Real.sq_sqrt hT'.le
  have hsTp : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT'
  have hsz : 0 < Real.sqrt z₀ := Real.sqrt_pos.mpr hz₀
  rw [hs4, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T), abs_sub_comm z' z]
  generalize Real.sqrt (T : ℝ) = sT at hsT hsTp ⊢
  rw [← hsT]
  field_simp

end LimitsToLearning
