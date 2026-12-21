import LimitsToLearning.MatrixBounds

/-!
# Causal convolutions and the Ky Fan step

Matrix facts used in the proofs of Theorems G.2 and G.3 and of Propositions G.2 and G.3.

* `causalConv θ a r c` is the `r × c` matrix of a causal convolution with lag coefficients
  `θ : ℕ → ℝ` and row offset `a`: entry `(t, s)` is `θ_{a+t−1−s}` if `s < a + t`, else `0`.
  With innovations `ε_{s+1}` in column `s`, row `t` is `∑_{j} θ_j ε_{a+t−j}`, the response at
  date `a + t` to past innovations. For one feedback coordinate `i` of the low-rank feedback
  (G.3): the training block is `𝚯^{(i)} = causalConv (Θ·ᵢ) 0 T T`, the evaluation block on
  training innovations is `𝚯_O^{(i)} = causalConv (Θ·ᵢ) T m T`, and the evaluation block on
  evaluation innovations is `𝚯_OO^{(i)} = causalConv (Θ·ᵢ) 0 m m`.
* `IsTopEigenframe Ω U`: the columns of `U` are orthonormal eigenvectors of `Ω` for its `J`
  largest eigenvalues (`U_J` of Theorem G.3), stated without enumerating eigenvalues: `ΩU = UΛ`
  with `Λ = diag(λ)`, and every vector orthogonal to the columns of `U` has Rayleigh quotient
  at most every `λᵢ`.
* `kyFan_tail_le`: the Ky Fan inequality ("≤" direction only) in frame form, used in the proof
  of Theorem G.3.
-/

namespace LimitsToLearning

open Matrix

/-- Causal convolution matrix: entry `(t, s)` is `θ (a + t − 1 − s)` if `s < a + t`, else `0`. -/
def causalConv (θ : ℕ → ℝ) (a r c : ℕ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun t s => if (s : ℕ) < a + (t : ℕ) then θ (a + (t : ℕ) - 1 - (s : ℕ)) else 0

/-- `U` (`P × J`) has orthonormal columns that span a top-`J` eigenspace of the symmetric
matrix `Ω`: `U'U = I`, `ΩU = U diag(λ)`, and `v'Ωv ≤ λᵢ v'v` for every `i` and every `v` with
`U'v = 0`. For symmetric `Ω` this says that `λ₁, …, λ_J` are eigenvalues of `Ω` and every other
eigenvalue (counted with multiplicity) is at most `minᵢ λᵢ`. -/
def IsTopEigenframe {P J : ℕ} (Om : Matrix (Fin P) (Fin P) ℝ) (U : Matrix (Fin P) (Fin J) ℝ) :
    Prop :=
  Uᵀ * U = 1 ∧ ∃ lam : Fin J → ℝ, Om * U = U * Matrix.diagonal lam ∧
    ∀ (i : Fin J) (v : Fin P → ℝ), Uᵀ *ᵥ v = 0 → v ⬝ᵥ (Om *ᵥ v) ≤ lam i * (v ⬝ᵥ v)

/-! ### Helpers -/

section ConvHelpers

/-- **Schur test**: if every row of `M` has absolute sum `≤ R` and every column has absolute
sum `≤ C`, then `‖Mv‖² ≤ R C ‖v‖²`. -/
theorem mulVec_dot_le_schur {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) {R C : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ t, ∑ s, |M t s| ≤ R) (hC : ∀ s, ∑ t, |M t s| ≤ C) (v : Fin c → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ R * C * (v ⬝ᵥ v) := by
  have hrow : ∀ t, (M *ᵥ v) t ^ 2 ≤ R * ∑ s, |M t s| * v s ^ 2 := by
    intro t
    have h1 : |(M *ᵥ v) t| ≤ ∑ s, |M t s| * |v s| := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    have h2 : (∑ s, |M t s| * |v s|) ^ 2 ≤ (∑ s, |M t s|) * ∑ s, |M t s| * v s ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => √|M t s|)
        (fun s => √|M t s| * |v s|)
      have e1 : ∀ s, √|M t s| * (√|M t s| * |v s|) = |M t s| * |v s| := fun s => by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ s, √|M t s| ^ 2 = |M t s| := fun s => Real.sq_sqrt (abs_nonneg _)
      have e3 : ∀ s, (√|M t s| * |v s|) ^ 2 = |M t s| * v s ^ 2 := fun s => by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      simp only [e1, e2, e3] at h
      exact h
    have h3 : 0 ≤ ∑ s, |M t s| * v s ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (M *ᵥ v) t ^ 2 = |(M *ᵥ v) t| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ s, |M t s| * |v s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ R * ∑ s, |M t s| * v s ^ 2 := mul_le_mul_of_nonneg_right (hR t) h3
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ t, (M *ᵥ v) t ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ t, R * ∑ s, |M t s| * v s ^ 2 := Finset.sum_le_sum fun t _ => hrow t
    _ = R * ∑ s, v s ^ 2 * ∑ t, |M t s| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ R * ∑ s, v s ^ 2 * C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hC s) (sq_nonneg _)) hR0
    _ = R * C * (v ⬝ᵥ v) := by
        rw [← Finset.sum_mul, dotProduct]
        simp only [sq]
        ring

/-- Row sums of a causal convolution: row `t` meets each lag `k < a + r` at most once. -/
private lemma conv_row_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (a r c : ℕ) (t : Fin r) :
    ∑ s : Fin c, (if (s : ℕ) < a + (t : ℕ) then g (a + (t : ℕ) - 1 - (s : ℕ)) else 0)
      ≤ ∑ k ∈ Finset.range (a + r), g k := by
  have ht := t.isLt
  rw [← Finset.sum_filter, ← Finset.sum_image (g := fun s : Fin c => a + (t : ℕ) - 1 - (s : ℕ))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    simp only [Finset.mem_range]
    omega
  · intro s hs s' hs' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
    simp only at h
    exact Fin.ext (by omega)

/-- Column sums of a causal convolution: column `s` meets each lag `k < a + r` at most once. -/
private lemma conv_col_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (a r c : ℕ) (s : Fin c) :
    ∑ t : Fin r, (if (s : ℕ) < a + (t : ℕ) then g (a + (t : ℕ) - 1 - (s : ℕ)) else 0)
      ≤ ∑ k ∈ Finset.range (a + r), g k := by
  rw [← Finset.sum_filter, ← Finset.sum_image (g := fun t : Fin r => a + (t : ℕ) - 1 - (s : ℕ))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    have := t.isLt
    simp only [Finset.mem_range]
    omega
  · intro t ht t' ht' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
    simp only at h
    exact Fin.ext (by omega)

private lemma causalConv_apply_eq (θ : ℕ → ℝ) (a r c : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (t : Fin r) (s : Fin c) :
    f (causalConv θ a r c t s)
      = if (s : ℕ) < a + (t : ℕ) then f (θ (a + (t : ℕ) - 1 - (s : ℕ))) else 0 := by
  simp only [causalConv, Matrix.of_apply]
  split_ifs <;> simp [hf]

/-- `(X'MX)_kk = x_k'Mx_k` for the column `x_k` of `X`. -/
private lemma diag_quad {P n : ℕ} (X : Matrix (Fin P) (Fin n) ℝ) (M : Matrix (Fin P) (Fin P) ℝ)
    (k : Fin n) : (Xᵀ * M * X) k k = (fun p => X p k) ⬝ᵥ (M *ᵥ fun p => X p k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `X'X = I` gives `‖X‖ ≤ 1`. -/
theorem opBound_orthonormal {P n : ℕ} {X : Matrix (Fin P) (Fin n) ℝ} (hX : Xᵀ * X = 1) :
    OpBound X 1 := by
  refine OpBound.of_sq zero_le_one fun v => ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  simp

end ConvHelpers

/-- Schur test / Young's inequality for causal convolutions: every row and every column of
`causalConv θ a r c` contains each lag `k < a + r` at most once, so
`‖causalConv θ a r c‖_op ≤ ∑_{k < a+r} |θ_k|`.
Used for `‖𝚯^{(i)}‖_op ≤ ∑_j |Θ_{j,i}|` in the proof of Theorem G.2 and for `𝚯_OO` in the proofs
of Propositions G.2 and G.3. -/
theorem causalConv_opBound (θ : ℕ → ℝ) (a r c : ℕ) :
    OpBound (causalConv θ a r c) (∑ k ∈ Finset.range (a + r), |θ k|) := by
  have hB : 0 ≤ ∑ k ∈ Finset.range (a + r), |θ k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have habs := causalConv_apply_eq θ a r c (fun x => |x|) abs_zero
  refine OpBound.of_sq hB fun v => ?_
  rw [sq]
  refine mulVec_dot_le_schur _ hB (fun t => ?_) (fun s => ?_) v
  · simp_rw [habs]; exact conv_row_le _ (fun _ => abs_nonneg _) a r c t
  · simp_rw [habs]; exact conv_col_le _ (fun _ => abs_nonneg _) a r c s

/-- Each row of `causalConv θ a r c` contains each lag at most once:
`‖causalConv θ a r c‖_F² ≤ r ∑_{k < a+r} θ_k²` (training block: `‖𝚯‖_F² ≤ T θ₂²`).
Used in the proofs of Theorems G.2 and G.3 and of Propositions G.2 and G.3. -/
theorem causalConv_frob_sq_le (θ : ℕ → ℝ) (a r c : ℕ) :
    frob (causalConv θ a r c) ^ 2 ≤ r * ∑ k ∈ Finset.range (a + r), θ k ^ 2 := by
  have hsq := causalConv_apply_eq θ a r c (fun x => x ^ 2) (by norm_num)
  rw [frob, Real.sq_sqrt (by positivity)]
  simp_rw [hsq]
  calc _ ≤ ∑ _t : Fin r, ∑ k ∈ Finset.range (a + r), θ k ^ 2 :=
        Finset.sum_le_sum fun t _ => conv_row_le (fun k => θ k ^ 2) (fun _ => sq_nonneg _) a r c t
    _ = r * ∑ k ∈ Finset.range (a + r), θ k ^ 2 := by simp

/-- The evaluation-on-training block (`a = c`): lag `k` occurs at most `k + 1` times, so
`‖causalConv θ c r c‖_F² ≤ ∑_{k < c+r} (1 + k) θ_k²` (`‖𝚯_O‖_F² ≤ ∑(1+k)‖Θ_k‖²`).
Used in the proofs of Theorems G.2 and G.3 and of Propositions G.2 and G.3 (there
`∑ᵢ ‖𝚯_O^{(i)}‖_F² ≤ φ̄²`). -/
theorem causalConv_frob_sq_le_lag (θ : ℕ → ℝ) (c r : ℕ) :
    frob (causalConv θ c r c) ^ 2 ≤ ∑ k ∈ Finset.range (c + r), ((k : ℝ) + 1) * θ k ^ 2 := by
  have hsq := causalConv_apply_eq θ c r c (fun x => x ^ 2) (by norm_num)
  rw [frob, Real.sq_sqrt (by positivity)]
  simp_rw [hsq]
  have hif : ∀ (t : Fin r) (s : Fin c),
      (if (s : ℕ) < c + (t : ℕ) then θ (c + (t : ℕ) - 1 - (s : ℕ)) ^ 2 else 0)
        = θ (c + (t : ℕ) - 1 - (s : ℕ)) ^ 2 := fun t s => by
    have := s.isLt
    split_ifs with h
    · rfl
    · exfalso; omega
  simp_rw [hif]
  rw [← Finset.sum_product' (f := fun (t : Fin r) (s : Fin c) => θ (c + (t : ℕ) - 1 - (s : ℕ)) ^ 2),
    Finset.univ_product_univ]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (c + r))
    (g := fun p : Fin r × Fin c => c + (p.1 : ℕ) - 1 - (p.2 : ℕ))
    (fun p _ => by have := p.1.isLt; simp only [Finset.mem_range]; omega)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => θ k ^ 2)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hcard : (Finset.univ.filter fun p : Fin r × Fin c => c + (p.1 : ℕ) - 1 - (p.2 : ℕ) = k).card
      ≤ (Finset.range (k + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 : ℕ)) ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      have := p.2.isLt
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro p hp p' hp' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
      simp only at h
      have := p.2.isLt; have := p'.2.isLt
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  rw [Finset.card_range] at hcard
  exact_mod_cast hcard

/-- **Ky Fan, "≤" direction, frame form**: for a positive
semidefinite `Ω`, a top-`J` eigenframe `U` and any orthonormal frame `V` with `K ≤ J` columns,
`tr((I − UU')Ω) ≤ tr((I − VV')Ω)`. With `tr((I − UU')Ω) = ∑_{i>J} λᵢ = τ_J²` this is
`τ_J² = min_{rank Π ≤ J} tr((I − Π)Ω)` in the direction used by the proof of Theorem G.3.
Used by `paper_thm_general_feedback_tau` and `thm_general_feedback_tau_of_bounded_ratio`
(`τ_J² ≤ ∑_{j≥J} ‖φ_j‖²` with `V` a frame of `span(φ_0, …, φ_{J−1})`). -/
theorem kyFan_tail_le {P J K : ℕ} (Om : Matrix (Fin P) (Fin P) ℝ) (hOm : Om.PosSemidef)
    (U : Matrix (Fin P) (Fin J) ℝ) (hU : IsTopEigenframe Om U)
    (V : Matrix (Fin P) (Fin K) ℝ) (hV : Vᵀ * V = 1) (hK : K ≤ J) :
    ((1 - U * Uᵀ) * Om).trace ≤ ((1 - V * Vᵀ) * Om).trace := by
  obtain ⟨hUU, lam, hOmU, hperp⟩ := hU
  have hsym : Omᵀ = Om := by
    have h := hOm.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUtOm : Uᵀ * Om = Matrix.diagonal lam * Uᵀ := by
    rw [← hsym, ← Matrix.transpose_mul, hOmU, Matrix.transpose_mul, Matrix.diagonal_transpose]
  -- reduce to `tr(V'ΩV) ≤ tr(U'ΩU)`
  have hred : ∀ {n : ℕ} (X : Matrix (Fin P) (Fin n) ℝ),
      ((1 - X * Xᵀ) * Om).trace = Om.trace - (Xᵀ * Om * X).trace := by
    intro n X
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc,
      Matrix.trace_mul_comm X, Matrix.mul_assoc]
  rw [hred U, hred V]
  suffices h : (Vᵀ * Om * V).trace ≤ (Uᵀ * Om * U).trace by linarith
  have hUOU : Uᵀ * Om * U = Matrix.diagonal lam := by
    rw [hUtOm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [hUOU, Matrix.trace_diagonal]
  have hquad : ∀ x : Fin P → ℝ, 0 ≤ x ⬝ᵥ (Om *ᵥ x) := fun x => by
    simpa using hOm.dotProduct_mulVec_nonneg x
  have hlam : ∀ i, 0 ≤ lam i := fun i => by
    have h := diag_quad U Om i
    rw [hUOU, Matrix.diagonal_apply_eq] at h
    rw [h]; exact hquad _
  -- decomposition `V = UA + W` with `U'W = 0`
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin J) (Fin K) ℝ, A = Uᵀ * V := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin P) (Fin K) ℝ, W = V - U * A := ⟨_, rfl⟩
  have hUW : Uᵀ * W = 0 := by
    rw [hW, Matrix.mul_sub, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hA, sub_self]
  have hWU : Wᵀ * U = 0 := by
    have h := congrArg Matrix.transpose hUW
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  have hVA : Vᵀ * U = Aᵀ := by rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hVdec : V = U * A + W := by rw [hW]; abel
  have hUU' : ∀ {n : ℕ} (X : Matrix (Fin J) (Fin n) ℝ), Uᵀ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hOmU' : ∀ {n : ℕ} (X : Matrix (Fin J) (Fin n) ℝ),
      Om * (U * X) = U * (Matrix.diagonal lam * X) := fun X => by
    rw [← Matrix.mul_assoc, hOmU, Matrix.mul_assoc]
  have hUtOm' : ∀ {n : ℕ} (X : Matrix (Fin P) (Fin n) ℝ),
      Uᵀ * (Om * X) = Matrix.diagonal lam * (Uᵀ * X) := fun X => by
    rw [← Matrix.mul_assoc, hUtOm, Matrix.mul_assoc]
  have hWU' : ∀ {n : ℕ} (X : Matrix (Fin J) (Fin n) ℝ), Wᵀ * (U * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hWU, Matrix.zero_mul]
  have hVA' : ∀ {n : ℕ} (X : Matrix (Fin J) (Fin n) ℝ), Vᵀ * (U * X) = Aᵀ * X := fun X => by
    rw [← Matrix.mul_assoc, hVA]
  have hexp : Vᵀ * Om * V = Aᵀ * Matrix.diagonal lam * A + Wᵀ * Om * W := by
    rw [hVdec]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, hOmU', hUU', hUtOm', hUW, hWU', Matrix.mul_zero, add_zero, zero_add]
  have hWW : Wᵀ * W = 1 - Aᵀ * A := by
    rw [hW]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hV, hVA', hUU', ← hA]
    abel
  have hWcol : ∀ k, Uᵀ *ᵥ (fun p => W p k) = 0 := fun k => by
    funext i
    have := congrFun (congrFun hUW i) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have : (Vᵀ * Om * V).trace = 0 := by simp [Matrix.trace]
    rw [this]
    exact Finset.sum_nonneg fun i _ => hlam i
  have hJ : 0 < J := lt_of_lt_of_le hKpos hK
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' hne lam
  have hμle : ∀ i, lam i0 ≤ lam i := fun i => by
    rw [← hi0]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hμ0 : 0 ≤ lam i0 := hlam i0
  have hWpart : (Wᵀ * Om * W).trace ≤ lam i0 * (Wᵀ * W).trace := by
    rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Matrix.diag_apply]
    rw [diag_quad W Om k]
    have hk : (Wᵀ * W) k k = (fun p => W p k) ⬝ᵥ (fun p => W p k) := by
      simp [Matrix.mul_apply, dotProduct]
    rw [hk]
    exact hperp i0 _ (hWcol k)
  have hApart : (Aᵀ * Matrix.diagonal lam * A).trace = ∑ i, lam i * ∑ k, A i k ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hAA : (Aᵀ * A).trace = ∑ i, ∑ k, A i k ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hc : ∀ i, ∑ k, A i k ^ 2 ≤ 1 := by
    intro i
    have hVt : OpBound Vᵀ 1 := (opBound_orthonormal hV).transpose
    have h1 := hVt.sq_le (fun p => U p i)
    have hu : (fun p => U p i) ⬝ᵥ (fun p => U p i) = 1 := by
      have := congrFun (congrFun hUU i) i
      simpa [Matrix.mul_apply, dotProduct] using this
    have h2 : ∑ k, A i k ^ 2 = (Vᵀ *ᵥ fun p => U p i) ⬝ᵥ (Vᵀ *ᵥ fun p => U p i) := by
      rw [hA]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, sq, mul_comm]
    rw [h2]
    rw [hu] at h1
    simpa using h1
  have hWtr : (Wᵀ * W).trace = K - ∑ i, ∑ k, A i k ^ 2 := by
    rw [hWW, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hAA]
  rw [hWtr, mul_sub] at hWpart
  have hsum : ∑ i, (lam i - lam i0) * ∑ k, A i k ^ 2 ≤ ∑ i, (lam i - lam i0) :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sub_nonneg.2 (hμle i)) (hc i)
  have e1 : ∑ i, (lam i - lam i0) * ∑ k, A i k ^ 2
      = ∑ i, lam i * ∑ k, A i k ^ 2 - lam i0 * ∑ i, ∑ k, A i k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (lam i - lam i0) = ∑ i, lam i - lam i0 * J := by
    rw [Finset.sum_sub_distrib]; simp [mul_comm]
  have hKJ : lam i0 * K ≤ lam i0 * J := mul_le_mul_of_nonneg_left (by exact_mod_cast hK) hμ0
  rw [hexp, Matrix.trace_add, hApart]
  linarith

end LimitsToLearning
