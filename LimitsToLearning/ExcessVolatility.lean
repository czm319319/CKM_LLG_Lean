import LimitsToLearning.Sample

/-!
# Proposition 4: parameter learning and excess volatility

Proves Proposition 4 (`paper_prop_excess`).

`S` is the `T × P` training signal matrix (row `τ` is `S_τ'`), `Ψ̂ = S'S/T`
(13), and the ridge estimate with shrinkage `λ = cz` is
`β̂_T(λ) = (λI + Ψ̂)⁻¹ S'y/T`. The LLG computed with the true second moment `Ψ` is
`𝓛̂ = T⁻¹ tr(Ψ Ψ̂ (λI + Ψ̂)⁻²)` ((28) with `Ψ̂_OOS` replaced by `Ψ`).

`T = 0` gives `Ψ̂ = 0`, `β̂ = 0` and `𝓛̂ = 0` (Lean's `x/0 = 0`); the statements are then
trivially true. For `λ > 0`, `λI + Ψ̂` is invertible because `Ψ̂` is positive semidefinite;
`Matrix.inv` is used.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Matrix

/-- Second-moment matrix `Ψ̂ = S'S/T` of the rows of a `T × P` signal matrix
(13). Applied to the evaluation signals it gives `Ψ̂_OOS = E_OOS[SS']`. -/
noncomputable def psiHat {T P : ℕ} (S : Matrix (Fin T) (Fin P) ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  (1 / (T : ℝ)) • (Sᵀ * S)

/-- Ridge resolvent `R = (λI + Ψ̂)⁻¹`. -/
noncomputable def ridgeResolvent {P : ℕ} (lam : ℝ) (Ψh : Matrix (Fin P) (Fin P) ℝ) :
    Matrix (Fin P) (Fin P) ℝ :=
  (lam • (1 : Matrix (Fin P) (Fin P) ℝ) + Ψh)⁻¹

/-- Ridge estimate `β̂_T(λ) = (λI + Ψ̂)⁻¹ S'y/T` (the paper takes `λ = cz`). -/
noncomputable def ridgeBeta {T P : ℕ} (S : Matrix (Fin T) (Fin P) ℝ) (y : Fin T → ℝ)
    (lam : ℝ) : Fin P → ℝ :=
  ridgeResolvent lam (psiHat S) *ᵥ ((1 / (T : ℝ)) • (Sᵀ *ᵥ y))

/-- LLG with the true second moment `Ψ`: `𝓛̂ = T⁻¹ tr(Ψ Ψ̂ (λI + Ψ̂)⁻²)`. -/
noncomputable def lhatTrue {T P : ℕ} (Ψ : Matrix (Fin P) (Fin P) ℝ)
    (S : Matrix (Fin T) (Fin P) ℝ) (lam : ℝ) : ℝ :=
  (1 / (T : ℝ)) * (Ψ * psiHat S * (ridgeResolvent lam (psiHat S) * ridgeResolvent lam (psiHat S))).trace

section Aux
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

/-- `v'Av = ∑_{i,j} v_i v_j A_ij`. -/
private lemma quadForm_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm A v = ∑ i, ∑ j, v i * v j * A i j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma memLp_dot {X : Ω → Fin n → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (u : Fin n → ℝ) : MemLp (fun ω => u ⬝ᵥ X ω) 2 μ := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun i _ => (hX i).const_mul (u i)

private lemma integral_dot [IsFiniteMeasure μ] {X : Ω → Fin n → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (h0 : ∀ i, ∫ ω, X ω i ∂μ = 0) (u : Fin n → ℝ) :
    ∫ ω, u ⬝ᵥ X ω ∂μ = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => ((hX i).integrable one_le_two).const_mul (u i)]
  simp [integral_const_mul, h0]

/-- `E[(u'X)(w'X)] = ∑_{i,j} u_i w_j E[X_i X_j]`. -/
private lemma integral_dot_mul_dot {X : Ω → Fin n → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i j, ∫ ω, X ω i * X ω j ∂μ = C i j) (u w : Fin n → ℝ) :
    ∫ ω, (u ⬝ᵥ X ω) * (w ⬝ᵥ X ω) ∂μ = ∑ i, ∑ j, u i * w j * C i j := by
  have hint : ∀ i j, Integrable (fun ω => u i * w j * (X ω i * X ω j)) μ :=
    fun i j => ((hX i).integrable_mul (hX j)).const_mul _
  have e : ∀ ω, (u ⬝ᵥ X ω) * (w ⬝ᵥ X ω) = ∑ i, ∑ j, u i * w j * (X ω i * X ω j) := by
    intro ω
    simp only [dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hC]

/-- `E[(u'X)²] = u'Cu` with `C = E[XX']`. -/
private lemma integral_sq_dot {X : Ω → Fin n → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i j, ∫ ω, X ω i * X ω j ∂μ = C i j) (u : Fin n → ℝ) :
    ∫ ω, (u ⬝ᵥ X ω) ^ 2 ∂μ = quadForm C u := by
  rw [quadForm_eq_sum, ← integral_dot_mul_dot hX C hC u u]
  simp only [sq]

/-- `E[(a + U)(b + V)] = ab + E[UV]` for centered square-integrable `U, V`. -/
private lemma integral_affine_mul [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hU : MemLp U 2 μ)
    (hV : MemLp V 2 μ) (hU0 : ∫ ω, U ω ∂μ = 0) (hV0 : ∫ ω, V ω ∂μ = 0) (a b : ℝ) :
    ∫ ω, (a + U ω) * (b + V ω) ∂μ = a * b + ∫ ω, U ω * V ω ∂μ := by
  have e : ∀ ω, (a + U ω) * (b + V ω) = (a * b + (a * V ω + b * U ω)) + U ω * V ω :=
    fun ω => by ring
  simp_rw [e]
  have iU : Integrable U μ := hU.integrable one_le_two
  have iV : Integrable V μ := hV.integrable one_le_two
  have i1 : Integrable (fun ω => a * V ω + b * U ω) μ := (iV.const_mul a).add (iU.const_mul b)
  have i2 : Integrable (fun ω => a * b + (a * V ω + b * U ω)) μ := (integrable_const _).add i1
  have i3 : Integrable (fun ω => U ω * V ω) μ := hU.integrable_mul hV
  rw [integral_add i2 i3, integral_add (integrable_const _) i1,
    integral_add (iV.const_mul a) (iU.const_mul b), integral_const_mul a V, integral_const_mul b U,
    hU0, hV0, integral_const]
  simp

end Aux

/-- Proposition 4, stated fiberwise (given the realized `S` and `β`).

Setting: `S` a fixed `T × P` matrix, `β` fixed, `c, z` real. The new signal `S_new` has
`E S_new = 0`, `E[S_new S_new'] = Ψ` (square integrable). The new shock `ε_new` has mean `0`,
variance `σ_ε²`, and is uncorrelated with `S_new`. The training innovations `ε ∈ ℝ^T` have
`E ε = 0`, `E εε' = σ_ε² I` (square integrable). Conclusions:
* (a) `Var[y_new | β] = β'Ψβ + σ_ε²`, with `y_new = β'S_new + ε_new`;
* (b) for every training sample `y`, `Var_{S_new}[Q_T(S_new) | S, y] = β̂'Ψβ̂`, with
  `Q_T(S_new) = β̂_T(cz)'S_new`;
* (c) for every `T`, `E_ε[β̂'Ψβ̂ | S, β] ≥ σ_ε² 𝓛̂`, with `y = Sβ + ε`.

Gaussianity of `ε`, of the prior and of `y` is not used, and `c = P/T` and
`z = σ_ε²/σ_β²` are not imposed. Positivity of `c` and `z` is not assumed: the proof uses only
`R' = R` and `RΨ̂ = Ψ̂R` for `R = (czI + Ψ̂)⁻¹`, which hold for every `c, z` (`Matrix.inv` is
`0` on singular matrices). For `cz > 0`, `R` is the true inverse.

The moments of the setting are taken given the realized `S` and `β`; uncorrelatedness of
`ε_new` and `S_new` means `E[S_new ε_new] = 0`. They follow from the paper's hypotheses that
`S_new` is independent of `(β, S, y)` with mean `0` and second moment `Ψ`, that `ε_new` is
independent of `(β, S_new, S, y)` with mean `0` and variance `σ_ε²`, and that
`y ~ N(Sβ, σ_ε² I)` given `S` and `β`. -/
theorem paper_prop_excess {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T P : ℕ}
    (S : Matrix (Fin T) (Fin P) ℝ) (β : Fin P → ℝ) (c z sig2 : ℝ)
    (Ψ : Matrix (Fin P) (Fin P) ℝ)
    (Snew : Ω → Fin P → ℝ) (epsNew : Ω → ℝ)
    (hS2 : ∀ i, MemLp (fun ω => Snew ω i) 2 μ)
    (hS0 : ∀ i, ∫ ω, Snew ω i ∂μ = 0)
    (hSΨ : ∀ i j, ∫ ω, Snew ω i * Snew ω j ∂μ = Ψ i j)
    (he2 : MemLp epsNew 2 μ)
    (he0 : ∫ ω, epsNew ω ∂μ = 0)
    (heV : ∫ ω, epsNew ω ^ 2 ∂μ = sig2)
    (hSe : ∀ i, ∫ ω, Snew ω i * epsNew ω ∂μ = 0)
    (eps : Ω → Fin T → ℝ)
    (hε2 : ∀ t, MemLp (fun ω => eps ω t) 2 μ)
    (hε0 : ∀ t, ∫ ω, eps ω t ∂μ = 0)
    (hεV : ∀ s t, ∫ ω, eps ω s * eps ω t ∂μ = if s = t then sig2 else 0) :
    variance (fun ω => β ⬝ᵥ Snew ω + epsNew ω) μ = quadForm Ψ β + sig2 ∧
    (∀ y : Fin T → ℝ, variance (fun ω => ridgeBeta S y (c * z) ⬝ᵥ Snew ω) μ
      = quadForm Ψ (ridgeBeta S y (c * z))) ∧
    sig2 * lhatTrue Ψ S (c * z)
      ≤ ∫ ω, quadForm Ψ (ridgeBeta S (S *ᵥ β + eps ω) (c * z)) ∂μ := by
  have hvar : ∀ v : Fin P → ℝ, variance (fun ω => v ⬝ᵥ Snew ω) μ = quadForm Ψ v := fun v => by
    rw [variance_of_integral_eq_zero (memLp_dot hS2 v).aestronglyMeasurable.aemeasurable
      (integral_dot hS2 hS0 v)]
    exact integral_sq_dot hS2 Ψ hSΨ v
  refine ⟨?_, fun y => hvar _, ?_⟩
  · -- (a)
    have hU := memLp_dot hS2 β
    have hUe : ∫ ω, (β ⬝ᵥ Snew ω) * epsNew ω ∂μ = 0 := by
      have e : ∀ ω, (β ⬝ᵥ Snew ω) * epsNew ω = ∑ i, β i * (Snew ω i * epsNew ω) := by
        intro ω
        simp only [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [e]
      rw [integral_finsetSum _ fun i _ => (show Integrable
        (fun ω => β i * (Snew ω i * epsNew ω)) μ from ((hS2 i).integrable_mul he2).const_mul _)]
      simp [integral_const_mul, hSe]
    have hX : MemLp (fun ω => β ⬝ᵥ Snew ω + epsNew ω) 2 μ := hU.add he2
    have i1 : Integrable (fun ω => (β ⬝ᵥ Snew ω) ^ 2) μ := hU.integrable_sq
    have i2 : Integrable (fun ω => 2 * ((β ⬝ᵥ Snew ω) * epsNew ω)) μ :=
      (hU.integrable_mul he2).const_mul 2
    have i12 : Integrable (fun ω => (β ⬝ᵥ Snew ω) ^ 2 + 2 * ((β ⬝ᵥ Snew ω) * epsNew ω)) μ :=
      i1.add i2
    have i3 : Integrable (fun ω => epsNew ω ^ 2) μ := he2.integrable_sq
    have iU : Integrable (fun ω => β ⬝ᵥ Snew ω) μ := hU.integrable one_le_two
    have ie : Integrable epsNew μ := he2.integrable one_le_two
    rw [variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable
      (by rw [integral_add iU ie, integral_dot hS2 hS0, he0, add_zero])]
    have e : ∀ ω, (β ⬝ᵥ Snew ω + epsNew ω) ^ 2
        = (β ⬝ᵥ Snew ω) ^ 2 + 2 * ((β ⬝ᵥ Snew ω) * epsNew ω) + epsNew ω ^ 2 :=
      fun ω => by ring
    simp_rw [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hUe, heV,
      integral_sq_dot hS2 Ψ hSΨ β]
    ring
  · -- (c): `β̂ = b + G ε` with `b = G S β`, `G = T⁻¹ R S'`
    set R := ridgeResolvent (c * z) (psiHat S) with hR
    set G : Matrix (Fin P) (Fin T) ℝ := (1 / (T : ℝ)) • (R * Sᵀ) with hG
    set b : Fin P → ℝ := G *ᵥ (S *ᵥ β) with hb
    have hlin : ∀ y, ridgeBeta S y (c * z) = G *ᵥ y := fun y => by
      rw [ridgeBeta, ← hR, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hG, Matrix.smul_mulVec]
    have hy : ∀ ω, ridgeBeta S (S *ᵥ β + eps ω) (c * z) = fun i => b i + G i ⬝ᵥ eps ω := by
      intro ω
      rw [hlin, Matrix.mulVec_add]
      rfl
    -- `E_ε[β̂'Ψβ̂] = b'Ψb + σ² ∑_{i,j} (GG')_ij Ψ_ij`
    have hmem : ∀ i, MemLp (fun ω => b i + G i ⬝ᵥ eps ω) 2 μ :=
      fun i => (memLp_const (b i)).add (memLp_dot hε2 (G i))
    have hint : ∀ i j, Integrable
        (fun ω => (b i + G i ⬝ᵥ eps ω) * (b j + G j ⬝ᵥ eps ω) * Ψ i j) μ :=
      fun i j => ((hmem i).integrable_mul (hmem j)).mul_const _
    have hE : ∫ ω, quadForm Ψ (ridgeBeta S (S *ᵥ β + eps ω) (c * z)) ∂μ
        = ∑ i, ∑ j, (b i * b j + sig2 * ∑ s, G i s * G j s) * Ψ i j := by
      simp_rw [hy, quadForm_eq_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, integral_affine_mul (memLp_dot hε2 (G i)) (memLp_dot hε2 (G j))
        (integral_dot hε2 hε0 _) (integral_dot hε2 hε0 _),
        integral_dot_mul_dot hε2 (fun s t => if s = t then sig2 else 0) hεV]
      congr 2
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    -- `GG' = T⁻¹ Ψ̂ R²`, using `R' = R` and `RΨ̂ = Ψ̂R`
    have hΨt : (psiHat S)ᵀ = psiHat S := by
      simp [psiHat, Matrix.transpose_smul, Matrix.transpose_mul]
    have hRt : Rᵀ = R := by
      rw [hR, ridgeResolvent, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one, hΨt]
    have hcomm : R * psiHat S = psiHat S * R := by
      set A := (c * z) • (1 : Matrix (Fin P) (Fin P) ℝ) + psiHat S with hA
      have hRA : R * A = A * R := by
        rw [hR, ridgeResolvent, ← hA]
        by_cases h : IsUnit A.det
        · rw [Matrix.nonsing_inv_mul A h, Matrix.mul_nonsing_inv A h]
        · rw [Matrix.nonsing_inv_apply_not_isUnit A h, zero_mul, mul_zero]
      have hP : psiHat S = A - (c * z) • (1 : Matrix (Fin P) (Fin P) ℝ) := by
        rw [hA, add_sub_cancel_left]
      rw [hP, Matrix.mul_sub, Matrix.sub_mul, hRA, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hGG : G * Gᵀ = (1 / (T : ℝ)) • (psiHat S * (R * R)) := by
      have h2 : psiHat S * (R * R) = (1 / (T : ℝ)) • (R * (Sᵀ * S) * R) := by
        rw [← Matrix.mul_assoc, ← hcomm, psiHat, Matrix.mul_smul, Matrix.smul_mul]
      rw [h2, hG, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hRt,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      simp only [Matrix.mul_assoc]
    have hLt : lhatTrue Ψ S (c * z) = ∑ i, ∑ j, (∑ s, G i s * G j s) * Ψ i j := by
      have h1 : lhatTrue Ψ S (c * z) = (Ψ * (G * Gᵀ)).trace := by
        rw [hGG, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, lhatTrue, ← hR,
          Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hb0 : 0 ≤ quadForm Ψ b := by
      rw [← integral_sq_dot hS2 Ψ hSΨ b]
      exact integral_nonneg fun ω => sq_nonneg _
    have hsplit : ∑ i, ∑ j, (b i * b j + sig2 * ∑ s, G i s * G j s) * Ψ i j
        = quadForm Ψ b + sig2 * ∑ i, ∑ j, (∑ s, G i s * G j s) * Ψ i j := by
      rw [quadForm_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hE, hsplit, hLt]
    linarith

end LimitsToLearning
