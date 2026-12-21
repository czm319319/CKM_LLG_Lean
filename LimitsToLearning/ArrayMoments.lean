import Mathlib

/-!
# Conditional mean and variance of one martingale-difference-array step

For one step `Δ = b u + d (u² − 1)` of a linear-plus-quadratic martingale-difference array,
with `b` and `d` measurable w.r.t. a sub-σ-algebra `m`, `b, u ∈ L⁴`, `d` bounded, and the
conditional moments of `u` given `m` equal to those of a standard normal up to order four
(`0, 1, 0, 3`), we show

* `Δ²` is integrable,
* `E[Δ | m] = 0`,
* `E[Δ² | m] = b² + 2 d²`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Elementary pointwise bounds -/

lemma abs_le_one_add_pow_four (x : ℝ) : |x| ≤ 1 + x ^ 4 :=
  abs_le.mpr ⟨by nlinarith [sq_nonneg (x ^ 2 - 1 / 2), sq_nonneg (x + 1 / 2)],
    by nlinarith [sq_nonneg (x ^ 2 - 1 / 2), sq_nonneg (x - 1 / 2)]⟩

lemma abs_sq_le_one_add_pow_four (x : ℝ) : |x ^ 2| ≤ 1 + x ^ 4 := by
  rw [abs_of_nonneg (sq_nonneg x)]
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]

lemma abs_pow_three_le_one_add_pow_four (x : ℝ) : |x ^ 3| ≤ 1 + x ^ 4 :=
  abs_le.mpr
    ⟨by nlinarith [mul_nonneg (sq_nonneg (x + 1)) (sq_nonneg x),
        mul_nonneg (sq_nonneg (x + 1)) (sq_nonneg (x - 1)), sq_nonneg (x ^ 2)],
      by nlinarith [mul_nonneg (sq_nonneg (x - 1)) (sq_nonneg x),
        mul_nonneg (sq_nonneg (x - 1)) (sq_nonneg (x + 1)), sq_nonneg (x ^ 2)]⟩

lemma abs_mul_le_one_add_pow_four (x y : ℝ) : |x * y| ≤ 1 + x ^ 4 + y ^ 4 :=
  abs_le.mpr
    ⟨by nlinarith [sq_nonneg (x + y), sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)],
      by nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]⟩

lemma abs_sq_mul_sq_le_pow_four (x y : ℝ) : |x ^ 2 * y ^ 2| ≤ x ^ 4 + y ^ 4 := by
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

lemma abs_mul_pow_three_le_pow_four (x y : ℝ) : |x * y ^ 3| ≤ x ^ 4 + y ^ 4 :=
  abs_le.mpr
    ⟨by nlinarith [mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y)),
        mul_nonneg (sq_nonneg (x + y)) (sq_nonneg y), sq_nonneg (x ^ 2)],
      by nlinarith [mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)),
        mul_nonneg (sq_nonneg (x - y)) (sq_nonneg y), sq_nonneg (x ^ 2)]⟩

/-! ### Integrability helpers -/

lemma integrable_of_abs_le {f g : Ω → ℝ} (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ ω, |f ω| ≤ g ω) : Integrable f μ :=
  hg.mono' hf (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)

lemma integrable_pow_four_of_memLp {u : Ω → ℝ} (hu : MemLp u 4 μ) :
    Integrable (fun ω => u ω ^ 4) μ := by
  have h : MemLp u ((4 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast hu
  refine (h.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact Even.pow_abs ⟨2, by norm_num⟩ (u ω)

/-! ### Main result -/

variable [IsProbabilityMeasure μ]

/-- Conditional mean and variance of one step `Δ = b u + d (u² − 1)` of a linear-plus-quadratic
martingale-difference array: `E[Δ | m] = 0` and `E[Δ² | m] = b² + 2 d²`. -/
theorem condExp_step_eq_zero_and_sq (hm : m ≤ mΩ) {u b d : Ω → ℝ}
    (hu : MemLp u 4 μ) (hb : MemLp b 4 μ) (hbm : StronglyMeasurable[m] b)
    (hdm : StronglyMeasurable[m] d) {C : ℝ} (hd : ∀ ω, |d ω| ≤ C)
    (h1 : μ[u | m] =ᵐ[μ] 0) (h2 : μ[fun ω => u ω ^ 2 | m] =ᵐ[μ] 1)
    (h3 : μ[fun ω => u ω ^ 3 | m] =ᵐ[μ] 0) (h4 : μ[fun ω => u ω ^ 4 | m] =ᵐ[μ] 3) :
    Integrable (fun ω => (b ω * u ω + d ω * (u ω ^ 2 - 1)) ^ 2) μ ∧
    μ[fun ω => b ω * u ω + d ω * (u ω ^ 2 - 1) | m] =ᵐ[μ] 0 ∧
    μ[fun ω => (b ω * u ω + d ω * (u ω ^ 2 - 1)) ^ 2 | m] =ᵐ[μ]
      fun ω => b ω ^ 2 + 2 * d ω ^ 2 := by
  -- measurability
  have hua : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
  have hba : AEStronglyMeasurable b μ := hb.aestronglyMeasurable
  have hda : AEStronglyMeasurable d μ := (hdm.mono hm).aestronglyMeasurable
  -- integrability of the monomials
  have iu4 : Integrable (fun ω => u ω ^ 4) μ := integrable_pow_four_of_memLp hu
  have ib4 : Integrable (fun ω => b ω ^ 4) μ := integrable_pow_four_of_memLp hb
  have i1u4 : Integrable (fun ω => 1 + u ω ^ 4) μ := (integrable_const 1).add iu4
  have i1bu4 : Integrable (fun ω => 1 + b ω ^ 4 + u ω ^ 4) μ :=
    ((integrable_const 1).add ib4).add iu4
  have ibu4 : Integrable (fun ω => b ω ^ 4 + u ω ^ 4) μ := ib4.add iu4
  have iu : Integrable u μ :=
    integrable_of_abs_le i1u4 hua fun ω => abs_le_one_add_pow_four (u ω)
  have iu2 : Integrable (fun ω => u ω ^ 2) μ :=
    integrable_of_abs_le i1u4 (hua.pow 2) fun ω => abs_sq_le_one_add_pow_four (u ω)
  have iu3 : Integrable (fun ω => u ω ^ 3) μ :=
    integrable_of_abs_le i1u4 (hua.pow 3) fun ω => abs_pow_three_le_one_add_pow_four (u ω)
  have ibu : Integrable (fun ω => b ω * u ω) μ :=
    integrable_of_abs_le i1bu4 (hba.mul hua) fun ω => abs_mul_le_one_add_pow_four (b ω) (u ω)
  have ib2u2 : Integrable (fun ω => b ω ^ 2 * u ω ^ 2) μ :=
    integrable_of_abs_le ibu4 ((hba.pow 2).mul (hua.pow 2))
      fun ω => abs_sq_mul_sq_le_pow_four (b ω) (u ω)
  have ibu3 : Integrable (fun ω => b ω * u ω ^ 3) μ :=
    integrable_of_abs_le ibu4 (hba.mul (hua.pow 3))
      fun ω => abs_mul_pow_three_le_pow_four (b ω) (u ω)
  -- bounds on `d`
  have hdC : ∀ᵐ ω ∂μ, ‖d ω‖ ≤ C :=
    Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hd ω
  have hd2C : ∀ᵐ ω ∂μ, ‖d ω ^ 2‖ ≤ C ^ 2 :=
    Eventually.of_forall fun ω => by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd ω) 2
  -- integrability of the building blocks
  have iA : Integrable (fun ω => u ω ^ 2 - 1) μ := iu2.sub (integrable_const 1)
  have iB : Integrable (fun ω => u ω ^ 3 - u ω) μ := iu3.sub iu
  have i2u2 : Integrable (fun ω => 2 * u ω ^ 2) μ := iu2.const_mul 2
  have i42 : Integrable (fun ω => u ω ^ 4 - 2 * u ω ^ 2) μ := iu4.sub i2u2
  have iD : Integrable (fun ω => u ω ^ 4 - 2 * u ω ^ 2 + 1) μ := i42.add (integrable_const 1)
  have idA : Integrable (fun ω => d ω * (u ω ^ 2 - 1)) μ := iA.bdd_mul hda hdC
  have ibB : Integrable (fun ω => b ω * (u ω ^ 3 - u ω)) μ :=
    (ibu3.sub ibu).congr (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
  have i2bdB : Integrable (fun ω => 2 * b ω * d ω * (u ω ^ 3 - u ω)) μ :=
    ((ibB.bdd_mul hda hdC).const_mul 2).congr (Eventually.of_forall fun ω => by ring)
  have id2D : Integrable (fun ω => d ω ^ 2 * (u ω ^ 4 - 2 * u ω ^ 2 + 1)) μ :=
    iD.bdd_mul (hda.pow 2) hd2C
  have iT12 : Integrable
      (fun ω => b ω ^ 2 * u ω ^ 2 + 2 * b ω * d ω * (u ω ^ 3 - u ω)) μ := ib2u2.add i2bdB
  -- expansion of `Δ²`
  have hexp : (fun ω => (b ω * u ω + d ω * (u ω ^ 2 - 1)) ^ 2) =
      fun ω => b ω ^ 2 * u ω ^ 2 + 2 * b ω * d ω * (u ω ^ 3 - u ω) +
        d ω ^ 2 * (u ω ^ 4 - 2 * u ω ^ 2 + 1) := by
    funext ω; ring
  -- conditional expectations of the polynomials in `u`
  have hA : μ[fun ω => u ω ^ 2 - 1 | m] =ᵐ[μ] 0 := by
    have e : μ[fun ω => u ω ^ 2 - 1 | m] =ᵐ[μ]
        fun ω => μ[fun ω => u ω ^ 2 | m] ω - μ[fun _ => (1 : ℝ) | m] ω :=
      condExp_sub iu2 (integrable_const (1 : ℝ)) m
    rw [condExp_const hm] at e
    filter_upwards [e, h2] with ω he h2'
    rw [he, h2']
    simp
  have hB : μ[fun ω => u ω ^ 3 - u ω | m] =ᵐ[μ] 0 := by
    have e : μ[fun ω => u ω ^ 3 - u ω | m] =ᵐ[μ]
        fun ω => μ[fun ω => u ω ^ 3 | m] ω - μ[u | m] ω :=
      condExp_sub iu3 iu m
    filter_upwards [e, h3, h1] with ω he h3' h1'
    rw [he, h3', h1']
    simp
  have hD : μ[fun ω => u ω ^ 4 - 2 * u ω ^ 2 + 1 | m] =ᵐ[μ] fun _ => (2 : ℝ) := by
    have e1 : μ[fun ω => u ω ^ 4 - 2 * u ω ^ 2 + 1 | m] =ᵐ[μ]
        fun ω => μ[fun ω => u ω ^ 4 - 2 * u ω ^ 2 | m] ω + μ[fun _ => (1 : ℝ) | m] ω :=
      condExp_add i42 (integrable_const (1 : ℝ)) m
    have e2 : μ[fun ω => u ω ^ 4 - 2 * u ω ^ 2 | m] =ᵐ[μ]
        fun ω => μ[fun ω => u ω ^ 4 | m] ω - μ[fun ω => 2 * u ω ^ 2 | m] ω :=
      condExp_sub iu4 i2u2 m
    have e3 : μ[fun ω => 2 * u ω ^ 2 | m] =ᵐ[μ] fun ω => 2 * μ[fun ω => u ω ^ 2 | m] ω :=
      condExp_smul (2 : ℝ) (fun ω => u ω ^ 2) m
    rw [condExp_const hm] at e1
    filter_upwards [e1, e2, e3, h2, h4] with ω he1 he2 he3 h2' h4'
    rw [he1, he2, he3, h2', h4']
    simp only [Pi.ofNat_apply]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- integrability of `Δ²`
    rw [hexp]
    exact iT12.add id2D
  · -- conditional mean
    have hadd : μ[fun ω => b ω * u ω + d ω * (u ω ^ 2 - 1) | m] =ᵐ[μ]
        fun ω => μ[fun ω => b ω * u ω | m] ω + μ[fun ω => d ω * (u ω ^ 2 - 1) | m] ω :=
      condExp_add ibu idA m
    have p1 : μ[fun ω => b ω * u ω | m] =ᵐ[μ] fun ω => b ω * μ[u | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hbm ibu iu
    have p2 : μ[fun ω => d ω * (u ω ^ 2 - 1) | m] =ᵐ[μ]
        fun ω => d ω * μ[fun ω => u ω ^ 2 - 1 | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hdm idA iA
    filter_upwards [hadd, p1, p2, h1, hA] with ω ha hp1 hp2 h1' hA'
    rw [ha, hp1, hp2, h1', hA']
    simp
  · -- conditional variance
    rw [hexp]
    have hadd1 : μ[fun ω => b ω ^ 2 * u ω ^ 2 + 2 * b ω * d ω * (u ω ^ 3 - u ω) +
          d ω ^ 2 * (u ω ^ 4 - 2 * u ω ^ 2 + 1) | m] =ᵐ[μ]
        fun ω => μ[fun ω => b ω ^ 2 * u ω ^ 2 + 2 * b ω * d ω * (u ω ^ 3 - u ω) | m] ω +
          μ[fun ω => d ω ^ 2 * (u ω ^ 4 - 2 * u ω ^ 2 + 1) | m] ω :=
      condExp_add iT12 id2D m
    have hadd2 : μ[fun ω => b ω ^ 2 * u ω ^ 2 + 2 * b ω * d ω * (u ω ^ 3 - u ω) | m] =ᵐ[μ]
        fun ω => μ[fun ω => b ω ^ 2 * u ω ^ 2 | m] ω +
          μ[fun ω => 2 * b ω * d ω * (u ω ^ 3 - u ω) | m] ω :=
      condExp_add ib2u2 i2bdB m
    have hbdm : StronglyMeasurable[m] (fun ω => 2 * b ω * d ω) :=
      (stronglyMeasurable_const.mul hbm).mul hdm
    have p1 : μ[fun ω => b ω ^ 2 * u ω ^ 2 | m] =ᵐ[μ]
        fun ω => b ω ^ 2 * μ[fun ω => u ω ^ 2 | m] ω :=
      condExp_mul_of_stronglyMeasurable_left (hbm.pow 2) ib2u2 iu2
    have p2 : μ[fun ω => 2 * b ω * d ω * (u ω ^ 3 - u ω) | m] =ᵐ[μ]
        fun ω => 2 * b ω * d ω * μ[fun ω => u ω ^ 3 - u ω | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hbdm i2bdB iB
    have p3 : μ[fun ω => d ω ^ 2 * (u ω ^ 4 - 2 * u ω ^ 2 + 1) | m] =ᵐ[μ]
        fun ω => d ω ^ 2 * μ[fun ω => u ω ^ 4 - 2 * u ω ^ 2 + 1 | m] ω :=
      condExp_mul_of_stronglyMeasurable_left (hdm.pow 2) id2D iD
    filter_upwards [hadd1, hadd2, p1, p2, p3, h2, hB, hD] with ω ha1 ha2 hp1 hp2 hp3 h2' hB' hD'
    rw [ha1, ha2, hp1, hp2, hp3, h2', hB', hD']
    simp only [Pi.one_apply, Pi.zero_apply]
    ring

end LimitsToLearning
