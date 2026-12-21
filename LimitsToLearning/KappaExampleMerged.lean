import LimitsToLearning.Kappa
import LimitsToLearning.RidgeConditions
import LimitsToLearning.Merged

/-!
# Example F.1 and case (ii) of Proposition K.2

* `paper_ex_kappa_fixed`: Example F.1, the limits (F.8)–(F.9) of `T𝓛̂`, `δ_T` and `κ*_T` for
  ridge regression on a fixed number of i.i.d. Gaussian signals.
* `paper_prop_merged_app_case_ii`: Proposition K.2, case (ii) (`J = 2`, `q̂ = q_γ(ρ̄)`), with
  `Assumed.HallHeydeCor31` as a hypothesis; `paper_lem_merged_pivotal_case_ii` and
  `paper_cor_merged_ensemble_case_ii` give case (ii) of Lemma K.1 and Corollary K.2. The
  bivariate quantile `q_γ(ρ)` of Appendix K is `KappaExampleMerged.maxCDF` and
  `KappaExampleMerged.pairQ`; `KappaExampleMerged.pairQ_spec` states the facts on `q_γ` given
  there. The monotonicity of `Φ₂(q, q; ρ)` in `ρ` is proved directly for two variables
  (`KappaExampleMerged.Gr_mono_r`), without Slepian's inequality.

Zero-denominator conventions are those of `Kappa.lean` (`Sample.delta`, `Sample.kappaStar`) and of
`Merged.lean` (`mgR2 = 1` on `{D = 0}`); `corr2` is `0` when a diagonal entry vanishes.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal Real

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ## Tools: Gaussian moments, moving-window LLN, continuous mapping -/

namespace KappaExampleMerged

theorem gaussianReal_fourth (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  change (∫ x, ((id : ℝ → ℝ) ^ 4) x ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  set a : ℝ := (v : ℝ)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (a * t ^ 2 / 2))
      (a * t * Real.exp (a * t ^ 2 / 2)) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).const_mul a |>.div_const 2).exp
    convert this using 1; ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t => a * t * Real.exp (a * t ^ 2 / 2))
      ((a + a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2 / 2)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul a).mul (h1 t)
    convert this using 1
    · funext x; simp only [Pi.mul_apply, id]
    · simp only [id]; ring
  have h3 : ∀ t : ℝ, HasDerivAt (fun t => (a + a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2 / 2))
      ((3 * a ^ 2 * t + a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2 / 2)) t := by
    intro t
    have := (((hasDerivAt_pow 2 t).const_mul (a ^ 2)).const_add a).mul (h1 t)
    convert this using 1; ring
  have h4 : ∀ t : ℝ, HasDerivAt (fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2 / 2))
      ((3 * a ^ 2 + 3 * a ^ 3 * t ^ 2 + (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * (a * t))
        * Real.exp (a * t ^ 2 / 2)) t := by
    intro t
    have := ((((hasDerivAt_id t).const_mul (3 * a ^ 2))).add
      ((hasDerivAt_pow 3 t).const_mul (a ^ 3))).mul (h1 t)
    convert this using 1
    · funext x; simp only [Pi.mul_apply, Pi.add_apply, id]
    · simp only [id, Pi.add_apply]; push_cast; ring
  have e1 : deriv (fun t => Real.exp (a * t ^ 2 / 2)) = fun t => a * t * Real.exp (a * t ^ 2 / 2) :=
    funext fun t => (h1 t).deriv
  have e2 : deriv (fun t => a * t * Real.exp (a * t ^ 2 / 2)) =
      fun t => (a + a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2 / 2) := funext fun t => (h2 t).deriv
  have e3 : deriv (fun t => (a + a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2 / 2)) =
      fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2 / 2) :=
    funext fun t => (h3 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, e1, e2, e3, (h4 0).deriv]
  simp


theorem gaussianReal_second (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  change (∫ x, ((id : ℝ → ℝ) ^ 2) x ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  set a : ℝ := (v : ℝ)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (a * t ^ 2 / 2))
      (a * t * Real.exp (a * t ^ 2 / 2)) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).const_mul a |>.div_const 2).exp
    convert this using 1; ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t => a * t * Real.exp (a * t ^ 2 / 2))
      ((a + a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2 / 2)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul a).mul (h1 t)
    convert this using 1
    · funext x; simp only [Pi.mul_apply, id]
    · simp only [id]; ring
  have e1 : deriv (fun t => Real.exp (a * t ^ 2 / 2)) = fun t => a * t * Real.exp (a * t ^ 2 / 2) :=
    funext fun t => (h1 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, e1, (h2 0).deriv]
  simp

section Proj
variable {d : ℕ}

/-- `U_u(x) = u'x`. -/
def pU (u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := u ⬝ᵥ x.ofLp

/-- `pB(u, v) = u'Av`. -/
def pB (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ := u ⬝ᵥ A *ᵥ v

lemma pU_eq_inner (u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pU u x = inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [pU, dotProduct_comm]

lemma pU_add (u v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : pU (u + v) x = pU u x + pU v x := by
  simp [pU, add_dotProduct]

lemma pU_sub (u v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : pU (u - v) x = pU u x - pU v x := by
  simp [pU, sub_dotProduct]

@[fun_prop] lemma continuous_pU (u : Fin d → ℝ) : Continuous (pU u) := by
  have : pU u = fun x => inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) x :=
    funext (pU_eq_inner u)
  rw [this]; fun_prop

lemma abs_pU_le (u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |pU u x| ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖x‖ := by
  rw [pU_eq_inner]; exact abs_real_inner_le_norm _ _

variable {A : Matrix (Fin d) (Fin d) ℝ}

lemma pB_comm (hA : A.PosSemidef) (u v : Fin d → ℝ) : pB A u v = pB A v u := by
  simp only [pB, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := hA.1.apply i j
  simp only [star_trivial] at h
  rw [← h]; ring

lemma pB_add_left (u v w : Fin d → ℝ) : pB A (u + v) w = pB A u w + pB A v w := by
  simp [pB, add_dotProduct]
lemma pB_sub_left (u v w : Fin d → ℝ) : pB A (u - v) w = pB A u w - pB A v w := by
  simp [pB, sub_dotProduct]
lemma pB_add_right (u v w : Fin d → ℝ) : pB A u (v + w) = pB A u v + pB A u w := by
  simp [pB, mulVec_add, dotProduct_add]
lemma pB_sub_right (u v w : Fin d → ℝ) : pB A u (v - w) = pB A u v - pB A u w := by
  simp [pB, mulVec_sub, dotProduct_sub]

lemma pB_self_nonneg (hA : A.PosSemidef) (u : Fin d → ℝ) : 0 ≤ pB A u u := by
  have := hA.dotProduct_mulVec_nonneg u
  simpa [pB] using this

lemma mp_pU (hA : A.PosSemidef) (u : Fin d → ℝ) :
    MeasurePreserving (pU u) (multivariateGaussian 0 A) (gaussianReal 0 (pB A u u).toNNReal) := by
  have h := measurePreserving_inner_multivariateGaussian (μ := 0) hA
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
  have e : (fun x => inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) x) = pU u :=
    funext fun x => (pU_eq_inner u x).symm
  rw [e] at h
  simpa [pB] using h

/-- Polynomially bounded continuous functions are integrable under a Gaussian. -/
lemma integrable_of_le_norm_pow (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsGaussian μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (C : ℝ) (k : ℕ)
    (h : ∀ x, |f x| ≤ C * ‖x‖ ^ k) : Integrable f μ := by
  have hk : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ k) μ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := (IsGaussian.memLp_id μ (k : ℝ≥0∞) (by simp)).integrable_norm_pow hk.ne'
      simpa using this
  refine (hk.const_mul C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using h x

variable (A) in
noncomputable abbrev gmu : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 A

lemma abs_pU2_le (u v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |pU u x * pU v x| ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖
      * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖) * ‖x‖ ^ 2 := by
  rw [abs_mul]
  have hu := abs_pU_le u x; have hv := abs_pU_le v x
  calc |pU u x| * |pU v x|
      ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖x‖)
        * (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) := by gcongr
    _ = _ := by ring

lemma abs_pU4_le (u v w t : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |pU u x * pU v x * pU w x * pU t x| ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖
      * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖
      * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖
      * ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d))‖) * ‖x‖ ^ 4 := by
  rw [abs_mul, abs_mul, abs_mul]
  have hu := abs_pU_le u x; have hv := abs_pU_le v x
  have hw := abs_pU_le w x; have ht := abs_pU_le t x
  calc |pU u x| * |pU v x| * |pU w x| * |pU t x|
      ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖x‖)
        * (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ * ‖x‖)
        * (‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ * ‖x‖)
        * (‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) := by gcongr
    _ = _ := by ring

lemma integrable_pU4 (u v w t : Fin d → ℝ) :
    Integrable (fun x => pU u x * pU v x * pU w x * pU t x) (gmu A) := by
  refine integrable_of_le_norm_pow _ (by fun_prop [continuous_pU])
    (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖
      * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ * ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d))‖) 4
    fun x => ?_
  rw [abs_mul, abs_mul, abs_mul]
  have hu := abs_pU_le u x; have hv := abs_pU_le v x
  have hw := abs_pU_le w x; have ht := abs_pU_le t x
  calc |pU u x| * |pU v x| * |pU w x| * |pU t x|
      ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) * (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ * ‖x‖)
        * (‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) * (‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) := by
        gcongr
    _ = _ := by ring

lemma integrable_pU2 (u v : Fin d → ℝ) :
    Integrable (fun x => pU u x * pU v x) (gmu A) := by
  refine integrable_of_le_norm_pow _ (by fun_prop [continuous_pU])
    (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖) 2
    fun x => ?_
  rw [abs_mul]
  have hu := abs_pU_le u x; have hv := abs_pU_le v x
  calc |pU u x| * |pU v x|
      ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) * (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ * ‖x‖) := by
        gcongr
    _ = _ := by ring

lemma integral_pU_sq (hA : A.PosSemidef) (u : Fin d → ℝ) :
    ∫ x, pU u x ^ 2 ∂(gmu A) = pB A u u := by
  have h := mp_pU hA u
  have e := integral_map (μ := gmu A) h.measurable.aemeasurable (f := fun y : ℝ => y ^ 2)
    (by fun_prop)
  rw [h.map_eq] at e
  rw [← e, gaussianReal_second, Real.coe_toNNReal _ (pB_self_nonneg hA u)]

lemma integral_pU_four (hA : A.PosSemidef) (u : Fin d → ℝ) :
    ∫ x, pU u x ^ 4 ∂(gmu A) = 3 * pB A u u ^ 2 := by
  have h := mp_pU hA u
  have e := integral_map (μ := gmu A) h.measurable.aemeasurable (f := fun y : ℝ => y ^ 4)
    (by fun_prop)
  rw [h.map_eq] at e
  rw [← e, gaussianReal_fourth, Real.coe_toNNReal _ (pB_self_nonneg hA u)]

lemma integral_pU2 (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    ∫ x, pU u x * pU v x ∂(gmu A) = pB A u v := by
  have e : (fun x => pU u x * pU v x) = fun x => (pU (u + v) x ^ 2 - pU (u - v) x ^ 2) / 4 := by
    funext x; rw [pU_add, pU_sub]; ring
  have i1 : Integrable (fun x => pU (u + v) x ^ 2) (gmu A) := by
    simpa [sq] using integrable_pU2 (A := A) (u + v) (u + v)
  have i2 : Integrable (fun x => pU (u - v) x ^ 2) (gmu A) := by
    simpa [sq] using integrable_pU2 (A := A) (u - v) (u - v)
  rw [e, integral_div, integral_sub i1 i2, integral_pU_sq hA, integral_pU_sq hA,
    pB_add_left, pB_add_right, pB_add_right, pB_sub_left, pB_sub_right, pB_sub_right, pB_comm hA v u]
  ring

lemma integral_pU22 (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    ∫ x, pU u x ^ 2 * pU v x ^ 2 ∂(gmu A) = pB A u u * pB A v v + 2 * pB A u v ^ 2 := by
  have e : (fun x => pU u x ^ 2 * pU v x ^ 2) = fun x =>
      (pU (u + v) x ^ 4 + pU (u - v) x ^ 4 - 2 * pU u x ^ 4 - 2 * pU v x ^ 4) / 12 := by
    funext x; rw [pU_add, pU_sub]; ring
  have i4 : ∀ w, Integrable (fun x => pU w x ^ 4) (gmu A) := fun w => by
    have := integrable_pU4 (A := A) w w w w
    refine this.congr (Filter.Eventually.of_forall fun x => ?_); simp only; ring
  have j1 : Integrable (fun x => pU (u + v) x ^ 4 + pU (u - v) x ^ 4) (gmu A) := (i4 _).add (i4 _)
  have j2 : Integrable (fun x => pU (u + v) x ^ 4 + pU (u - v) x ^ 4 - 2 * pU u x ^ 4) (gmu A) :=
    j1.sub ((i4 _).const_mul _)
  rw [e, integral_div, integral_sub j2 ((i4 _).const_mul _), integral_sub j1 ((i4 _).const_mul _),
    integral_add (i4 _) (i4 _),
    integral_const_mul, integral_const_mul, integral_pU_four hA, integral_pU_four hA,
    integral_pU_four hA, integral_pU_four hA,
    pB_add_left, pB_add_right, pB_add_right, pB_sub_left, pB_sub_right, pB_sub_right, pB_comm hA v u]
  ring

lemma integral_pU112 (hA : A.PosSemidef) (u v w : Fin d → ℝ) :
    ∫ x, pU u x * pU v x * pU w x ^ 2 ∂(gmu A) = pB A u v * pB A w w + 2 * pB A u w * pB A v w := by
  have e : (fun x => pU u x * pU v x * pU w x ^ 2) = fun x =>
      (pU (u + v) x ^ 2 * pU w x ^ 2 - pU (u - v) x ^ 2 * pU w x ^ 2) / 4 := by
    funext x; rw [pU_add, pU_sub]; ring
  have i : ∀ a, Integrable (fun x => pU a x ^ 2 * pU w x ^ 2) (gmu A) := fun a => by
    have := integrable_pU4 (A := A) a a w w
    refine this.congr (Filter.Eventually.of_forall fun x => ?_); simp only; ring
  rw [e, integral_div, integral_sub (i _) (i _), integral_pU22 hA, integral_pU22 hA,
    pB_add_left, pB_add_right, pB_add_right, pB_sub_left, pB_sub_right, pB_sub_right,
    pB_add_left, pB_sub_left, pB_comm hA v u]
  ring

/-- **Gaussian mixed fourth moment** (Isserlis for four projections). -/
theorem integral_pU1111 (hA : A.PosSemidef) (u v w t : Fin d → ℝ) :
    ∫ x, pU u x * pU v x * pU w x * pU t x ∂(gmu A) =
      pB A u v * pB A w t + pB A u w * pB A v t + pB A u t * pB A v w := by
  have e : (fun x => pU u x * pU v x * pU w x * pU t x) = fun x =>
      (pU u x * pU v x * pU (w + t) x ^ 2 - pU u x * pU v x * pU (w - t) x ^ 2) / 4 := by
    funext x; rw [pU_add, pU_sub]; ring
  have i : ∀ a, Integrable (fun x => pU u x * pU v x * pU a x ^ 2) (gmu A) := fun a => by
    have := integrable_pU4 (A := A) u v a a
    refine this.congr (Filter.Eventually.of_forall fun x => ?_); simp only; ring
  rw [e, integral_div, integral_sub (i _) (i _), integral_pU112 hA, integral_pU112 hA,
    pB_add_left, pB_add_right, pB_add_right, pB_sub_left, pB_sub_right, pB_sub_right,
    pB_add_right, pB_sub_right, pB_add_right, pB_sub_right, pB_comm hA t w]
  ring

end Proj

section OP

/-- **Weak law of large numbers over moving windows**: Chebyshev. -/
theorem lln_window {E : Type*} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → E} {μ : Measure E} (hind : iIndepFun S P) (hlaw : ∀ t, HasLaw (S t) μ P)
    {g : E → ℝ} (hgm : Measurable g) (hg : MemLp g 2 μ) (a N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) :
    LittleOP P (fun n ω => (∑ i : Fin (N n), g (S (a n + i) ω)) / N n - ∫ x, g x ∂μ) := by
  intro ε hε
  set m := ∫ x, g x ∂μ
  set V := variance g μ
  have hX : ∀ t, MemLp (fun ω => g (S t ω)) 2 P := fun t => (hlaw t).memLp_comp hg
  have hE : ∀ t, ∫ ω, g (S t ω) ∂P = m := fun t =>
    (hlaw t).integral_comp hgm.aestronglyMeasurable
  have hV : ∀ t, variance (fun ω => g (S t ω)) P = V := fun t => by
    simp only [V]
    rw [← (hlaw t).map_eq, variance_map hgm.aemeasurable (hlaw t).aemeasurable]
    rfl
  have key : ∀ n, 0 < N n → P {ω | ε ≤ |(∑ i : Fin (N n), g (S (a n + i) ω)) / N n - m|}
      ≤ ENNReal.ofReal (V / N n / ε ^ 2) := by
    intro n hn
    set Xs : Fin (N n) → Ω → ℝ := fun i ω => g (S (a n + i) ω)
    have hNpos : (0 : ℝ) < N n := by exact_mod_cast hn
    have hY : (fun ω => (∑ i : Fin (N n), g (S (a n + i) ω)) / N n)
        = fun ω => (N n : ℝ)⁻¹ * (∑ i, Xs i) ω := by
      funext ω; simp [Xs, Finset.sum_apply, div_eq_inv_mul]
    have hsum : MemLp (∑ i, Xs i) 2 P := memLp_finsetSum' _ fun i _ => hX _
    have hYm : MemLp (fun ω => (N n : ℝ)⁻¹ * (∑ i, Xs i) ω) 2 P := hsum.const_mul _
    have hEY : P[fun ω => (N n : ℝ)⁻¹ * (∑ i, Xs i) ω] = m := by
      rw [integral_const_mul]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (hX _).integrable one_le_two]
      simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hVY : variance (fun ω => (N n : ℝ)⁻¹ * (∑ i, Xs i) ω) P = V / N n := by
      rw [variance_const_mul, IndepFun.variance_sum (fun i _ => hX _)]
      · simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · intro i _ j _ hij
        have hne : a n + (i : ℕ) ≠ a n + (j : ℕ) := by
          intro h; exact hij (Fin.ext (by omega))
        exact (hind.indepFun hne).comp hgm hgm
    have hc := meas_ge_le_variance_div_sq hYm hε
    rw [hEY, hVY] at hc
    refine le_trans (le_of_eq ?_) hc
    congr 1; ext ω; simp [Xs, Finset.sum_apply, div_eq_inv_mul]
  have hlim : Tendsto (fun n => ENNReal.ofReal (V / N n / ε ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n => ((N n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have := (h1.const_mul V).div_const (ε ^ 2)
    simpa [div_eq_mul_inv] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  exact key n hn

/-- **Finite-dimensional continuous mapping in probability**. -/
theorem littleOP_continuousAt {P : Measure Ω} {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ}
    {x : ι → ℝ} (hX : ∀ i, LittleOP P (fun n ω => X n ω i - x i)) {g : (ι → ℝ) → ℝ}
    (hg : ContinuousAt g x) : LittleOP P (fun n ω => g (X n ω) - g x) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg ε hε
  have hsub : ∀ n, {ω | ε ≤ |g (X n ω) - g x|} ⊆ ⋃ i, {ω | δ / 2 ≤ |X n ω i - x i|} := by
    intro n ω hω
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hc
    have hd : dist (X n ω) x < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i; rw [Real.dist_eq]; linarith [hc i]
    have := hδg hd
    rw [Real.dist_eq] at this
    exact absurd hω (by simp only [Set.mem_ofPred_eq, not_le]; exact this)
  have hsum : Tendsto (fun n => ∑ i, P {ω | δ / 2 ≤ |X n ω i - x i|}) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => hX i (δ / 2) (by positivity)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)

end OP

end KappaExampleMerged

/-! ## Example F.1: deterministic algebra -/

namespace KappaExampleMerged
section KappaAlg
variable {d : ℕ}

/-- Isserlis tensor `W_ijkl = Ψ_ij Ψ_kl + Ψ_ik Ψ_jl + Ψ_il Ψ_jk`. -/
def isserlisW (Ψ : Matrix (Fin d) (Fin d) ℝ) (i j k l : Fin d) : ℝ :=
  Ψ i j * Ψ k l + Ψ i k * Ψ j l + Ψ i l * Ψ j k

/-- `M(z, A, B) = (zI + A)⁻¹ B (zI + A)⁻¹`. -/
noncomputable def kM (zv : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ridgeResolvent zv A * B * ridgeResolvent zv A

/-- `∑_ij M_ij A_ij`. -/
def kL (M A : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, M i j * A i j

/-- `∑_ij M_ij ∑_kl β_k β_l H_ijkl`. -/
def kN (β : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (H : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ℝ := ∑ i, ∑ j, M i j * ∑ k, ∑ l, β k * β l * H i j k l

/-- `∑_ijkl M_ij M_kl H_ijkl`. -/
def kC (M : Matrix (Fin d) (Fin d) ℝ) (H : Fin d → Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * H i j k l

lemma transpose_of_posDef {Ψ : Matrix (Fin d) (Fin d) ℝ} (hΨ : Ψ.PosDef) : Ψᵀ = Ψ := by
  have h := hΨ.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma symm_apply {Ψ : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) (i j : Fin d) : Ψ i j = Ψ j i := by
  have := congrFun (congrFun h j) i
  simpa using this

lemma ridgeResolvent_transpose {zv : ℝ} {Ψ : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) :
    (ridgeResolvent zv Ψ)ᵀ = ridgeResolvent zv Ψ := by
  unfold ridgeResolvent
  rw [Matrix.transpose_nonsing_inv]
  congr 1
  simp [Matrix.transpose_add, Matrix.transpose_smul, h]

lemma kL_eq_trace {M Ψ : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) : kL M Ψ = (M * Ψ).trace := by
  simp only [kL, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symm_apply h i j]

/-- Contraction of the Isserlis tensor with `ββ'`. -/
lemma sum_isserlisW_beta (Ψ : Matrix (Fin d) (Fin d) ℝ) (β : Fin d → ℝ) (i j : Fin d) :
    ∑ k, ∑ l, β k * β l * isserlisW Ψ i j k l =
      Ψ i j * quadForm Ψ β + 2 * ((Ψ *ᵥ β) i * (Ψ *ᵥ β) j) := by
  have e1 : ∑ k, ∑ l, β k * β l * (Ψ i k * Ψ j l) = (Ψ *ᵥ β) i * (Ψ *ᵥ β) j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ k, ∑ l, β k * β l * (Ψ i l * Ψ j k) = (Ψ *ᵥ β) i * (Ψ *ᵥ β) j := by
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have e0 : ∑ k, ∑ l, β k * β l * (Ψ i j * Ψ k l) = Ψ i j * quadForm Ψ β := by
    simp only [quadForm, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [isserlisW, mul_add, Finset.sum_add_distrib, e0, e1, e2]
  ring

lemma quadForm_sandwich {Ψ M : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) (β : Fin d → ℝ) :
    quadForm (Ψ * M * Ψ) β = ∑ i, ∑ j, M i j * ((Ψ *ᵥ β) i * (Ψ *ᵥ β) j) := by
  have : quadForm (Ψ * M * Ψ) β = (Ψ *ᵥ β) ⬝ᵥ M *ᵥ (Ψ *ᵥ β) := by
    rw [quadForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    conv_lhs => rw [← h]
    rw [Matrix.vecMul_transpose]
  rw [this]
  set p := Ψ *ᵥ β
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma kN_isserlis {Ψ M : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) (β : Fin d → ℝ) :
    kN β M (isserlisW Ψ) = (M * Ψ).trace * quadForm Ψ β + 2 * quadForm (Ψ * M * Ψ) β := by
  simp only [kN, sum_isserlisW_beta, mul_add, Finset.sum_add_distrib, quadForm_sandwich h,
    ← kL_eq_trace h, kL, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Contraction of the Isserlis tensor with a symmetric `M`. -/
lemma sum_isserlisW_M {Ψ M : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) (hM : Mᵀ = M) (i j : Fin d) :
    ∑ k, ∑ l, M k l * isserlisW Ψ i j k l = Ψ i j * kL M Ψ + 2 * (Ψ * M * Ψ) i j := by
  have e0 : ∑ k, ∑ l, M k l * (Ψ i j * Ψ k l) = Ψ i j * kL M Ψ := by
    simp only [kL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e1 : ∑ k, ∑ l, M k l * (Ψ i k * Ψ j l) = (Ψ * M * Ψ) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [symm_apply h j l]; ring
  have e2 : ∑ k, ∑ l, M k l * (Ψ i l * Ψ j k) = (Ψ * M * Ψ) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [symm_apply h j k, symm_apply hM k l]; ring
  simp only [isserlisW, mul_add, Finset.sum_add_distrib, e0, e1, e2]
  ring

lemma kC_isserlis {Ψ M : Matrix (Fin d) (Fin d) ℝ} (h : Ψᵀ = Ψ) (hM : Mᵀ = M) :
    kC M (isserlisW Ψ) = (M * Ψ).trace ^ 2 + 2 * ((M * Ψ) ^ 2).trace := by
  have hC : kC M (isserlisW Ψ) = ∑ i, ∑ j, M i j * ∑ k, ∑ l, M k l * isserlisW Ψ i j k l := by
    simp only [kC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have htr : ((M * Ψ) ^ 2).trace = ∑ i, ∑ j, M i j * (Ψ * M * Ψ) i j := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag]
    have e : M * Ψ * (M * Ψ) = M * (Ψ * M * Ψ) := by simp only [Matrix.mul_assoc]
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hs : (Ψ * M * Ψ)ᵀ = Ψ * M * Ψ := by
      simp only [Matrix.transpose_mul, h, hM, Matrix.mul_assoc]
    exact symm_apply hs j i
  rw [hC, htr, ← kL_eq_trace h]
  simp only [sum_isserlisW_M h hM, mul_add, Finset.sum_add_distrib, kL, Finset.mul_sum,
    Finset.sum_mul, sq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Positivity facts of Example F.1. -/
lemma kappa_limits_pos {Ψ : Matrix (Fin d) (Fin d) ℝ} (hΨ : Ψ.PosDef) {β : Fin d → ℝ} (hβ : β ≠ 0)
    {zb : ℝ} (hzb : 0 ≤ zb) :
    let Q := ridgeResolvent zb Ψ
    let M := Q * Ψ * Q
    (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det ≠ 0 ∧ Mᵀ = M ∧
    0 < (M * Ψ).trace ∧ 0 < quadForm Ψ β ∧ 0 < quadForm (Ψ * M * Ψ) β := by
  intro Q M
  have hS := transpose_of_posDef hΨ
  have hApd : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).PosDef :=
    Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.one.smul hzb) hΨ
  have hdet : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det ≠ 0 := hApd.det_pos.ne'
  have hunit : IsUnit (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det := isUnit_iff_ne_zero.2 hdet
  have hQt : Qᵀ = Q := ridgeResolvent_transpose hS
  have hMt : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, hQt, hS, Matrix.mul_assoc]
  -- `Q (zI + Ψ) = 1`, so `QΨ = 1 - zQ`
  have hQA : Q * (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hAQ : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ) * Q = 1 := Matrix.mul_nonsing_inv _ hunit
  have hb : 0 < quadForm Ψ β := by
    have := hΨ.dotProduct_mulVec_pos hβ
    simpa [quadForm] using this
  -- `Ψ = (zI + Ψ) (QΨ)`
  have hrec : ∀ v : Fin d → ℝ, Ψ *ᵥ v = (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ) *ᵥ ((Q * Ψ) *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAQ, Matrix.one_mul]
  refine ⟨hdet, hMt, ?_, hb, ?_⟩
  · -- `MΨ = (QΨ)²` with `QΨ` symmetric and nonzero
    have hQΨ : Q * Ψ = 1 - zb • Q := by
      have : Q * (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ) = zb • Q + Q * Ψ := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      rw [hQA] at this
      rw [eq_sub_iff_add_eq, add_comm, ← this]
    have hsym : (Q * Ψ).IsSymm := by
      rw [Matrix.IsSymm, hQΨ, Matrix.transpose_sub, Matrix.transpose_smul, hQt,
        Matrix.transpose_one]
    have hne : Q * Ψ ≠ 0 := by
      intro h0
      have := hrec β
      rw [h0, Matrix.zero_mulVec, Matrix.mulVec_zero] at this
      have hb' := hb
      rw [quadForm, this, dotProduct_zero] at hb'
      exact lt_irrefl _ hb'
    have hMΨ : M * Ψ = (Q * Ψ) * (Q * Ψ) := by simp only [M, Matrix.mul_assoc]
    rw [hMΨ]
    exact trace_mul_self_pos hsym hne
  · -- `β'ΨMΨβ = y'Ψy` with `y = QΨβ ≠ 0`
    set y := (Q * Ψ) *ᵥ β with hy
    have hyne : y ≠ 0 := by
      intro h0
      have := hrec β
      rw [← hy, h0, Matrix.mulVec_zero] at this
      have hb' := hb
      rw [quadForm, this, dotProduct_zero] at hb'
      exact lt_irrefl _ hb'
    have e : quadForm (Ψ * M * Ψ) β = quadForm Ψ y := by
      have h1 : (Ψ * M * Ψ) *ᵥ β = Ψ *ᵥ (Q *ᵥ (Ψ *ᵥ y)) := by
        simp only [hy, M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : β ᵥ* Ψ = Ψ *ᵥ β := by
        conv_lhs => rw [← hS]
        rw [Matrix.vecMul_transpose]
      have h3 : (Ψ *ᵥ β) ᵥ* Q = Q *ᵥ (Ψ *ᵥ β) := by
        conv_lhs => rw [← hQt]
        rw [Matrix.vecMul_transpose]
      rw [quadForm, quadForm, h1, Matrix.dotProduct_mulVec, h2, Matrix.dotProduct_mulVec, h3,
        Matrix.mulVec_mulVec, ← hy]
    rw [e]
    have := hΨ.dotProduct_mulVec_pos hyne
    simpa [quadForm] using this

section SumComm
variable {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]

lemma sum_comm_in3 (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

lemma sum_comm_in4 (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ b, ∑ c, ∑ e, ∑ a, f a b c e := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => sum_comm_in3 _

lemma sum_comm_in5 (f : α → β → γ → δ → ε → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g = ∑ b, ∑ c, ∑ e, ∑ g, ∑ a, f a b c e g := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => sum_comm_in4 _

end SumComm

/-- Exact ridge-weight identities of Example F.1, deterministic. -/
lemma kappa_sample_identities {T m : ℕ} (hT : 0 < T) (hm : 0 < m) (Sg : ℕ → Fin d → ℝ) (zv : ℝ)
    (β : Fin d → ℝ) (x : Sample T m) (hK : x.K = ridgeKernel Sg zv T m)
    (hf : ∀ s, x.fIS s = β ⬝ᵥ Sg s) (hfO : ∀ t, x.fO t = β ⬝ᵥ Sg (T + t)) :
    (T : ℝ) * x.Lhat = kL (kM zv (psiHat (sigTrain Sg T)) (psiHat (sigEval Sg T m)))
        (psiHat (sigTrain Sg T)) ∧
    x.kappaStar = kN β (kM zv (psiHat (sigTrain Sg T)) (psiHat (sigEval Sg T m)))
        (fun i j k l => (∑ s : Fin T, Sg s i * Sg s j * Sg s k * Sg s l) / T) /
      (kL (kM zv (psiHat (sigTrain Sg T)) (psiHat (sigEval Sg T m))) (psiHat (sigTrain Sg T))
        * quadForm (psiHat (sigEval Sg T m)) β) ∧
    x.delta = (kC (kM zv (psiHat (sigTrain Sg T)) (psiHat (sigEval Sg T m)))
        (fun i j k l => (∑ s : Fin T, Sg s i * Sg s j * Sg s k * Sg s l) / T)
        - kL (kM zv (psiHat (sigTrain Sg T)) (psiHat (sigEval Sg T m)))
          (psiHat (sigTrain Sg T)) ^ 2) /
      kL (kM zv (psiHat (sigTrain Sg T)) (psiHat (sigEval Sg T m))) (psiHat (sigTrain Sg T)) ^ 2 := by
  set X := sigTrain Sg T with hX
  set Y := sigEval Sg T m with hY
  set A := psiHat X with hA
  set Bm := psiHat Y with hB
  set Q := ridgeResolvent zv A with hQ
  set M := kM zv A Bm with hM
  set H : Fin d → Fin d → Fin d → Fin d → ℝ :=
    fun i j k l => (∑ s : Fin T, Sg s i * Sg s j * Sg s k * Sg s l) / T with hH
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hAt : Aᵀ = A := by
    simp [hA, psiHat, Matrix.transpose_smul, Matrix.transpose_mul]
  have hQt : Qᵀ = Q := ridgeResolvent_transpose hAt
  have hYY : Yᵀ * Y = (m : ℝ) • Bm := by
    simp [hB, psiHat, smul_smul, hmr]
  -- `A = T⁻² X M Xᵀ`
  have hAm : x.A = (1 / (T : ℝ) ^ 2) • (X * M * Xᵀ) := by
    rw [Sample.A, hK, ridgeKernel]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← hQ, hQt, ← hX, ← hY]
    simp only [Matrix.mul_assoc]
    have e : X * (Q * (Yᵀ * (Y * (Q * Xᵀ)))) = (m : ℝ) • (X * (M * Xᵀ)) := by
      rw [← Matrix.mul_assoc Yᵀ Y, hYY]
      simp only [hM, kM, ← hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [e, smul_smul]
    congr 1
    field_simp
  set u : Fin T → ℝ := fun s => ∑ i, ∑ j, Sg s i * M i j * Sg s j with hu
  have hw : ∀ s, x.w s = (1 / (T : ℝ) ^ 2) * u s := by
    intro s
    rw [Sample.w, hAm, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [hu, Matrix.mul_apply, Matrix.transpose_apply, hX, sigTrain, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  have hAij : ∀ i j, A i j = (∑ s : Fin T, Sg s i * Sg s j) / T := by
    intro i j
    simp [hA, psiHat, hX, sigTrain, Matrix.mul_apply, div_eq_inv_mul]
  -- the three sums
  have hsu : ∑ s, u s = T * kL M A := by
    simp only [hu, kL, hAij, mul_div_assoc', Finset.mul_sum]
    rw [sum_comm_in3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  have hus : ∀ s, u s * (β ⬝ᵥ Sg s) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      Sg s i * M i j * Sg s j * (β k * Sg s k) * (β l * Sg s l) := by
    intro s
    rw [sq]
    simp only [hu, dotProduct]
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have huu : ∀ s, u s ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      Sg s i * M i j * Sg s j * (Sg s k * M k l * Sg s l) := by
    intro s
    rw [sq]
    simp only [hu]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hsq : ∑ s, u s * (β ⬝ᵥ Sg s) ^ 2 = T * kN β M H := by
    simp only [hus]
    rw [sum_comm_in5]
    simp only [kN, hH, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => ?_
    field_simp
  have hsc : ∑ s, u s ^ 2 = T * kC M H := by
    simp only [huu]
    rw [sum_comm_in5]
    simp only [kC, hH, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => ?_
    field_simp
  -- assemble
  have hL : x.Lhat = kL M A / T := by
    rw [Sample.Lhat_eq]
    simp only [hw, ← Finset.mul_sum, hsu]
    field_simp
  have hq : x.q = kN β M H / T := by
    simp only [Sample.q, hw, hf, mul_assoc, ← Finset.mul_sum, hsq]
    field_simp
  have ha : x.a = quadForm Bm β := by
    simp only [Sample.a, avgO, hfO, quadForm, dotProduct, Matrix.mulVec, hB, psiHat, hY, sigEval,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul,
      sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [sum_comm_in3]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun t _ => ?_
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]; field_simp
  · rw [Sample.kappaStar, hq, hL, ha, div_mul_eq_mul_div, div_div_div_cancel_right₀ hTr]
  · by_cases h0 : kL M A = 0
    · have : x.Lhat = 0 := by rw [hL, h0, zero_div]
      simp [Sample.delta, this, h0]
    · have hLne : x.Lhat ≠ 0 := by rw [hL]; exact div_ne_zero h0 hTr
      have hom : ∀ s, x.omega s = u s / kL M A := by
        intro s
        rw [Sample.omega, hw, hL]
        field_simp
      simp only [Sample.delta, hLne, ↓reduceIte]
      simp only [hom]
      have e : ∑ s, (u s / kL M A - 1) ^ 2
          = (∑ s, u s ^ 2) / kL M A ^ 2 - 2 * (∑ s, u s) / kL M A + T := by
        have : ∀ s, (u s / kL M A - 1) ^ 2 = u s ^ 2 / kL M A ^ 2 - 2 * u s / kL M A + 1 := by
          intro s; field_simp; ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      rw [e, hsc, hsu]
      field_simp
      ring

end KappaAlg
end KappaExampleMerged

/-! ## Example F.1 -/

/-- The hypotheses of Example F.1 for a sequence of experiments
`E n` built on one signal path `S`:
* `S_t ∈ ℝ^d` (`d` fixed) i.i.d. `N(0, Ψ)` with `Ψ` positive definite (`pd`, `indep`, `law`);
* `f_t = β'S_t` with `β ≠ 0` (`f_eq`, `ne`);
* the forecast is the ridge forecast (12) with penalty `z_T ≥ 0` (`K_eq`, `z_nn`):
  the kernel of experiment `n` is `ridgeKernel` of the path with penalty `z n ω`, training length
  `(E n).T` and evaluation length `(E n).m` (the matrix inverse is Lean's total inverse, so
  `z_T = 0` with a singular `Ψ̂` is allowed);
* `z_T →_p z̄ ≥ 0` (`z_lim`, `zb_nn`); `T, T_OOS → ∞` (`T_lim`, `m_lim`).
The innovations, `𝓗` and `σ²` of `E n` are unrestricted: no conclusion depends on them. -/
structure FixedKappaConditions (P : Measure Ω) (E : ℕ → Experiment Ω) {d : ℕ}
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Ψ : Matrix (Fin d) (Fin d) ℝ) (β : Fin d → ℝ)
    (z : ℕ → Ω → ℝ) (zb : ℝ) : Prop where
  pd : Ψ.PosDef
  ne : β ≠ 0
  indep : iIndepFun S P
  law : ∀ t, HasLaw (S t) (multivariateGaussian 0 Ψ) P
  f_eq : ∀ n t ω, (E n).f t ω = β ⬝ᵥ (S t ω).ofLp
  K_eq : ∀ n ω, (E n).K ω = ridgeKernel (fun t => (S t ω).ofLp) (z n ω) (E n).T (E n).m
  z_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ z n ω
  zb_nn : 0 ≤ zb
  z_lim : LittleOP P (fun n ω => z n ω - zb)
  T_lim : Tendsto (fun n => (E n).T) atTop atTop
  m_lim : Tendsto (fun n => (E n).m) atTop atTop

namespace KappaExampleMerged
section KappaConv
variable {d : ℕ}

/-- Index set of the finite-dimensional data vector `(z, Ψ̂, Ψ̂_OOS, H)`. -/
abbrev KIdx (d : ℕ) := (Unit ⊕ (Fin d × Fin d)) ⊕ ((Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d × Fin d))

def vz (v : KIdx d → ℝ) : ℝ := v (.inl (.inl ()))
def vA (v : KIdx d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => v (.inl (.inr (i, j)))
def vB (v : KIdx d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => v (.inr (.inl (i, j)))
def vH (v : KIdx d → ℝ) : Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l => v (.inr (.inr (i, j, k, l)))

/-- The limit point `(z̄, Ψ, Ψ, W)`. -/
def kpt (zb : ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ) : KIdx d → ℝ
  | .inl (.inl _) => zb
  | .inl (.inr (i, j)) => Ψ i j
  | .inr (.inl (i, j)) => Ψ i j
  | .inr (.inr (i, j, k, l)) => isserlisW Ψ i j k l

/-- The sample data vector. -/
noncomputable def kdata (Sg : ℕ → Fin d → ℝ) (zv : ℝ) (T m : ℕ) : KIdx d → ℝ
  | .inl (.inl _) => zv
  | .inl (.inr (i, j)) => psiHat (sigTrain Sg T) i j
  | .inr (.inl (i, j)) => psiHat (sigEval Sg T m) i j
  | .inr (.inr (i, j, k, l)) => (∑ s : Fin T, Sg s i * Sg s j * Sg s k * Sg s l) / T

noncomputable def gM (v : KIdx d → ℝ) : Matrix (Fin d) (Fin d) ℝ := kM (vz v) (vA v) (vB v)
noncomputable def gL (v : KIdx d → ℝ) : ℝ := kL (gM v) (vA v)
noncomputable def gK (β : Fin d → ℝ) (v : KIdx d → ℝ) : ℝ :=
  kN β (gM v) (vH v) / (gL v * quadForm (vB v) β)
noncomputable def gD (v : KIdx d → ℝ) : ℝ := (kC (gM v) (vH v) - gL v ^ 2) / gL v ^ 2

lemma vA_kpt (zb : ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ) : vA (kpt zb Ψ) = Ψ := by ext i j; rfl
lemma vB_kpt (zb : ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ) : vB (kpt zb Ψ) = Ψ := by ext i j; rfl
lemma vz_kpt (zb : ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ) : vz (kpt zb Ψ) = zb := rfl
lemma vH_kpt (zb : ℝ) (Ψ : Matrix (Fin d) (Fin d) ℝ) : vH (kpt zb Ψ) = isserlisW Ψ := rfl

lemma continuous_kL : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
    kL p.1 p.2 := by
  unfold kL; fun_prop

lemma continuous_kN (β : Fin d → ℝ) : Continuous fun p : Matrix (Fin d) (Fin d) ℝ ×
    (Fin d → Fin d → Fin d → Fin d → ℝ) => kN β p.1 p.2 := by
  unfold kN; fun_prop

lemma continuous_kC : Continuous fun p : Matrix (Fin d) (Fin d) ℝ ×
    (Fin d → Fin d → Fin d → Fin d → ℝ) => kC p.1 p.2 := by
  unfold kC; fun_prop

lemma continuous_quadForm (β : Fin d → ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => quadForm A β := by
  unfold quadForm; simp only [dotProduct, Matrix.mulVec]; fun_prop

lemma continuous_vA : Continuous (vA : (KIdx d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_matrix fun _ _ => continuous_apply _
lemma continuous_vB : Continuous (vB : (KIdx d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_matrix fun _ _ => continuous_apply _
lemma continuous_vH : Continuous (vH : (KIdx d → ℝ) → Fin d → Fin d → Fin d → Fin d → ℝ) := by
  unfold vH; fun_prop
lemma continuous_vz : Continuous (vz : (KIdx d → ℝ) → ℝ) := continuous_apply _

lemma continuousAt_gM {zb : ℝ} {Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hdet : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det ≠ 0) :
    ContinuousAt gM (kpt zb Ψ) := by
  have hc : Continuous fun v : KIdx d → ℝ => vz v • (1 : Matrix (Fin d) (Fin d) ℝ) + vA v :=
    (continuous_vz.smul continuous_const).add continuous_vA
  have hpt : vz (kpt zb Ψ) • (1 : Matrix (Fin d) (Fin d) ℝ) + vA (kpt zb Ψ) = zb • 1 + Ψ := by
    rw [vz_kpt, vA_kpt]
  have hinv : ContinuousAt (fun v : KIdx d → ℝ => (vz v • (1 : Matrix (Fin d) (Fin d) ℝ) + vA v)⁻¹)
      (kpt zb Ψ) := by
    have := continuousAt_matrix_inv (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
    rw [← hpt] at this
    exact ContinuousAt.comp (f := fun v : KIdx d → ℝ => vz v • (1 : Matrix (Fin d) (Fin d) ℝ) + vA v)
      (x := kpt zb Ψ) this hc.continuousAt
  exact (hinv.mul continuous_vB.continuousAt).mul hinv

lemma continuousAt_gL {zb : ℝ} {Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hdet : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det ≠ 0) :
    ContinuousAt gL (kpt zb Ψ) := by
  show ContinuousAt (fun v => kL (gM v) (vA v)) _
  exact ContinuousAt.comp (g := fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
    kL p.1 p.2) (f := fun v => (gM v, vA v)) (x := kpt zb Ψ) continuous_kL.continuousAt
    ((continuousAt_gM hdet).prodMk continuous_vA.continuousAt)

lemma continuousAt_gK {zb : ℝ} {Ψ : Matrix (Fin d) (Fin d) ℝ} (β : Fin d → ℝ)
    (hdet : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det ≠ 0)
    (h0 : gL (kpt zb Ψ) * quadForm (vB (kpt zb Ψ)) β ≠ 0) :
    ContinuousAt (gK β) (kpt zb Ψ) := by
  have hN : ContinuousAt (fun v => kN β (gM v) (vH v)) (kpt zb Ψ) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
      kN β p.1 p.2) (f := fun v => (gM v, vH v)) (x := kpt zb Ψ) (continuous_kN β).continuousAt
      ((continuousAt_gM hdet).prodMk continuous_vH.continuousAt)
  have hq : ContinuousAt (fun v => quadForm (vB v) β) (kpt zb Ψ) :=
    ((continuous_quadForm β).comp continuous_vB).continuousAt
  exact hN.div ((continuousAt_gL hdet).mul hq) h0

lemma continuousAt_gD {zb : ℝ} {Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hdet : (zb • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ).det ≠ 0) (h0 : gL (kpt zb Ψ) ^ 2 ≠ 0) :
    ContinuousAt gD (kpt zb Ψ) := by
  have hC : ContinuousAt (fun v => kC (gM v) (vH v)) (kpt zb Ψ) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
      kC p.1 p.2) (f := fun v => (gM v, vH v)) (x := kpt zb Ψ) continuous_kC.continuousAt
      ((continuousAt_gM hdet).prodMk continuous_vH.continuousAt)
  exact (hC.sub ((continuousAt_gL hdet).pow 2)).div ((continuousAt_gL hdet).pow 2) h0

lemma pU_single (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : pU (Pi.single i 1) x = x.ofLp i := by
  simp [pU, single_dotProduct]

lemma pB_single (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    pB A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [pB, single_dotProduct, Matrix.mulVec_single]

/-- `MemLp 2` of polynomially bounded continuous functions under a Gaussian. -/
lemma memLp_two_of_le_norm_pow (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsGaussian μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (C : ℝ) (k : ℕ)
    (h : ∀ x, |f x| ≤ C * ‖x‖ ^ k) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine integrable_of_le_norm_pow μ (hf.pow 2) (C ^ 2) (2 * k) fun x => ?_
  rw [abs_pow]
  calc |f x| ^ 2 ≤ (C * ‖x‖ ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = C ^ 2 * ‖x‖ ^ (2 * k) := by ring

end KappaConv
end KappaExampleMerged

open KappaExampleMerged in
/-- Convergence of the data vector `(z_T, Ψ̂, Ψ̂_OOS, H)` to `(z̄, Ψ, Ψ, W)` (by `lln_window`). -/
lemma kappa_data_conv {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {E : ℕ → Experiment Ω} {S : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Ψ : Matrix (Fin d) (Fin d) ℝ} {β : Fin d → ℝ} {z : ℕ → Ω → ℝ} {zb : ℝ}
    (h : FixedKappaConditions P E S Ψ β z zb) (c : KIdx d) :
    LittleOP P (fun n ω => kdata (fun t => (S t ω).ofLp) (z n ω) (E n).T (E n).m c
      - kpt zb Ψ c) := by
  have hps := h.pd.posSemidef
  rcases c with (_ | ⟨i, j⟩) | (⟨i, j⟩ | ⟨i, j, k, l⟩)
  · exact h.z_lim
  · have hg : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        pU (Pi.single i 1) x * pU (Pi.single j 1) x := by fun_prop
    have hl := lln_window h.indep h.law hg.measurable
      (memLp_two_of_le_norm_pow _ hg _ 2 fun x => (abs_pU2_le _ _ x)) (fun _ => 0)
      (fun n => (E n).T) h.T_lim
    refine LittleOP.congr_eventually hl (Eventually.of_forall fun n ω => ?_)
    rw [show (∫ x, pU (Pi.single i 1) x * pU (Pi.single j 1) x ∂multivariateGaussian 0 Ψ)
        = Ψ i j from (integral_pU2 hps _ _).trans (pB_single _ _ _)]
    simp [kdata, kpt, psiHat, sigTrain, Matrix.mul_apply, pU_single, div_eq_inv_mul]
  · have hg : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        pU (Pi.single i 1) x * pU (Pi.single j 1) x := by fun_prop
    have hl := lln_window h.indep h.law hg.measurable
      (memLp_two_of_le_norm_pow _ hg _ 2 fun x => (abs_pU2_le _ _ x)) (fun n => (E n).T)
      (fun n => (E n).m) h.m_lim
    refine LittleOP.congr_eventually hl (Eventually.of_forall fun n ω => ?_)
    rw [show (∫ x, pU (Pi.single i 1) x * pU (Pi.single j 1) x ∂multivariateGaussian 0 Ψ)
        = Ψ i j from (integral_pU2 hps _ _).trans (pB_single _ _ _)]
    simp [kdata, kpt, psiHat, sigEval, Matrix.mul_apply, pU_single, div_eq_inv_mul]
  · have hg : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        pU (Pi.single i 1) x * pU (Pi.single j 1) x * pU (Pi.single k 1) x
          * pU (Pi.single l 1) x := by fun_prop
    have hl := lln_window h.indep h.law hg.measurable
      (memLp_two_of_le_norm_pow _ hg _ 4 fun x => (abs_pU4_le _ _ _ _ x)) (fun _ => 0)
      (fun n => (E n).T) h.T_lim
    refine LittleOP.congr_eventually hl (Eventually.of_forall fun n ω => ?_)
    rw [show (∫ x, pU (Pi.single i 1) x * pU (Pi.single j 1) x * pU (Pi.single k 1) x
          * pU (Pi.single l 1) x ∂multivariateGaussian 0 Ψ) = isserlisW Ψ i j k l by
        rw [integral_pU1111 hps]; simp only [pB_single, isserlisW]]
    simp [kdata, kpt, pU_single]

namespace KappaExampleMerged

lemma kdata_vA (Sg : ℕ → Fin d → ℝ) (zv : ℝ) (T m : ℕ) :
    vA (kdata Sg zv T m) = psiHat (sigTrain Sg T) := by ext i j; rfl
lemma kdata_vB (Sg : ℕ → Fin d → ℝ) (zv : ℝ) (T m : ℕ) :
    vB (kdata Sg zv T m) = psiHat (sigEval Sg T m) := by ext i j; rfl
lemma kdata_vz (Sg : ℕ → Fin d → ℝ) (zv : ℝ) (T m : ℕ) : vz (kdata Sg zv T m) = zv := rfl
lemma kdata_vH (Sg : ℕ → Fin d → ℝ) (zv : ℝ) (T m : ℕ) :
    vH (kdata Sg zv T m) = fun i j k l => (∑ s : Fin T, Sg s i * Sg s j * Sg s k * Sg s l) / T :=
  rfl

/-- `k = 1 + 2/d` when `Ψ = I`. -/
lemma kappa_k_one {β : Fin d → ℝ} (hβ : β ≠ 0) {zb : ℝ} (hzb : 0 ≤ zb) :
    1 + 2 * quadForm (1 * (ridgeResolvent zb (1 : Matrix (Fin d) (Fin d) ℝ) * 1 *
      ridgeResolvent zb 1) * 1) β / ((ridgeResolvent zb (1 : Matrix (Fin d) (Fin d) ℝ) * 1 *
      ridgeResolvent zb 1 * 1).trace * quadForm 1 β) = 1 + 2 / (d : ℝ) := by
  set c : ℝ := (zb + 1)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (by linarith)
  have hQ : ridgeResolvent zb (1 : Matrix (Fin d) (Fin d) ℝ) = c • 1 := by
    unfold ridgeResolvent
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_assoc, Matrix.one_mul, smul_add, smul_smul, ← add_smul]
    have hz1 : zb + 1 ≠ 0 := by linarith
    rw [show c * zb + c = 1 by rw [hc]; field_simp, one_smul]
  have hs : β ⬝ᵥ β ≠ 0 := fun h0 => hβ (dotProduct_self_eq_zero.1 h0)
  have hd : (d : ℝ) ≠ 0 := by
    rintro h0
    have : d = 0 := by exact_mod_cast h0
    subst this
    exact hβ (Subsingleton.elim _ _)
  rw [hQ]
  simp only [Matrix.mul_one, Matrix.one_mul, smul_mul_assoc, Matrix.one_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, quadForm,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  field_simp

/-- `k = 3` when `d = 1`. -/
lemma kappa_k_d1 (Ψ M : Matrix (Fin 1) (Fin 1) ℝ) (β : Fin 1 → ℝ) (hL : 0 < (M * Ψ).trace)
    (hb : 0 < quadForm Ψ β) :
    1 + 2 * quadForm (Ψ * M * Ψ) β / ((M * Ψ).trace * quadForm Ψ β) = 3 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_one, quadForm, dotProduct,
    Matrix.mulVec] at hL hb ⊢
  have h1 : M 0 0 * Ψ 0 0 ≠ 0 := hL.ne'
  have h2 : β 0 * (Ψ 0 0 * β 0) ≠ 0 := hb.ne'
  have hM0 : M 0 0 ≠ 0 := left_ne_zero_of_mul h1
  have hΨ0 : Ψ 0 0 ≠ 0 := right_ne_zero_of_mul h1
  have hβ0 : β 0 ≠ 0 := left_ne_zero_of_mul h2
  field_simp
  ring

lemma bigOP_of_littleOP_sub {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (h : LittleOP P (fun n ω => X n ω - c)) : BigOP P X := by
  have h2 : BigOP P (fun _ _ => c) := BigOP.of_bigO1 ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩
  exact (h.bigOP.add h2).congr' fun n ω => by simp

end KappaExampleMerged

/-- Example F.1. Under `FixedKappaConditions`, with `M = (z̄I + Ψ)⁻¹Ψ(z̄I + Ψ)⁻¹` and
`L = tr(MΨ)`:
* (F.8) `T 𝓛̂ →_p L` and `δ_T →_p 2 tr((MΨ)²)/L²`;
* (F.9) `κ*_T →_p k := 1 + 2β'ΨMΨβ/(L β'Ψβ)`, and `k > 1`;
* if `Ψ = I`, then `k = 1 + 2/d`; if `d = 1` (a single predictor), then `k = 3` (for every
  positive scalar `Ψ`, not only `Ψ = I`).
`δ_T` and `κ*_T` use the conventions of `Sample.delta` (`0` on `{𝓛̂ = 0}`) and
`Sample.kappaStar` (`0` on `{𝓛̂ E_OOS[f²] = 0}`), which Proposition F.1 permits. The
strict inequality is a statement about the limit, not a finite-sample one. -/
theorem paper_ex_kappa_fixed {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (E : ℕ → Experiment Ω) (S : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Matrix (Fin d) (Fin d) ℝ) (β : Fin d → ℝ) (z : ℕ → Ω → ℝ) (zb : ℝ)
    (h : FixedKappaConditions P E S Ψ β z zb) :
    let Q := ridgeResolvent zb Ψ
    let M := Q * Ψ * Q
    let L := (M * Ψ).trace
    let k := 1 + 2 * quadForm (Ψ * M * Ψ) β / (L * quadForm Ψ β)
    LittleOP P (fun n ω => ((E n).T : ℝ) * ((E n).sample ω).Lhat - L) ∧
    LittleOP P (fun n ω => ((E n).sample ω).delta - 2 * ((M * Ψ) ^ 2).trace / L ^ 2) ∧
    LittleOP P (fun n ω => ((E n).sample ω).kappaStar - k) ∧
    1 < k ∧
    (Ψ = 1 → k = 1 + 2 / (d : ℝ)) ∧
    (d = 1 → k = 3) := by
  intro Q M L k
  obtain ⟨hdet, hMt, hL, hb, hnum⟩ := KappaExampleMerged.kappa_limits_pos h.pd h.ne h.zb_nn
  have hS := KappaExampleMerged.transpose_of_posDef h.pd
  have hgM : KappaExampleMerged.gM (KappaExampleMerged.kpt zb Ψ) = M := by
    simp only [KappaExampleMerged.gM, KappaExampleMerged.kM, KappaExampleMerged.vz_kpt, KappaExampleMerged.vA_kpt, KappaExampleMerged.vB_kpt]; rfl
  have hgL : KappaExampleMerged.gL (KappaExampleMerged.kpt zb Ψ) = L := by
    rw [KappaExampleMerged.gL, hgM, KappaExampleMerged.vA_kpt, KappaExampleMerged.kL_eq_trace hS]
  have hgK : KappaExampleMerged.gK β (KappaExampleMerged.kpt zb Ψ) = k := by
    rw [KappaExampleMerged.gK, hgM, KappaExampleMerged.vH_kpt, KappaExampleMerged.vB_kpt, hgL, KappaExampleMerged.kN_isserlis hS]
    simp only [k, L, M, Q]
    field_simp
  have hgD : KappaExampleMerged.gD (KappaExampleMerged.kpt zb Ψ) = 2 * ((M * Ψ) ^ 2).trace / L ^ 2 := by
    rw [KappaExampleMerged.gD, hgM, KappaExampleMerged.vH_kpt, hgL, KappaExampleMerged.kC_isserlis hS hMt]
    ring
  have hev : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m :=
    (h.T_lim.eventually_gt_atTop 0).and (h.m_lim.eventually_gt_atTop 0)
  have hid : ∀ n ω, 0 < (E n).T → 0 < (E n).m →
      ((E n).T : ℝ) * ((E n).sample ω).Lhat
        = KappaExampleMerged.gL (KappaExampleMerged.kdata (fun t => (S t ω).ofLp) (z n ω) (E n).T (E n).m) ∧
      ((E n).sample ω).kappaStar
        = KappaExampleMerged.gK β (KappaExampleMerged.kdata (fun t => (S t ω).ofLp) (z n ω) (E n).T (E n).m) ∧
      ((E n).sample ω).delta
        = KappaExampleMerged.gD (KappaExampleMerged.kdata (fun t => (S t ω).ofLp) (z n ω) (E n).T (E n).m) := by
    intro n ω hT hm
    have := KappaExampleMerged.kappa_sample_identities hT hm (fun t => (S t ω).ofLp) (z n ω) β
      ((E n).sample ω) (h.K_eq n ω) (fun s => h.f_eq n s ω) (fun t => h.f_eq n _ ω)
    simp only [KappaExampleMerged.gL, KappaExampleMerged.gK, KappaExampleMerged.gD, KappaExampleMerged.gM, KappaExampleMerged.kdata_vA,
      KappaExampleMerged.kdata_vB, KappaExampleMerged.kdata_vz, KappaExampleMerged.kdata_vH]
    exact this
  have hconv := kappa_data_conv h
  refine ⟨?_, ?_, ?_, ?_, fun hΨ1 => ?_, fun hd1 => ?_⟩
  · have := KappaExampleMerged.littleOP_continuousAt hconv (KappaExampleMerged.continuousAt_gL hdet)
    rw [hgL] at this
    refine LittleOP.congr_eventually this ?_
    filter_upwards [hev] with n hn ω
    rw [(hid n ω hn.1 hn.2).1]
  · have := KappaExampleMerged.littleOP_continuousAt hconv
      (KappaExampleMerged.continuousAt_gD hdet (by rw [hgL]; positivity))
    rw [hgD] at this
    refine LittleOP.congr_eventually this ?_
    filter_upwards [hev] with n hn ω
    rw [(hid n ω hn.1 hn.2).2.2]
  · have := KappaExampleMerged.littleOP_continuousAt hconv
      (KappaExampleMerged.continuousAt_gK β hdet (by rw [hgL, KappaExampleMerged.vB_kpt]; positivity))
    rw [hgK] at this
    refine LittleOP.congr_eventually this ?_
    filter_upwards [hev] with n hn ω
    rw [(hid n ω hn.1 hn.2).2.1]
  · have : 0 < 2 * quadForm (Ψ * M * Ψ) β / (L * quadForm Ψ β) := by positivity
    simp only [k]; linarith
  · subst hΨ1
    exact KappaExampleMerged.kappa_k_one h.ne h.zb_nn
  · subst hd1
    exact KappaExampleMerged.kappa_k_d1 Ψ M β hL hb

/-! ## Proposition K.2, case (ii) -/

namespace KappaExampleMerged

/-- `Φ₂(q, q; r) = P(max(G₁, G₂) ≤ q)` for `(G₁, G₂) ~ N(0, [[1, r], [r, 1]])`.
Meaningful for `r ∈ [-1, 1]` (otherwise the matrix is not positive semidefinite and Mathlib's
`multivariateGaussian` is the Dirac mass at `0`); it is only applied to clamped correlations. -/
noncomputable def maxCDF (r q : ℝ) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![1, r; r, 1]).real
    {x | max (x 0) (x 1) ≤ q}

/-- The `(1 − γ)`-quantile `q_γ(r)` of `max(G₁, G₂)`: the solution of `Φ₂(q, q; r) = 1 − γ`,
as `sInf` of the solution set. `pairQ_spec` shows that for `0 < γ < 1/2` and
`r ∈ [-1, 1]` the solution set is a singleton, so `pairQ γ r` is that solution. -/
noncomputable def pairQ (γ r : ℝ) : ℝ := sInf {q : ℝ | maxCDF r q = 1 - γ}

/-- Clamping `ρ̄ = max{-1, min{1, ρ̂}}` of Proposition K.2(ii). -/
def clampR (r : ℝ) : ℝ := max (-1) (min 1 r)

/-- Correlation of a `2 × 2` covariance matrix, `A₀₁/(√A₀₀ √A₁₁)` ((K.8):
`ρ = 𝖱₁₂ = Σ₁₂/(s₁s₂)`); `0` when a diagonal entry is `0` (Lean `x/0 = 0`), an event
of vanishing probability under the nondegeneracy of the `s_j`. -/
noncomputable def corr2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 1 / (√(A 0 0) * √(A 1 1))

/-! ### Bivariate Gaussian facts -/

/-- Two independent standard normals `(X, Z)` on `Fin 2 → ℝ`. -/
noncomputable abbrev nu2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- `Y_r = rX + √(1 − r²) Z`. -/
noncomputable def Yr (r : ℝ) (w : Fin 2 → ℝ) : ℝ := r * w 0 + √(1 - r ^ 2) * w 1

/-- `G(r, q) = P(max(X, Y_r) ≤ q)`. -/
noncomputable def Gr (r q : ℝ) : ℝ := nu2.real {w | max (w 0) (Yr r w) ≤ q}

/-- `A_r = [[1, 0], [r, √(1 − r²)]]`. -/
noncomputable def Ar (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; r, √(1 - r ^ 2)]

lemma Ar_mul (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    Ar r * 1 * (Ar r)ᵀ = !![1, r; r, 1] := by
  have h : √(1 - r ^ 2) * √(1 - r ^ 2) = 1 - r ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [hr.1, hr.2])
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ar, Matrix.mul_apply, Fin.sum_univ_two, h]
  ring

/-- **Representation**: `N(0, R_r)` is the law of `(X, Y_r)`. -/
lemma multivariateGaussian_Rr (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![1, r; r, 1] =
      nu2.map (fun w => WithLp.toLp 2 (Ar r *ᵥ w)) := by
  rw [← Ar_mul r hr, ← map_mulVec_multivariateGaussian Matrix.PosSemidef.one,
    multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma Ar_mulVec (r : ℝ) (w : Fin 2 → ℝ) :
    Ar r *ᵥ w = ![w 0, Yr r w] := by
  ext i; fin_cases i <;> simp [Ar, Yr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma isProb_nu2 : IsProbabilityMeasure nu2 := by infer_instance

lemma measurable_Yr (r : ℝ) : Measurable (Yr r) := by unfold Yr; fun_prop

lemma mp_eval0 : MeasurePreserving (fun w : Fin 2 → ℝ => w 0) nu2 (gaussianReal 0 1) :=
  measurePreserving_eval _ 0

lemma mp_Yr (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving (Yr r) nu2 (gaussianReal 0 1) := by
  have hR : (!![1, r; r, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [← Ar_mul r hr]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same (Ar r)
  have h1 := measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := 1)
  rw [multivariateGaussian_Rr r hr] at h1
  have h2 : MeasurePreserving (fun w : Fin 2 → ℝ => WithLp.toLp 2 (Ar r *ᵥ w)) nu2
      (nu2.map (fun w => WithLp.toLp 2 (Ar r *ᵥ w))) := ⟨by fun_prop, rfl⟩
  have h3 := h1.comp h2
  have e : ((fun x : EuclideanSpace ℝ (Fin 2) => x 1) ∘ fun w : Fin 2 → ℝ =>
      WithLp.toLp 2 (Ar r *ᵥ w)) = Yr r := by
    funext w; simp [Ar, Yr, Matrix.vecHead, Matrix.vecTail]
  rw [e] at h3
  simpa using h3

/-- `maxCDF r q = G(r, q)` on `[-1, 1]`. -/
lemma maxCDF_eq_Gr (r q : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) : maxCDF r q = Gr r q := by
  rw [maxCDF, multivariateGaussian_Rr r hr, Gr, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop)]
  · congr 2
    ext w; simp [Ar, Yr, Matrix.vecHead, Matrix.vecTail]
  · exact measurableSet_le (by fun_prop) measurable_const

/-- `Φ` as a measure of a half-line. -/
lemma nu2_w0_le (q : ℝ) : nu2.real {w : Fin 2 → ℝ | w 0 ≤ q} = cdf (gaussianReal 0 1) q := by
  rw [cdf_eq_real, ← mp_eval0.measureReal_preimage measurableSet_Iic.nullMeasurableSet]; rfl

lemma nu2_w0_gt (q : ℝ) : nu2.real {w : Fin 2 → ℝ | q < w 0} = 1 - cdf (gaussianReal 0 1) q := by
  rw [← nu2_w0_le, ← probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) measurable_const)]
  congr 1; ext w; simp

lemma nu2_Yr_gt (r q : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    nu2.real {w : Fin 2 → ℝ | q < Yr r w} = 1 - cdf (gaussianReal 0 1) q := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic,
    ← (mp_Yr r hr).measureReal_preimage measurableSet_Iic.compl.nullMeasurableSet]
  congr 1; ext w; simp

lemma measurableSet_maxle (r q : ℝ) :
    MeasurableSet {w : Fin 2 → ℝ | max (w 0) (Yr r w) ≤ q} :=
  measurableSet_le ((measurable_pi_apply 0).max (measurable_Yr r)) measurable_const

/-- `G(r, q) ≤ Φ(q)`. -/
lemma Gr_le_cdf (r q : ℝ) : Gr r q ≤ cdf (gaussianReal 0 1) q := by
  rw [← nu2_w0_le]
  refine measureReal_mono fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  exact le_trans (le_max_left _ _) hw

/-- `1 − G(r, q) ≤ 2(1 − Φ(q))`. -/
lemma one_sub_Gr_le (r q : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    1 - Gr r q ≤ 2 * (1 - cdf (gaussianReal 0 1) q) := by
  rw [Gr, ← probReal_compl_eq_one_sub (measurableSet_maxle r q)]
  calc nu2.real {w : Fin 2 → ℝ | max (w 0) (Yr r w) ≤ q}ᶜ
      ≤ nu2.real ({w : Fin 2 → ℝ | q < w 0} ∪ {w | q < Yr r w}) := by
        refine measureReal_mono fun w hw => ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, max_le_iff, not_and_or, not_le] at hw
        exact hw
    _ ≤ _ := measureReal_union_le _ _
    _ = _ := by rw [nu2_w0_gt, nu2_Yr_gt r q hr]; ring

/-- `G(r, q)` is monotone in `q`. -/
lemma Gr_mono_q (r : ℝ) {a b : ℝ} (hab : a ≤ b) : Gr r a ≤ Gr r b :=
  measureReal_mono fun w hw => le_trans hw hab

lemma gaussian_Ioo_pos {a b : ℝ} (hab : a < b) : 0 < gaussianReal 0 1 (Set.Ioo a b) := by
  rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
  have hs : Function.support (gaussianPDF 0 1) = Set.univ :=
    Set.eq_univ_of_forall fun y => (gaussianPDF_pos 0 one_ne_zero y).ne'
  rw [hs, Set.univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith)

/-- `G(r, q)` is strictly increasing in `q ≥ 0`. -/
lemma Gr_strict_q {r : ℝ} (hr : r ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Gr r a < Gr r b := by
  set box : Set (Fin 2 → ℝ) := Set.univ.pi fun i => if i = 0 then Set.Ioo a b else Set.Iio 0
  have hbox : 0 < nu2.real box := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    exact ENNReal.mul_pos (gaussian_Ioo_pos hab).ne'
      ((gaussian_Ioo_pos (show (-1 : ℝ) < 0 by norm_num)).trans_le
        (measure_mono Set.Ioo_subset_Iio_self)).ne'
  have hsub : box ⊆ {w : Fin 2 → ℝ | max (w 0) (Yr r w) ≤ b} \ {w | max (w 0) (Yr r w) ≤ a} := by
    intro w hw
    simp only [box, Set.mem_pi, Set.mem_univ, true_implies] at hw
    have h0 := hw 0; have h1 := hw 1
    simp only [Fin.isValue, ↓reduceIte, Set.mem_Ioo, one_ne_zero, Set.mem_Iio] at h0 h1
    have hY : Yr r w ≤ w 0 := by
      unfold Yr
      have := Real.sqrt_nonneg (1 - r ^ 2)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos this h1.le]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, max_eq_left hY]
    exact ⟨h0.2.le, not_le.2 h0.1⟩
  have hdiff := measureReal_mono (μ := nu2) hsub
  rw [measureReal_sdiff (fun w hw => le_trans hw hab.le) (measurableSet_maxle r a)] at hdiff
  unfold Gr; linarith

/-- Endpoint `r = 1`: `G(1, q) = Φ(q)`. -/
lemma Gr_one (q : ℝ) : Gr 1 q = cdf (gaussianReal 0 1) q := by
  rw [Gr, ← nu2_w0_le]
  congr 1; ext w; simp [Yr]

/-- Endpoint `r = -1`: `G(-1, q) = 2Φ(q) − 1` for `q ≥ 0`. -/
lemma Gr_neg_one {q : ℝ} (hq : 0 ≤ q) : Gr (-1) q = 2 * cdf (gaussianReal 0 1) q - 1 := by
  have hY : ∀ w : Fin 2 → ℝ, Yr (-1) w = - w 0 := fun w => by simp [Yr]
  have hset : {w : Fin 2 → ℝ | max (w 0) (Yr (-1) w) ≤ q}
      = {w | w 0 ≤ q} \ {w | w 0 < -q} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, max_le_iff, not_lt, hY]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hlt : nu2.real {w : Fin 2 → ℝ | w 0 < -q} = cdf (gaussianReal 0 1) (-q) := by
    rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (gaussian_singleton (-q))),
      ← mp_eval0.measureReal_preimage measurableSet_Iio.nullMeasurableSet]
    rfl
  have hsub : {w : Fin 2 → ℝ | w 0 < -q} ⊆ {w | w 0 ≤ q} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢; linarith
  rw [Gr, hset, measureReal_sdiff hsub (measurableSet_lt (by fun_prop) measurable_const),
    nu2_w0_le, hlt, gaussian_cdf_neg]
  ring

/-- Joint continuity of `G` at `(r₀, q₀)`, `r₀ ∈ [-1, 1]` (dominated convergence). -/
lemma Gr_continuousAt {r0 q0 : ℝ} (hr : r0 ∈ Set.Icc (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => Gr p.1 p.2) (r0, q0) := by
  have hG : (fun p : ℝ × ℝ => Gr p.1 p.2) = fun p => ∫ w,
      ({w : Fin 2 → ℝ | max (w 0) (Yr p.1 w) ≤ p.2}).indicator (1 : (Fin 2 → ℝ) → ℝ) w ∂nu2 := by
    funext p; rw [integral_indicator_one (measurableSet_maxle _ _)]; rfl
  rw [hG]
  refine continuousAt_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall fun p =>
      (measurable_const.indicator (measurableSet_maxle _ _)).aestronglyMeasurable
  · refine Eventually.of_forall fun p => Eventually.of_forall fun w => ?_
    simp only [Set.indicator, Pi.one_apply, Real.norm_eq_abs]
    split_ifs <;> simp
  · have h1 : ∀ᵐ w ∂nu2, w 0 ≠ q0 := by
      rw [ae_iff]; simp only [ne_eq, not_not]
      have := mp_eval0.measure_preimage (s := {q0}) (measurableSet_singleton _).nullMeasurableSet
      rw [gaussian_singleton] at this
      exact this
    have h2 : ∀ᵐ w ∂nu2, Yr r0 w ≠ q0 := by
      rw [ae_iff]; simp only [ne_eq, not_not]
      have := (mp_Yr r0 hr).measure_preimage (s := {q0})
        (measurableSet_singleton _).nullMeasurableSet
      rw [gaussian_singleton] at this
      exact this
    filter_upwards [h1, h2] with w hw1 hw2
    have hc : Continuous (fun p : ℝ × ℝ => max (w 0) (Yr p.1 w) - p.2) := by
      unfold Yr; fun_prop
    have hne : max (w 0) (Yr r0 w) ≠ q0 := by
      rcases max_choice (w 0) (Yr r0 w) with h | h <;> rw [h] <;> assumption
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ p in 𝓝 (r0, q0), max (w 0) (Yr p.1 w) - p.2 < 0 :=
        hc.continuousAt.eventually (gt_mem_nhds (by simp only; linarith))
      refine (continuousAt_const (y := (1 : ℝ))).congr (hev.mono fun p hp => ?_)
      have : max (w 0) (Yr p.1 w) ≤ p.2 := by linarith
      show (1 : ℝ) = Set.indicator {w : Fin 2 → ℝ | max (w 0) (Yr p.1 w) ≤ p.2} 1 w
      rw [Set.indicator_of_mem (show w ∈ {w : Fin 2 → ℝ | max (w 0) (Yr p.1 w) ≤ p.2} from this)]
      rfl
    · have hev : ∀ᶠ p in 𝓝 (r0, q0), 0 < max (w 0) (Yr p.1 w) - p.2 :=
        hc.continuousAt.eventually (lt_mem_nhds (by simp only; linarith))
      refine (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun p hp => ?_)
      have : ¬ max (w 0) (Yr p.1 w) ≤ p.2 := by linarith
      show (0 : ℝ) = Set.indicator {w : Fin 2 → ℝ | max (w 0) (Yr p.1 w) ≤ p.2} 1 w
      rw [Set.indicator_of_notMem (show w ∉ {w : Fin 2 → ℝ | max (w 0) (Yr p.1 w) ≤ p.2} from this)]

/-- Exchangeability of `N(0, R_r)`, transported to `(X, Y_r)`. -/
lemma nu2_swap (r q : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    nu2.real {w : Fin 2 → ℝ | q < Yr r w ∧ w 0 < Yr r w}
      = nu2.real {w : Fin 2 → ℝ | q < w 0 ∧ Yr r w < w 0} := by
  set R : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]
  have hR : R.PosSemidef := by
    rw [show R = Ar r * 1 * (Ar r)ᵀ from (Ar_mul r hr).symm]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same (Ar r)
  set Pm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hPR : Pm * R * Pmᵀ = R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hswap := map_mulVec_multivariateGaussian hR Pm
  rw [hPR] at hswap
  set φ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun w => WithLp.toLp 2 (Ar r *ᵥ w)
  have hφ : Measurable φ := by fun_prop
  have hrep := multivariateGaussian_Rr r hr
  set B : Set (EuclideanSpace ℝ (Fin 2)) := {x | q < x 1 ∧ x 0 < x 1}
  set B' : Set (EuclideanSpace ℝ (Fin 2)) := {x | q < x 0 ∧ x 1 < x 0}
  have hc : ∀ i : Fin 2, Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x i) :=
    fun i => by fun_prop
  have hB : MeasurableSet B := (measurableSet_lt measurable_const (hc 1)).inter
    (measurableSet_lt (hc 0) (hc 1))
  have hB' : MeasurableSet B' := (measurableSet_lt measurable_const (hc 0)).inter
    (measurableSet_lt (hc 1) (hc 0))
  have e1 : {w : Fin 2 → ℝ | q < Yr r w ∧ w 0 < Yr r w} = φ ⁻¹' B := by
    ext w; simp [φ, B, Ar, Yr, Matrix.vecHead, Matrix.vecTail]
  have e2 : {w : Fin 2 → ℝ | q < w 0 ∧ Yr r w < w 0} = φ ⁻¹' B' := by
    ext w; simp [φ, B', Ar, Yr, Matrix.vecHead, Matrix.vecTail]
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) => WithLp.toLp 2 (Pm *ᵥ WithLp.ofLp x)) ⁻¹' B
      = B' := by
    ext x; simp [B, B', Pm, dotProduct, Fin.sum_univ_two]
  rw [e1, e2, measureReal_def, measureReal_def, ← Measure.map_apply hφ hB,
    ← Measure.map_apply hφ hB']
  show ((nu2.map φ) B).toReal = ((nu2.map φ) B').toReal
  rw [← hrep]
  conv_lhs => rw [← hswap]
  rw [Measure.map_apply (by fun_prop) hB, hpre]

/-- Tail decomposition by exchangeability. -/
lemma tail_decomp (r q : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    1 - Gr r q = nu2.real {w : Fin 2 → ℝ | q < w 0 ∧ Yr r w ≤ w 0}
      + nu2.real {w : Fin 2 → ℝ | q < w 0 ∧ Yr r w < w 0} := by
  rw [Gr, ← probReal_compl_eq_one_sub (measurableSet_maxle r q), ← nu2_swap r q hr]
  have hset : {w : Fin 2 → ℝ | max (w 0) (Yr r w) ≤ q}ᶜ
      = {w | q < w 0 ∧ Yr r w ≤ w 0} ∪ {w | q < Yr r w ∧ w 0 < Yr r w} := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, max_le_iff, not_and_or,
      not_le]
    constructor
    · rintro (h | h)
      · rcases le_or_gt (Yr r w) (w 0) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨by linarith, h'⟩
      · rcases le_or_gt (Yr r w) (w 0) with h' | h'
        · exact Or.inl ⟨by linarith, h'⟩
        · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
  rw [hset, measureReal_union]
  · rw [Set.disjoint_left]
    rintro w ⟨-, h1⟩ ⟨-, h2⟩
    linarith
  · exact (measurableSet_lt measurable_const (measurable_Yr r)).inter
      (measurableSet_lt (by fun_prop) (measurable_Yr r))

/-- The deterministic comparison behind `Gr_mono_r`. -/
lemma win {r s x z : ℝ} (hr : -1 ≤ r) (h : r < s) (hs : s < 1) (hx : 0 < x)
    (hy : s * x + √(1 - s ^ 2) * z ≤ x) : r * x + √(1 - r ^ 2) * z < x := by
  rcases le_or_gt z 0 with hz | hz
  · have := Real.sqrt_nonneg (1 - r ^ 2)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this hz]
  · set A := √(1 - r ^ 2)
    set B := √(1 - s ^ 2)
    have hA2 : A ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    have hB2 : B ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have h1s : 0 < 1 - s := by linarith
    have h1r : 0 < 1 - r := by linarith
    -- `A(1 − s) < (1 − r)B`
    have hsq : (A * (1 - s)) ^ 2 < ((1 - r) * B) ^ 2 := by
      rw [mul_pow, mul_pow, hA2, hB2]
      have : (1 - r ^ 2) * (1 - s) ^ 2 - (1 - r) ^ 2 * (1 - s ^ 2)
          = (1 - r) * (1 - s) * (2 * (r - s)) := by ring
      nlinarith [mul_pos h1r h1s]
    have hlt : A * (1 - s) < (1 - r) * B :=
      lt_of_pow_lt_pow_left₀ 2 (mul_nonneg h1r.le hB0) hsq
    have hBz : B * z ≤ (1 - s) * x := by linarith
    have : A * z * (1 - s) < (1 - s) * ((1 - r) * x) := by
      calc A * z * (1 - s) = A * (1 - s) * z := by ring
        _ < (1 - r) * B * z := mul_lt_mul_of_pos_right hlt hz
        _ = (1 - r) * (B * z) := by ring
        _ ≤ (1 - r) * ((1 - s) * x) := mul_le_mul_of_nonneg_left hBz h1r.le
        _ = (1 - s) * ((1 - r) * x) := by ring
    have : A * z < (1 - r) * x := by nlinarith
    linarith

/-- `G(·, q)` is monotone on `[-1, 1]` for `q ≥ 0`: the two-variable case of Slepian's
inequality, proved directly by exchangeability. -/
lemma Gr_mono_r {r s q : ℝ} (hr : -1 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) (hq : 0 ≤ q) :
    Gr r q ≤ Gr s q := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · rw [Gr_one]; exact Gr_le_cdf r q
  rcases eq_or_lt_of_le hrs with rfl | hrs'
  · exact le_rfl
  have hrI : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨hr, by linarith⟩
  have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hs⟩
  have key : 1 - Gr s q ≤ 1 - Gr r q := by
    rw [tail_decomp s q hsI, tail_decomp r q hrI]
    have hw : ∀ w : Fin 2 → ℝ, q < w 0 → Yr s w ≤ w 0 → Yr r w < w 0 := fun w h1 h2 =>
      win hr hrs' hs' (by linarith) h2
    refine add_le_add (measureReal_mono fun w hw' => ?_) (measureReal_mono fun w hw' => ?_)
    · simp only [Set.mem_ofPred_eq] at hw' ⊢
      exact ⟨hw'.1, (hw w hw'.1 hw'.2).le⟩
    · simp only [Set.mem_ofPred_eq] at hw' ⊢
      exact ⟨hw'.1, hw w hw'.1 hw'.2.le⟩
  linarith

lemma continuous_cdf_gaussian : Continuous (cdf (gaussianReal 0 1)) := by
  rw [continuous_iff_continuousAt]
  intro q
  have h := (Gr_continuousAt (r0 := 1) (q0 := q) ⟨by norm_num, le_rfl⟩).comp
    (Continuous.continuousAt (f := fun q : ℝ => ((1 : ℝ), q)) (by fun_prop))
  have e : ((fun p : ℝ × ℝ => Gr p.1 p.2) ∘ fun q : ℝ => ((1 : ℝ), q)) = cdf (gaussianReal 0 1) :=
    funext fun q => Gr_one q
  rwa [e] at h

lemma Gr_continuous_q {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) : Continuous (fun q => Gr r q) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact (Gr_continuousAt (q0 := q) hr).comp
    (Continuous.continuousAt (f := fun q : ℝ => (r, q)) (by fun_prop))

lemma Gr_continuousAt_r {r0 : ℝ} (hr : r0 ∈ Set.Icc (-1 : ℝ) 1) (q : ℝ) :
    ContinuousAt (fun r => Gr r q) r0 :=
  ContinuousAt.comp (g := fun p : ℝ × ℝ => Gr p.1 p.2) (f := fun r : ℝ => (r, q)) (x := r0)
    (Gr_continuousAt (q0 := q) hr) (by fun_prop)

lemma Gr_lt_of_neg {r q : ℝ} (hq : q < 0) : Gr r q < 1 / 2 :=
  (Gr_le_cdf r q).trans_lt (gaussian_cdf_lt_half hq)

/-- `G(r, b) − G(r, a) ≤ 2(Φ(b) − Φ(a))` for `a ≤ b`. -/
lemma Gr_sub_le {r a b : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hab : a ≤ b) :
    Gr r b - Gr r a ≤ 2 * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  have hsub : {w : Fin 2 → ℝ | max (w 0) (Yr r w) ≤ b} \ {w | max (w 0) (Yr r w) ≤ a}
      ⊆ ({w | w 0 ≤ b} \ {w | w 0 ≤ a}) ∪ ({w | Yr r w ≤ b} \ {w | Yr r w ≤ a}) := by
    intro w hw
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, max_le_iff, not_and_or, not_le,
      Set.mem_union] at hw ⊢
    rcases hw with ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h2, h3⟩
  have hY : ∀ c, nu2.real {w : Fin 2 → ℝ | Yr r w ≤ c} = cdf (gaussianReal 0 1) c := fun c => by
    rw [cdf_eq_real, ← (mp_Yr r hr).measureReal_preimage measurableSet_Iic.nullMeasurableSet]
    rfl
  have h1 := measureReal_mono (μ := nu2) hsub
  have h2 := measureReal_union_le (μ := nu2) ({w : Fin 2 → ℝ | w 0 ≤ b} \ {w | w 0 ≤ a})
    ({w | Yr r w ≤ b} \ {w | Yr r w ≤ a})
  have s0 : {w : Fin 2 → ℝ | max (w 0) (Yr r w) ≤ a} ⊆ {w | max (w 0) (Yr r w) ≤ b} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢; exact le_trans hw hab
  rw [measureReal_sdiff s0 (measurableSet_maxle r a)] at h1
  have s1 : {w : Fin 2 → ℝ | w 0 ≤ a} ⊆ {w | w 0 ≤ b} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢; exact le_trans hw hab
  have s2 : {w : Fin 2 → ℝ | Yr r w ≤ a} ⊆ {w | Yr r w ≤ b} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢; exact le_trans hw hab
  rw [measureReal_sdiff s1 (measurableSet_le (by fun_prop) measurable_const),
    measureReal_sdiff s2 (measurableSet_le (measurable_Yr r) measurable_const), nu2_w0_le,
    nu2_w0_le, hY, hY] at h2
  unfold Gr; linarith

section Quantile
variable {γ : ℝ}

/-- Characterization of `pairQ`. -/
lemma pairQ_char (hγ0 : 0 < γ) (hγ : γ < 1 / 2) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    Gr r (pairQ γ r) = 1 - γ ∧ 0 < pairQ γ r ∧ ∀ q, Gr r q = 1 - γ → q = pairQ γ r := by
  -- existence
  obtain ⟨Qb, hQb⟩ : ∃ Qb : ℝ, 0 ≤ Qb ∧ 1 - γ / 2 ≤ cdf (gaussianReal 0 1) Qb := by
    have := (tendsto_order.1 (tendsto_cdf_atTop (μ := gaussianReal 0 1))).1 (1 - γ / 2)
      (by linarith)
    obtain ⟨Q, hQ⟩ := (this.and (eventually_ge_atTop 0)).exists
    exact ⟨Q, hQ.2, hQ.1.le⟩
  have h0 : Gr r 0 < 1 - γ := by
    have := Gr_le_cdf r 0
    rw [gaussian_cdf_zero] at this; linarith
  have hQ : 1 - γ ≤ Gr r Qb := by
    have := one_sub_Gr_le r Qb hr; linarith
  obtain ⟨q0, hq0I, hq0⟩ := intermediate_value_Icc hQb.1 (Gr_continuous_q hr).continuousOn
    ⟨h0.le, hQ⟩
  have hq0pos : 0 < q0 := by
    rcases eq_or_lt_of_le hq0I.1 with h | h
    · subst h; linarith
    · exact h
  -- uniqueness
  have huniq : ∀ q, Gr r q = 1 - γ → q = q0 := by
    intro q hq
    have hqnn : 0 ≤ q := by
      by_contra hneg
      have := Gr_lt_of_neg (r := r) (not_le.1 hneg); linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := Gr_strict_q hr.2 hqnn h; linarith
    · have := Gr_strict_q hr.2 hq0pos.le h; linarith
  have hset : {q : ℝ | maxCDF r q = 1 - γ} = {q0} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, maxCDF_eq_Gr r q hr]
    exact ⟨huniq q, fun h => h ▸ hq0⟩
  have hpq : pairQ γ r = q0 := by rw [pairQ, hset, csInf_singleton]
  rw [hpq]
  exact ⟨hq0, hq0pos, huniq⟩

lemma pairQ_antitone (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    AntitoneOn (pairQ γ) (Set.Icc (-1) 1) := by
  intro r hr s hs hrs
  obtain ⟨hr1, hr2, -⟩ := pairQ_char hγ0 hγ hr
  obtain ⟨hs1, hs2, -⟩ := pairQ_char hγ0 hγ hs
  by_contra hlt
  push Not at hlt
  have h1 := Gr_mono_r hr.1 hrs hs.2 hr2.le (q := pairQ γ r)
  have h2 := Gr_strict_q hs.2 hr2.le hlt
  linarith

lemma pairQ_continuousOn (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ContinuousOn (pairQ γ) (Set.Icc (-1) 1) := by
  intro r0 hr0
  obtain ⟨h1, h2, -⟩ := pairQ_char hγ0 hγ hr0
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    set c := max a (pairQ γ r0 / 2)
    have hc0 : 0 ≤ c := le_trans (by linarith) (le_max_right _ _)
    have hc1 : c < pairQ γ r0 := max_lt ha (by linarith)
    have hlt : Gr r0 c < 1 - γ := h1 ▸ Gr_strict_q hr0.2 hc0 hc1
    have hev := (Gr_continuousAt_r hr0 c).eventually (gt_mem_nhds hlt)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r hr hrI
    obtain ⟨g1, -, -⟩ := pairQ_char hγ0 hγ hrI
    by_contra hle
    push Not at hle
    have := Gr_mono_q r (show pairQ γ r ≤ c from le_trans hle (le_max_left a _))
    linarith
  · intro b hb
    have hgt : 1 - γ < Gr r0 b := h1 ▸ Gr_strict_q hr0.2 h2.le hb
    have hev := (Gr_continuousAt_r hr0 b).eventually (lt_mem_nhds hgt)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r hr hrI
    obtain ⟨g1, -, -⟩ := pairQ_char hγ0 hγ hrI
    by_contra hle
    push Not at hle
    have := Gr_mono_q r hle
    linarith

/-- **Uniform tail**: for every `e > 0` there is `h ∈ (0, 1/2]` with
`1 − G(r, q_γ(r) − 2h) ≤ γ + e` for all `r ∈ [-1, 1]`. From `Gr_sub_le` and the uniform
continuity of `Φ`; it takes the place of the density bound
`Φ₂(q, q; ρ) − Φ₂(q − δ, q − δ; ρ) ≤ 2δ/√(2π)` in the proof of Proposition K.2(ii). -/
lemma pairQ_uniform_tail (hγ0 : 0 < γ) (hγ : γ < 1 / 2) {e : ℝ} (he : 0 < e) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ ∀ r ∈ Set.Icc (-1 : ℝ) 1, 1 - Gr r (pairQ γ r - 2 * h) ≤ γ + e := by
  set U := pairQ γ (-1)
  have hU : ∀ r ∈ Set.Icc (-1 : ℝ) 1, pairQ γ r ≤ U := fun r hr =>
    pairQ_antitone hγ0 hγ ⟨le_rfl, by norm_num⟩ hr hr.1
  have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := U)).uniformContinuousOn_of_continuous
    continuous_cdf_gaussian.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (e / 2) (by linarith)
  refine ⟨min (δ / 4) (1 / 2), by positivity, min_le_right _ _, fun r hr => ?_⟩
  set h := min (δ / 4) (1 / 2)
  obtain ⟨g1, g2, -⟩ := pairQ_char hγ0 hγ hr
  have hh1 : h ≤ δ / 4 := min_le_left _ _
  have hh2 : h ≤ 1 / 2 := min_le_right _ _
  have hh0 : 0 < h := by positivity
  have hx : pairQ γ r ∈ Set.Icc (-1 : ℝ) U := ⟨by linarith, hU r hr⟩
  have hy : pairQ γ r - 2 * h ∈ Set.Icc (-1 : ℝ) U := ⟨by linarith, by linarith [hU r hr]⟩
  have hd := hδc _ hx _ hy (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  rw [Real.dist_eq] at hd
  have hs := Gr_sub_le hr (show pairQ γ r - 2 * h ≤ pairQ γ r by linarith)
  have := (abs_lt.1 hd).2
  linarith

end Quantile

end KappaExampleMerged
namespace KappaExampleMerged

/-- The facts on `q_γ` stated in Appendix K: for
`0 < γ < 1/2`, on `[-1, 1]` the equation `Φ₂(q, q; r) = 1 − γ` has a unique solution, which is
`pairQ γ r` and is positive; `pairQ γ` is antitone and continuous on `[-1, 1]`; at the endpoints
`Φ(q_γ(1)) = 1 − γ` (`q_γ(1) = z_{1−γ}`) and `Φ(q_γ(-1)) = 1 − γ/2` (`q_γ(-1) = z_{1−γ/2}`). -/
theorem pairQ_spec {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    (∀ r ∈ Set.Icc (-1 : ℝ) 1, ∃! q : ℝ, maxCDF r q = 1 - γ) ∧
    (∀ r ∈ Set.Icc (-1 : ℝ) 1, maxCDF r (pairQ γ r) = 1 - γ ∧ 0 < pairQ γ r) ∧
    AntitoneOn (pairQ γ) (Set.Icc (-1) 1) ∧
    ContinuousOn (pairQ γ) (Set.Icc (-1) 1) ∧
    cdf (gaussianReal 0 1) (pairQ γ 1) = 1 - γ ∧
    cdf (gaussianReal 0 1) (pairQ γ (-1)) = 1 - γ / 2 := by
  have hI1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hIm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine ⟨fun r hr => ?_, fun r hr => ?_, pairQ_antitone hγ0 hγ, pairQ_continuousOn hγ0 hγ,
    ?_, ?_⟩
  · obtain ⟨h1, -, h3⟩ := pairQ_char hγ0 hγ hr
    refine ⟨pairQ γ r, show maxCDF r (pairQ γ r) = 1 - γ by rw [maxCDF_eq_Gr _ _ hr]; exact h1,
      fun q hq => ?_⟩
    have hq' : maxCDF r q = 1 - γ := hq
    rw [maxCDF_eq_Gr _ _ hr] at hq'
    exact h3 q hq'
  · obtain ⟨h1, h2, -⟩ := pairQ_char hγ0 hγ hr
    exact ⟨by rw [maxCDF_eq_Gr _ _ hr]; exact h1, h2⟩
  · obtain ⟨h1, -, -⟩ := pairQ_char hγ0 hγ hI1
    rwa [Gr_one] at h1
  · obtain ⟨h1, h2, -⟩ := pairQ_char hγ0 hγ hIm1
    rw [Gr_neg_one h2.le] at h1
    linarith

end KappaExampleMerged

namespace KappaExampleMerged

/-- **Correlation perturbation**, deterministic: for `2 × 2` matrices `S` (positive
semidefinite) and `Σ`, if `|S_jl − Σ_jl| ≤ d²` for `jl = 00, 11, 01` and `√Σ_jj ≥ c > 2d ≥ 0`,
then `corr2 Σ ≤ corr2 S + 2d/c + 2d²/c²`, `√S_jj ≥ c/2`, `|corr2 S| ≤ 1` and
`|√S_jj − √Σ_jj| ≤ d`. -/
lemma corr_perturb {S Sg : Matrix (Fin 2) (Fin 2) ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hdc : d < c / 2) (hS : S.PosSemidef) (hs0 : c ≤ √(Sg 0 0)) (hs1 : c ≤ √(Sg 1 1))
    (h00 : |S 0 0 - Sg 0 0| ≤ d ^ 2) (h11 : |S 1 1 - Sg 1 1| ≤ d ^ 2)
    (h01 : |S 0 1 - Sg 0 1| ≤ d ^ 2) :
    corr2 Sg ≤ corr2 S + (2 * d / c + 2 * d ^ 2 / c ^ 2) ∧ c / 2 ≤ √(S 0 0) ∧
      c / 2 ≤ √(S 1 1) ∧ |corr2 S| ≤ 1 ∧ |√(S 0 0) - √(Sg 0 0)| ≤ d ∧
      |√(S 1 1) - √(Sg 1 1)| ≤ d := by
  have hS00 : 0 ≤ S 0 0 := hS.diag_nonneg
  have hS11 : 0 ≤ S 1 1 := hS.diag_nonneg
  have hSg00 : 0 ≤ Sg 0 0 := by
    by_contra h; rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 h).le] at hs0; linarith
  have hSg11 : 0 ≤ Sg 1 1 := by
    by_contra h; rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 h).le] at hs1; linarith
  set t0 := √(S 0 0); set t1 := √(S 1 1); set s0 := √(Sg 0 0); set s1 := √(Sg 1 1)
  have hsq : ∀ x : ℝ, 0 ≤ x → √|x| ≤ d → True := fun _ _ _ => trivial
  have hd0 : |t0 - s0| ≤ d := by
    refine (MergedAppI.abs_sqrt_sub_sqrt_le hS00 hSg00).trans ?_
    rw [show d = √(d ^ 2) from (Real.sqrt_sq hd).symm]
    exact Real.sqrt_le_sqrt h00
  have hd1 : |t1 - s1| ≤ d := by
    refine (MergedAppI.abs_sqrt_sub_sqrt_le hS11 hSg11).trans ?_
    rw [show d = √(d ^ 2) from (Real.sqrt_sq hd).symm]
    exact Real.sqrt_le_sqrt h11
  have ht0 : c / 2 ≤ t0 := by linarith [(abs_le.1 hd0).1]
  have ht1 : c / 2 ≤ t1 := by linarith [(abs_le.1 hd1).1]
  have ht0p : 0 < t0 := by linarith
  have ht1p : 0 < t1 := by linarith
  have hs0p : 0 < s0 := by linarith
  have hs1p : 0 < s1 := by linarith
  -- `|S₀₁| ≤ t₀ t₁`
  have hsym : S 1 0 = S 0 1 := by
    have := hS.1.apply 0 1
    simpa using this
  have hdet : S 0 1 ^ 2 ≤ S 0 0 * S 1 1 := by
    have := hS.det_nonneg
    rw [Matrix.det_fin_two, hsym] at this
    nlinarith
  have hS01 : |S 0 1| ≤ t0 * t1 := by
    rw [← Real.sqrt_mul hS00, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdet
  have hr : |corr2 S| ≤ 1 := by
    rw [corr2, abs_div, abs_of_pos (mul_pos ht0p ht1p), div_le_one (mul_pos ht0p ht1p)]
    exact hS01
  refine ⟨?_, ht0, ht1, hr, hd0, hd1⟩
  -- `ρ − r' = (Σ₀₁ − S₀₁)/(s₀s₁) + r'(t₀t₁ − s₀s₁)/(s₀s₁)`
  set r' := corr2 S
  have hr' : S 0 1 = r' * (t0 * t1) := by
    show S 0 1 = S 0 1 / (t0 * t1) * (t0 * t1)
    field_simp
  have hs01 : 0 < s0 * s1 := mul_pos hs0p hs1p
  have hc2 : c ^ 2 ≤ s0 * s1 := by nlinarith
  have hdecomp : corr2 Sg - r' = (Sg 0 1 - S 0 1) / (s0 * s1) + r' * ((t0 * t1 - s0 * s1) / (s0 * s1)) := by
    show Sg 0 1 / (s0 * s1) - r' = _
    rw [hr']; field_simp; ring
  have hA : (Sg 0 1 - S 0 1) / (s0 * s1) ≤ d ^ 2 / c ^ 2 := by
    rw [div_le_div_iff₀ hs01 (by positivity)]
    have : Sg 0 1 - S 0 1 ≤ d ^ 2 := by linarith [(abs_le.1 h01).1]
    nlinarith
  have hB : |t0 * t1 - s0 * s1| ≤ d * (s1 + d) + s0 * d := by
    have e : t0 * t1 - s0 * s1 = (t0 - s0) * t1 + s0 * (t1 - s1) := by ring
    rw [e]
    calc |(t0 - s0) * t1 + s0 * (t1 - s1)| ≤ |t0 - s0| * t1 + s0 * |t1 - s1| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos ht1p, abs_of_pos hs0p]
      _ ≤ d * (s1 + d) + s0 * d := by
          have : t1 ≤ s1 + d := by linarith [(abs_le.1 hd1).2]
          gcongr
  have hC : r' * ((t0 * t1 - s0 * s1) / (s0 * s1)) ≤ 2 * d / c + d ^ 2 / c ^ 2 := by
    calc r' * ((t0 * t1 - s0 * s1) / (s0 * s1)) ≤ |r' * ((t0 * t1 - s0 * s1) / (s0 * s1))| :=
          le_abs_self _
      _ = |r'| * (|t0 * t1 - s0 * s1| / (s0 * s1)) := by rw [abs_mul, abs_div, abs_of_pos hs01]
      _ ≤ 1 * ((d * (s1 + d) + s0 * d) / (s0 * s1)) := by
          gcongr
      _ = d / s0 + d ^ 2 / (s0 * s1) + d / s1 := by field_simp
      _ ≤ d / c + d ^ 2 / c ^ 2 + d / c := by
          gcongr
      _ = 2 * d / c + d ^ 2 / c ^ 2 := by ring
  have e2 : 2 * d / c + 2 * d ^ 2 / c ^ 2 = d ^ 2 / c ^ 2 + (2 * d / c + d ^ 2 / c ^ 2) := by ring
  have : corr2 Sg - r' ≤ 2 * d / c + 2 * d ^ 2 / c ^ 2 := by
    rw [hdecomp, e2]; exact add_le_add hA hC
  linarith

/-- **Conditional tail bound with a random target**, real-valued form. -/
lemma tail_of_condLaw [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ) {V : ℕ → Ω → ℝ}
    (hV : ∀ n, Measurable (V n)) {ν : ℕ → Ω → Measure ℝ}
    (h : CondLawTendstoRandom P H V ν) {h1 b : ℝ} (hh1 : 0 < h1) (hb0 : 0 ≤ b)
    {Bad : ℕ → Set Ω} (hBad : Tendsto (fun n => P (Bad n)) atTop (𝓝 0))
    (hb : ∀ n ω, ω ∉ Bad n → ν n ω (Set.Ioi (-(2 * h1))) ≤ ENNReal.ofReal b)
    (hν : ∀ n ω, IsProbabilityMeasure (ν n ω)) :
    limsup (fun n => P {ω | -h1 < V n ω}) atTop ≤ ENNReal.ofReal (b + h1) := by
  set A : Set ℝ := Set.Ioi (-h1)
  have hA : MeasurableSet A := measurableSet_Ioi
  set C : ℕ → Set Ω := fun n =>
    Bad n ∪ {ω | h1 ≤ levyProkhorovDist (condLaw P (H n) (V n) ω) (ν n ω)}
  have hC : Tendsto (fun n => P (C n)) atTop (𝓝 0) := by
    have hsum := hBad.add (h.2 h1 hh1)
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => measure_union_le _ _
  have hpt : ∀ n ω, condExpKernel P (H n) ω (V n ⁻¹' A)
      ≤ ENNReal.ofReal (b + h1) + (C n).indicator 1 ω := by
    intro n ω
    by_cases hω : ω ∈ C n
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      exact prob_le_one.trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      simp only [C, Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hω
      obtain ⟨hbad, hlp⟩ := hω
      have := isProbabilityMeasure_condLaw (m₀ := H n) P (hV n) ω
      have := hν n ω
      have hE : levyProkhorovEDist (condLaw P (H n) (V n) ω) (ν n ω) < ENNReal.ofReal h1 := by
        rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff hh1).2 hlp
      have h2 := left_measure_le_of_levyProkhorovEDist_lt hE hA
      rw [ENNReal.toReal_ofReal hh1.le] at h2
      have hth : Metric.thickening h1 A ⊆ Set.Ioi (-(2 * h1)) := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
        simp only [A, Set.mem_Ioi] at hy ⊢
        rw [Real.dist_eq] at hxy
        linarith [(abs_lt.1 hxy).1]
      calc condExpKernel P (H n) ω (V n ⁻¹' A) = condLaw P (H n) (V n) ω A := by
            rw [condLaw, Measure.map_apply (hV n) hA]
        _ ≤ ν n ω (Metric.thickening h1 A) + ENNReal.ofReal h1 := h2
        _ ≤ ENNReal.ofReal b + ENNReal.ofReal h1 :=
            add_le_add ((measure_mono hth).trans (hb n ω hbad)) le_rfl
        _ = ENNReal.ofReal (b + h1) := (ENNReal.ofReal_add hb0 hh1.le).symm
  have hint : ∀ n, ∫⁻ ω, condExpKernel P (H n) ω (V n ⁻¹' A) ∂P = P (V n ⁻¹' A) := by
    intro n
    have hSm : MeasurableSet (V n ⁻¹' A) := hV n hA
    have hmeas : Measurable[H n] (fun ω => condExpKernel P (H n) ω (V n ⁻¹' A)) :=
      Kernel.measurable_coe _ hSm
    rw [← lintegral_trim (hH n) hmeas, ← Measure.bind_apply hSm (Kernel.aemeasurable _),
      condExpKernel_comp_trim (hH n)]
  have hle : ∀ n, P {ω | -h1 < V n ω} ≤ ENNReal.ofReal (b + h1) + P (C n) := by
    intro n
    calc P {ω | -h1 < V n ω} = P (V n ⁻¹' A) := rfl
      _ = ∫⁻ ω, condExpKernel P (H n) ω (V n ⁻¹' A) ∂P := (hint n).symm
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (b + h1) + (C n).indicator 1 ω) ∂P := lintegral_mono (hpt n)
      _ = ENNReal.ofReal (b + h1) + ∫⁻ ω, (C n).indicator 1 ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (b + h1) + P (C n) := add_le_add le_rfl (lintegral_indicator_one_le _)
  calc limsup (fun n => P {ω | -h1 < V n ω}) atTop
      ≤ limsup (fun n => ENNReal.ofReal (b + h1) + P (C n)) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = ENNReal.ofReal (b + h1) := by
        have := (tendsto_const_nhds (x := ENNReal.ofReal (b + h1))).add hC
        rw [add_zero] at this
        exact this.limsup_eq

/-- Standardizing a `2 × 2` covariance by its diagonal. -/
lemma diag_std {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (h0 : 0 < S 0 0)
    (h1 : 0 < S 1 1) :
    Matrix.diagonal (fun j => 1 / √(S j j)) * S * (Matrix.diagonal (fun j => 1 / √(S j j)))ᵀ
      = !![1, corr2 S; corr2 S, 1] := by
  have hsym : S 1 0 = S 0 1 := by
    have := hS.1.apply 0 1
    simpa using this
  have e0 : √(S 0 0) * √(S 0 0) = S 0 0 := Real.mul_self_sqrt h0.le
  have e1 : √(S 1 1) * √(S 1 1) = S 1 1 := Real.mul_self_sqrt h1.le
  have p0 : 0 < √(S 0 0) := Real.sqrt_pos.2 h0
  have p1 : 0 < √(S 1 1) := Real.sqrt_pos.2 h1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal, corr2, hsym] <;> field_simp <;>
    linarith

/-- Tail of the standardized Gaussian target. -/
lemma target_tail {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (h0 : 0 < S 0 0)
    (h1 : 0 < S 1 1) (Q h : ℝ) :
    ((multivariateGaussian 0 (Matrix.diagonal (fun j => 1 / √(S j j)) * S *
      (Matrix.diagonal (fun j => 1 / √(S j j)))ᵀ)).map
        (fun z : EuclideanSpace ℝ (Fin 2) => max (z 0) (z 1) - Q)) (Set.Ioi (-(2 * h)))
      = ENNReal.ofReal (1 - maxCDF (corr2 S) (Q - 2 * h)) := by
  rw [diag_std hS h0 h1]
  have hc : ∀ i : Fin 2, Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x i) :=
    fun i => by fun_prop
  have hg : Measurable (fun z : EuclideanSpace ℝ (Fin 2) => max (z 0) (z 1) - Q) :=
    ((hc 0).max (hc 1)).sub_const _
  have hset : (fun z : EuclideanSpace ℝ (Fin 2) => max (z 0) (z 1) - Q) ⁻¹' Set.Ioi (-(2 * h))
      = {x : EuclideanSpace ℝ (Fin 2) | max (x 0) (x 1) ≤ Q - 2 * h}ᶜ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_le]; constructor <;> intro hx <;> linarith
  have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | max (x 0) (x 1) ≤ Q - 2 * h} :=
    measurableSet_le ((hc 0).max (hc 1)) measurable_const
  rw [Measure.map_apply hg measurableSet_Ioi, hset, prob_compl_eq_one_sub hms, maxCDF,
    ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal]

lemma abs_corr2_le_one {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) : |corr2 S| ≤ 1 := by
  have hS00 : 0 ≤ S 0 0 := hS.diag_nonneg
  have hS11 : 0 ≤ S 1 1 := hS.diag_nonneg
  have hsym : S 1 0 = S 0 1 := by
    have := hS.1.apply 0 1
    simpa using this
  have hdet : S 0 1 ^ 2 ≤ S 0 0 * S 1 1 := by
    have := hS.det_nonneg
    rw [Matrix.det_fin_two, hsym] at this
    nlinarith
  have hS01 : |S 0 1| ≤ √(S 0 0) * √(S 1 1) := by
    rw [← Real.sqrt_mul hS00, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdet
  rcases (mul_nonneg (Real.sqrt_nonneg (S 0 0)) (Real.sqrt_nonneg (S 1 1))).eq_or_lt with h | h
  · rw [corr2, ← h, div_zero, abs_zero]; exact zero_le_one
  · rw [corr2, abs_div, abs_of_pos h, div_le_one h]; exact hS01

lemma clampR_mem (r : ℝ) : clampR r ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampR_of_mem {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) : clampR r = r := by
  rw [clampR, min_eq_right hr.2, max_eq_right hr.1]

lemma continuous_clampR : Continuous clampR := by unfold clampR; fun_prop

lemma continuous_pairQ_clamp {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    Continuous (fun r => pairQ γ (clampR r)) :=
  (pairQ_continuousOn hγ0 hγ).comp_continuous continuous_clampR clampR_mem

lemma dist_max_le (Q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (max (x 0) (x 1) - Q) (max (y 0) (y 1) - Q) ≤ 1 * dist x y := by
  rw [Real.dist_eq, one_mul, dist_eq_norm, sub_sub_sub_cancel_right]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have := PiLp.norm_apply_le (x - y) 0
    simpa [Real.norm_eq_abs] using this
  · have := PiLp.norm_apply_le (x - y) 1
    simpa [Real.norm_eq_abs] using this

end KappaExampleMerged

open KappaExampleMerged in
/-- Proposition K.2, **case (ii)**: `J = 2` and `q̂ = q_γ(ρ̄)`, `ρ̄ = max{-1, min{1, ρ̂}}`.
Under the conditions of the proposition (`MergedConditions` with `J = 2`, read as in case (i):
retained forms, and the negligibility condition (E.8) not assumed; see `Merged.lean`):
* (K.9) conditionally on `𝓗`, `(√m(R̂²_j − ϑ_j))_{j=1,2} ⇒ N(0, Σ + o_p(1))`
  (`MergedJointCLT`, random-target reading), and `ϑ_j ≤ R̃²_*` for every `j`, `n`, `ω`;
* for any standard errors with `σ̂_j ≥ s_j − o_p(1)` (`j = 1, 2`) and any correlation estimate
  with `ρ̂ ≤ ρ + o_p(1)`, `ρ = Σ₁₂/(s₁s₂)` (`corr2` of `Σ`), and every `0 < γ < 1/2`,
  (K.10) with `q̂ = q_γ(ρ̄)` is an asymptotic one-sided `(1 − γ)` lower confidence
  bound for `R̃²_*`: `limsup P(R̃²_* < max{0, max_j(R̂²_j − q̂ σ̂_j/√m)}) ≤ γ`.
`v` is `σ_ε²`. `P` of a possibly non-measurable event is the outer measure: neither `σ̂_j` nor
`ρ̂` needs to be measurable. -/
theorem paper_prop_merged_app_case_ii [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (K : (n : ℕ) → Fin 2 → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (v δ Cmom : ℝ)
    (SL SQ : Finset (Fin 2)) (ρL ρQ : Matrix (Fin 2) (Fin 2) ℝ)
    (h : MergedConditions P E K v δ Cmom SL SQ ρL ρQ) :
    MergedJointCLT P E K v ∧
      (∀ n j ω, (E n).mgTheta (K n) v j ω ≤ (E n).Rtilde2 v ω) ∧
      ∀ (σh : (n : ℕ) → Fin 2 → Ω → ℝ) (rh : ℕ → Ω → ℝ),
        (∀ j, LiminfGeInProb P (fun n ω => σh n j ω) (fun n ω => (E n).mgs (K n) v j ω)) →
        LiminfGeInProb P (fun n ω => corr2 ((E n).mgSigma (K n) v ω)) rh →
        ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
          limsup (fun n => P {ω | (E n).Rtilde2 v ω <
            (E n).mgLB (K n) (pairQ γ (clampR (rh n ω))) (σh n) ω}) atTop
            ≤ ENNReal.ofReal γ := by
  classical
  obtain ⟨c1, c2, -⟩ := paper_prop_merged_app_case_i hHH E K v δ Cmom SL SQ ρL ρQ h
  refine ⟨c1, c2, ?_⟩
  intro σh rh hσh hrh γ hγ0 hγ
  have hσ : 0 < v := (h.homosk 0).sigEps_pos
  have hHle : ∀ n, (E n).H ≤ mΩ := fun n => (h.homosk n).H_le
  obtain ⟨hPSD, hErr, hCGm, hStatm, hS⟩ := MergedAppI.joint_clt hHH E K v δ Cmom SL SQ ρL ρQ h
  set S : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun n ω => MergedAppI.cmat (E n) (K n) v SL SQ ω
    * MergedAppI.gam SL SQ ρL ρQ * (MergedAppI.cmat (E n) (K n) v SL SQ ω)ᵀ with hSdef
  set Sg : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun n ω => (E n).mgSigma (K n) v ω with hSgdef
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω => (E n).mgStat (K n) v ω with hXdef
  have hSm : ∀ n i j, Measurable[(E n).H] (fun ω => S n ω i j) := hCGm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hγ0.le hε'.le]
  set e' : ℝ := (ε : ℝ) / 4 with he'
  have he'0 : 0 < e' := by positivity
  -- the margin `h₁` from the uniform tail (`pairQ_uniform_tail`)
  obtain ⟨h0, hh0, -, htail0⟩ := pairQ_uniform_tail hγ0 hγ he'0
  set h1 : ℝ := min h0 e' with hh1def
  have hh1 : 0 < h1 := lt_min hh0 he'0
  have htail : ∀ r ∈ Set.Icc (-1 : ℝ) 1, 1 - Gr r (pairQ γ r - 2 * h1) ≤ γ + e' := by
    intro r hr
    have := Gr_mono_q r (show pairQ γ r - 2 * h0 ≤ pairQ γ r - 2 * h1 by
      linarith [min_le_left h0 e'])
    linarith [htail0 r hr]
  -- nondegeneracy constant `c`
  obtain ⟨ca, hca, hsca⟩ := h.s_nondeg 0
  obtain ⟨cb, hcb, hscb⟩ := h.s_nondeg 1
  set c : ℝ := min ca cb with hcdef
  have hc : 0 < c := lt_min hca hcb
  -- quantile bounds and uniform continuity
  set U : ℝ := pairQ γ (-1) with hUdef
  have hqpos : ∀ r ∈ Set.Icc (-1 : ℝ) 1, 0 < pairQ γ r := fun r hr =>
    (pairQ_char hγ0 hγ hr).2.1
  have hqU : ∀ r ∈ Set.Icc (-1 : ℝ) 1, pairQ γ r ≤ U := fun r hr =>
    pairQ_antitone hγ0 hγ ⟨le_rfl, by norm_num⟩ hr hr.1
  have hU0 : 0 < U := hqpos _ ⟨le_rfl, by norm_num⟩
  obtain ⟨a, ha, hac⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (pairQ_continuousOn hγ0 hγ)) (h1 / 2) (by positivity)
  -- choice of `d`
  obtain ⟨d, hd0, hdc, hda, hdU⟩ : ∃ d : ℝ, 0 < d ∧ d < c / 2 ∧
      d + (2 * d / c + 2 * d ^ 2 / c ^ 2) < a ∧ 4 * U * d / c < h1 / 2 := by
    have hcont1 : Continuous fun d : ℝ => d + (2 * d / c + 2 * d ^ 2 / c ^ 2) := by fun_prop
    have hcont2 : Continuous fun d : ℝ => 4 * U * d / c := by fun_prop
    have e1 := (hcont1.tendsto 0).eventually (gt_mem_nhds (show (fun d : ℝ =>
      d + (2 * d / c + 2 * d ^ 2 / c ^ 2)) 0 < a by simp [ha]))
    have e2 := (hcont2.tendsto 0).eventually (gt_mem_nhds (show (fun d : ℝ =>
      4 * U * d / c) 0 < h1 / 2 by simp; positivity))
    have e3 : ∀ᶠ d in 𝓝 (0 : ℝ), d < c / 2 := gt_mem_nhds (by positivity)
    obtain ⟨d, ⟨⟨h1', h2'⟩, h3'⟩, h4'⟩ :=
      ((((e1.and e2).and e3).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨d, h4', h3', h1', h2'⟩
  -- standardized statistic and the moving threshold
  set Dm : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun n ω =>
    Matrix.diagonal (fun j => 1 / √(S n ω j j)) with hDmdef
  set Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω =>
    WithLp.toLp 2 (Dm n ω *ᵥ WithLp.ofLp (X n ω)) with hZdef
  set Q : ℕ → Ω → ℝ := fun n ω => pairQ γ (clampR (corr2 (S n ω))) with hQdef
  set V : ℕ → Ω → ℝ := fun n ω => max (Z n ω 0) (Z n ω 1) - Q n ω with hVdef
  -- `t_j ≥ c/2` with probability → 1
  have htc : ∀ j : Fin 2, Tendsto (fun n => P {ω | √(S n ω j j) < c / 2}) atTop (𝓝 0) := by
    intro j
    have hsj : Tendsto (fun n => P {ω | √(Sg n ω j j) < c}) atTop (𝓝 0) := by
      have hmono : ∀ c' : ℝ, c ≤ c' → Tendsto (fun n => P {ω | √(Sg n ω j j) < c'}) atTop (𝓝 0) →
          Tendsto (fun n => P {ω | √(Sg n ω j j) < c}) atTop (𝓝 0) := fun c' hcc' h' =>
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
          fun n => measure_mono fun ω (hω : √(Sg n ω j j) < c) =>
            (show √(Sg n ω j j) < c' by linarith)
      fin_cases j
      · exact hmono ca (min_le_left _ _) hsca
      · exact hmono cb (min_le_right _ _) hscb
    have her := hErr j j ((c / 2) ^ 2) (by positivity)
    have hsum := hsj.add her
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h1' := MergedAppI.abs_sqrt_sub_sqrt_le (hPSD n ω).diag_nonneg
      (MergedAppI.mgSigma_diag_nonneg (E n) (K n) hσ j ω) (a := S n ω j j)
    have h2' : √|S n ω j j - Sg n ω j j| < c / 2 := by
      rw [show c / 2 = √((c / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_lt_sqrt (abs_nonneg _) hcon.2
    have := (abs_le.1 h1').1
    linarith [hcon.1]
  -- (b) conditional law of `V` and the tail bound (`target_tail`, `tail_of_condLaw`)
  have hDmeas : ∀ n i j, Measurable[(E n).H] (fun ω => Dm n ω i j) := by
    intro n i j
    simp only [hDmdef, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; exact measurable_const.div (hSm n i i).sqrt
    · exact measurable_const
  have hDbdd : ∀ i j, BigOP P (fun n ω => Dm n ω i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine (MergedAppI.bigOP_one_div_of_away (τ := fun n ω => √(S n ω i i))
        (fun _ _ => Real.sqrt_nonneg _) (half_pos hc) (htc i)).congr' fun n ω => ?_
      simp [hDmdef]
    · refine (BigOP.of_bigO1 (P := P) (a := fun _ => 0)
        ⟨0, Eventually.of_forall fun _ => by simp⟩).congr' fun n ω => ?_
      simp [hDmdef, hij]
  have hZlaw := CondLawTendstoRandom.map_mulVec_gaussian hHle hStatm hPSD hDmeas hDbdd hS
  have hXc : ∀ n (j : Fin 2), Measurable (fun ω => (X n ω).ofLp j) := fun n j =>
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp j).comp (hStatm n)
  have hZm : ∀ n, Measurable (Z n) := by
    intro n
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).measurable.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      ((hDmeas n i j).mono (hHle n) le_rfl).mul (hXc n j)
  have hQm : ∀ n, Measurable[(E n).H] (Q n) := by
    intro n
    have hc2 : Measurable[(E n).H] (fun ω => corr2 (S n ω)) := by
      simp only [corr2]
      exact (hSm n 0 1).div ((hSm n 0 0).sqrt.mul (hSm n 1 1).sqrt)
    exact (continuous_pairQ_clamp hγ0 hγ).measurable.comp hc2
  have hVlaw := hZlaw.map_param (Θ := ℝ) hZm (fun _ _ => inferInstance) hQm
    (fun n => ae_condExpKernel_eq_self (hHle n) (hQm n))
    (g := fun q z => max (z 0) (z 1) - q)
    (show Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => max (p.2 0) (p.2 1) - p.1) by
      fun_prop)
    (L := fun _ => 1) (fun q x y => dist_max_le q x y)
    (BigOP.of_bigO1 (a := fun _ => 1) ⟨1, Eventually.of_forall fun _ => by simp⟩)
  have hZc : ∀ n (j : Fin 2), Measurable (fun ω => Z n ω j) := fun n j =>
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) => x j).comp (hZm n)
  have hVm : ∀ n, Measurable (V n) := fun n =>
    ((hZc n 0).max (hZc n 1)).sub ((hQm n).mono (hHle n) le_rfl)
  set Bad' : ℕ → Set Ω := fun n => {ω | S n ω 0 0 ≤ 0} ∪ {ω | S n ω 1 1 ≤ 0} with hBad'def
  have hBad' : Tendsto (fun n => P (Bad' n)) atTop (𝓝 0) := by
    have hsum := (htc 0).add (htc 1)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [hBad'def, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with h' | h'
    · left; rw [Real.sqrt_eq_zero_of_nonpos h']; positivity
    · right; rw [Real.sqrt_eq_zero_of_nonpos h']; positivity
  have hb : ∀ n ω, ω ∉ Bad' n → (fun n ω => (multivariateGaussian 0 (Dm n ω * S n ω * (Dm n ω)ᵀ)).map
      ((fun q (z : EuclideanSpace ℝ (Fin 2)) => max (z 0) (z 1) - q) (Q n ω))) n ω
        (Set.Ioi (-(2 * h1))) ≤ ENNReal.ofReal (γ + e') := by
    intro n ω hω
    simp only [hBad'def, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
    have hr'I : corr2 (S n ω) ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (abs_corr2_le_one (hPSD n ω))
    simp only [hDmdef]
    rw [target_tail (hPSD n ω) hω.1 hω.2, hQdef]
    simp only
    rw [clampR_of_mem hr'I, maxCDF_eq_Gr _ _ hr'I]
    exact ENNReal.ofReal_le_ofReal (htail _ hr'I)
  have hK7 := tail_of_condLaw hHle hVm hVlaw hh1 (by positivity) hBad' hb
    (fun _ _ => inferInstance)
  -- (a) the bad events
  set Bad : ℕ → Set Ω := fun n =>
    (({ω | √(Sg n ω 0 0) < c} ∪ {ω | √(Sg n ω 1 1) < c}) ∪
      ({ω | d ^ 2 ≤ |S n ω 0 0 - Sg n ω 0 0|} ∪ {ω | d ^ 2 ≤ |S n ω 1 1 - Sg n ω 1 1|})) ∪
    (({ω | d ^ 2 ≤ |S n ω 0 1 - Sg n ω 0 1|} ∪ {ω | σh n 0 ω < √(Sg n ω 0 0) - d}) ∪
      ({ω | σh n 1 ω < √(Sg n ω 1 1) - d} ∪ {ω | corr2 (Sg n ω) < rh n ω - d})) with hBaddef
  have tu : ∀ {A B : ℕ → Set Ω}, Tendsto (fun n => P (A n)) atTop (𝓝 0) →
      Tendsto (fun n => P (B n)) atTop (𝓝 0) → Tendsto (fun n => P (A n ∪ B n)) atTop (𝓝 0) := by
    intro A B hA hB
    have hsum := hA.add hB
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => measure_union_le _ _
  have hs' : ∀ j : Fin 2, Tendsto (fun n => P {ω | √(Sg n ω j j) < c}) atTop (𝓝 0) := by
    intro j
    have hmono : ∀ c' : ℝ, c ≤ c' → Tendsto (fun n => P {ω | √(Sg n ω j j) < c'}) atTop (𝓝 0) →
        Tendsto (fun n => P {ω | √(Sg n ω j j) < c}) atTop (𝓝 0) := fun c' hcc' h' =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
        fun n => measure_mono fun ω (hω : √(Sg n ω j j) < c) =>
          (show √(Sg n ω j j) < c' by linarith)
    fin_cases j
    · exact hmono ca (min_le_left _ _) hsca
    · exact hmono cb (min_le_right _ _) hscb
  have hBad : Tendsto (fun n => P (Bad n)) atTop (𝓝 0) :=
    tu (tu (tu (hs' 0) (hs' 1)) (tu (hErr 0 0 _ (by positivity)) (hErr 1 1 _ (by positivity))))
      (tu (tu (hErr 0 1 _ (by positivity)) (hσh 0 d hd0)) (tu (hσh 1 d hd0) (hrh d hd0)))
  -- (c) off the bad events, a violation of the bound forces `V > −h₁`
  have hm_ev : ∀ᶠ n in atTop, 0 < (E n).m := h.m_tendsto.eventually_gt_atTop 0
  have hincl : ∀ n, 0 < (E n).m → ∀ ω,
      (E n).Rtilde2 v ω < (E n).mgLB (K n) (pairQ γ (clampR (rh n ω))) (σh n) ω →
      ω ∈ {ω | -h1 < V n ω} ∪ Bad n := by
    intro n hn ω hω
    by_cases hB : ω ∈ Bad n
    · exact Or.inr hB
    left
    simp only [hBaddef, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hB
    obtain ⟨⟨⟨hs0, hs1⟩, h00, h11⟩, ⟨h01, hσ0⟩, hσ1, hrhω⟩ := hB
    obtain ⟨hcorr, ht0, ht1, habs, hd0', hd1'⟩ :=
      corr_perturb hc hd0.le hdc (hPSD n ω) hs0 hs1 h00.le h11.le h01.le
    set qh := pairQ γ (clampR (rh n ω)) with hqh
    -- some `j` with `q̂ σ̂_j < X_j` (as in case (i))
    obtain ⟨j, hj⟩ : ∃ j, qh * σh n j ω < X n ω j := by
      have h0 := MergedAppI.Rtilde2_nonneg (E n) hσ ω
      have hlt : (E n).Rtilde2 v ω < ⨆ j, ((E n).mgR2 (K n) j ω
          - qh * σh n j ω / Real.sqrt ((E n).m : ℝ)) := by
        unfold Experiment.mgLB at hω
        rcases le_total (⨆ j, ((E n).mgR2 (K n) j ω
            - qh * σh n j ω / Real.sqrt ((E n).m : ℝ))) 0 with hle0 | hle0
        · rw [max_eq_left hle0] at hω; linarith
        · rwa [max_eq_right hle0] at hω
      obtain ⟨j, hj'⟩ := exists_lt_of_lt_ciSup hlt
      refine ⟨j, ?_⟩
      have hth := MergedAppI.theta_le (E n) (K n) hσ j ω
      have hsm : 0 < Real.sqrt ((E n).m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      have h3 : qh * σh n j ω / Real.sqrt ((E n).m : ℝ)
          < (E n).mgR2 (K n) j ω - (E n).mgTheta (K n) v j ω := by linarith
      rw [div_lt_iff₀ hsm] at h3
      show qh * σh n j ω < Real.sqrt ((E n).m : ℝ)
        * ((E n).mgR2 (K n) j ω - (E n).mgTheta (K n) v j ω)
      linarith
    set r' := corr2 (S n ω) with hr'def
    have hr'I : r' ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 habs
    have hQω : Q n ω = pairQ γ r' := by simp only [hQdef]; rw [clampR_of_mem hr'I]
    set δ' := d + (2 * d / c + 2 * d ^ 2 / c ^ 2) with hδ'
    have hδ'0 : 0 ≤ δ' := by positivity
    set r'' := min 1 (r' + δ') with hr''
    have hr''I : r'' ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_min (by norm_num) (by linarith [hr'I.1]), min_le_left _ _⟩
    have hcl : clampR (rh n ω) ≤ r'' := by
      refine max_le hr''I.1 (min_le_min_left 1 ?_)
      linarith
    have hq1 : pairQ γ r'' ≤ qh := pairQ_antitone hγ0 hγ (clampR_mem _) hr''I hcl
    have hdist : dist r'' r' < a := by
      have h1' : r' ≤ r'' := le_min hr'I.2 (by linarith)
      have h2' : r'' ≤ r' + δ' := min_le_right _ _
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hq2 := hac r'' hr''I r' hr'I hdist
    rw [Real.dist_eq] at hq2
    have hq3 : pairQ γ r' - h1 / 2 < qh := by linarith [(abs_lt.1 hq2).1]
    have hqh0 : 0 < qh := hqpos _ (clampR_mem _)
    have hqhU : qh ≤ U := hqU _ (clampR_mem _)
    -- scale transfer
    have htj : c / 2 ≤ √(S n ω j j) ∧ √(Sg n ω j j) - d ≤ σh n j ω ∧
        |√(S n ω j j) - √(Sg n ω j j)| ≤ d := by
      fin_cases j
      · exact ⟨ht0, hσ0, hd0'⟩
      · exact ⟨ht1, hσ1, hd1'⟩
    obtain ⟨htj1, htj2, htj3⟩ := htj
    set t := √(S n ω j j) with htdef
    have ht0' : 0 < t := by linarith
    have hσt : t - 2 * d ≤ σh n j ω := by linarith [(abs_le.1 htj3).2]
    have hkey : (pairQ γ r' - h1) * t < X n ω j := by
      have e1 : qh * (t - 2 * d) ≤ qh * σh n j ω := mul_le_mul_of_nonneg_left hσt hqh0.le
      have e2 : 2 * d * U * 4 < h1 * c := by
        have := hdU
        rw [div_lt_iff₀ hc] at this
        linarith
      have e3 : 2 * d * qh ≤ 2 * d * U := mul_le_mul_of_nonneg_left hqhU (by positivity)
      have e4 : h1 / 2 * (c / 2) ≤ (qh - pairQ γ r' + h1) * t := by
        have : h1 / 2 ≤ qh - pairQ γ r' + h1 := by linarith
        exact mul_le_mul this htj1 (by positivity) (by linarith)
      have e1' : qh * (t - 2 * d) = qh * t - 2 * d * qh := by ring
      have e4' : (qh - pairQ γ r' + h1) * t = qh * t - (pairQ γ r' - h1) * t := by ring
      linarith
    have hZj : Z n ω j = X n ω j / t := by
      simp only [hZdef, hDmdef, Matrix.mulVec_diagonal]
      show 1 / √(S n ω j j) * (X n ω).ofLp j = X n ω j / t
      rw [htdef]; field_simp
    have hZgt : pairQ γ r' - h1 < Z n ω j := by
      rw [hZj, lt_div_iff₀ ht0']; exact hkey
    have hmax : Z n ω j ≤ max (Z n ω 0) (Z n ω 1) := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    show -h1 < max (Z n ω 0) (Z n ω 1) - Q n ω
    rw [hQω]; linarith
  -- (d) assemble
  have hle : ∀ᶠ n in atTop, P {ω | (E n).Rtilde2 v ω <
      (E n).mgLB (K n) (pairQ γ (clampR (rh n ω))) (σh n) ω}
        ≤ P {ω | -h1 < V n ω} + P (Bad n) := by
    filter_upwards [hm_ev] with n hn
    exact (measure_mono fun ω hω => hincl n hn ω hω).trans (measure_union_le _ _)
  have hBad0 : limsup (fun n => P (Bad n)) atTop = 0 := hBad.limsup_eq
  calc limsup (fun n => P {ω | (E n).Rtilde2 v ω <
        (E n).mgLB (K n) (pairQ γ (clampR (rh n ω))) (σh n) ω}) atTop
      ≤ limsup (fun n => P {ω | -h1 < V n ω} + P (Bad n)) atTop := limsup_le_limsup hle
    _ ≤ limsup (fun n => P {ω | -h1 < V n ω}) atTop + limsup (fun n => P (Bad n)) atTop :=
        ENNReal.limsup_add_le _ _
    _ ≤ ENNReal.ofReal (γ + e' + h1) + 0 := by rw [hBad0]; exact add_le_add hK7 le_rfl
    _ ≤ ENNReal.ofReal (γ + ε) := by
        rw [add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have : h1 ≤ e' := min_le_right _ _
        linarith

/-! ## Case (ii) of Lemma K.1 and Corollary K.2 -/

open KappaExampleMerged in
/-- Lemma K.1, consequence, with **case (ii)** of Proposition K.2. With `J = 2`: if, for each
`j`, the conditions of case (a) of Theorem I.1 hold for `K̂_j` (`MainCaseAConditions`, with its
own finite penalty grid `Kg n j` containing the reporting penalty `z j`) and the conditions of
Proposition K.2 hold (`MergedConditions`, which contains the nondegeneracy of `s_j`), then the
pivotal standard errors `σ̂_j = σ̂_{R²,j}` (`Experiment.sigHat`) satisfy `σ̂_j ≥ s_j − o_p(1)`,
the joint CLT and `ϑ_j ≤ R̃²_*` hold, and for every correlation estimate with
`ρ̂ ≤ ρ + o_p(1)` (`ρ = corr2 Σ`) and every `0 < γ < 1/2`, (K.10) with these `σ̂_j`
and `q̂ = q_γ(ρ̄)`, `ρ̄ = max{-1, min{1, ρ̂}}`, is an asymptotic one-sided `(1 − γ)` lower
confidence bound for `R̃²_*`. Case (i) is `paper_lem_merged_pivotal_b`. -/
theorem paper_lem_merged_pivotal_case_ii [StandardBorelSpace Ω]
    (hHH : Assumed.HallHeydeCor31) {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω) (K : (n : ℕ) → Fin 2 → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (v δ Cmom : ℝ) (SL SQ : Finset (Fin 2)) (ρL ρQ : Matrix (Fin 2) (Fin 2) ℝ)
    {ι : Fin 2 → Type} [∀ j, Fintype (ι j)]
    (Kg : (n : ℕ) → (j : Fin 2) → ι j → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : (j : Fin 2) → ι j)
    (hmain : ∀ j, MainCaseAConditions P (fun n => (E n).withK (K n j)) v δ Cmom
      (fun n => Kg n j) (z j))
    (h : MergedConditions P E K v δ Cmom SL SQ ρL ρQ) :
    (∀ j, LiminfGeInProb P (fun n ω => ((E n).withK (K n j)).sigHat (Kg n j) ω)
        (fun n ω => (E n).mgs (K n) v j ω)) ∧
      MergedJointCLT P E K v ∧
      (∀ n j ω, (E n).mgTheta (K n) v j ω ≤ (E n).Rtilde2 v ω) ∧
      ∀ rh : ℕ → Ω → ℝ,
        LiminfGeInProb P (fun n ω => corr2 ((E n).mgSigma (K n) v ω)) rh →
        ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
          limsup (fun n => P {ω | (E n).Rtilde2 v ω <
            (E n).mgLB (K n) (pairQ γ (clampR (rh n ω)))
              (fun j ω => ((E n).withK (K n j)).sigHat (Kg n j) ω) ω}) atTop
            ≤ ENNReal.ofReal γ := by
  have hl := merged_pivotal_liminf E K v δ Cmom Kg z hmain
  obtain ⟨hclt, hth, hlb⟩ :=
    paper_prop_merged_app_case_ii hHH E K v δ Cmom SL SQ ρL ρQ h
  exact ⟨hl, hclt, hth, fun rh hrh => hlb _ rh hl hrh⟩

open KappaExampleMerged in
/-- Corollary K.2, **case (ii)**. With `J = 2` feature maps, `K̄_j = (1/6) ∑_{ℓ=1}^6 K̂_{ℓ,j}`
(`lagAvg` of the lag kernels `Kl n ℓ j`) and penalty family
`u ↦ K̄_j(u) = (1/6) ∑_ℓ K̂_{ℓ,j}(u)`: if the conditions of Proposition K.2 hold for `(K̄_j)_j`
and those of Lemma K.1 hold for each `K̄_j`, then for every correlation estimate with
`ρ̂ ≤ ρ + o_p(1)` (`ρ = corr2 Σ` of the averaged kernels) and every `0 < γ < 1/2`,
(K.10) with `R̂²_j` and `σ̂_j = σ̂_{R²,j}` computed from `K̄_j` and
`q̂ = q_γ(max{-1, min{1, ρ̂}})` is an asymptotic one-sided `(1 − γ)` lower confidence bound for
`R̃²_*`. As in case (i) (`paper_cor_merged_ensemble`), the ridge structure of `K̂_{ℓ,j}` is not
modeled: only the averaging matters. -/
theorem paper_cor_merged_ensemble_case_ii [StandardBorelSpace Ω]
    (hHH : Assumed.HallHeydeCor31) {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Experiment Ω)
    (Kl : (n : ℕ) → Fin 6 → Fin 2 → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    {ι : Fin 2 → Type} [∀ j, Fintype (ι j)]
    (Kgl : (n : ℕ) → (j : Fin 2) → Fin 6 → ι j → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : (j : Fin 2) → ι j) (v δ Cmom : ℝ)
    (SL SQ : Finset (Fin 2)) (ρL ρQ : Matrix (Fin 2) (Fin 2) ℝ)
    (h : MergedConditions P E (fun n j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) v δ Cmom
      SL SQ ρL ρQ)
    (hmain : ∀ j, MainCaseAConditions P
      (fun n => (E n).withK (fun ω => lagAvg (fun ℓ => Kl n ℓ j ω))) v δ Cmom
      (fun n u ω => lagAvg (fun ℓ => Kgl n j ℓ u ω)) (z j)) :
    ∀ rh : ℕ → Ω → ℝ,
      LiminfGeInProb P (fun n ω => corr2 ((E n).mgSigma
        (fun j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) v ω)) rh →
      ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
        limsup (fun n => P {ω | (E n).Rtilde2 v ω <
          (E n).mgLB (fun j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) (pairQ γ (clampR (rh n ω)))
            (fun j ω => ((E n).withK (fun ω => lagAvg (fun ℓ => Kl n ℓ j ω))).sigHat
              (fun u ω => lagAvg (fun ℓ => Kgl n j ℓ u ω)) ω) ω}) atTop
          ≤ ENNReal.ofReal γ :=
  (paper_lem_merged_pivotal_case_ii hHH E (fun n j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) v δ Cmom
    SL SQ ρL ρQ (fun n j u ω => lagAvg (fun ℓ => Kgl n j ℓ u ω)) z hmain h).2.2.2

end LimitsToLearning
