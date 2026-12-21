import Mathlib

/-!
# Gaussian integration by parts, the Gaussian Poincaré inequality, and Lemma G.1

* `paper_lem_gauss_interp`: **Lemma G.1** (Gaussian interpolation).

Results used by the random-feature modules `RFCoupling` and `RFFeedbackClt`:

* `gaussian_coord_ibp`: coordinate Gaussian integration by parts (Stein's lemma) under the
  standard Gaussian law `γ n` on `ℝⁿ`.
* `gaussian_poincare`: Gaussian Poincaré inequality with constant `1`.
* `gauss_interp_prod`: Lemma G.1 on the canonical product space `γ n ⊗ γ n`.
* `gauss_interp_endpoint` (endpoint comparison), `gauss_interp_integral` (integrated identity,
  used in the paragraph after Proposition G.4).
* `map_interp_eq_gaussian`, `gaussian_absolutelyContinuous`, `integrable_of_polyGrowth`,
  `integrable_of_polyGrowth_prod`, `measurable_coordDeriv`, `coordDeriv_eq_lineDeriv`.
* `gaussian_stein_1d`, `gaussian_poincare_1d`: the scalar results.

Conventions. Shocks are `Fin n → ℝ` (sup norm; polynomial growth and local Lipschitz continuity
do not depend on the norm in fixed dimension). `coordDeriv i F x` is the derivative of
`t ↦ F (update x i t)` at `x i`, with Mathlib's total convention (value `0` where the partial
derivative does not exist); this is the paper's "where it exists" reading. On pairs `(x, υ)`,
`dx i` and `dv i` are the coordinate derivatives in the first and second block.

No named input (module `Assumed`) is used.
-/

namespace LimitsToLearning.Gauss

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ## Definitions -/

/-- A shock vector in `ℝⁿ`. -/
abbrev Shock (n : ℕ) := Fin n → ℝ

/-- A pair `(x, υ)` of shock vectors. -/
abbrev ShockPair (n : ℕ) := Shock n × Shock n

/-- The standard Gaussian law `N(0, Iₙ)` on `ℝⁿ`, as the product of `n` copies of `N(0,1)`. -/
def γ (n : ℕ) : Measure (Shock n) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (γ n) := by
  unfold γ; infer_instance

variable {n : ℕ}

/-- Coordinate partial derivative `∂ᵢF(x)`: the derivative of `t ↦ F(x₁,…,t,…,xₙ)` at `t = xᵢ`,
equal to `0` where that derivative does not exist (Mathlib's `deriv` convention). -/
def coordDeriv (i : Fin n) (F : Shock n → ℝ) (x : Shock n) : ℝ :=
  deriv (fun t => F (Function.update x i t)) (x i)

/-- Partial derivative `∂ˣᵢG` in the `i`-th coordinate of the first block. -/
def dx (i : Fin n) (G : ShockPair n → ℝ) (p : ShockPair n) : ℝ :=
  coordDeriv i (fun x => G (x, p.2)) p.1

/-- Partial derivative `∂ᵛᵢG` in the `i`-th coordinate of the second block. -/
def dv (i : Fin n) (G : ShockPair n → ℝ) (p : ShockPair n) : ℝ :=
  coordDeriv i (fun v => G (p.1, v)) p.2

/-- The mixed partial `∂ᵛᵢ∂ˣᵢG` of the paper (`0` where it does not exist). -/
def mixedPartial (i : Fin n) (G : ShockPair n → ℝ) : ShockPair n → ℝ :=
  dv i (dx i G)

/-- Polynomial growth: `|F p| ≤ C (1 + ‖p‖)^k` for some `C ≥ 0`, `k ∈ ℕ`. -/
def PolyGrowth {E : Type*} [Norm E] (F : E → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ p, |F p| ≤ C * (1 + ‖p‖) ^ k

/-- The interpolated second argument `υ^ρ = ρ x + √(1-ρ²) y`. -/
def interp (ρ : ℝ) (x y : Shock n) : Shock n :=
  ρ • x + Real.sqrt (1 - ρ ^ 2) • y

/-- `φ(ρ) = E[G(ζ, υ^ρ)]` on the canonical product space `(ζ, ζ') ~ γ n ⊗ γ n`. -/
def gaussInterp (G : ShockPair n → ℝ) (ρ : ℝ) : ℝ :=
  ∫ p, G (p.1, interp ρ p.1 p.2) ∂((γ n).prod (γ n))

/-- `φ(ρ) = E[G(ζ, υ^ρ)]` for random vectors `ζ = Z`, `ζ' = Z'` on a probability space. -/
def interpMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Z' : Ω → Shock n)
    (G : ShockPair n → ℝ) (ρ : ℝ) : ℝ :=
  ∫ ω, G (Z ω, interp ρ (Z ω) (Z' ω)) ∂P

/-- The hypotheses of Lemma G.1, one field per condition of the lemma:
`x ↦ G(x, υ)` is `C²`; `G`, `∂ˣᵢG`, `∂ˣᵢ∂ˣᵢG` are (jointly) continuous; each `∂ˣᵢG` is locally
Lipschitz on `ℝ²ⁿ`; `G`, `∂ˣᵢG`, `∂ˣᵢ∂ˣᵢG` and, where it exists, `∂ᵛᵢ∂ˣᵢG` have polynomial growth. -/
structure GaussInterpHyp (G : ShockPair n → ℝ) : Prop where
  smooth : ∀ v : Shock n, ContDiff ℝ 2 (fun x => G (x, v))
  cont : Continuous G
  contX : ∀ i, Continuous (dx i G)
  contXX : ∀ i, Continuous (dx i (dx i G))
  lipX : ∀ i, LocallyLipschitz (dx i G)
  growth : PolyGrowth G
  growthX : ∀ i, PolyGrowth (dx i G)
  growthXX : ∀ i, PolyGrowth (dx i (dx i G))
  growthVX : ∀ i, PolyGrowth (mixedPartial i G)

/-! ## Coordinate calculus and Gaussian helpers -/

/-- The coordinate derivative is Mathlib's line derivative along the basis vector `eᵢ`. -/
theorem coordDeriv_eq_lineDeriv (i : Fin n) (F : Shock n → ℝ) (x : Shock n) :
    coordDeriv i F x = lineDeriv ℝ F x (Pi.single i 1) := by
  set g : ℝ → ℝ := fun s => F (x + s • Pi.single i (1 : ℝ)) with hg
  have h : (fun t => F (Function.update x i t)) = fun t => g (t - x i) := by
    funext t
    simp only [hg]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [coordDeriv, h, deriv_comp_sub_const (f := g), sub_self]
  rfl

/-- Coordinate derivatives of a continuous function are measurable. -/
theorem measurable_coordDeriv (i : Fin n) {F : Shock n → ℝ} (hF : Continuous F) :
    Measurable (coordDeriv i F) := by
  have h : coordDeriv i F = fun x => lineDeriv ℝ F x (Pi.single i 1) :=
    funext (coordDeriv_eq_lineDeriv i F)
  rw [h]
  exact measurable_lineDeriv hF

/-- All moments of the coordinates: `id ∈ Lᵖ(γ n)`. -/
lemma memLp_id_gamma (p : NNReal) : MemLp (id : Shock n → Shock n) p (γ n) := by
  rw [memLp_pi_iff]
  intro i
  exact (memLp_id_gaussianReal p).comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i)

lemma memLp_id_gamma_prod (p : NNReal) :
    MemLp (id : ShockPair n → ShockPair n) p ((γ n).prod (γ n)) :=
  memLp_prod_iff.2 ⟨(memLp_id_gamma p).comp_fst _, (memLp_id_gamma p).comp_snd _⟩

lemma integrable_one_add_norm_pow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (h : ∀ p : NNReal, MemLp (id : E → E) p μ) (k : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ k) μ := by
  have : MemLp (fun x : E => 1 + ‖x‖) k μ := (memLp_const 1).add (h k).norm
  refine this.integrable_norm_pow'.congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

lemma integrable_of_polyGrowth' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (h : ∀ p : NNReal, MemLp (id : E → E) p μ)
    {f : E → ℝ} (hm : AEStronglyMeasurable f μ) (hf : PolyGrowth f) : Integrable f μ := by
  obtain ⟨C, k, -, hb⟩ := hf
  exact ((integrable_one_add_norm_pow h k).const_mul C).mono' hm
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hb p)

/-- `γ n` is a Gaussian measure. -/
instance isGaussian_gamma : IsGaussian (γ n) := by
  have h : (γ n).map (EuclideanSpace.equiv (Fin n) ℝ).symm =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := map_pi_eq_stdGaussian
  rw [← isGaussian_map_equiv_iff (EuclideanSpace.equiv (Fin n) ℝ).symm, h]
  infer_instance

lemma integral_id_gamma : ∫ x, x ∂(γ n) = 0 := by
  have hint : ∀ i, Integrable (fun x : Shock n => x i) (γ n) := fun i =>
    ((memLp_id_gamma 1).integrable le_rfl).eval i
  ext i
  rw [eval_integral hint i]
  have hmp : MeasurePreserving (Function.eval i) (γ n) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have e1 : ∫ t, t ∂((γ n).map (Function.eval i)) = ∫ x, x i ∂γ n :=
    integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id
  rw [← e1, hmp.map_eq]
  simp

/-- The standard Gaussian law on `ℝⁿ` is absolutely continuous with respect to Lebesgue
measure. -/
theorem gaussian_absolutelyContinuous : γ n ≪ (volume : Measure (Shock n)) := by
  induction n with
  | zero =>
    have h : γ 0 = (volume : Measure (Shock 0)) := by
      simp only [γ, volume_pi]
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [h]
  | succ k ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have h1 : MeasurePreserving e.symm ((gaussianReal 0 1).prod (γ k)) (γ (k + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).symm
    have h2 : MeasurePreserving e.symm ((volume : Measure ℝ).prod (volume : Measure (Shock k)))
        (volume : Measure (Shock (k + 1))) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map e.symm.measurable

/-- A.e.-measurable functions of polynomial growth are integrable under `γ n`. -/
theorem integrable_of_polyGrowth {f : Shock n → ℝ} (hm : AEStronglyMeasurable f (γ n))
    (hf : PolyGrowth f) : Integrable f (γ n) := by
  exact integrable_of_polyGrowth' memLp_id_gamma hm hf

/-- A.e.-measurable functions of polynomial growth are integrable under `γ n ⊗ γ n`. -/
theorem integrable_of_polyGrowth_prod {f : ShockPair n → ℝ}
    (hm : AEStronglyMeasurable f ((γ n).prod (γ n))) (hf : PolyGrowth f) :
    Integrable f ((γ n).prod (γ n)) := by
  exact integrable_of_polyGrowth' memLp_id_gamma_prod hm hf

/-- For `0 ≤ ρ ≤ 1`, `υ^ρ = ρζ + √(1-ρ²)ζ'` has law `γ n` when `(ζ, ζ') ~ γ n ⊗ γ n`. -/
theorem map_interp_eq_gaussian {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ((γ n).prod (γ n)).map (fun p => interp ρ p.1 p.2) = γ n := by
  have hrot := IsGaussian.map_rotation_eq_self (μ := γ n)
    (by simpa using integral_id_gamma (n := n)) (Real.arccos ρ)
  have hfun : (fun p : ShockPair n => interp ρ p.1 p.2) =
      Prod.fst ∘ ContinuousLinearMap.rotation (Real.arccos ρ) := by
    ext p i
    simp [interp, ContinuousLinearMap.rotation_apply,
      Real.cos_arccos (by linarith [hρ.1]) hρ.2, Real.sin_arccos]
  rw [hfun, ← Measure.map_map (g := Prod.fst)
    (f := ⇑(ContinuousLinearMap.rotation (E := Shock n) (Real.arccos ρ))) measurable_fst
    (ContinuousLinearMap.rotation (E := Shock n) (Real.arccos ρ)).continuous.measurable, hrot]
  simp

/-! ## Scalar Gaussian calculus -/

local notation "γ1" => gaussianReal 0 1
local notation "pdf" => gaussianPDFReal 0 1

lemma pdf_eq (t : ℝ) : pdf t = (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma hasDerivAt_pdf (t : ℝ) : HasDerivAt pdf (-(t * pdf t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-t) t := by
    have := ((hasDerivAt_pow 2 t).neg).div_const 2
    convert this using 1; push_cast; ring
  have h2 := (h1.exp).const_mul ((√(2 * Real.pi))⁻¹)
  have : pdf = fun t => (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := funext pdf_eq
  rw [this]; convert h2 using 1; ring

lemma tendsto_pdf_atTop : Tendsto pdf atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
    have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).atTop_div_const (two_pos (α := ℝ))
    have h := tendsto_neg_atTop_atBot.comp this
    refine h.congr fun t => ?_
    simp [neg_div]
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ((√(2 * Real.pi))⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp [pdf_eq]

lemma integrable_gauss_iff {f : ℝ → ℝ} :
    Integrable f γ1 ↔ Integrable (fun x => pdf x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, smul_eq_mul]

lemma integral_gauss_eq (f : ℝ → ℝ) : ∫ x, f x ∂γ1 = ∫ x, pdf x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

lemma integrable_id_gauss : Integrable (fun x : ℝ => x) γ1 :=
  (memLp_id_gaussianReal 1).integrable le_rfl

lemma tail_integral (t : ℝ) : ∫ z in Ioi t, z * pdf z = pdf t := by
  have hint : IntegrableOn (fun z => z * pdf z) (Ioi t) := by
    have := integrable_gauss_iff.1 integrable_id_gauss
    exact (this.congr (ae_of_all _ fun z => by simp [mul_comm])).integrableOn
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun z => -pdf z) (m := 0)
    (fun x _ => by have := (hasDerivAt_pdf x).neg; rwa [neg_neg] at this) hint
    (by simpa using tendsto_pdf_atTop.neg)
  simpa using this

/-- The nonnegative Stein kernel. -/
def steinKernel (q : ℝ × ℝ) : ℝ := (if q.1 ≤ q.2 then q.2 else 0) - (if q.1 ≤ 0 then q.2 else 0)

lemma steinKernel_nonneg (q : ℝ × ℝ) : 0 ≤ steinKernel q := by
  unfold steinKernel; split_ifs <;> linarith

lemma measurable_steinKernel : Measurable steinKernel := by
  unfold steinKernel
  exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_snd
    measurable_const).sub
    (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_snd
      measurable_const)

lemma integral_steinKernel_gauss (t : ℝ) : ∫ z, steinKernel (t, z) ∂γ1 = pdf t := by
  have h1 : Integrable (fun z : ℝ => if t ≤ z then z else 0) γ1 := by
    have := integrable_id_gauss.indicator (measurableSet_Ici (a := t))
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [indicator, mem_Ici]
  have h2 : Integrable (fun z : ℝ => if t ≤ 0 then z else 0) γ1 := by
    split_ifs
    · exact integrable_id_gauss
    · exact integrable_zero _ _ _
  simp only [steinKernel]
  rw [integral_sub h1 h2]
  have h3 : ∫ z, (if t ≤ 0 then z else 0) ∂γ1 = 0 := by
    split_ifs
    · simp
    · simp
  rw [h3, sub_zero, integral_gauss_eq, ← tail_integral t, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  congr 1; ext z
  by_cases hz : t ≤ z <;> simp [indicator, hz, mul_comm]

lemma steinKernel_eq (t z : ℝ) : steinKernel (t, z) =
    if 0 ≤ z then z * (Ioc 0 z).indicator 1 t else -z * (Ioc z 0).indicator 1 t := by
  unfold steinKernel
  by_cases hz : 0 ≤ z <;> by_cases h1 : t ≤ z <;> by_cases h2 : t ≤ 0 <;>
    by_cases h3 : 0 < t <;> by_cases h4 : z < t <;>
    simp [hz, h1, h2, h3, h4, indicator, mem_Ioc] <;> linarith

lemma integrable_steinKernel_section (t : ℝ) : Integrable (fun z => steinKernel (t, z)) γ1 := by
  have h1 : Integrable (fun z : ℝ => if t ≤ z then z else 0) γ1 := by
    have := integrable_id_gauss.indicator (measurableSet_Ici (a := t))
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [indicator, mem_Ici]
  have h2 : Integrable (fun z : ℝ => if t ≤ 0 then z else 0) γ1 := by
    split_ifs
    · exact integrable_id_gauss
    · exact integrable_zero _ _ _
  exact h1.sub h2

lemma integral_steinKernel_mul (h : ℝ → ℝ) (z : ℝ) :
    ∫ t, steinKernel (t, z) * h t = z * ∫ t in (0:ℝ)..z, h t := by
  simp_rw [steinKernel_eq]
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    have : ∀ t, z * (Ioc 0 z).indicator 1 t * h t = (Ioc 0 z).indicator (fun t => z * h t) t := by
      intro t; by_cases ht : t ∈ Ioc 0 z <;> simp [ht, indicator]
    simp_rw [this]
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hz,
      integral_const_mul]
  · simp only [hz, ↓reduceIte]
    have : ∀ t, -z * (Ioc z 0).indicator 1 t * h t =
        (Ioc z 0).indicator (fun t => -z * h t) t := by
      intro t; by_cases ht : t ∈ Ioc z 0 <;> simp [ht, indicator]
    simp_rw [this]
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le (le_of_lt (not_le.1 hz)), integral_const_mul]
    ring

/-- Gaussian primitive identity. -/
theorem stein_primitive (h : ℝ → ℝ) (hm : Measurable h) (hint : Integrable h γ1) :
    Integrable (fun z => z * ∫ t in (0:ℝ)..z, h t) γ1 ∧
    ∫ z, z * (∫ t in (0:ℝ)..z, h t) ∂γ1 = ∫ t, h t ∂γ1 := by
  set F : ℝ × ℝ → ℝ := fun q => steinKernel q * h q.1 with hFdef
  have hFm : Measurable F := measurable_steinKernel.mul (hm.comp measurable_fst)
  have hp : Integrable (fun t => pdf t * h t) volume := integrable_gauss_iff.1 hint
  have houter : ∀ t, ∫ z, F (t, z) ∂γ1 = pdf t * h t := by
    intro t; simp only [F]; rw [integral_mul_const, integral_steinKernel_gauss]
  have hF : Integrable F (volume.prod γ1) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun t => (integrable_steinKernel_section t).mul_const (h t)
    · have : (fun t => ∫ z, ‖F (t, z)‖ ∂γ1) = fun t => |pdf t * h t| := by
        ext t
        simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (steinKernel_nonneg _)]
        rw [integral_mul_const, integral_steinKernel_gauss, abs_mul,
          abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      rw [this]
      exact hp.abs
  have hinner : ∀ z, ∫ t, F (t, z) = z * ∫ t in (0:ℝ)..z, h t := integral_steinKernel_mul h
  constructor
  · have := hF.integral_prod_right
    simp only [hinner] at this
    exact this
  · have e := integral_prod_symm F hF
    have e2 := integral_prod F hF
    simp only [hinner] at e
    simp only [houter] at e2
    rw [← e, e2, integral_gauss_eq]

lemma ac_of_locallyLipschitz {g : ℝ → ℝ} (hg : LocallyLipschitz g) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨K, hK⟩ :=
    (hg.locallyLipschitzOn (s := uIcc a b)).exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

/-! ## Stein's lemma (Gaussian integration by parts) -/

/-- **Scalar Stein identity.** For locally Lipschitz `g` with `g' ∈ L¹(N(0,1))`:
`z g(z) ∈ L¹` and `E[Z g(Z)] = E[g'(Z)]`. (Stein (1981), Lemma 1.) -/
theorem gaussian_stein_1d (g : ℝ → ℝ) (hg : LocallyLipschitz g)
    (hd : Integrable (deriv g) (gaussianReal 0 1)) :
    Integrable (fun z => z * g z) (gaussianReal 0 1) ∧
      (∫ z, z * g z ∂gaussianReal 0 1) = ∫ z, deriv g z ∂gaussianReal 0 1 := by
  obtain ⟨h1, h2⟩ := stein_primitive (deriv g) (measurable_deriv g) hd
  have hH : ∀ z, ∫ t in (0:ℝ)..z, deriv g t = g z - g 0 := fun z =>
    (ac_of_locallyLipschitz hg 0 z).integral_deriv_eq_sub
  simp only [hH] at h1 h2
  have hlin : Integrable (fun z : ℝ => g 0 * z) γ1 := integrable_id_gauss.const_mul _
  have heq : (fun z => z * g z) = fun z => z * (g z - g 0) + g 0 * z := by ext z; ring
  rw [heq]
  refine ⟨h1.add hlin, ?_⟩
  rw [integral_add h1 hlin, h2, integral_const_mul]
  simp


/-- **Coordinate Gaussian integration by parts.** For locally Lipschitz `F : ℝⁿ → ℝ` with
`xᵢF(x)` and `∂ᵢF` integrable under `N(0, Iₙ)`: `E[ζᵢ F(ζ)] = E[∂ᵢF(ζ)]`. -/
theorem gaussian_coord_ibp (i : Fin n) (F : Shock n → ℝ) (hF : LocallyLipschitz F)
    (hprod : Integrable (fun x => x i * F x) (γ n))
    (hd : Integrable (coordDeriv i F) (γ n)) :
    (∫ x, x i * F x ∂γ n) = ∫ x, coordDeriv i F x ∂γ n := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
    have hmp : MeasurePreserving e.symm ((gaussianReal 0 1).prod (γ k)) (γ (k + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) i).symm
    have hsymm : ∀ q : ℝ × Shock k, e.symm q = Fin.insertNth i q.1 q.2 := fun q => rfl
    rw [← hmp.integral_comp' (fun x => x i * F x), ← hmp.integral_comp' (coordDeriv i F)]
    have hprod' := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hprod
    have hd' := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hd
    rw [integral_prod_symm (fun q => e.symm q i * F (e.symm q)) hprod',
      integral_prod_symm (fun q => coordDeriv i F (e.symm q)) hd']
    refine integral_congr_ae ?_
    filter_upwards [hprod'.prod_left_ae, hd'.prod_left_ae] with y h1 h2
    simp only [Function.comp_def, hsymm, Fin.insertNth_apply_same] at h1 h2 ⊢
    have hderiv : ∀ t, coordDeriv i F (Fin.insertNth i t y) =
        deriv (fun s => F (Fin.insertNth i s y)) t := by
      intro t; simp [coordDeriv, Fin.update_insertNth]
    simp only [hderiv] at h2 ⊢
    have hl : LocallyLipschitz (fun s => F (Fin.insertNth i s y)) :=
      hF.comp (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
        simp [Fin.dist_insertNth_insertNth]).locallyLipschitz
    exact (gaussian_stein_1d _ hl h2).2

/-! ## Gaussian Poincaré inequality -/

/-- Interval Cauchy–Schwarz: `(∫ₐᵇ f)² ≤ (b - a) ∫ₐᵇ f²` for `a ≤ b`. -/
lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  set I := ∫ t in a..b, f t
  set c := I / (b - a)
  have hba : 0 < b - a := by linarith
  have h0 : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hexp : ∫ t in a..b, (f t - c) ^ 2 = (∫ t in a..b, f t ^ 2) - 2 * c * I + c ^ 2 * (b - a) := by
    have e : ∀ t, (f t - c) ^ 2 = f t ^ 2 - 2 * c * f t + c ^ 2 := fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at h0
  have hc : c * (b - a) = I := by simp only [c]; field_simp
  nlinarith [hc]

/-- On `[-R, R]`, the derivative of a locally Lipschitz function is bounded. -/
lemma exists_bound_deriv {g : ℝ → ℝ} (hg : LocallyLipschitz g) (R : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Icc (-R) R, |deriv g t| ≤ K := by
  obtain ⟨K, hK⟩ := (hg.locallyLipschitzOn (s := Icc (-R - 1) (R + 1))).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  refine ⟨K, fun t ht => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) hK

lemma intervalIntegrable_deriv_sq {g : ℝ → ℝ} (hg : LocallyLipschitz g) (z : ℝ) :
    IntervalIntegrable (fun t => deriv g t ^ 2) volume 0 z := by
  obtain ⟨K, hK⟩ := exists_bound_deriv hg |z|
  refine (intervalIntegrable_const (c := K ^ 2)).mono_fun'
    ((measurable_deriv g).pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun t ht => ?_)
  have ht' : t ∈ Icc (-|z|) |z| := by
    rcases le_total 0 z with hz | hz
    · rw [uIoc_of_le hz] at ht
      exact ⟨by linarith [ht.1, abs_nonneg z], by rw [abs_of_nonneg hz]; exact ht.2⟩
    · rw [uIoc_of_ge hz] at ht
      exact ⟨by rw [abs_of_nonpos hz]; linarith [ht.1], by linarith [ht.2, abs_nonneg z]⟩
  have := hK t ht'
  show ‖deriv g t ^ 2‖ ≤ K ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [abs_nonneg (deriv g t), sq_abs (deriv g t)]

/-- Pointwise bound (Cauchy–Schwarz) `(g z - g 0)² ≤ z ∫₀ᶻ g'²`. -/
lemma sq_sub_le_mul_integral {g : ℝ → ℝ} (hg : LocallyLipschitz g) (z : ℝ) :
    (g z - g 0) ^ 2 ≤ z * ∫ t in (0 : ℝ)..z, deriv g t ^ 2 := by
  have hac := ac_of_locallyLipschitz hg 0 z
  have hF := hac.integral_deriv_eq_sub
  rcases le_total 0 z with hz | hz
  · have := sq_intervalIntegral_le hz hac.intervalIntegrable_deriv (intervalIntegrable_deriv_sq hg z)
    rw [hF, sub_zero] at this
    exact this
  · have := sq_intervalIntegral_le hz hac.intervalIntegrable_deriv.symm
      (intervalIntegrable_deriv_sq hg z).symm
    rw [intervalIntegral.integral_symm, hF, intervalIntegral.integral_symm 0 z] at this
    nlinarith [this]

/-- **Scalar Gaussian Poincaré inequality** (Chernoff (1981)): for locally Lipschitz `g` with
`g, g' ∈ L²(N(0,1))`, `Var g(Z) ≤ E[g'(Z)²]`. -/
theorem gaussian_poincare_1d (g : ℝ → ℝ) (hg : LocallyLipschitz g)
    (h2 : MemLp g 2 (gaussianReal 0 1)) (hd : MemLp (deriv g) 2 (gaussianReal 0 1)) :
    variance g (gaussianReal 0 1) ≤ ∫ z, (deriv g z) ^ 2 ∂gaussianReal 0 1 := by
  have hh : Integrable (fun t => deriv g t ^ 2) (gaussianReal 0 1) := hd.integrable_sq
  obtain ⟨hp1, hp2⟩ := stein_primitive (fun t => deriv g t ^ 2) ((measurable_deriv g).pow_const 2) hh
  have hgm : AEStronglyMeasurable g (gaussianReal 0 1) := h2.aestronglyMeasurable
  have hsq : Integrable (fun z => (g z - g 0) ^ 2) (gaussianReal 0 1) :=
    (h2.sub (memLp_const (g 0))).integrable_sq
  have e1 : variance g (gaussianReal 0 1) = variance (fun z => g z - g 0) (gaussianReal 0 1) :=
    (variance_sub_const hgm (g 0)).symm
  have e2 : variance (fun z => g z - g 0) (gaussianReal 0 1) ≤
      ∫ z, (g z - g 0) ^ 2 ∂gaussianReal 0 1 := by
    have := variance_le_expectation_sq (μ := gaussianReal 0 1) (X := fun z => g z - g 0)
      (hgm.sub aestronglyMeasurable_const)
    simpa only [Pi.pow_apply] using this
  have e3 : ∫ z, (g z - g 0) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ z, z * (∫ t in (0 : ℝ)..z, deriv g t ^ 2) ∂gaussianReal 0 1 := by
    refine integral_mono hsq hp1 ?_
    intro z
    exact sq_sub_le_mul_integral hg z
  rw [e1, ← hp2]
  exact e2.trans e3

/-! ## Two-block tensorization of the variance -/

section Tensorization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Pythagoras when integrating out the first block. -/
lemma pythagoras_snd {H : α × β → ℝ} (hm : Measurable H) (hH : MemLp H 2 (μ.prod ν)) :
    MemLp (fun y => ∫ x, H (x, y) ∂μ) 2 ν ∧
    ∫ p, (H p - ∫ x, H (x, p.2) ∂μ) ^ 2 ∂(μ.prod ν) =
      ∫ p, H p ^ 2 ∂(μ.prod ν) - ∫ y, (∫ x, H (x, y) ∂μ) ^ 2 ∂ν := by
  set h : β → ℝ := fun y => ∫ x, H (x, y) ∂μ with hdef
  have hH2 : Integrable (fun p => H p ^ 2) (μ.prod ν) := hH.integrable_sq
  have hsec : ∀ᵐ y ∂ν, MemLp (fun x => H (x, y)) 2 μ := by
    filter_upwards [hH2.prod_left_ae] with y hy
    exact (memLp_two_iff_integrable_sq (hm.comp measurable_prodMk_right).aestronglyMeasurable).2 hy
  have hhm : Measurable h := (hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hjensen : ∀ᵐ y ∂ν, h y ^ 2 ≤ ∫ x, H (x, y) ^ 2 ∂μ := by
    filter_upwards [hsec] with y hy
    have := variance_nonneg (fun x => H (x, y)) μ
    rw [variance_eq_sub hy] at this
    simp only [Pi.pow_apply] at this
    linarith
  have hh2 : Integrable (fun y => h y ^ 2) ν := by
    refine hH2.integral_prod_right.mono' (hhm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hjensen] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hy
  have hhL2 : MemLp h 2 ν := (memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).2 hh2
  refine ⟨hhL2, ?_⟩
  have hhP : MemLp (fun p : α × β => h p.2) 2 (μ.prod ν) := hhL2.comp_snd μ
  have hcross : Integrable (fun p => H p * h p.2) (μ.prod ν) := hH.integrable_mul hhP
  have hhP2 : Integrable (fun p : α × β => h p.2 ^ 2) (μ.prod ν) := hhP.integrable_sq
  have expand : (fun p => (H p - h p.2) ^ 2) =
      fun p => H p ^ 2 - 2 * (H p * h p.2) + h p.2 ^ 2 := by ext; ring
  change ∫ p, (H p - h p.2) ^ 2 ∂(μ.prod ν) = _
  rw [expand, integral_add (f := fun p => H p ^ 2 - 2 * (H p * h p.2))
    (g := fun p => h p.2 ^ 2) (hH2.sub (hcross.const_mul 2)) hhP2,
    integral_sub (f := fun p => H p ^ 2) (g := fun p => 2 * (H p * h p.2)) hH2
      (hcross.const_mul 2), integral_const_mul]
  have e1 : ∫ p, H p * h p.2 ∂(μ.prod ν) = ∫ y, h y ^ 2 ∂ν := by
    rw [integral_prod_symm _ hcross]
    congr 1; ext y
    change ∫ x, H (x, y) * h y ∂μ = h y ^ 2
    rw [integral_mul_const]; ring
  have e2 : ∫ p, h p.2 ^ 2 ∂(μ.prod ν) = ∫ y, h y ^ 2 ∂ν := by
    rw [integral_prod_symm _ hhP2]; simp
  rw [e1, e2]; ring

/-- Pythagoras when integrating out the second block. -/
lemma pythagoras_fst {H : α × β → ℝ} (hm : Measurable H) (hH : MemLp H 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, H (x, y) ∂ν) 2 μ ∧
    ∫ p, (H p - ∫ y, H (p.1, y) ∂ν) ^ 2 ∂(μ.prod ν) =
      ∫ p, H p ^ 2 ∂(μ.prod ν) - ∫ x, (∫ y, H (x, y) ∂ν) ^ 2 ∂μ := by
  have hm' : Measurable (fun q : β × α => H q.swap) := hm.comp measurable_swap
  have hH' : MemLp (fun q : β × α => H q.swap) 2 (ν.prod μ) :=
    hH.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  obtain ⟨h1, h2⟩ := pythagoras_snd (μ := ν) (ν := μ) hm' hH'
  refine ⟨h1, ?_⟩
  have s1 := integral_prod_swap (μ := μ) (ν := ν)
    (fun p : α × β => (H p - ∫ y, H (p.1, y) ∂ν) ^ 2)
  have s2 := integral_prod_swap (μ := μ) (ν := ν) (fun p : α × β => H p ^ 2)
  rw [← s1, ← s2]
  exact h2

/-- **Two-block tensorization of the variance.** -/
lemma variance_prod_le {F : α × β → ℝ} (hm : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    variance F (μ.prod ν) ≤
      ∫ x, variance (fun y => F (x, y)) ν ∂μ + ∫ y, variance (fun x => F (x, y)) μ ∂ν := by
  set u : α → ℝ := fun x => ∫ y, F (x, y) ∂ν with hu
  set v : β → ℝ := fun y => ∫ x, F (x, y) ∂μ with hv
  set m : ℝ := ∫ p, F p ∂(μ.prod ν) with hmdef
  have hF1 : Integrable F (μ.prod ν) := hF.integrable one_le_two
  obtain ⟨huL2, hA⟩ := pythagoras_fst hm hF
  obtain ⟨hvL2, hB⟩ := pythagoras_snd hm hF
  have hum : Measurable u := (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hvm : Measurable v := (hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  -- the two section-variance integrals
  have hVx : ∫ x, variance (fun y => F (x, y)) ν ∂μ = ∫ p, (F p - u p.1) ^ 2 ∂(μ.prod ν) := by
    rw [integral_prod (fun p => (F p - u p.1) ^ 2) ((hF.sub (huL2.comp_fst ν)).integrable_sq)]
    congr 1; ext x
    exact variance_eq_integral (X := fun y => F (x, y)) (hm.comp measurable_prodMk_left).aemeasurable
  have hVy : ∫ y, variance (fun x => F (x, y)) μ ∂ν = ∫ p, (F p - v p.2) ^ 2 ∂(μ.prod ν) := by
    rw [integral_prod_symm (fun p => (F p - v p.2) ^ 2) ((hF.sub (hvL2.comp_snd μ)).integrable_sq)]
    congr 1; ext y
    exact variance_eq_integral (X := fun x => F (x, y)) (hm.comp measurable_prodMk_right).aemeasurable
  -- means
  have hmu : ∫ x, u x ∂μ = m := (integral_prod _ hF1).symm
  have hmv : ∫ y, v y ∂ν = m := (integral_prod_symm _ hF1).symm
  -- second Pythagoras on G = F - u ∘ fst
  set G : α × β → ℝ := fun p => F p - u p.1 with hG
  have hGm : Measurable G := hm.sub (hum.comp measurable_fst)
  have hGL2 : MemLp G 2 (μ.prod ν) := hF.sub (huL2.comp_fst ν)
  obtain ⟨-, hC⟩ := pythagoras_snd hGm hGL2
  have hhG : ∀ᵐ y ∂ν, ∫ x, G (x, y) ∂μ = v y - m := by
    filter_upwards [hF1.prod_left_ae] with y hy
    simp only [G]
    rw [integral_sub hy ((huL2.integrable one_le_two)), hmu]
  have hvar_v : ∫ y, (∫ x, G (x, y) ∂μ) ^ 2 ∂ν = ∫ y, v y ^ 2 ∂ν - m ^ 2 := by
    rw [integral_congr_ae (hhG.mono fun y hy => by rw [hy])]
    have h1 := variance_eq_integral (μ := ν) hvm.aemeasurable
    have h2 := variance_eq_sub hvL2
    simp only [Pi.pow_apply] at h2
    rw [hmv] at h1 h2
    rw [← h1, h2]
  have hnonneg : 0 ≤ ∫ p, (G p - ∫ x, G (x, p.2) ∂μ) ^ 2 ∂(μ.prod ν) :=
    integral_nonneg fun p => sq_nonneg _
  have hG2 : ∫ p, G p ^ 2 ∂(μ.prod ν) = ∫ p, (F p - u p.1) ^ 2 ∂(μ.prod ν) := rfl
  rw [hC, hvar_v, hG2, hA] at hnonneg
  have hvarF := variance_eq_sub hF
  simp only [Pi.pow_apply] at hvarF
  rw [hvarF, hVx, hVy, hA, hB]
  change ∫ p, F p ^ 2 ∂(μ.prod ν) - m ^ 2 ≤ _
  linarith

lemma ae_memLp_sec_right {g : α × β → ℝ} (hm : Measurable g) (h : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => g (x, y)) 2 ν := by
  filter_upwards [h.integrable_sq.prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq (hm.comp measurable_prodMk_left).aestronglyMeasurable).2 hx

lemma ae_memLp_sec_left {g : α × β → ℝ} (hm : Measurable g) (h : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => g (x, y)) 2 μ := by
  filter_upwards [h.integrable_sq.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq (hm.comp measurable_prodMk_right).aestronglyMeasurable).2 hy

end Tensorization

/-- **Gaussian Poincaré inequality.** For locally Lipschitz `F : ℝⁿ → ℝ` with `F` and every
`∂ᵢF` in `L²(N(0, Iₙ))`: `Var F(ζ) ≤ ∑ᵢ E[(∂ᵢF(ζ))²]`. -/
theorem gaussian_poincare (F : Shock n → ℝ) (hF : LocallyLipschitz F)
    (h2 : MemLp F 2 (γ n)) (hd : ∀ i, MemLp (coordDeriv i F) 2 (γ n)) :
    variance F (γ n) ≤ ∑ i, ∫ x, (coordDeriv i F x) ^ 2 ∂γ n := by
  induction n with
  | zero =>
    have h : γ 0 = Measure.dirac (fun i : Fin 0 => i.elim0) := by
      simp only [γ]; exact Measure.pi_of_empty _ _
    rw [h, variance_dirac]
    simp
  | succ k ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp : MeasurePreserving e.symm ((gaussianReal 0 1).prod (γ k)) (γ (k + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).symm
    have hsymm : ∀ q : ℝ × Shock k, e.symm q = Fin.insertNth 0 q.1 q.2 := fun q => rfl
    have hFc : Continuous F := hF.continuous
    set Ft : ℝ × Shock k → ℝ := fun q => F (e.symm q) with hFt
    have hFtm : Measurable Ft := hFc.measurable.comp e.symm.measurable
    have hFt2 : MemLp Ft 2 ((gaussianReal 0 1).prod (γ k)) := h2.comp_measurePreserving hmp
    set D : Fin (k + 1) → ℝ × Shock k → ℝ := fun i q => coordDeriv i F (e.symm q) with hD
    have hDm : ∀ i, Measurable (D i) := fun i =>
      (measurable_coordDeriv i hFc).comp e.symm.measurable
    have hD2 : ∀ i, MemLp (D i) 2 ((gaussianReal 0 1).prod (γ k)) := fun i =>
      (hd i).comp_measurePreserving hmp
    have hDint : ∀ i, ∫ q, D i q ^ 2 ∂((gaussianReal 0 1).prod (γ k)) =
        ∫ x, coordDeriv i F x ^ 2 ∂γ (k + 1) := fun i =>
      hmp.integral_comp' (g := fun x => coordDeriv i F x ^ 2)
    -- section derivative identities
    have hsecY : ∀ (t : ℝ) (j : Fin k) (y : Shock k),
        coordDeriv j (fun y => Ft (t, y)) y = D (Fin.succAbove 0 j) (t, y) := by
      intro t j y
      simp only [hFt, hD, hsymm, coordDeriv, Fin.insertNth_update, Fin.insertNth_apply_succAbove]
    have hsecT : ∀ (s : ℝ) (y : Shock k),
        deriv (fun s => Ft (s, y)) s = D 0 (s, y) := by
      intro s y
      simp [hFt, hD, hsymm, coordDeriv]
    have hlipY : ∀ t : ℝ, LocallyLipschitz (fun y : Shock k => Ft (t, y)) := fun t =>
      hF.comp (LipschitzWith.of_dist_le_mul (K := 1) (f := fun y : Shock k => e.symm (t, y))
        fun a b => by
          simp only [hsymm]
          rw [Fin.dist_insertNth_insertNth]
          simp).locallyLipschitz
    have hlipT : ∀ y : Shock k, LocallyLipschitz (fun s : ℝ => Ft (s, y)) := fun y =>
      hF.comp (LipschitzWith.of_dist_le_mul (K := 1) (f := fun s : ℝ => e.symm (s, y))
        fun a b => by
          simp only [hsymm]
          rw [Fin.dist_insertNth_insertNth]
          simp).locallyLipschitz
    -- the two blocks
    have hblock1 : ∫ t, variance (fun y => Ft (t, y)) (γ k) ∂(gaussianReal 0 1) ≤
        ∑ j : Fin k, ∫ x, coordDeriv (Fin.succAbove 0 j) F x ^ 2 ∂γ (k + 1) := by
      have hint : ∀ j : Fin k, Integrable (fun t => ∫ y, D (Fin.succAbove 0 j) (t, y) ^ 2 ∂γ k)
          (gaussianReal 0 1) := fun j => (hD2 _).integrable_sq.integral_prod_left
      calc ∫ t, variance (fun y => Ft (t, y)) (γ k) ∂(gaussianReal 0 1)
          ≤ ∫ t, ∑ j : Fin k, ∫ y, D (Fin.succAbove 0 j) (t, y) ^ 2 ∂γ k ∂(gaussianReal 0 1) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun t => variance_nonneg _ _)
              (integrable_finsetSum _ fun j _ => hint j) ?_
            have hall : ∀ᵐ t ∂(gaussianReal 0 1), ∀ j : Fin k,
                MemLp (fun y => D (Fin.succAbove 0 j) (t, y)) 2 (γ k) :=
              ae_all_iff.2 fun j => ae_memLp_sec_right (hDm _) (hD2 _)
            filter_upwards [ae_memLp_sec_right hFtm hFt2, hall] with t ht hj
            have hj' : ∀ j, MemLp (coordDeriv j (fun y => Ft (t, y))) 2 (γ k) := fun j => by
              rw [show coordDeriv j (fun y => Ft (t, y)) = fun y => D (Fin.succAbove 0 j) (t, y)
                from funext (hsecY t j)]
              exact hj j
            have := ih (fun y => Ft (t, y)) (hlipY t) ht hj'
            simp only [hsecY] at this
            exact this
        _ = ∑ j : Fin k, ∫ x, coordDeriv (Fin.succAbove 0 j) F x ^ 2 ∂γ (k + 1) := by
            rw [integral_finsetSum _ fun j _ => hint j]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hDint, integral_prod (fun q => D (Fin.succAbove 0 j) q ^ 2)
              (hD2 _).integrable_sq]
    have hblock2 : ∫ y, variance (fun s => Ft (s, y)) (gaussianReal 0 1) ∂γ k ≤
        ∫ x, coordDeriv 0 F x ^ 2 ∂γ (k + 1) := by
      have hint : Integrable (fun y => ∫ s, D 0 (s, y) ^ 2 ∂(gaussianReal 0 1)) (γ k) :=
        (hD2 0).integrable_sq.integral_prod_right
      calc ∫ y, variance (fun s => Ft (s, y)) (gaussianReal 0 1) ∂γ k
          ≤ ∫ y, ∫ s, D 0 (s, y) ^ 2 ∂(gaussianReal 0 1) ∂γ k := by
            refine integral_mono_of_nonneg (ae_of_all _ fun y => variance_nonneg _ _) hint ?_
            filter_upwards [ae_memLp_sec_left hFtm hFt2, ae_memLp_sec_left (hDm 0) (hD2 0)]
              with y hy hdy
            have hdy' : MemLp (deriv (fun s => Ft (s, y))) 2 (gaussianReal 0 1) := by
              rw [show deriv (fun s => Ft (s, y)) = fun s => D 0 (s, y) from funext fun s =>
                hsecT s y]
              exact hdy
            have := gaussian_poincare_1d (fun s => Ft (s, y)) (hlipT y) hy hdy'
            simp only [hsecT] at this
            exact this
        _ = ∫ x, coordDeriv 0 F x ^ 2 ∂γ (k + 1) := by
            rw [← hDint, integral_prod_symm (fun q => D 0 q ^ 2) (hD2 0).integrable_sq]
    have hvar : variance F (γ (k + 1)) = variance Ft ((gaussianReal 0 1).prod (γ k)) :=
      (hmp.variance_fun_comp hFc.measurable.aemeasurable).symm
    rw [hvar, Fin.sum_univ_succAbove _ 0]
    have := variance_prod_le hFtm hFt2
    linarith

/-! ## Infrastructure for Lemma G.1 -/

section InterpInfra

lemma dx_eq_lineDeriv (i : Fin n) (G : ShockPair n → ℝ) (p : ShockPair n) :
    dx i G p = lineDeriv ℝ G p (Pi.single i 1, 0) := by
  rw [dx, coordDeriv_eq_lineDeriv]
  simp only [lineDeriv]
  congr 1
  funext t
  congr 1
  ext <;> simp

lemma dv_eq_lineDeriv (i : Fin n) (G : ShockPair n → ℝ) (p : ShockPair n) :
    dv i G p = lineDeriv ℝ G p (0, Pi.single i 1) := by
  rw [dv, coordDeriv_eq_lineDeriv]
  simp only [lineDeriv]
  congr 1
  funext t
  congr 1
  ext <;> simp

lemma measurable_dx (i : Fin n) {G : ShockPair n → ℝ} (hG : Continuous G) :
    Measurable (dx i G) := by
  have h : dx i G = fun p => lineDeriv ℝ G p (Pi.single i 1, 0) := funext (dx_eq_lineDeriv i G)
  rw [h]
  exact measurable_lineDeriv hG

lemma measurable_dv (i : Fin n) {G : ShockPair n → ℝ} (hG : Continuous G) :
    Measurable (dv i G) := by
  have h : dv i G = fun p => lineDeriv ℝ G p (0, Pi.single i 1) := funext (dv_eq_lineDeriv i G)
  rw [h]
  exact measurable_lineDeriv hG

lemma clm_apply_eq_sum (L : Shock n →L[ℝ] ℝ) (u : Shock n) :
    L u = ∑ i, u i * L (Pi.single i 1) := by
  conv_lhs => rw [show u = ∑ i, u i • (Pi.single i 1 : Shock n) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

section PolyGrowthAlg

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma PolyGrowth.le_of_norm_le {f : F → ℝ} (hf : PolyGrowth f) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (q : E) (q' : F), ‖q'‖ ≤ c * (1 + ‖q‖) →
      |f q'| ≤ C * (1 + ‖q‖) ^ k := by
  obtain ⟨C, k, hC, hb⟩ := hf
  refine ⟨C * (1 + c) ^ k, k, by positivity, fun q q' hq => ?_⟩
  have h1 : 1 + ‖q'‖ ≤ (1 + c) * (1 + ‖q‖) := by nlinarith [norm_nonneg q]
  calc |f q'| ≤ C * (1 + ‖q'‖) ^ k := hb q'
    _ ≤ C * ((1 + c) * (1 + ‖q‖)) ^ k := by gcongr
    _ = C * (1 + c) ^ k * (1 + ‖q‖) ^ k := by rw [mul_pow]; ring

lemma PolyGrowth.comp {f : F → ℝ} (hf : PolyGrowth f) {φ : E → F} {c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ q, ‖φ q‖ ≤ c * (1 + ‖q‖)) : PolyGrowth (fun q => f (φ q)) := by
  obtain ⟨C, k, hC, hb⟩ := hf.le_of_norm_le (E := E) hc
  exact ⟨C, k, hC, fun q => hb q (φ q) (hφ q)⟩

lemma PolyGrowth.mul {f g : E → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun q => f q * g q) := by
  obtain ⟨C1, k1, hC1, h1⟩ := hf
  obtain ⟨C2, k2, hC2, h2⟩ := hg
  refine ⟨C1 * C2, k1 + k2, mul_nonneg hC1 hC2, fun q => ?_⟩
  rw [abs_mul, pow_add]
  calc |f q| * |g q| ≤ (C1 * (1 + ‖q‖) ^ k1) * (C2 * (1 + ‖q‖) ^ k2) :=
        mul_le_mul (h1 q) (h2 q) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + ‖q‖) ^ k1 * (1 + ‖q‖) ^ k2) := by ring

lemma PolyGrowth.add {f g : E → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun q => f q + g q) := by
  obtain ⟨C1, k1, hC1, h1⟩ := hf
  obtain ⟨C2, k2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, k1 + k2, add_nonneg hC1 hC2, fun q => ?_⟩
  have hq : 1 ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
  have e1 : (1 + ‖q‖) ^ k1 ≤ (1 + ‖q‖) ^ (k1 + k2) := pow_le_pow_right₀ hq (by omega)
  have e2 : (1 + ‖q‖) ^ k2 ≤ (1 + ‖q‖) ^ (k1 + k2) := pow_le_pow_right₀ hq (by omega)
  calc |f q + g q| ≤ |f q| + |g q| := abs_add_le _ _
    _ ≤ C1 * (1 + ‖q‖) ^ k1 + C2 * (1 + ‖q‖) ^ k2 := add_le_add (h1 q) (h2 q)
    _ ≤ C1 * (1 + ‖q‖) ^ (k1 + k2) + C2 * (1 + ‖q‖) ^ (k1 + k2) := by gcongr
    _ = (C1 + C2) * (1 + ‖q‖) ^ (k1 + k2) := by ring

lemma PolyGrowth.const_mul {f : E → ℝ} (hf : PolyGrowth f) (c : ℝ) :
    PolyGrowth (fun q => c * f q) := by
  obtain ⟨C, k, hC, h⟩ := hf
  refine ⟨|c| * C, k, by positivity, fun q => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h q) (abs_nonneg c)

lemma PolyGrowth.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (h : ∀ i ∈ s, PolyGrowth (f i)) : PolyGrowth (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun q => by simp⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma polyGrowth_of_abs_le_norm {f : E → ℝ} (h : ∀ q, |f q| ≤ ‖q‖) : PolyGrowth f :=
  ⟨1, 1, zero_le_one, fun q => by simp only [one_mul, pow_one]; linarith [h q]⟩

end PolyGrowthAlg

lemma polyGrowth_snd_coord (i : Fin n) : PolyGrowth (fun q : ShockPair n => q.2 i) :=
  polyGrowth_of_abs_le_norm fun q =>
    (norm_le_pi_norm q.2 i).trans (norm_snd_le q) |>.trans_eq' (Real.norm_eq_abs _).symm

lemma polyGrowth_fst_coord (i : Fin n) : PolyGrowth (fun q : ShockPair n => q.1 i) :=
  polyGrowth_of_abs_le_norm fun q =>
    (norm_le_pi_norm q.1 i).trans (norm_fst_le q) |>.trans_eq' (Real.norm_eq_abs _).symm

/-- `a(r) = √(1 - r²)`. -/
local notation "aa" r:max => Real.sqrt (1 - r ^ 2)

/-- `(x, y) ↦ (x, ρx + √(1-ρ²) y)`. -/
def mixMap (r : ℝ) (q : ShockPair n) : ShockPair n := (q.1, interp r q.1 q.2)

/-- `(v, w) ↦ (rv - √(1-r²) w, v)`. -/
def tMap (r : ℝ) (q : ShockPair n) : ShockPair n :=
  (r • q.1 - Real.sqrt (1 - r ^ 2) • q.2, q.1)

lemma continuous_mixMap_uncurry :
    Continuous (fun x : ℝ × ShockPair n => mixMap x.1 x.2) := by
  unfold mixMap interp
  fun_prop

lemma continuous_tMap_uncurry :
    Continuous (fun x : ℝ × ShockPair n => tMap x.1 x.2) := by
  unfold tMap
  fun_prop

lemma continuous_mixMap (r : ℝ) : Continuous (mixMap (n := n) r) :=
  continuous_mixMap_uncurry.comp (Continuous.prodMk_right r)

lemma continuous_tMap (r : ℝ) : Continuous (tMap (n := n) r) :=
  continuous_tMap_uncurry.comp (Continuous.prodMk_right r)

lemma sqrt_one_sub_sq_le_one (r : ℝ) : (aa r) ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg r])

lemma norm_comb_le {r : ℝ} (hr : |r| ≤ 1) (x y : Shock n) (s : ℝ) (hs : |s| ≤ 1) :
    ‖r • x + s • y‖ ≤ ‖x‖ + ‖y‖ := by
  calc ‖r • x + s • y‖ ≤ ‖r • x‖ + ‖s • y‖ := norm_add_le _ _
    _ = |r| * ‖x‖ + |s| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := by gcongr
    _ = ‖x‖ + ‖y‖ := by ring

lemma abs_sqrt_one_sub_sq_le (r : ℝ) : |aa r| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_one_sub_sq_le_one r

lemma norm_mixMap_le {r : ℝ} (hr : |r| ≤ 1) (q : ShockPair n) :
    ‖mixMap r q‖ ≤ 2 * (1 + ‖q‖) := by
  have h1 := norm_fst_le q
  have h2 := norm_snd_le q
  have h3 := norm_comb_le hr q.1 q.2 _ (abs_sqrt_one_sub_sq_le r)
  rw [mixMap, Prod.norm_def, interp]
  refine max_le ?_ ?_ <;> nlinarith [norm_nonneg q]

lemma norm_tMap_le {r : ℝ} (hr : |r| ≤ 1) (q : ShockPair n) :
    ‖tMap r q‖ ≤ 2 * (1 + ‖q‖) := by
  have h1 := norm_fst_le q
  have h2 := norm_snd_le q
  have h3 := norm_comb_le hr q.1 q.2 (-(aa r)) (by rw [abs_neg]; exact abs_sqrt_one_sub_sq_le r)
  rw [tMap, Prod.norm_def, sub_eq_add_neg, ← neg_smul]
  refine max_le ?_ ?_ <;> nlinarith [norm_nonneg q]


lemma rotation_arccos_apply {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (q : ShockPair n) :
    ContinuousLinearMap.rotation (Real.arccos r) q =
      (r • q.1 + Real.sqrt (1 - r ^ 2) • q.2, -Real.sqrt (1 - r ^ 2) • q.1 + r • q.2) := by
  rw [ContinuousLinearMap.rotation_apply, Real.cos_arccos hr.1 hr.2, Real.sin_arccos]

lemma tMap_rotation {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (q : ShockPair n) :
    tMap r (ContinuousLinearMap.rotation (Real.arccos r) q) = mixMap r q := by
  have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
    Real.sq_sqrt (by nlinarith [hr.1, hr.2])
  rw [rotation_arccos_apply hr]
  ext j
  · simp only [tMap, mixMap, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination (q.1 j) * hsq
  · simp [tMap, mixMap, interp]

lemma map_rotation_gamma (θ : ℝ) :
    ((γ n).prod (γ n)).map (ContinuousLinearMap.rotation θ) = (γ n).prod (γ n) :=
  IsGaussian.map_rotation_eq_self (by simpa using integral_id_gamma (n := n)) θ

lemma map_mixMap_eq_map_tMap {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    ((γ n).prod (γ n)).map (mixMap r) = ((γ n).prod (γ n)).map (tMap r) := by
  have h : mixMap (n := n) r = tMap r ∘ ContinuousLinearMap.rotation (Real.arccos r) := by
    funext q; exact (tMap_rotation hr q).symm
  rw [h, ← Measure.map_map (continuous_tMap r).measurable
    (ContinuousLinearMap.rotation (E := Shock n) (Real.arccos r)).continuous.measurable,
    map_rotation_gamma]

/-- `φ(r) = ∫ f(tMap r p) dλ` on `[-1, 1]`. -/
lemma gaussInterp_eq_tMap {f : ShockPair n → ℝ} (hf : Measurable f) {r : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    gaussInterp f r = ∫ p, f (tMap r p) ∂((γ n).prod (γ n)) := by
  have e1 : gaussInterp f r = ∫ p, f p ∂(((γ n).prod (γ n)).map (mixMap r)) := by
    rw [integral_map (continuous_mixMap r).aemeasurable hf.aestronglyMeasurable]; rfl
  rw [e1, map_mixMap_eq_map_tMap hr,
    integral_map (continuous_tMap r).aemeasurable hf.aestronglyMeasurable]

/-- Continuity of `φ` on `[-1, 1]` (dominated convergence). -/
lemma continuousOn_gaussInterp {f : ShockPair n → ℝ} (hc : Continuous f) (hf : PolyGrowth f) :
    ContinuousOn (gaussInterp f) (Icc (-1) 1) := by
  obtain ⟨C, k, hC, hb⟩ := hf.le_of_norm_le (E := ShockPair n) (c := 2) (by norm_num)
  refine continuousOn_of_dominated (bound := fun q => C * (1 + ‖q‖) ^ k) ?_ ?_ ?_ ?_
  · intro r _
    exact (hc.comp (continuous_mixMap r)).aestronglyMeasurable
  · intro r hr
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs]
    exact hb q _ (norm_mixMap_le (abs_le.2 ⟨hr.1, hr.2⟩) q)
  · exact (integrable_one_add_norm_pow memLp_id_gamma_prod k).const_mul C
  · exact ae_of_all _ fun q =>
      (hc.comp (continuous_mixMap_uncurry.comp (Continuous.prodMk_left q))).continuousOn


lemma sqrt_one_sub_sq_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < (aa s) :=
  Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])

lemma hasDerivAt_sqrt_one_sub_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => aa s) (-s / aa s) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have hpos : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have := h1.sqrt hpos
  convert this using 1
  have := sqrt_one_sub_sq_pos hs
  field_simp

/-- Path derivative. -/
lemma hasDerivAt_tMap_path {G : ShockPair n → ℝ} (hsm : ∀ v, ContDiff ℝ 2 (fun x => G (x, v)))
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (p : ShockPair n) :
    HasDerivAt (fun s => G (tMap s p))
      (∑ i, dx i G (tMap s p) * (p.1 i + s / (aa s) * p.2 i)) s := by
  set g : Shock n → ℝ := fun x => G (x, p.1) with hgdef
  have hg : Differentiable ℝ g := (hsm p.1).differentiable (by norm_num)
  have hx : HasDerivAt (fun s : ℝ => s • p.1 - (aa s) • p.2) (p.1 + (s / aa s) • p.2) s := by
    have := ((hasDerivAt_id s).smul_const p.1).sub ((hasDerivAt_sqrt_one_sub_sq hs).smul_const p.2)
    refine HasDerivAt.congr_deriv this ?_
    ext j; simp [neg_div]
  have hcomp : HasDerivAt (fun s => G (tMap s p))
      (fderiv ℝ g (s • p.1 - (aa s) • p.2) (p.1 + (s / aa s) • p.2)) s :=
    (hg _).hasFDerivAt.comp_hasDerivAt s hx
  convert hcomp using 1
  rw [clm_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : dx i G (tMap s p) = fderiv ℝ g (s • p.1 - (aa s) • p.2) (Pi.single i 1) := by
    rw [dx, coordDeriv_eq_lineDeriv]
    show lineDeriv ℝ g (s • p.1 - (aa s) • p.2) (Pi.single i 1) = _
    rw [(hg _).lineDeriv_eq_fderiv]
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The derivative integrand of `ψ(s) = ∫ G(tMap s p) dλ`. -/
def psiDeriv (G : ShockPair n → ℝ) (s : ℝ) (p : ShockPair n) : ℝ :=
  ∑ i, dx i G (tMap s p) * (p.1 i + s / (aa s) * p.2 i)

lemma measurable_psiDeriv {G : ShockPair n → ℝ} (hc : Continuous G) (r : ℝ) :
    Measurable (psiDeriv G r) := by
  unfold psiDeriv
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_dx i hc).comp (continuous_tMap r).measurable).mul
      (((measurable_pi_apply i).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))

/-- Dominated differentiation of `ψ`. -/
lemma hasDerivAt_psi {G : ShockPair n → ℝ} (hG : GaussInterpHyp G) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => ∫ p, G (tMap s p) ∂((γ n).prod (γ n)))
      (∫ p, psiDeriv G r p ∂((γ n).prod (γ n))) r := by
  set b : ℝ := (1 + |r|) / 2 with hb
  have hrb : |r| < b := by rw [hb]; linarith [abs_lt.2 ⟨hr.1, hr.2⟩]
  have hb1 : b < 1 := by rw [hb]; linarith [abs_lt.2 ⟨hr.1, hr.2⟩]
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hsb : ∀ s ∈ Icc (-b) b, s ∈ Ioo (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsb' : ∀ s ∈ Icc (-b) b, |s| ≤ 1 := fun s hs =>
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set ab : ℝ := Real.sqrt (1 - b ^ 2) with hab
  have hab0 : 0 < ab := Real.sqrt_pos.2 (by nlinarith)
  set K : ℝ := b / ab with hK
  have hK0 : 0 ≤ K := div_nonneg hb0 hab0.le
  have hsK : ∀ s ∈ Icc (-b) b, |s / aa s| ≤ K := by
    intro s hs
    have hsabs : |s| ≤ b := abs_le.2 ⟨hs.1, hs.2⟩
    have has : ab ≤ aa s := Real.sqrt_le_sqrt (by nlinarith [sq_abs s, abs_nonneg s])
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ hb0 hsabs hab0 has
  choose C k hC hbd using fun i =>
    (hG.growthX i).le_of_norm_le (E := ShockPair n) (c := 2) (by norm_num)
  have hmeasF' : Measurable (psiDeriv G r) := measurable_psiDeriv hG.cont r
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (γ n).prod (γ n))
    (F := fun s p => G (tMap s p)) (F' := psiDeriv G) (x₀ := r)
    (bound := fun p => (1 + K) * ∑ i, C i * (1 + ‖p‖) ^ (k i + 1))
    (show Icc (-b) b ∈ 𝓝 r from
      Icc_mem_nhds (by linarith [neg_abs_le r]) (by linarith [le_abs_self r]))
    (Eventually.of_forall fun s => (hG.cont.comp (continuous_tMap s)).aestronglyMeasurable)
    (integrable_of_polyGrowth_prod (hG.cont.comp (continuous_tMap r)).aestronglyMeasurable
      (hG.growth.comp (by norm_num) (norm_tMap_le (abs_le.2 ⟨hr.1.le, hr.2.le⟩))))
    hmeasF'.aestronglyMeasurable ?_ ?_ ?_
  · exact key.2
  · refine ae_of_all _ fun p s hs => ?_
    rw [Real.norm_eq_abs, psiDeriv, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 : |dx i G (tMap s p)| ≤ C i * (1 + ‖p‖) ^ k i :=
      hbd i p _ (norm_tMap_le (hsb' s hs) p)
    have h2 : |p.1 i + s / aa s * p.2 i| ≤ (1 + K) * (1 + ‖p‖) := by
      have e1 : |p.1 i| ≤ ‖p‖ := ((Real.norm_eq_abs _).symm.le.trans
        (norm_le_pi_norm p.1 i)).trans (norm_fst_le p)
      have e2 : |p.2 i| ≤ ‖p‖ := ((Real.norm_eq_abs _).symm.le.trans
        (norm_le_pi_norm p.2 i)).trans (norm_snd_le p)
      calc |p.1 i + s / aa s * p.2 i| ≤ |p.1 i| + |s / aa s| * |p.2 i| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ ‖p‖ + K * ‖p‖ := add_le_add e1 (mul_le_mul (hsK s hs) e2 (abs_nonneg _) hK0)
        _ ≤ (1 + K) * (1 + ‖p‖) := by nlinarith [norm_nonneg p]
    rw [abs_mul]
    calc |dx i G (tMap s p)| * |p.1 i + s / aa s * p.2 i|
        ≤ (C i * (1 + ‖p‖) ^ k i) * ((1 + K) * (1 + ‖p‖)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity [hC i])
      _ = (1 + K) * (C i * (1 + ‖p‖) ^ (k i + 1)) := by ring
  · exact (integrable_finsetSum _ fun i _ =>
      (integrable_one_add_norm_pow memLp_id_gamma_prod (k i + 1)).const_mul (C i)).const_mul _
  · exact ae_of_all _ fun p s hs => hasDerivAt_tMap_path hG.smooth (hsb s hs) p


/-- Stein in the second block after rotating back:
`E[yᵢ H(x, rx + a y)] = a E[∂ᵛᵢH(x, rx + a y)]`. -/
lemma integral_coord_mul_mix {H : ShockPair n → ℝ} (i : Fin n) (hHc : Continuous H)
    (hHl : LocallyLipschitz H) (hHg : PolyGrowth H) (hMg : PolyGrowth (dv i H)) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ∫ q, q.2 i * H (mixMap r q) ∂((γ n).prod (γ n)) =
      (aa r) * ∫ q, dv i H (mixMap r q) ∂((γ n).prod (γ n)) := by
  set a : ℝ := aa r with ha_def
  have hr1 : |r| ≤ 1 := abs_le.2 ⟨hr.1.le, hr.2.le⟩
  have hpt : ∀ x y : Shock n, coordDeriv i (fun y => H (x, r • x + a • y)) y =
      a * dv i H (x, r • x + a • y) := by
    intro x y
    rw [coordDeriv_eq_lineDeriv, dv_eq_lineDeriv, ← smul_eq_mul, ← lineDeriv_smul]
    simp only [lineDeriv]
    congr 1
    funext t
    congr 1
    ext j
    · simp
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_mk, Prod.snd_add,
        smul_zero]
      ring
  have hf1 : Integrable (fun q : ShockPair n => q.2 i * H (mixMap r q)) ((γ n).prod (γ n)) :=
    integrable_of_polyGrowth_prod
      ((((measurable_pi_apply i).comp measurable_snd).mul
        (hHc.comp (continuous_mixMap r)).measurable).aestronglyMeasurable)
      ((polyGrowth_snd_coord i).mul (hHg.comp (by norm_num) (norm_mixMap_le hr1)))
  have hf2 : Integrable (fun q : ShockPair n => dv i H (mixMap r q)) ((γ n).prod (γ n)) :=
    integrable_of_polyGrowth_prod
      ((measurable_dv i hHc).comp (continuous_mixMap r).measurable).aestronglyMeasurable
      (hMg.comp (by norm_num) (norm_mixMap_le hr1))
  rw [integral_prod _ hf1, integral_prod _ hf2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf1.prod_right_ae, hf2.prod_right_ae] with x h1 h2
  have hU : LocallyLipschitz (fun y : Shock n => H (x, r • x + a • y)) :=
    hHl.comp (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop))
  have hd : Integrable (coordDeriv i (fun y => H (x, r • x + a • y))) (γ n) := by
    rw [show coordDeriv i (fun y => H (x, r • x + a • y)) =
      fun y => a * dv i H (x, r • x + a • y) from funext (hpt x)]
    exact h2.const_mul a
  have key := gaussian_coord_ibp i _ hU h1 hd
  simp only [hpt] at key
  rw [integral_const_mul] at key
  exact key

/-- The derivative of `φ` on `(-1, 1)`. -/
lemma hasDerivAt_gaussInterp {G : ShockPair n → ℝ} (hG : GaussInterpHyp G) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (gaussInterp G) (∑ i, gaussInterp (mixedPartial i G) r) r := by
  have hrI : r ∈ Icc (-1 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hr1 : |r| ≤ 1 := abs_le.2 ⟨hr.1.le, hr.2.le⟩
  have heq : gaussInterp G =ᶠ[𝓝 r] fun s => ∫ p, G (tMap s p) ∂((γ n).prod (γ n)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact gaussInterp_eq_tMap hG.cont.measurable ⟨hs.1.le, hs.2.le⟩
  refine ((hasDerivAt_psi hG hr).congr_of_eventuallyEq heq).congr_deriv ?_
  set a : ℝ := aa r with ha_def
  have ha : 0 < a := sqrt_one_sub_sq_pos hr
  have hsq : a ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [hr.1, hr.2])
  set R := ContinuousLinearMap.rotation (E := Shock n) (Real.arccos r)
  have e1 : ∫ p, psiDeriv G r p ∂((γ n).prod (γ n)) =
      ∫ q, psiDeriv G r (R q) ∂((γ n).prod (γ n)) := by
    conv_lhs => rw [← map_rotation_gamma (Real.arccos r)]
    rw [integral_map R.continuous.aemeasurable
      (measurable_psiDeriv hG.cont r).aestronglyMeasurable]
  have hc : ∀ x y : ℝ, (r * x + a * y) + r / a * (-a * x + r * y) = 1 / a * y := by
    intro x y
    field_simp
    linear_combination y * hsq
  have e2 : ∀ q : ShockPair n, psiDeriv G r (R q) =
      ∑ i, 1 / a * (q.2 i * dx i G (mixMap r q)) := by
    intro q
    unfold psiDeriv
    rw [tMap_rotation hrI]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rotation_arccos_apply hrI]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    rw [← neg_mul, hc]
    ring
  have hint : ∀ i, Integrable (fun q : ShockPair n => q.2 i * dx i G (mixMap r q))
      ((γ n).prod (γ n)) := fun i =>
    integrable_of_polyGrowth_prod
      ((((measurable_pi_apply i).comp measurable_snd).mul
        ((hG.contX i).comp (continuous_mixMap r)).measurable).aestronglyMeasurable)
      ((polyGrowth_snd_coord i).mul ((hG.growthX i).comp (by norm_num) (norm_mixMap_le hr1)))
  rw [e1, integral_congr_ae (ae_of_all _ e2),
    integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_coord_mul_mix i (hG.contX i) (hG.lipX i) (hG.growthX i)
    (hG.growthVX i) hr]
  field_simp
  rfl


lemma stronglyMeasurable_gaussInterp {f : ShockPair n → ℝ} (hf : Measurable f) :
    StronglyMeasurable (gaussInterp f) := by
  unfold gaussInterp
  exact StronglyMeasurable.integral_prod_right (f := fun ρ (p : ShockPair n) => f (mixMap ρ p))
    (hf.comp continuous_mixMap_uncurry.measurable).stronglyMeasurable

lemma abs_gaussInterp_le {f : ShockPair n → ℝ} (hf : PolyGrowth f) :
    ∃ B : ℝ, ∀ ρ ∈ Icc (-1 : ℝ) 1, |gaussInterp f ρ| ≤ B := by
  obtain ⟨C, k, hC, hb⟩ := hf.le_of_norm_le (E := ShockPair n) (c := 2) (by norm_num)
  refine ⟨∫ q, C * (1 + ‖q‖) ^ k ∂((γ n).prod (γ n)), fun ρ hρ => ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_one_add_norm_pow memLp_id_gamma_prod k).const_mul C) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  exact hb q _ (norm_mixMap_le (abs_le.2 ⟨hρ.1, hρ.2⟩) q)

end InterpInfra

/-! ## Lemma G.1 (Gaussian interpolation) -/

/-- **Lemma G.1 on the canonical product space.** Under the hypotheses of Lemma G.1,
`φ(ρ) = E[G(ζ, ρζ + √(1-ρ²)ζ')]` with `(ζ, ζ') ~ γ n ⊗ γ n` is continuous on `[0,1]` and
differentiable at every `ρ ∈ [0,1)` with `φ'(ρ) = ∑ᵢ E[∂ᵛᵢ∂ˣᵢG(ζ, υ^ρ)]`. -/
theorem gauss_interp_prod {G : ShockPair n → ℝ} (hG : GaussInterpHyp G) :
    ContinuousOn (gaussInterp G) (Icc 0 1) ∧
      ∀ ρ ∈ Ico (0 : ℝ) 1,
        HasDerivAt (gaussInterp G) (∑ i, gaussInterp (mixedPartial i G) ρ) ρ := by
  exact ⟨(continuousOn_gaussInterp hG.cont hG.growth).mono (Icc_subset_Icc (by norm_num) le_rfl),
    fun ρ hρ => hasDerivAt_gaussInterp hG ⟨by linarith [hρ.1], hρ.2⟩⟩

/-- **Lemma G.1** (Gaussian interpolation). Let `G : ℝⁿ × ℝⁿ → ℝ` satisfy the hypotheses
`GaussInterpHyp`, and let `ζ = Z`, `ζ' = Z'` be independent `N(0, Iₙ)` vectors. Then
`φ(ρ) = E[G(ζ, ρζ + √(1-ρ²)ζ')]` is continuous on `[0,1]` and, for `ρ ∈ [0,1)`,
`φ'(ρ) = ∑ₜ E[∂ᵛₜ∂ˣₜG(ζ, υ^ρ)]`. The derivative is two-sided, also at `ρ = 0` (the formula
defines `φ` on `[-1,1]`); this implies the right derivative at `0` in the paper's statement. -/
theorem paper_lem_gauss_interp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z Z' : Ω → Shock n} {G : ShockPair n → ℝ}
    (hG : GaussInterpHyp G) (hZ : HasLaw Z (γ n) P) (hZ' : HasLaw Z' (γ n) P)
    (hind : IndepFun Z Z' P) :
    ContinuousOn (interpMean P Z Z' G) (Icc 0 1) ∧
      ∀ ρ ∈ Ico (0 : ℝ) 1,
        HasDerivAt (interpMean P Z Z' G) (∑ i, interpMean P Z Z' (mixedPartial i G) ρ) ρ := by
  have hlaw : P.map (fun ω => (Z ω, Z' ω)) = (γ n).prod (γ n) := (hind.hasLaw_prod hZ hZ').map_eq
  have hmean : ∀ f : ShockPair n → ℝ, Measurable f → interpMean P Z Z' f = gaussInterp f := by
    intro f hf
    funext ρ
    unfold interpMean gaussInterp
    rw [← hlaw]
    exact (integral_map (hZ.aemeasurable.prodMk hZ'.aemeasurable)
      (hf.comp (continuous_mixMap ρ).measurable).aestronglyMeasurable).symm
  have hM : ∀ i, interpMean P Z Z' (mixedPartial i G) = gaussInterp (mixedPartial i G) :=
    fun i => hmean _ (measurable_dv i (hG.contX i))
  simp only [hM, hmean G hG.cont.measurable]
  exact gauss_interp_prod hG

/-- **Endpoint comparison.** Under the hypotheses of Lemma G.1, a bound `B` on
`|φ'(ρ)| = |∑ᵢ E[∂ᵛᵢ∂ˣᵢG(ζ, υ^ρ)]|` for `0 < ρ < 1` bounds `|φ(1) − φ(0)|`. -/
theorem gauss_interp_endpoint {G : ShockPair n → ℝ} (hG : GaussInterpHyp G) {B : ℝ}
    (hB : ∀ ρ ∈ Ioo (0 : ℝ) 1, |∑ i, gaussInterp (mixedPartial i G) ρ| ≤ B) :
    |gaussInterp G 1 - gaussInterp G 0| ≤ B := by
  obtain ⟨hc, hd⟩ := gauss_interp_prod hG
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (gaussInterp G)
    (fun ρ => ∑ i, gaussInterp (mixedPartial i G) ρ) zero_lt_one hc
    (fun x hx => hd x ⟨hx.1.le, hx.2⟩)
  have : gaussInterp G 1 - gaussInterp G 0 = ∑ i, gaussInterp (mixedPartial i G) c := by
    rw [hcd]; simp
  rw [this]
  exact hB c hc'

/-- **Integrated interpolation identity** (used in the paragraph after Proposition G.4): under the
hypotheses of Lemma G.1, `∫₀¹ ∑ᵢ E[∂ᵛᵢ∂ˣᵢG(ζ, υ^ρ)] dρ = φ(1) − φ(0)`. -/
theorem gauss_interp_integral {G : ShockPair n → ℝ} (hG : GaussInterpHyp G) :
    ∫ ρ in (0 : ℝ)..1, ∑ i, gaussInterp (mixedPartial i G) ρ =
      gaussInterp G 1 - gaussInterp G 0 := by
  obtain ⟨hc, hd⟩ := gauss_interp_prod hG
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun x hx => hd x ⟨hx.1.le, hx.2⟩) ?_
  choose B hB using fun i => abs_gaussInterp_le (hG.growthVX i)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := ∑ i, B i) (by simp)
    (Finset.measurable_sum _ fun i _ =>
      (stronglyMeasurable_gaussInterp (measurable_dv i (hG.contX i))).measurable).aestronglyMeasurable
    ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ρ hρ => ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact hB i ρ ⟨by linarith [hρ.1], hρ.2⟩

end

end LimitsToLearning.Gauss
