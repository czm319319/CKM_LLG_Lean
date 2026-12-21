import LimitsToLearning.Setup

/-! # Conditional moment estimates of Appendix B

Under `AssHet`, with `M = C_𝓗`, the paper's three facts (B.5), (B.6) and (B.7), stated as
`CondLE` bounds given `𝓗`. `CondLE` is
the set-lintegral form of `E[X | 𝓗] ≤ Y`, so no integrability is assumed anywhere; the
localization to `{C_𝓗 ≤ M}` and to bounded coefficients happens inside the proofs.

The fourth-moment bound is proved directly (no appeal to Burkholder's inequality) with the
constant `C_B = 16`, by induction on the number of summands:
`(X + d)⁴ ≤ X⁴ + 4X³d + 8X²d² + 3d⁴`, the term `X³d` has conditional mean zero, and the
conditional Cauchy–Schwarz inequality bounds `E[X²d² | 𝓗]`. -/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

section Real

/-- AM–GM with weights: `x z ≤ x² q/(2p) + z² p/(2q)` for `p, q > 0`. -/
lemma mul_le_weighted_sq (x z p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    x * z ≤ x ^ 2 * (q / p / 2) + z ^ 2 * (p / q / 2) := by
  have key : x ^ 2 * (q / p / 2) + z ^ 2 * (p / q / 2) - x * z
      = (q * x - p * z) ^ 2 / (2 * p * q) := by
    field_simp
    ring
  have : 0 ≤ (q * x - p * z) ^ 2 / (2 * p * q) := by positivity
  linarith

lemma weighted_sq_eq (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p ^ 2 * (q / p / 2) + q ^ 2 * (p / q / 2) = p * q := by
  field_simp
  ring

/-- `(d + x)⁴ ≤ x⁴ + 8x²d² + 3d⁴ + 4x³d` (the difference is `2d²(x − d)²`). -/
lemma add_pow_four_le (x d : ℝ) :
    (d + x) ^ 4 ≤ x ^ 4 + 8 * (x ^ 2 * d ^ 2) + 3 * d ^ 4 + 4 * (x ^ 3 * d) := by
  have e : x ^ 4 + 8 * (x ^ 2 * d ^ 2) + 3 * d ^ 4 + 4 * (x ^ 3 * d) - (d + x) ^ 4
      = 2 * (d ^ 2 * (x - d) ^ 2) := by ring
  have : 0 ≤ 2 * (d ^ 2 * (x - d) ^ 2) := by positivity
  linarith

lemma abs_pow_three_mul_le (x y : ℝ) : |x ^ 3 * y| ≤ x ^ 4 + y ^ 4 := by
  rw [abs_mul, abs_pow, ← Even.pow_abs (⟨2, rfl⟩ : Even 4) x, ← Even.pow_abs (⟨2, rfl⟩ : Even 4) y]
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have h4x : 0 ≤ |x| ^ 4 := by positivity
  have h4y : 0 ≤ |y| ^ 4 := by positivity
  rcases le_total |x| |y| with h | h
  · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 3) hy
    nlinarith
  · have := mul_le_mul_of_nonneg_left h (pow_nonneg hx 3)
    nlinarith

lemma sq_mul_sq_le (x y : ℝ) : |x ^ 2 * y ^ 2| ≤ x ^ 4 + y ^ 4 := by
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2), sq_nonneg (y ^ 2)]

/-- The pointwise step of the fourth-moment induction, `C_B = 16`. -/
lemma burkholder_pt (C q c : ℝ) (hq : 0 ≤ q) :
    ENNReal.ofReal (16 * C * q ^ 2) + 8 * ENNReal.ofReal (√(16 * C * q ^ 2) * √(c ^ 4 * C))
      + 3 * ENNReal.ofReal (c ^ 4 * C) ≤ ENNReal.ofReal (16 * C * (c ^ 2 + q) ^ 2) := by
  rcases le_or_gt C 0 with hC | hC
  · have h1 : 16 * C * q ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg q)
    have h2 : c ^ 4 * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hC
    rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, Real.sqrt_eq_zero'.2 h1]
    simp
  · have e : √(16 * C * q ^ 2) * √(c ^ 4 * C) = 4 * C * q * c ^ 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show 16 * C * q ^ 2 * (c ^ 4 * C) = (4 * C * q * c ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h1 : 0 ≤ 16 * C * q ^ 2 := by positivity
    have h2 : 0 ≤ 8 * (4 * C * q * c ^ 2) := by positivity
    have h3 : 0 ≤ 3 * (c ^ 4 * C) := by positivity
    calc ENNReal.ofReal (16 * C * q ^ 2) + 8 * ENNReal.ofReal (√(16 * C * q ^ 2) * √(c ^ 4 * C))
          + 3 * ENNReal.ofReal (c ^ 4 * C)
        = ENNReal.ofReal (16 * C * q ^ 2 + 8 * (4 * C * q * c ^ 2) + 3 * (c ^ 4 * C)) := by
          rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), e, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (16 * C * (c ^ 2 + q) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 16 * C * (c ^ 2 + q) ^ 2 - (16 * C * q ^ 2 + 8 * (4 * C * q * c ^ 2)
              + 3 * (c ^ 4 * C)) = 13 * C * c ^ 4 := by ring
          have : 0 ≤ 13 * C * c ^ 4 := by positivity
          linarith

end Real

section Measures

/-- Orthogonal sums in lintegral form: `E[(∑ ξ_i)²] = ∑ E[ξ_i²]`. -/
lemma lintegral_sq_sum_of_orth {μ : Measure Ω} {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (ξ : ι → Ω → ℝ) (hξ : ∀ i ∈ s, MemLp (ξ i) 2 μ)
    (horth : ∀ i ∈ s, ∀ k ∈ s, i < k → ∫ ω, ξ i ω * ξ k ω ∂μ = 0) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, ξ i ω) ^ 2) ∂μ
      = ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (ξ i ω ^ 2) ∂μ := by
  have hS : MemLp (fun ω => ∑ i ∈ s, ξ i ω) 2 μ := memLp_finsetSum _ hξ
  rw [← ofReal_integral_eq_lintegral_ofReal hS.integrable_sq (ae_of_all _ fun ω => sq_nonneg _),
    integral_sq_sum_of_orth (mΩ := mΩ) s ξ hξ horth,
    ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _]
  exact Finset.sum_congr rfl fun i hi =>
    ofReal_integral_eq_lintegral_ofReal (hξ i hi).integrable_sq (ae_of_all _ fun ω => sq_nonneg _)

/-- `∫⁻ (F + G) = ∫⁻ F` when `∫ G = 0` (all integrable, `F ≥ 0`, `F + G ≥ 0`). -/
lemma lintegral_ofReal_add_of_integral_eq_zero {μ : Measure Ω} {F G : Ω → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (hF0 : ∀ ω, 0 ≤ F ω)
    (hFG0 : ∀ ω, 0 ≤ F ω + G ω) (hG0 : ∫ ω, G ω ∂μ = 0) :
    ∫⁻ ω, ENNReal.ofReal (F ω + G ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ := by
  have hFG : Integrable (fun ω => F ω + G ω) μ := hF.add hG
  rw [← ofReal_integral_eq_lintegral_ofReal hFG (ae_of_all _ hFG0),
    ← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF0), integral_add hF hG, hG0,
    add_zero]

end Measures

/-! ### General facts about `CondLE` -/

section General

variable {P : Measure Ω} {m : MeasurableSpace Ω}

/-- `CondLE` is monotone in both arguments. -/
lemma CondLE.mono {X X' Y Y' : Ω → ℝ} (h : CondLE (mΩ := mΩ) P m X Y)
    (hX : ∀ ω, X' ω ≤ X ω) (hY : ∀ ω, Y ω ≤ Y' ω) : CondLE (mΩ := mΩ) P m X' Y' := by
  let _ : MeasurableSpace Ω := mΩ
  exact fun A hA => (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hX ω)).trans
    ((h A hA).trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hY ω)))

lemma CondLE.trans {X Y Z : Ω → ℝ} (h1 : CondLE (mΩ := mΩ) P m X Y)
    (h2 : CondLE (mΩ := mΩ) P m Y Z) : CondLE (mΩ := mΩ) P m X Z :=
  fun A hA => (h1 A hA).trans (h2 A hA)

/-- A `CondLE` bound given `m` holds given any smaller `m'`. -/
lemma CondLE.of_le {m' : MeasurableSpace Ω} (hm' : m' ≤ m) {X Y : Ω → ℝ}
    (h : CondLE (mΩ := mΩ) P m X Y) : CondLE (mΩ := mΩ) P m' X Y :=
  fun A hA => h A (hm' A hA)

lemma CondEq.condLE {X Y : Ω → ℝ} (h : CondEq (mΩ := mΩ) P m X Y) :
    CondLE (mΩ := mΩ) P m X Y := fun A hA => (h A hA).le

lemma CondEq.condLE_symm {X Y : Ω → ℝ} (h : CondEq (mΩ := mΩ) P m X Y) :
    CondLE (mΩ := mΩ) P m Y X := fun A hA => (h A hA).ge

/-- The bound `Y` and its positive part give the same `CondLE` statement. -/
lemma CondLE.of_max_zero {X Y : Ω → ℝ} (h : CondLE (mΩ := mΩ) P m X (fun ω => max (Y ω) 0)) :
    CondLE (mΩ := mΩ) P m X Y := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  refine (h A hA).trans_eq (lintegral_congr fun ω => ?_)
  dsimp only
  rcases le_total (Y ω) 0 with hY | hY
  · rw [max_eq_right hY, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hY]
  · rw [max_eq_left hY]

lemma CondLE.restrict (hm : m ≤ mΩ) {X Y : Ω → ℝ} (h : CondLE (mΩ := mΩ) P m X Y) {A : Set Ω}
    (hA : MeasurableSet[m] A) : CondLE (mΩ := mΩ) (P.restrict A) m X Y := by
  let _ : MeasurableSpace Ω := mΩ
  intro B hB
  rw [Measure.restrict_restrict (hm _ hB)]
  exact h _ (hB.inter hA)

lemma CondEq.restrict (hm : m ≤ mΩ) {X Y : Ω → ℝ} (h : CondEq (mΩ := mΩ) P m X Y) {A : Set Ω}
    (hA : MeasurableSet[m] A) : CondEq (mΩ := mΩ) (P.restrict A) m X Y := by
  let _ : MeasurableSpace Ω := mΩ
  intro B hB
  rw [Measure.restrict_restrict (hm _ hB)]
  exact h _ (hB.inter hA)

/-- `CondLE` tested on an `m`-event `A` against an `m`-measurable weight `g`. -/
lemma CondLE.setLIntegral_mul_le (hm : m ≤ mΩ) {X Y : Ω → ℝ} (h : CondLE (mΩ := mΩ) P m X Y)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) {A : Set Ω} (hA : MeasurableSet[m] A)
    {g : Ω → ENNReal} (hg : Measurable[m] g) :
    ∫⁻ ω in A, ENNReal.ofReal (X ω) * g ω ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (Y ω) * g ω ∂P :=
  CondLE.lintegral_mul_le (mΩ := mΩ) hm (CondLE.restrict (mΩ := mΩ) hm h hA) hX hY hg

/-- `CondEq` tested on an `m`-event `A` against an `m`-measurable weight `g`. -/
lemma CondEq.setLIntegral_mul_eq (hm : m ≤ mΩ) {X Y : Ω → ℝ} (h : CondEq (mΩ := mΩ) P m X Y)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) {A : Set Ω} (hA : MeasurableSet[m] A)
    {g : Ω → ENNReal} (hg : Measurable[m] g) :
    ∫⁻ ω in A, ENNReal.ofReal (X ω) * g ω ∂P = ∫⁻ ω in A, ENNReal.ofReal (Y ω) * g ω ∂P :=
  le_antisymm (CondLE.setLIntegral_mul_le (mΩ := mΩ) hm (CondEq.condLE (mΩ := mΩ) h) hX hY hA hg)
    (CondLE.setLIntegral_mul_le (mΩ := mΩ) hm (CondEq.condLE_symm (mΩ := mΩ) h) hY hX hA hg)

/-- Multiplying by an `m`-measurable weight `w ≥ 0` preserves `CondLE`. -/
lemma CondLE.mul_left (hm : m ≤ mΩ) {X Y w : Ω → ℝ} (h : CondLE (mΩ := mΩ) P m X Y)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (hw : Measurable[m] w) (hw0 : ∀ ω, 0 ≤ w ω) :
    CondLE (mΩ := mΩ) P m (fun ω => w ω * X ω) (fun ω => w ω * Y ω) := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  have e : ∀ Z : Ω → ℝ, ∫⁻ ω in A, ENNReal.ofReal (w ω * Z ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (Z ω) * ENNReal.ofReal (w ω) ∂P := fun Z =>
    lintegral_congr fun ω => by rw [ENNReal.ofReal_mul (hw0 ω), mul_comm]
  rw [e X, e Y]
  exact CondLE.setLIntegral_mul_le (mΩ := mΩ) hm h hX hY hA hw.ennreal_ofReal

/-- Sum of two `CondLE` bounds (nonnegative quantities). -/
lemma CondLE.add {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (h₁ : CondLE (mΩ := mΩ) P m X₁ Y₁)
    (h₂ : CondLE (mΩ := mΩ) P m X₂ Y₂) (hX₁ : Measurable[mΩ] X₁) (hY₁ : Measurable[mΩ] Y₁)
    (hX0₁ : ∀ ω, 0 ≤ X₁ ω) (hX0₂ : ∀ ω, 0 ≤ X₂ ω) (hY0₁ : ∀ ω, 0 ≤ Y₁ ω)
    (hY0₂ : ∀ ω, 0 ≤ Y₂ ω) :
    CondLE (mΩ := mΩ) P m (fun ω => X₁ ω + X₂ ω) (fun ω => Y₁ ω + Y₂ ω) := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  simp only [ENNReal.ofReal_add (hX0₁ _) (hX0₂ _), ENNReal.ofReal_add (hY0₁ _) (hY0₂ _)]
  rw [lintegral_add_left hX₁.ennreal_ofReal, lintegral_add_left hY₁.ennreal_ofReal]
  exact add_le_add (h₁ A hA) (h₂ A hA)

/-- Finite sums of `CondLE` bounds (nonnegative quantities). -/
lemma CondLE.finset_sum {ι : Type*} (s : Finset ι) {X Y : ι → Ω → ℝ}
    (h : ∀ i ∈ s, CondLE (mΩ := mΩ) P m (X i) (Y i)) (hX : ∀ i ∈ s, Measurable[mΩ] (X i))
    (hY : ∀ i ∈ s, Measurable[mΩ] (Y i)) (hX0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω)
    (hY0 : ∀ i ∈ s, ∀ ω, 0 ≤ Y i ω) :
    CondLE (mΩ := mΩ) P m (fun ω => ∑ i ∈ s, X i ω) (fun ω => ∑ i ∈ s, Y i ω) := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  calc ∫⁻ ω in A, ENNReal.ofReal (∑ i ∈ s, X i ω) ∂P
      = ∫⁻ ω in A, ∑ i ∈ s, ENNReal.ofReal (X i ω) ∂P :=
        lintegral_congr fun ω => ENNReal.ofReal_sum_of_nonneg fun i hi => hX0 i hi ω
    _ = ∑ i ∈ s, ∫⁻ ω in A, ENNReal.ofReal (X i ω) ∂P :=
        lintegral_finsetSum _ fun i hi => (hX i hi).ennreal_ofReal
    _ ≤ ∑ i ∈ s, ∫⁻ ω in A, ENNReal.ofReal (Y i ω) ∂P := Finset.sum_le_sum fun i hi => h i hi A hA
    _ = ∫⁻ ω in A, ∑ i ∈ s, ENNReal.ofReal (Y i ω) ∂P :=
        (lintegral_finsetSum _ fun i hi => (hY i hi).ennreal_ofReal).symm
    _ = ∫⁻ ω in A, ENNReal.ofReal (∑ i ∈ s, Y i ω) ∂P :=
        lintegral_congr fun ω => (ENNReal.ofReal_sum_of_nonneg fun i hi => hY0 i hi ω).symm

/-- Localization: it suffices to check `CondLE` on `m`-events where an `m`-measurable `F` is
bounded. -/
lemma CondLE.of_localize {X Y F : Ω → ℝ} (hF : Measurable[m] F)
    (h : ∀ (K : ℕ) (A : Set Ω), MeasurableSet[m] A → (∀ ω ∈ A, F ω ≤ K) →
      ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P) :
    CondLE (mΩ := mΩ) P m X Y := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  have hU : A = ⋃ K : ℕ, A ∩ {ω | F ω ≤ K} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, h, (exists_nat_ge (F ω)).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  have hd : Directed (· ⊆ ·) fun K : ℕ => A ∩ {ω | F ω ≤ K} :=
    Monotone.directed_le fun K K' hKK' => Set.inter_subset_inter_right _
      fun ω (hω : F ω ≤ K) => show F ω ≤ K' from hω.trans (Nat.cast_le.2 hKK')
  calc ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P
      = ∫⁻ ω in ⋃ K : ℕ, A ∩ {ω | F ω ≤ K}, ENNReal.ofReal (X ω) ∂P := by rw [← hU]
    _ = ⨆ K : ℕ, ∫⁻ ω in A ∩ {ω | F ω ≤ K}, ENNReal.ofReal (X ω) ∂P :=
        setLIntegral_iUnion_of_directed _ hd
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P := by
        refine iSup_le fun K => ?_
        have hAK : MeasurableSet[m] (A ∩ {ω | F ω ≤ K}) := hA.inter (hF measurableSet_Iic)
        exact (h K _ hAK fun ω hω => hω.2).trans (lintegral_mono_set Set.inter_subset_left)

/-- A `CondLE` bound that is bounded on an `m`-event gives integrability there. -/
lemma CondLE.integrable_restrict [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (h : CondLE (mΩ := mΩ) P m X Y) (hX : Measurable[mΩ] X) (hX0 : ∀ ω, 0 ≤ X ω) {A : Set Ω}
    (hA : MeasurableSet[m] A) {K : ℝ} (hK : ∀ ω ∈ A, Y ω ≤ K) : Integrable X (P.restrict A) := by
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hX0)).2 ?_⟩
  calc ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P := h A hA
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal K ∂P :=
        setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal (hK ω hω)
    _ = ENNReal.ofReal K * P A := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Conditional Jensen for squares: if `E[X | m] = Y` (`X, Y ≥ 0`, `Y` `m`-measurable), then
`E[Y² | m] ≤ E[X² | m]`. -/
lemma CondEq.condLE_sq [IsFiniteMeasure P] (hm : m ≤ mΩ) {X Y : Ω → ℝ}
    (h : CondEq (mΩ := mΩ) P m X Y) (hX : Measurable[mΩ] X) (hX0 : ∀ ω, 0 ≤ X ω)
    (hY : Measurable[m] Y) (hY0 : ∀ ω, 0 ≤ Y ω) :
    CondLE (mΩ := mΩ) P m (fun ω => Y ω ^ 2) (fun ω => X ω ^ 2) := by
  let _ : MeasurableSpace Ω := mΩ
  have hYm : Measurable[mΩ] Y := hY.mono hm le_rfl
  refine CondLE.of_localize (mΩ := mΩ) hY fun K A hA hAK => ?_
  -- `J = ∫_A X Y = ∫_A Y²`
  have hJ : ∫⁻ ω in A, ENNReal.ofReal (X ω) * ENNReal.ofReal (Y ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P := by
    refine le_antisymm ?_ ?_
    · refine (CondLE.setLIntegral_mul_le (mΩ := mΩ) hm (CondEq.condLE (mΩ := mΩ) h) hX hYm hA
        hY.ennreal_ofReal).trans_eq (lintegral_congr fun ω => ?_)
      rw [← ENNReal.ofReal_mul (hY0 ω), sq]
    · refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
        (CondLE.setLIntegral_mul_le (mΩ := mΩ) hm (CondEq.condLE_symm (mΩ := mΩ) h) hYm hX hA
          hY.ennreal_ofReal)
      rw [← ENNReal.ofReal_mul (hY0 ω), sq]
  -- `2 X Y ≤ X² + Y²`
  have h2 : 2 * ∫⁻ ω in A, ENNReal.ofReal (X ω) * ENNReal.ofReal (Y ω) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 2) ∂P + ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left (hX.pow_const 2).ennreal_ofReal]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul (hX0 ω), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (X ω - Y ω)])
  have hfin : ∫⁻ ω in A, ENNReal.ofReal (Y ω ^ 2) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in A, ENNReal.ofReal ((K : ℝ) ^ 2) ∂P) ?_
      (setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (hY0 ω) (hAK ω hω) 2))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [hJ, two_mul] at h2
  exact ENNReal.le_of_add_le_add_right hfin h2

/-- If `E[X² | m] ≤ a` with `a ≤ 0` on an `m`-event `B`, then `X = 0` a.e. on `B`. -/
lemma CondLE.setLIntegral_mul_eq_zero {X a : Ω → ℝ}
    (hXa : CondLE (mΩ := mΩ) P m (fun ω => X ω ^ 2) a) (hX : Measurable[mΩ] X) {B : Set Ω}
    (hB : MeasurableSet[m] B) (hBa : ∀ ω ∈ B, a ω ≤ 0) (W : Ω → ℝ) :
    ∫⁻ ω in B, ENNReal.ofReal (X ω * W ω) ∂P = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have h0 : ∫⁻ ω in B, ENNReal.ofReal (X ω ^ 2) ∂P = 0 := by
    refine le_antisymm ((hXa B hB).trans ?_) zero_le
    calc ∫⁻ ω in B, ENNReal.ofReal (a ω) ∂P ≤ ∫⁻ _ in B, 0 ∂P :=
          setLIntegral_mono measurable_const fun ω hω => by
            rw [ENNReal.ofReal_of_nonpos (hBa ω hω)]
      _ = 0 := lintegral_zero
  rw [lintegral_eq_zero_iff (hX.pow_const 2).ennreal_ofReal] at h0
  refine (lintegral_congr_ae (h0.mono fun ω hω => ?_)).trans lintegral_zero
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω ⊢
  have : X ω = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hω (sq_nonneg _))
  simp [this]

/-- The conditional Cauchy–Schwarz bound on an `m`-event where `a, b > 0`. -/
lemma CondLE.setLIntegral_mul_le_sqrt (hm : m ≤ mΩ) {X Z a b : Ω → ℝ} (hX : Measurable[mΩ] X)
    (hZ : Measurable[mΩ] Z) (ha : Measurable[m] a) (hb : Measurable[m] b)
    (hXa : CondLE (mΩ := mΩ) P m (fun ω => X ω ^ 2) a)
    (hZb : CondLE (mΩ := mΩ) P m (fun ω => Z ω ^ 2) b) {B : Set Ω} (hB : MeasurableSet[m] B)
    (hBa : ∀ ω ∈ B, 0 < a ω) (hBb : ∀ ω ∈ B, 0 < b ω) :
    ∫⁻ ω in B, ENNReal.ofReal (X ω * Z ω) ∂P
      ≤ ∫⁻ ω in B, ENNReal.ofReal (√(a ω) * √(b ω)) ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hBm : MeasurableSet[mΩ] B := hm _ hB
  have hsa : Measurable[m] fun ω => √(a ω) := Real.continuous_sqrt.measurable.comp ha
  have hsb : Measurable[m] fun ω => √(b ω) := Real.continuous_sqrt.measurable.comp hb
  obtain ⟨w₁, hw₁d⟩ : ∃ w₁ : Ω → ENNReal, w₁ = fun ω => ENNReal.ofReal (√(b ω) / √(a ω) / 2) :=
    ⟨_, rfl⟩
  obtain ⟨w₂, hw₂d⟩ : ∃ w₂ : Ω → ENNReal, w₂ = fun ω => ENNReal.ofReal (√(a ω) / √(b ω) / 2) :=
    ⟨_, rfl⟩
  have hw₁ : Measurable[m] w₁ := hw₁d ▸ ((hsb.div hsa).div_const 2).ennreal_ofReal
  have hw₂ : Measurable[m] w₂ := hw₂d ▸ ((hsa.div hsb).div_const 2).ennreal_ofReal
  have hw₁M : Measurable[mΩ] w₁ := hw₁.mono hm le_rfl
  have haM : Measurable[mΩ] a := ha.mono hm le_rfl
  have hpt : ∀ ω ∈ B, ENNReal.ofReal (X ω * Z ω)
      ≤ ENNReal.ofReal (X ω ^ 2) * w₁ ω + ENNReal.ofReal (Z ω ^ 2) * w₂ ω := by
    intro ω hω
    have hsa := Real.sqrt_pos.2 (hBa ω hω)
    have hsb := Real.sqrt_pos.2 (hBb ω hω)
    have h1 : 0 ≤ X ω ^ 2 * (√(b ω) / √(a ω) / 2) := by positivity
    have h2 : 0 ≤ Z ω ^ 2 * (√(a ω) / √(b ω) / 2) := by positivity
    rw [hw₁d, hw₂d]
    calc ENNReal.ofReal (X ω * Z ω)
        ≤ ENNReal.ofReal (X ω ^ 2 * (√(b ω) / √(a ω) / 2)
            + Z ω ^ 2 * (√(a ω) / √(b ω) / 2)) :=
          ENNReal.ofReal_le_ofReal (mul_le_weighted_sq _ _ _ _ hsa hsb)
      _ = _ := by
          rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_mul (sq_nonneg _)]
  have hend : ∀ ω ∈ B, ENNReal.ofReal (a ω) * w₁ ω + ENNReal.ofReal (b ω) * w₂ ω
      = ENNReal.ofReal (√(a ω) * √(b ω)) := by
    intro ω hω
    have ha0 := hBa ω hω
    have hb0 := hBb ω hω
    have hsa := Real.sqrt_pos.2 ha0
    have hsb := Real.sqrt_pos.2 hb0
    have h1 : 0 ≤ a ω * (√(b ω) / √(a ω) / 2) := by positivity
    have h2 : 0 ≤ b ω * (√(a ω) / √(b ω) / 2) := by positivity
    rw [hw₁d, hw₂d, ← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul hb0.le,
      ← ENNReal.ofReal_add h1 h2]
    congr 1
    have ea : a ω = √(a ω) ^ 2 := (Real.sq_sqrt ha0.le).symm
    have eb : b ω = √(b ω) ^ 2 := (Real.sq_sqrt hb0.le).symm
    calc a ω * (√(b ω) / √(a ω) / 2) + b ω * (√(a ω) / √(b ω) / 2)
        = √(a ω) ^ 2 * (√(b ω) / √(a ω) / 2) + √(b ω) ^ 2 * (√(a ω) / √(b ω) / 2) := by
          rw [← ea, ← eb]
      _ = √(a ω) * √(b ω) := weighted_sq_eq _ _ hsa hsb
  have s1 := CondLE.setLIntegral_mul_le (mΩ := mΩ) hm hXa (hX.pow_const 2) haM hB hw₁
  have s2 := CondLE.setLIntegral_mul_le (mΩ := mΩ) hm hZb (hZ.pow_const 2)
    (hb.mono hm le_rfl) hB hw₂
  calc ∫⁻ ω in B, ENNReal.ofReal (X ω * Z ω) ∂P
      ≤ ∫⁻ ω in B, (ENNReal.ofReal (X ω ^ 2) * w₁ ω + ENNReal.ofReal (Z ω ^ 2) * w₂ ω) ∂P :=
        setLIntegral_mono' hBm hpt
    _ = ∫⁻ ω in B, ENNReal.ofReal (X ω ^ 2) * w₁ ω ∂P
          + ∫⁻ ω in B, ENNReal.ofReal (Z ω ^ 2) * w₂ ω ∂P :=
        lintegral_add_left ((hX.pow_const 2).ennreal_ofReal.mul hw₁M) _
    _ ≤ ∫⁻ ω in B, ENNReal.ofReal (a ω) * w₁ ω ∂P + ∫⁻ ω in B, ENNReal.ofReal (b ω) * w₂ ω ∂P :=
        add_le_add s1 s2
    _ = ∫⁻ ω in B, (ENNReal.ofReal (a ω) * w₁ ω + ENNReal.ofReal (b ω) * w₂ ω) ∂P :=
        (lintegral_add_left (haM.ennreal_ofReal.mul hw₁M) _).symm
    _ = ∫⁻ ω in B, ENNReal.ofReal (√(a ω) * √(b ω)) ∂P := setLIntegral_congr_fun hBm hend

/-- Conditional Cauchy–Schwarz: `E[X Z | m] ≤ √a √b` if `E[X² | m] ≤ a` and `E[Z² | m] ≤ b`
with `m`-measurable `a, b` (negative values of `a, b` are allowed; `√` of them is `0`). -/
lemma CondLE.mul_sqrt (hm : m ≤ mΩ) {X Z a b : Ω → ℝ} (hX : Measurable[mΩ] X)
    (hZ : Measurable[mΩ] Z) (ha : Measurable[m] a) (hb : Measurable[m] b)
    (hXa : CondLE (mΩ := mΩ) P m (fun ω => X ω ^ 2) a)
    (hZb : CondLE (mΩ := mΩ) P m (fun ω => Z ω ^ 2) b) :
    CondLE (mΩ := mΩ) P m (fun ω => X ω * Z ω) (fun ω => √(a ω) * √(b ω)) := by
  let _ : MeasurableSpace Ω := mΩ
  intro A hA
  have hpa : MeasurableSet[m] {ω | 0 < a ω} := ha (measurableSet_Ioi (a := (0 : ℝ)))
  have hpb : MeasurableSet[m] {ω | 0 < b ω} := hb (measurableSet_Ioi (a := (0 : ℝ)))
  have hA₁ : MeasurableSet[m] (A ∩ {ω | a ω ≤ 0}) := hA.inter (ha measurableSet_Iic)
  have hA₂ : MeasurableSet[m] (A ∩ {ω | b ω ≤ 0}) := hA.inter (hb measurableSet_Iic)
  have hA₃ : MeasurableSet[m] (A ∩ ({ω | 0 < a ω} ∩ {ω | 0 < b ω})) := hA.inter (hpa.inter hpb)
  have hsub : A ⊆ (A ∩ {ω | a ω ≤ 0} ∪ A ∩ {ω | b ω ≤ 0})
      ∪ A ∩ ({ω | 0 < a ω} ∩ {ω | 0 < b ω}) := by
    intro ω hω
    by_cases h1 : a ω ≤ 0
    · exact Or.inl (Or.inl ⟨hω, h1⟩)
    by_cases h2 : b ω ≤ 0
    · exact Or.inl (Or.inr ⟨hω, h2⟩)
    exact Or.inr ⟨hω, not_le.1 h1, not_le.1 h2⟩
  have z₁ := CondLE.setLIntegral_mul_eq_zero (mΩ := mΩ) hXa hX hA₁ (fun ω hω => hω.2) Z
  have z₂ : ∫⁻ ω in A ∩ {ω | b ω ≤ 0}, ENNReal.ofReal (X ω * Z ω) ∂P = 0 := by
    have := CondLE.setLIntegral_mul_eq_zero (mΩ := mΩ) hZb hZ hA₂ (fun ω hω => hω.2) X
    rw [← this]
    exact lintegral_congr fun ω => by rw [mul_comm]
  have hmain := CondLE.setLIntegral_mul_le_sqrt (mΩ := mΩ) hm hX hZ ha hb hXa hZb hA₃
    (fun ω hω => hω.2.1) (fun ω hω => hω.2.2)
  have hU := lintegral_union_le (μ := P) (fun ω => ENNReal.ofReal (X ω * Z ω))
    (A ∩ {ω | a ω ≤ 0}) (A ∩ {ω | b ω ≤ 0})
  have hU' := lintegral_union_le (μ := P) (fun ω => ENNReal.ofReal (X ω * Z ω))
    (A ∩ {ω | a ω ≤ 0} ∪ A ∩ {ω | b ω ≤ 0}) (A ∩ ({ω | 0 < a ω} ∩ {ω | 0 < b ω}))
  rw [z₁, z₂, zero_add] at hU
  have hU0 : ∫⁻ ω in A ∩ {ω | a ω ≤ 0} ∪ A ∩ {ω | b ω ≤ 0}, ENNReal.ofReal (X ω * Z ω) ∂P = 0 :=
    le_antisymm hU zero_le
  rw [hU0, zero_add] at hU'
  exact (lintegral_mono_set hsub).trans (hU'.trans
    (hmain.trans (lintegral_mono_set Set.inter_subset_left)))

/-- Mean-zero bridge localized to an `m`-event inside `{L ≤ K}`. -/
lemma CondMeanZeroLoc.setIntegral_mul_eq_zero [IsFiniteMeasure P] (hm : m ≤ mΩ) {X L : Ω → ℝ}
    (h : CondMeanZeroLoc (mΩ := mΩ) P m X L) {K : ℝ} {A : Set Ω} (hA : MeasurableSet[m] A)
    (hAK : ∀ ω ∈ A, L ω ≤ K) {g : Ω → ℝ} (hg : Measurable[m] g)
    (hgX : Integrable (fun ω => g ω * X ω) (P.restrict A)) :
    ∫ ω in A, g ω * X ω ∂P = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have hsub : ∀ s : Set Ω, s ⊆ A → s ∩ {ω | L ω ≤ K} = s := fun s hs =>
    Set.inter_eq_left.2 fun ω hω => hAK ω (hs hω)
  have hZ : Integrable X (P.restrict A) := by
    have := (h K A hA).1
    rwa [hsub A le_rfl] at this
  have h0 : ∀ s, MeasurableSet[m] s → ∫ ω in s, X ω ∂(P.restrict A) = 0 := by
    intro s hs
    rw [Measure.restrict_restrict (hm _ hs)]
    have := (h K (s ∩ A) (hs.inter hA)).2
    rwa [hsub _ Set.inter_subset_right] at this
  exact integral_mul_eq_zero_of_setIntegral_eq_zero (mΩ := mΩ) hm hZ h0 hg.stronglyMeasurable hgX

/-- Mean-zero bridge for `X − Y` with `E[X | m] = Y`, on an `m`-event `A`. -/
lemma CondEq.setIntegral_mul_sub_eq_zero [IsFiniteMeasure P] (hm : m ≤ mΩ) {X Y : Ω → ℝ}
    (h : CondEq (mΩ := mΩ) P m X Y) (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω) {A : Set Ω}
    (hA : MeasurableSet[m] A) (hX : Integrable X (P.restrict A))
    (hY : Integrable Y (P.restrict A)) {g : Ω → ℝ} (hg : Measurable[m] g)
    (hgXY : Integrable (fun ω => g ω * (X ω - Y ω)) (P.restrict A)) :
    ∫ ω in A, g ω * (X ω - Y ω) ∂P = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have hR := CondEq.restrict (mΩ := mΩ) hm h hA
  exact integral_mul_eq_zero_of_setIntegral_eq_zero (mΩ := mΩ) hm (hX.sub hY)
    (fun s hs => CondEq.setIntegral_sub_eq_zero (mΩ := mΩ) hR hX0 hY0 hX hY hs)
    hg.stronglyMeasurable hgXY

end General

/-! ### The filtration `𝒢_t` -/

namespace Experiment

variable (E : Experiment Ω)

omit mΩ in
lemma H_le_G (t : ℕ) : E.H ≤ E.G t := le_sup_left

omit mΩ in
lemma G_mono {t t' : ℕ} (h : t ≤ t') : E.G t ≤ E.G t' := by
  unfold Experiment.G
  refine sup_le_sup_left (iSup₂_le fun i hi => ?_) _
  exact le_iSup₂_of_le (f := fun (i : ℕ) (_ : 1 ≤ i ∧ i ≤ t') =>
    MeasurableSpace.comap (E.eps i) inferInstance) i ⟨hi.1, hi.2.trans h⟩ le_rfl

omit mΩ in
/-- `ε_i` is `𝒢_t`-measurable for `1 ≤ i ≤ t`. -/
lemma measurable_eps_G {i t : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) : Measurable[E.G t] (E.eps i) :=
  measurable_iff_comap_le.2 (le_sup_of_le_right (le_iSup₂_of_le i ⟨h1, h2⟩ le_rfl))

end Experiment

/-! ### The estimates under `AssHet` -/

namespace AssHet

variable {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}

lemma G_le (h : AssHet P E C sigLow) (t : ℕ) : E.G t ≤ mΩ :=
  sup_le h.H_le (iSup₂_le fun i _ => (h.eps_meas i).comap_le)

lemma meas_H (h : AssHet P E C sigLow) {f : Ω → ℝ} (hf : Measurable[E.H] f) : Measurable f :=
  hf.mono h.H_le le_rfl

lemma meas_G (h : AssHet P E C sigLow) {t : ℕ} {f : Ω → ℝ} (hf : Measurable[E.G t] f) :
    Measurable f :=
  hf.mono (h.G_le t) le_rfl

lemma meas_sig2 (h : AssHet P E C sigLow) (t : ℕ) : Measurable (E.sig2 (t + 1)) :=
  h.meas_G (h.sig2_meas t)

lemma meas_C (h : AssHet P E C sigLow) : Measurable C := h.meas_H h.C_meas

/-- `E[σ⁴_{t+1} | 𝒢_t] ≤ E[ε⁴_{t+1} | 𝒢_t]` (conditional Jensen). -/
lemma sig4_condLE_G [IsFiniteMeasure P] (h : AssHet P E C sigLow) (t : ℕ) :
    CondLE P (E.G t) (fun ω => E.sig2 (t + 1) ω ^ 2) (fun ω => E.eps (t + 1) ω ^ 4) :=
  (CondEq.condLE_sq (h.G_le t) (h.sig2_def t) ((h.eps_meas _).pow_const 2)
    (fun ω => sq_nonneg _) (h.sig2_meas t) (fun ω => h.sig2_nonneg _ ω)).mono
    (fun ω => le_rfl) (fun ω => le_of_eq (by ring))

/-- First bound of (B.5): `E[σ_t⁴ | 𝓗] ≤ C_𝓗`. -/
theorem garch_moment_sig4 [IsFiniteMeasure P] (h : AssHet P E C sigLow) (t : ℕ) :
    CondLE P E.H (fun ω => E.sig2 (t + 1) ω ^ 2) C :=
  ((h.sig4_condLE_G t).of_le (E.H_le_G t)).trans (h.fourth t)

/-- Second bound of (B.5): `E[σ_t² | 𝓗] ≤ C_𝓗^{1/2}`. -/
theorem garch_moment_sig2 (h : AssHet P E C sigLow) (t : ℕ) :
    CondLE P E.H (E.sig2 (t + 1)) (fun ω => √(C ω)) := by
  have h1 : CondLE P E.H (fun ω => E.eps (t + 1) ω ^ 2 * (fun _ => (1 : ℝ)) ω)
      (fun ω => √(C ω) * √((fun _ => (1 : ℝ)) ω)) :=
    CondLE.mul_sqrt h.H_le ((h.eps_meas _).pow_const 2) measurable_const h.C_meas
      measurable_const ((h.fourth t).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl))
      (fun A _ => le_of_eq (by simp))
  exact ((CondEq.condLE_symm (h.sig2_def t)).of_le (E.H_le_G t)).trans
    (h1.mono (fun ω => by simp) (fun ω => by simp))

/-- `E[(ε²_{t+1} − σ²_{t+1})² | 𝒢_t] ≤ E[ε⁴_{t+1} | 𝒢_t]`. -/
lemma mds_sq_condLE_G [IsFiniteMeasure P] (h : AssHet P E C sigLow) (t : ℕ) :
    CondLE P (E.G t) (fun ω => (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2)
      (fun ω => E.eps (t + 1) ω ^ 4) := by
  intro A hA
  have hx : Measurable fun ω => E.eps (t + 1) ω ^ 2 := (h.eps_meas _).pow_const 2
  have hy := h.meas_sig2 t
  have hd : Measurable fun ω => (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2 :=
    (hx.sub hy).pow_const 2
  have hJ := CondEq.setLIntegral_mul_eq (h.G_le t) (h.sig2_def t) hx hy hA
    (h.sig2_meas t).ennreal_ofReal
  have hσ : ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω) * ENNReal.ofReal (E.sig2 (t + 1) ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω ^ 2) ∂P :=
    lintegral_congr fun ω => by rw [← ENNReal.ofReal_mul (h.sig2_nonneg _ ω), sq]
  have hid : ∫⁻ ω in A, ENNReal.ofReal ((E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2) ∂P
      + 2 * ∫⁻ ω in A, ENNReal.ofReal (E.eps (t + 1) ω ^ 2)
          * ENNReal.ofReal (E.sig2 (t + 1) ω) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (E.eps (t + 1) ω ^ 4) ∂P
        + ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω ^ 2) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left hd.ennreal_ofReal,
      ← lintegral_add_left ((h.eps_meas _).pow_const 4).ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    have hx0 : 0 ≤ E.eps (t + 1) ω ^ 2 := sq_nonneg _
    have hy0 := h.sig2_nonneg (t + 1) ω
    have h1 : 0 ≤ 2 * (E.eps (t + 1) ω ^ 2 * E.sig2 (t + 1) ω) := by positivity
    have h2 : 0 ≤ E.eps (t + 1) ω ^ 4 := by positivity
    calc ENNReal.ofReal ((E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2)
          + 2 * (ENNReal.ofReal (E.eps (t + 1) ω ^ 2) * ENNReal.ofReal (E.sig2 (t + 1) ω))
        = ENNReal.ofReal ((E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2)
          + ENNReal.ofReal (2 * (E.eps (t + 1) ω ^ 2 * E.sig2 (t + 1) ω)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_mul hx0]
      _ = ENNReal.ofReal ((E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2
          + 2 * (E.eps (t + 1) ω ^ 2 * E.sig2 (t + 1) ω)) :=
          (ENNReal.ofReal_add (sq_nonneg _) h1).symm
      _ = ENNReal.ofReal (E.eps (t + 1) ω ^ 4 + E.sig2 (t + 1) ω ^ 2) := by congr 1; ring
      _ = _ := ENNReal.ofReal_add h2 (sq_nonneg _)
  have hle := h.sig4_condLE_G t A hA
  rw [hJ, hσ] at hid
  by_cases hfin : ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω ^ 2) ∂P = ⊤
  · rw [hfin, top_le_iff] at hle
    rw [hle]
    exact le_top
  · have h3 : ∫⁻ ω in A, ENNReal.ofReal ((E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2) ∂P
        + ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω ^ 2) ∂P
        + ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω ^ 2) ∂P
        ≤ ∫⁻ ω in A, ENNReal.ofReal (E.eps (t + 1) ω ^ 4) ∂P
          + ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω ^ 2) ∂P := by
      rw [add_assoc, ← two_mul]
      exact hid.le
    exact le_self_add.trans (ENNReal.le_of_add_le_add_right hfin h3)

/-- Third bound of (B.5): `E[(ε_t² − σ_t²)² | 𝓗] ≤ C_𝓗`. -/
theorem garch_moment_mds [IsFiniteMeasure P] (h : AssHet P E C sigLow) (t : ℕ) :
    CondLE P E.H (fun ω => (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) ^ 2) C :=
  ((h.mds_sq_condLE_G t).of_le (E.H_le_G t)).trans (h.fourth t)

/-! #### Localization helpers -/

lemma integrable_eps4 [IsFiniteMeasure P] (h : AssHet P E C sigLow) (t : ℕ) {A : Set Ω}
    (hA : MeasurableSet[E.H] A) {K : ℝ} (hK : ∀ ω ∈ A, C ω ≤ K) :
    Integrable (fun ω => E.eps (t + 1) ω ^ 4) (P.restrict A) :=
  (h.fourth t).integrable_restrict ((h.eps_meas _).pow_const 4) (fun ω => by positivity) hA hK

lemma integrable_sig4 [IsFiniteMeasure P] (h : AssHet P E C sigLow) (t : ℕ) {A : Set Ω}
    (hA : MeasurableSet[E.H] A) {K : ℝ} (hK : ∀ ω ∈ A, C ω ≤ K) :
    Integrable (fun ω => E.sig2 (t + 1) ω ^ 2) (P.restrict A) :=
  (h.garch_moment_sig4 t).integrable_restrict ((h.meas_sig2 t).pow_const 2)
    (fun _ => sq_nonneg _) hA hK

/-! #### The bound (B.7) -/

/-- (B.7): if `Y_t` is `𝒢_t`-measurable (so `Y_t` multiplies `ε_{t+1}`) with
`E[Y_t⁴ | 𝓗] ≤ b_t`, `b_t` `𝓗`-measurable, then
`E[(∑_t ε_{t+1} Y_t)² | 𝓗] ≤ C_𝓗^{1/2} ∑_t b_t^{1/2}`. -/
theorem garch_cs [IsFiniteMeasure P] (h : AssHet P E C sigLow) (s : Finset ℕ)
    (Y b : ℕ → Ω → ℝ) (hY : ∀ t ∈ s, Measurable[E.G t] (Y t))
    (hb : ∀ t ∈ s, Measurable[E.H] (b t))
    (hYb : ∀ t ∈ s, CondLE P E.H (fun ω => Y t ω ^ 4) (b t)) :
    CondLE P E.H (fun ω => (∑ t ∈ s, E.eps (t + 1) ω * Y t ω) ^ 2)
      (fun ω => √(C ω) * ∑ t ∈ s, √(b t ω)) := by
  have hF : Measurable[E.H] fun ω => max (C ω) 0 + ∑ t ∈ s, |b t ω| :=
    (h.C_meas.max measurable_const).add
      (Finset.measurable_sum _ fun t ht => continuous_abs.measurable.comp (hb t ht))
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hCK : ∀ ω ∈ A, C ω ≤ K := fun ω hω =>
    ((le_max_left _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hAK ω hω)
  have hbK : ∀ t ∈ s, ∀ ω ∈ A, b t ω ≤ K := fun t ht ω hω =>
    ((le_abs_self _).trans ((Finset.single_le_sum (f := fun t => |b t ω|)
      (fun _ _ => abs_nonneg _) ht).trans (le_add_of_nonneg_left (le_max_right _ _)))).trans
      (hAK ω hω)
  have hε4 : ∀ t, Integrable (fun ω => E.eps (t + 1) ω ^ 4) (P.restrict A) :=
    fun t => h.integrable_eps4 t hA hCK
  have hY4 : ∀ t ∈ s, Integrable (fun ω => Y t ω ^ 4) (P.restrict A) := fun t ht =>
    (hYb t ht).integrable_restrict ((h.meas_G (hY t ht)).pow_const 4) (fun ω => by positivity)
      hA (hbK t ht)
  have hζ : ∀ t ∈ s, MemLp (fun ω => E.eps (t + 1) ω * Y t ω) 2 (P.restrict A) := by
    intro t ht
    have hm : Measurable fun ω => E.eps (t + 1) ω * Y t ω :=
      (h.eps_meas _).mul (h.meas_G (hY t ht))
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine ((hε4 t).add (hY4 t ht)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact (le_abs_self _).trans (sq_mul_sq_le _ _)
  have horth : ∀ i ∈ s, ∀ k ∈ s, i < k →
      ∫ ω, (E.eps (i + 1) ω * Y i ω) * (E.eps (k + 1) ω * Y k ω) ∂(P.restrict A) = 0 := by
    intro i hi k hk hik
    have hg : Measurable[E.G k] fun ω => E.eps (i + 1) ω * Y i ω * Y k ω :=
      ((E.measurable_eps_G (i := i + 1) (t := k) (by omega) (by omega)).mul
        ((hY i hi).mono (E.G_mono hik.le) le_rfl)).mul (hY k hk)
    have hint : Integrable (fun ω => E.eps (i + 1) ω * Y i ω * Y k ω * E.eps (k + 1) ω)
        (P.restrict A) :=
      ((hζ i hi).integrable_mul (hζ k hk)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    have h0 := CondMeanZeroLoc.setIntegral_mul_eq_zero (h.G_le k) (h.mds k) (E.H_le_G k _ hA)
      hCK hg hint
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans h0
    ring
  have hsum := lintegral_sq_sum_of_orth s (fun t ω => E.eps (t + 1) ω * Y t ω) hζ horth
  rw [hsum]
  have hterm : ∀ t ∈ s, ∫⁻ ω in A, ENNReal.ofReal ((E.eps (t + 1) ω * Y t ω) ^ 2) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (√(C ω) * √(b t ω)) ∂P := by
    intro t ht
    have hY2 : Measurable[E.G t] fun ω => Y t ω ^ 2 := (hY t ht).pow_const 2
    have e1 : ∫⁻ ω in A, ENNReal.ofReal ((E.eps (t + 1) ω * Y t ω) ^ 2) ∂P
        = ∫⁻ ω in A, ENNReal.ofReal (E.eps (t + 1) ω ^ 2) * ENNReal.ofReal (Y t ω ^ 2) ∂P :=
      lintegral_congr fun ω => by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    have e2 := CondEq.setLIntegral_mul_eq (h.G_le t) (h.sig2_def t)
      ((h.eps_meas _).pow_const 2) (h.meas_sig2 t) (E.H_le_G t _ hA) hY2.ennreal_ofReal
    have e3 : ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω) * ENNReal.ofReal (Y t ω ^ 2) ∂P
        = ∫⁻ ω in A, ENNReal.ofReal (E.sig2 (t + 1) ω * Y t ω ^ 2) ∂P :=
      lintegral_congr fun ω => (ENNReal.ofReal_mul (h.sig2_nonneg _ ω)).symm
    have hcs := CondLE.mul_sqrt h.H_le (h.meas_sig2 t) (h.meas_G hY2) h.C_meas (hb t ht)
      (h.garch_moment_sig4 t) ((hYb t ht).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl))
    rw [e1, e2, e3]
    exact hcs A hA
  calc ∑ t ∈ s, ∫⁻ ω in A, ENNReal.ofReal ((E.eps (t + 1) ω * Y t ω) ^ 2) ∂P
      ≤ ∑ t ∈ s, ∫⁻ ω in A, ENNReal.ofReal (√(C ω) * √(b t ω)) ∂P := Finset.sum_le_sum hterm
    _ = ∫⁻ ω in A, ∑ t ∈ s, ENNReal.ofReal (√(C ω) * √(b t ω)) ∂P :=
        (lintegral_finsetSum _ fun t ht =>
          (h.meas_C.sqrt.mul (h.meas_H (hb t ht)).sqrt).ennreal_ofReal).symm
    _ = ∫⁻ ω in A, ENNReal.ofReal (√(C ω) * ∑ t ∈ s, √(b t ω)) ∂P :=
        lintegral_congr fun ω => by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity]

/-! #### Martingale-difference sums of `ε² − σ²` -/

/-- With `𝓗`-measurable weights `w_t`:
`E[(∑_t w_t (ε²_{t+1} − σ²_{t+1}))² | 𝓗] ≤ C_𝓗 ∑_t w_t²`. -/
theorem garch_mds_sum [IsFiniteMeasure P] (h : AssHet P E C sigLow) (s : Finset ℕ)
    (w : ℕ → Ω → ℝ) (hw : ∀ t ∈ s, Measurable[E.H] (w t)) :
    CondLE P E.H (fun ω => (∑ t ∈ s, w t ω * (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω)) ^ 2)
      (fun ω => C ω * ∑ t ∈ s, w t ω ^ 2) := by
  have hF : Measurable[E.H] fun ω => max (C ω) 0 + ∑ t ∈ s, |w t ω| :=
    (h.C_meas.max measurable_const).add
      (Finset.measurable_sum _ fun t ht => continuous_abs.measurable.comp (hw t ht))
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hCK : ∀ ω ∈ A, C ω ≤ K := fun ω hω =>
    ((le_max_left _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hAK ω hω)
  have hwK : ∀ t ∈ s, ∀ ω ∈ A, |w t ω| ≤ K := fun t ht ω hω =>
    ((Finset.single_le_sum (f := fun t => |w t ω|)
      (fun _ _ => abs_nonneg _) ht).trans (le_add_of_nonneg_left (le_max_right _ _))).trans
      (hAK ω hω)
  have hξm : ∀ t, Measurable fun ω => E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω := fun t =>
    ((h.eps_meas _).pow_const 2).sub (h.meas_sig2 t)
  have hterm : ∀ t ∈ s, CondLE P E.H
      (fun ω => (w t ω * (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω)) ^ 2)
      (fun ω => w t ω ^ 2 * max (C ω) 0) := fun t ht =>
    (((h.garch_moment_mds t).mono (fun ω => le_rfl) (fun ω => le_max_left _ _)).mul_left
      h.H_le ((hξm t).pow_const 2) (h.meas_C.max measurable_const) ((hw t ht).pow_const 2)
      (fun ω => sq_nonneg _)).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl)
  have hζ : ∀ t ∈ s, MemLp (fun ω => w t ω * (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω)) 2
      (P.restrict A) := by
    intro t ht
    have hm : Measurable fun ω => w t ω * (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω) :=
      (h.meas_H (hw t ht)).mul (hξm t)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine (hterm t ht).integrable_restrict (hm.pow_const 2) (fun ω => sq_nonneg _) hA
      (K := (K : ℝ) ^ 2 * K) (fun ω hω => ?_)
    have h1 : w t ω ^ 2 ≤ (K : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwK t ht ω hω) 2
    exact mul_le_mul h1 (max_le (hCK ω hω) hK0) (le_max_right _ _) (sq_nonneg _)
  have hε2 : ∀ t, Integrable (fun ω => E.eps (t + 1) ω ^ 2) (P.restrict A) := fun t =>
    ((integrable_const (1 : ℝ)).add (h.integrable_eps4 t hA hCK)).mono'
      ((h.eps_meas _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        show _ ≤ 1 + E.eps (t + 1) ω ^ 4
        nlinarith [sq_nonneg (E.eps (t + 1) ω ^ 2 - 1)])
  have hσ2 : ∀ t, Integrable (E.sig2 (t + 1)) (P.restrict A) := fun t =>
    ((integrable_const (1 : ℝ)).add (h.integrable_sig4 t hA hCK)).mono'
      (h.meas_sig2 t).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h.sig2_nonneg _ ω)]
        show _ ≤ 1 + E.sig2 (t + 1) ω ^ 2
        nlinarith [sq_nonneg (E.sig2 (t + 1) ω - 1)])
  have horth : ∀ i ∈ s, ∀ k ∈ s, i < k →
      ∫ ω, (w i ω * (E.eps (i + 1) ω ^ 2 - E.sig2 (i + 1) ω))
        * (w k ω * (E.eps (k + 1) ω ^ 2 - E.sig2 (k + 1) ω)) ∂(P.restrict A) = 0 := by
    intro i hi k hk hik
    have hg : Measurable[E.G k]
        fun ω => w i ω * (E.eps (i + 1) ω ^ 2 - E.sig2 (i + 1) ω) * w k ω :=
      (((hw i hi).mono (E.H_le_G k) le_rfl).mul
        (((E.measurable_eps_G (i := i + 1) (t := k) (by omega) (by omega)).pow_const 2).sub
          ((h.sig2_meas i).mono (E.G_mono hik.le) le_rfl))).mul
        ((hw k hk).mono (E.H_le_G k) le_rfl)
    have hint : Integrable (fun ω => w i ω * (E.eps (i + 1) ω ^ 2 - E.sig2 (i + 1) ω) * w k ω
        * ((fun ω => E.eps (k + 1) ω ^ 2) ω - E.sig2 (k + 1) ω)) (P.restrict A) :=
      ((hζ i hi).integrable_mul (hζ k hk)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    have h0 := CondEq.setIntegral_mul_sub_eq_zero (h.G_le k) (h.sig2_def k)
      (fun ω => sq_nonneg _) (fun ω => h.sig2_nonneg _ ω) (E.H_le_G k _ hA) (hε2 k) (hσ2 k)
      hg hint
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans h0
    ring
  have hmeas : ∀ t ∈ s, Measurable fun ω => ENNReal.ofReal (w t ω ^ 2 * max (C ω) 0) := by
    intro t ht
    have h1 : Measurable fun ω => w t ω ^ 2 := (h.meas_H (hw t ht)).pow_const 2
    have h2 : Measurable fun ω => max (C ω) 0 := h.meas_C.max measurable_const
    exact (h1.mul h2).ennreal_ofReal
  have hsum := lintegral_sq_sum_of_orth s
    (fun t ω => w t ω * (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω)) hζ horth
  rw [hsum]
  calc ∑ t ∈ s, ∫⁻ ω in A,
        ENNReal.ofReal ((w t ω * (E.eps (t + 1) ω ^ 2 - E.sig2 (t + 1) ω)) ^ 2) ∂P
      ≤ ∑ t ∈ s, ∫⁻ ω in A, ENNReal.ofReal (w t ω ^ 2 * max (C ω) 0) ∂P :=
        Finset.sum_le_sum fun t ht => hterm t ht A hA
    _ = ∫⁻ ω in A, ∑ t ∈ s, ENNReal.ofReal (w t ω ^ 2 * max (C ω) 0) ∂P :=
        (lintegral_finsetSum _ hmeas).symm
    _ = ∫⁻ ω in A, ENNReal.ofReal (C ω * ∑ t ∈ s, w t ω ^ 2) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun t _ => mul_nonneg (sq_nonneg _) (le_max_right _ _)), ← Finset.sum_mul]
        rcases le_total (C ω) 0 with hC | hC
        · rw [max_eq_right hC, mul_zero, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
        · rw [max_eq_left hC, mul_comm]

/-! #### The bound (B.6), proved directly with `C_B = 16` -/

/-- One induction step of the fourth-moment bound. If `X` is `𝒢_a`-measurable with
`E[X⁴ | 𝓗] ≤ 16 C_𝓗 q²` (`q ≥ 0` `𝓗`-measurable) and `c` is `𝓗`-measurable, then
`E[(c ε_{a+1} + X)⁴ | 𝓗] ≤ 16 C_𝓗 (c² + q)²`. With `d = c ε_{a+1}`:
`(d + X)⁴ ≤ X⁴ + 8X²d² + 3d⁴ + 4X³d`, `E[X³d | 𝓗] = 0`,
`E[X²d² | 𝓗] ≤ (16 C q²)^{1/2} (C c⁴)^{1/2} = 4 C q c²` and `E[d⁴ | 𝓗] ≤ C c⁴`, so the bound is
`C (16q² + 32 q c² + 3c⁴) ≤ 16 C (c² + q)²`. -/
lemma burkholder_step [IsFiniteMeasure P] (h : AssHet P E C sigLow) (a : ℕ) {X q c : Ω → ℝ}
    (hX : Measurable[E.G a] X) (hq : Measurable[E.H] q) (hq0 : ∀ ω, 0 ≤ q ω)
    (hc : Measurable[E.H] c)
    (ih : CondLE P E.H (fun ω => X ω ^ 4) (fun ω => 16 * C ω * q ω ^ 2)) :
    CondLE P E.H (fun ω => (c ω * E.eps (a + 1) ω + X ω) ^ 4)
      (fun ω => 16 * C ω * (c ω ^ 2 + q ω) ^ 2) := by
  have hXm : Measurable X := h.meas_G hX
  have hcm : Measurable c := h.meas_H hc
  have hqm : Measurable q := h.meas_H hq
  have hdm : Measurable fun ω => c ω * E.eps (a + 1) ω := hcm.mul (h.eps_meas _)
  have hF : Measurable[E.H] fun ω => max (C ω) 0 + |c ω| + q ω :=
    ((h.C_meas.max measurable_const).add (continuous_abs.measurable.comp hc)).add hq
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hCK : ∀ ω ∈ A, C ω ≤ K := fun ω hω => by
    have := hAK ω hω; have := le_max_left (C ω) 0; have := abs_nonneg (c ω)
    have := hq0 ω; linarith
  have hcK : ∀ ω ∈ A, |c ω| ≤ K := fun ω hω => by
    have := hAK ω hω; have := le_max_right (C ω) 0; have := hq0 ω; linarith
  have hqK : ∀ ω ∈ A, q ω ≤ K := fun ω hω => by
    have := hAK ω hω; have := le_max_right (C ω) 0; have := abs_nonneg (c ω); linarith
  -- `E[d⁴ | 𝓗] ≤ c⁴ C`
  have hd4 : CondLE P E.H (fun ω => (c ω * E.eps (a + 1) ω) ^ 4) (fun ω => c ω ^ 4 * C ω) :=
    ((h.fourth a).mul_left h.H_le ((h.eps_meas _).pow_const 4) h.meas_C (hc.pow_const 4)
      (fun ω => by positivity)).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl)
  -- conditional Cauchy–Schwarz for `X² d²`
  have hcs : CondLE P E.H (fun ω => X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
      (fun ω => √(16 * C ω * q ω ^ 2) * √(c ω ^ 4 * C ω)) :=
    CondLE.mul_sqrt h.H_le (hXm.pow_const 2) (hdm.pow_const 2)
      ((measurable_const.mul h.C_meas).mul (hq.pow_const 2)) ((hc.pow_const 4).mul h.C_meas)
      (ih.mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl))
      (hd4.mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl))
  -- integrability on `A`
  have iX4 : Integrable (fun ω => X ω ^ 4) (P.restrict A) :=
    ih.integrable_restrict (hXm.pow_const 4) (fun ω => by positivity) hA
      (K := 16 * K * (K : ℝ) ^ 2) (fun ω hω => by
        have h1 : q ω ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (hq0 ω) (hqK ω hω) 2
        have h2 : 16 * C ω * q ω ^ 2 ≤ 16 * K * q ω ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hCK ω hω]) (sq_nonneg _)
        have h3 : 16 * (K : ℝ) * q ω ^ 2 ≤ 16 * K * K ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith)
  have id4 : Integrable (fun ω => (c ω * E.eps (a + 1) ω) ^ 4) (P.restrict A) :=
    hd4.integrable_restrict (hdm.pow_const 4) (fun ω => by positivity) hA
      (K := (K : ℝ) ^ 4 * K) (fun ω hω => by
        have h1 : c ω ^ 4 ≤ (K : ℝ) ^ 4 := by
          rw [← Even.pow_abs (⟨2, rfl⟩ : Even 4)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcK ω hω) 4
        have h2 : c ω ^ 4 * C ω ≤ c ω ^ 4 * K :=
          mul_le_mul_of_nonneg_left (hCK ω hω) (by positivity)
        have h3 : c ω ^ 4 * (K : ℝ) ≤ K ^ 4 * K := mul_le_mul_of_nonneg_right h1 hK0
        linarith)
  have iX2d2 : Integrable (fun ω => X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2) (P.restrict A) :=
    (iX4.add id4).mono' ((hXm.pow_const 2).mul (hdm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact sq_mul_sq_le _ _)
  have iX3d : Integrable (fun ω => X ω ^ 3 * (c ω * E.eps (a + 1) ω)) (P.restrict A) :=
    (iX4.add id4).mono' ((hXm.pow_const 3).mul hdm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_pow_three_mul_le _ _)
  -- the cross term has conditional mean zero
  have hcross : ∫ ω, 4 * (X ω ^ 3 * (c ω * E.eps (a + 1) ω)) ∂(P.restrict A) = 0 := by
    have hg : Measurable[E.G a] fun ω => X ω ^ 3 * c ω :=
      (hX.pow_const 3).mul (hc.mono (E.H_le_G a) le_rfl)
    have h0 := CondMeanZeroLoc.setIntegral_mul_eq_zero (h.G_le a) (h.mds a) (E.H_le_G a _ hA)
      hCK hg (iX3d.congr (ae_of_all _ fun ω => by ring))
    have e : ∫ ω, X ω ^ 3 * (c ω * E.eps (a + 1) ω) ∂(P.restrict A) = 0 :=
      (integral_congr_ae (ae_of_all _ fun ω => by ring)).trans h0
    rw [integral_const_mul, e, mul_zero]
  have hF0 : ∀ ω, 0 ≤ X ω ^ 4 + 8 * (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
      + 3 * (c ω * E.eps (a + 1) ω) ^ 4 := fun ω => by positivity
  have hFG0 : ∀ ω, 0 ≤ X ω ^ 4 + 8 * (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
      + 3 * (c ω * E.eps (a + 1) ω) ^ 4 + 4 * (X ω ^ 3 * (c ω * E.eps (a + 1) ω)) := fun ω =>
    (by positivity : (0 : ℝ) ≤ (c ω * E.eps (a + 1) ω + X ω) ^ 4).trans (add_pow_four_le _ _)
  have iF : Integrable (fun ω => X ω ^ 4 + 8 * (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
      + 3 * (c ω * E.eps (a + 1) ω) ^ 4) (P.restrict A) :=
    (iX4.add (iX2d2.const_mul 8)).add (id4.const_mul 3)
  have iG : Integrable (fun ω => 4 * (X ω ^ 3 * (c ω * E.eps (a + 1) ω))) (P.restrict A) :=
    iX3d.const_mul 4
  have hsplit := lintegral_ofReal_add_of_integral_eq_zero iF iG hF0 hFG0 hcross
  have hm1 : Measurable fun ω => ENNReal.ofReal (X ω ^ 4) := (hXm.pow_const 4).ennreal_ofReal
  have hm2 : Measurable fun ω => ENNReal.ofReal (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2) :=
    ((hXm.pow_const 2).mul (hdm.pow_const 2)).ennreal_ofReal
  have hm3 : Measurable fun ω => ENNReal.ofReal ((c ω * E.eps (a + 1) ω) ^ 4) :=
    (hdm.pow_const 4).ennreal_ofReal
  have hCq : Measurable fun ω => 16 * C ω * q ω ^ 2 :=
    (measurable_const.mul h.meas_C).mul (hqm.pow_const 2)
  have hcC : Measurable fun ω => c ω ^ 4 * C ω := (hcm.pow_const 4).mul h.meas_C
  have hn1 : Measurable fun ω => ENNReal.ofReal (16 * C ω * q ω ^ 2) := hCq.ennreal_ofReal
  have hn2 : Measurable fun ω => ENNReal.ofReal (√(16 * C ω * q ω ^ 2) * √(c ω ^ 4 * C ω)) :=
    (hCq.sqrt.mul hcC.sqrt).ennreal_ofReal
  have hn3 : Measurable fun ω => ENNReal.ofReal (c ω ^ 4 * C ω) := hcC.ennreal_ofReal
  have hm12 : Measurable fun ω => ENNReal.ofReal (X ω ^ 4)
      + 8 * ENNReal.ofReal (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2) := hm1.add (hm2.const_mul 8)
  have hn12 : Measurable fun ω => ENNReal.ofReal (16 * C ω * q ω ^ 2)
      + 8 * ENNReal.ofReal (√(16 * C ω * q ω ^ 2) * √(c ω ^ 4 * C ω)) := hn1.add (hn2.const_mul 8)
  calc ∫⁻ ω in A, ENNReal.ofReal ((c ω * E.eps (a + 1) ω + X ω) ^ 4) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 4 + 8 * (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
          + 3 * (c ω * E.eps (a + 1) ω) ^ 4 + 4 * (X ω ^ 3 * (c ω * E.eps (a + 1) ω))) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (add_pow_four_le _ _)
    _ = ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 4 + 8 * (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
          + 3 * (c ω * E.eps (a + 1) ω) ^ 4) ∂P := hsplit
    _ = ∫⁻ ω in A, (ENNReal.ofReal (X ω ^ 4)
          + 8 * ENNReal.ofReal (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2)
          + 3 * ENNReal.ofReal ((c ω * E.eps (a + 1) ω) ^ 4)) ∂P := by
        refine lintegral_congr fun ω => ?_
        have h1 : 0 ≤ X ω ^ 4 := by positivity
        have h2 : 0 ≤ 8 * (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2) := by positivity
        have h3 : 0 ≤ 3 * (c ω * E.eps (a + 1) ω) ^ 4 := by positivity
        rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_ofNat]
    _ = ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 4) ∂P
          + 8 * ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 2 * (c ω * E.eps (a + 1) ω) ^ 2) ∂P
          + 3 * ∫⁻ ω in A, ENNReal.ofReal ((c ω * E.eps (a + 1) ω) ^ 4) ∂P := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1,
          lintegral_const_mul 8 hm2, lintegral_const_mul 3 hm3]
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (16 * C ω * q ω ^ 2) ∂P
          + 8 * ∫⁻ ω in A, ENNReal.ofReal (√(16 * C ω * q ω ^ 2) * √(c ω ^ 4 * C ω)) ∂P
          + 3 * ∫⁻ ω in A, ENNReal.ofReal (c ω ^ 4 * C ω) ∂P := by
        gcongr ?_ + 8 * ?_ + 3 * ?_
        · exact ih A hA
        · exact hcs A hA
        · exact hd4 A hA
    _ = ∫⁻ ω in A, (ENNReal.ofReal (16 * C ω * q ω ^ 2)
          + 8 * ENNReal.ofReal (√(16 * C ω * q ω ^ 2) * √(c ω ^ 4 * C ω))
          + 3 * ENNReal.ofReal (c ω ^ 4 * C ω)) ∂P := by
        rw [lintegral_add_left hn12, lintegral_add_left hn1,
          lintegral_const_mul 8 hn2, lintegral_const_mul 3 hn3]
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (16 * C ω * (c ω ^ 2 + q ω) ^ 2) ∂P :=
        lintegral_mono fun ω => burkholder_pt _ _ _ (hq0 ω)

/-- (B.6), proved directly (no appeal to Burkholder's inequality) with
`C_B = 16`: for `𝓗`-measurable coefficients `c_i`,
`E[(∑_{i∈s} c_i ε_{i+1})⁴ | 𝓗] ≤ 16 C_𝓗 (∑_{i∈s} c_i²)²`. -/
theorem garch_burkholder [IsFiniteMeasure P] (h : AssHet P E C sigLow) (c : ℕ → Ω → ℝ)
    (s : Finset ℕ) (hc : ∀ i ∈ s, Measurable[E.H] (c i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, c i ω * E.eps (i + 1) ω) ^ 4)
      (fun ω => 16 * C ω * (∑ i ∈ s, c i ω ^ 2) ^ 2) := by
  induction s using Finset.induction_on_max with
  | empty => intro A _; simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun ha => lt_irrefl a (hlt a ha)
    have hcs : ∀ i ∈ s, Measurable[E.H] (c i) := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hX : Measurable[E.G a] fun ω => ∑ i ∈ s, c i ω * E.eps (i + 1) ω :=
      Finset.measurable_sum _ fun i hi =>
        ((hcs i hi).mono (E.H_le_G a) le_rfl).mul
          (E.measurable_eps_G (i := i + 1) (t := a) (by omega) (by have := hlt i hi; omega))
    have hq : Measurable[E.H] fun ω => ∑ i ∈ s, c i ω ^ 2 :=
      Finset.measurable_sum _ fun i hi => (hcs i hi).pow_const 2
    simp only [Finset.sum_insert has]
    exact h.burkholder_step a hX hq (fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (hc a (Finset.mem_insert_self a s)) (ih hcs)

end AssHet

/-! ### Constant-variance builders -/

section ConstVariance

variable {P : Measure Ω} {E : Experiment Ω}

omit mΩ in
/-- `x⁴ ≤ 1 + |x|^{4+δ}` (the statement of `pow_four_le_one_add_rpow` in ConfidenceBound.lean). -/
private lemma pow_four_le_one_add_rpow' {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    x ^ 4 ≤ 1 + |x| ^ (4 + δ) := by
  have h4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs ⟨2, by norm_num⟩ x).symm
  have hr : 0 ≤ |x| ^ (4 + δ) := Real.rpow_nonneg (abs_nonneg x) _
  rcases le_or_gt |x| 1 with h | h
  · have : |x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    linarith
  · have : |x| ^ 4 ≤ |x| ^ (4 + δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h.le (by push_cast; linarith)
    linarith

/-- Assumption 4 gives Assumption 1 with `σ̲² = σ_ε²` and `C_𝓗 = 1 + max(C, 0)` (from
`x⁴ ≤ 1 + |x|^{4+δ}` and the tower property; `E[ε²_{t+1} | 𝓗] = σ_ε²` from the statement given
`𝒢_t ⊇ 𝓗`). `AssHet.sig2_nonneg` constrains every index, including `σ_0²`, which Assumption 4
leaves free; hence `h0`.
Used in the proof of Theorem M.1(i), applied to the NTK experiment. -/
theorem AssHomosk.toAss1 {sigEps δ Cmom : ℝ} (h : AssHomosk P E sigEps δ Cmom)
    (h0 : ∀ ω, 0 ≤ E.sig2 0 ω) : Ass1 P E (fun _ => 1 + max Cmom 0) sigEps sigEps := by
  have hsig : ∀ t, E.sig2 (t + 1) = fun _ => sigEps := fun t => funext (h.sig2_const t)
  have h4 : ∀ t, CondLE (mΩ := mΩ) P (E.G t) (fun ω => E.eps (t + 1) ω ^ 4)
      (fun _ => 1 + max Cmom 0) := by
    intro t
    have h1 : CondLE (mΩ := mΩ) P (E.G t) (fun ω => |E.eps (t + 1) ω| ^ (4 + δ))
        (fun _ => max Cmom 0) :=
      (h.moment t).mono (fun _ => le_rfl) (fun _ => le_max_left _ _)
    have h0 : CondLE (mΩ := mΩ) P (E.G t) (fun _ => (1 : ℝ)) (fun _ => 1) := fun _ _ => le_rfl
    exact (CondLE.add h0 h1 measurable_const measurable_const (fun _ => zero_le_one)
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ => zero_le_one)
      (fun _ => le_max_right _ _)).mono
      (fun ω => pow_four_le_one_add_rpow' h.δ_pos.le _) (fun _ => le_rfl)
  exact
    { H_le := h.H_le
      f_meas := h.f_meas
      K_meas := h.K_meas
      C_meas := measurable_const
      eps_meas := h.eps_meas
      sig2_meas := fun t => by rw [hsig t]; exact measurable_const
      sig2_nonneg := fun t ω => by
        rcases t with _ | t
        · exact h0 ω
        · rw [h.sig2_const t ω]; exact h.sigEps_pos.le
      mds := fun t M A hA => by
        by_cases hc : 1 + max Cmom 0 ≤ M
        · simpa [hc] using h.mds t 0 A hA
        · simp [hc]
      sig2_def := fun t => by rw [hsig t]; exact h.var t
      sigLow_pos := h.sigEps_pos
      sig2_low := fun t ω => (h.sig2_const t ω).ge
      fourth := fun t => (h4 t).of_le (E.H_le_G t)
      sigEps_pos := h.sigEps_pos
      var_H := fun t => (h.var t).of_le (E.H_le_G t) }

/-- (A.1) holds trivially with `C' = 0` when `σ²_{t+1} ≡ σ_ε²` (every summand is `0`).
Used in the proof of Theorem M.1(i). -/
theorem VolMixing.of_const {C : Ω → ℝ} {sigEps : ℝ} (hsig : ∀ t ω, E.sig2 (t + 1) ω = sigEps) :
    VolMixing P E C (fun _ => 0) sigEps := by
  refine ⟨measurable_const, fun M s t => ?_, fun M s => ae_of_all _ fun ω _ => ?_⟩
  · simp [hsig]
  · simp [hsig]

end ConstVariance

end LimitsToLearning
