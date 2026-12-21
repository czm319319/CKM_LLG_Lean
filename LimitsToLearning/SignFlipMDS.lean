import LimitsToLearning.CondMoments
import LimitsToLearning.CharFunDense
import LimitsToLearning.MartingaleTools
import LimitsToLearning.Sample
import LimitsToLearning.SignFlip

/-!
# Proposition C.2: sign flips without strict exogeneity

`paper_prop_flip_mds` proves Proposition C.2: the sign-flip `p`-value of the pooled statistic
(C.2) satisfies `P(p ≤ α) → ⌊α(B+1)⌋/(B+1) ≤ α`.

Setting. A sequence of evaluation samples indexed by `k : ℕ`, of length `m k`, with the
number of series `n`, of feature maps `J` and of sign draws `B` fixed. The training size never
enters. Evaluation row `t : Fin (m k)` carries the forecasts `f̂_{ij,t}` (`fh k ω t i j`) and
the outcomes `y_{i,t+1}` (`Y k ω t i`); `ψ_{t+1} = (y_{i,t+1} f̂_{ij,t})_{(i,j)}` (`mdsPsi`). The
filtration `F k t` is the paper's `ℱ_t` at evaluation row `t` (indices shifted by `T`).

Objects, deterministic in the label panel `y`, the forecasts and `N̂`:
`a_ij = E_OOS[y_i f̂_ij]`, `c_ij = E_OOS[f̂_ij²]`, `d_ij = E_OOS[y_i²] + N̂_ij`, the pooled statistic
`R̂ = n⁻¹ ∑_i max_j (2a_ij − c_ij + N̂_ij)/d_ij` (C.2), `Z = √m a`,
`g = √m (N̂ − c)/d`. The sign flips act on the labels only, one sign per month shared across
series (`signAct`); the forecasts and `N̂` are held fixed, so `c`, `d`, `N̂`, `g` are flip invariant
and only `a` changes. The `p`-value is `flipPValue` of `SignFlip.lean` (38), with
`Φ(y) = R̂(y)`.

Formulation choices:
* `N̂` is any measurable random array, held fixed in the flips (the paper's `N̂ = ∑ w y²` over
  training labels is a special case).
* The sign draws are i.i.d. uniform and independent of `σ(Y, f̂, N̂)`. The paper draws them
  independently of the evaluation labels and of `𝒞` as in Proposition C.1, which implies
  this weaker requirement.
* As in the paper, the martingale-difference null `E[y_{i,t+1} | ℱ_t] = 0` is not a hypothesis.
  The paper uses it only to derive `Z →_d N(0, Σ)` by the martingale CLT, the marginal part of
  (iii); the flip argument conditions on the data and needs only the quadratic-variation lemma,
  which holds for any array (`qv_littleOP`).
* The paper's `m = T_OOS → ∞` is not assumed; the proof does not use it.
* `E‖ψ‖² < ∞` makes the entries of `ψψ'` and `‖ψ‖² 1{‖ψ‖ > ε√m}` integrable, so (ii) uses
  Mathlib's `condExp`.
* `G ~ N(0, Σ)` independent of `g_∞` is stated through the joint law: `(g, Z)` converges in
  distribution to `μ_g ⊗ N(0, Σ)` for some probability measure `μ_g` (the law of `g_∞`).
* `n ≥ 1` and `J ≥ 1` are implicit in the paper (`n⁻¹ ∑_i`, `max_{j ≤ J}`). They are needed:
  with `n = 0` the statistic is constant and `p = 1`.
* `d_ij ≤ 0` events: `x/0 = 0` in Lean; they have vanishing probability by (iii).
No named input is used.

Proof, through the conditional characteristic function of the sign-flipped sums (a product of
cosines).
1. Exact algebra: `√m R̂(s·y) = φ(1/d, g, Z(s·y))` with `φ(e, g, z) = n⁻¹ ∑_i max_j (2 z e + g)`,
   so `p ≤ α` is the rank event `#{c : φ_0 ≤ φ_c} ≤ ⌊α(B+1)⌋` of the stacked vector
   `V = (1/d, g, Z^{(0)}, …, Z^{(B)})` (`sqrt_mul_pooledStat`, `flip_card_iff`).
2. Lenglart turns the conditional Lindeberg condition into the realized one
   (`realized_lindeberg`); the quadratic-variation lemma, linearity of `condExp` and (ii) give
   `u'E_OOS[ψψ']u →_p u'Σu` (`qv_quadForm`); hence `Σ ⪰ 0` (`sig_posSemidef`) and
   `∏_t cos(u'ψ_t/√m) →_p exp(−u'Σu/2)` (`cos_prod_littleOP`).
3. The draws are independent uniform signs, so `E[e^{i⟪V, w⟫}] = E[F ∏_b ∏_t cos(·)]`
   (`charFun_flipVecData_eq`); with (iii) and `1/d →_p 1/d̄` this converges to the characteristic
   function of `ν = law(1/d̄, g_∞, G_0, …, G_B)`, `G_c` i.i.d. `N(0, Σ)` independent of `g_∞`
   (`flip_charFun_tendsto`, `charFun_flipLim`); Lévy's theorem gives `V →_d ν`.
4. Under `ν` ties are null (level sets of `φ` lie in hyperplanes, `Σ ≻ 0`) and the `B+1`
   statistics are exchangeable, so `ν(rank event) = ⌊α(B+1)⌋/(B+1)` and its frontier is null
   (`limit_flipSet`); portmanteau concludes.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction
open Matrix

section Defs

variable {m n J : ℕ}

/-- `a_ij = E_OOS[y_i f̂_ij]`. -/
noncomputable def mdsA (fh : Fin m → Fin n → Fin J → ℝ) (y : Fin m → Fin n → ℝ)
    (i : Fin n) (j : Fin J) : ℝ :=
  avgO (fun t => y t i * fh t i j)

/-- `c_ij = E_OOS[f̂_ij²]`. -/
noncomputable def mdsC (fh : Fin m → Fin n → Fin J → ℝ) (i : Fin n) (j : Fin J) : ℝ :=
  avgO (fun t => fh t i j ^ 2)

/-- `d_ij = E_OOS[y_i²] + N̂_ij`. -/
noncomputable def mdsD (Nh : Fin n → Fin J → ℝ) (y : Fin m → Fin n → ℝ)
    (i : Fin n) (j : Fin J) : ℝ :=
  avgO (fun t => y t i ^ 2) + Nh i j

/-- The pooled statistic `R̂ = n⁻¹ ∑_i max_{j ≤ J} (2a_ij − c_ij + N̂_ij)/d_ij` (C.2), as
a function of the label panel `y` (forecasts and `N̂` fixed). The maximum over
`Fin J` is `⨆`, which is the maximum for `J ≥ 1`. -/
noncomputable def pooledStat (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, ⨆ j, (2 * mdsA fh y i j - mdsC fh i j + Nh i j) / mdsD Nh y i j

/-- `ψ_{t+1} = (y_{i,t+1} f̂_{ij,t})_{(i,j)}`. -/
def mdsPsi (fh : Fin m → Fin n → Fin J → ℝ) (y : Fin m → Fin n → ℝ) (t : Fin m) :
    Fin n × Fin J → ℝ :=
  fun p => y t p.1 * fh t p.1 p.2

/-- `Z_ij = √m a_ij`. -/
noncomputable def mdsZ (fh : Fin m → Fin n → Fin J → ℝ) (y : Fin m → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin J) :=
  WithLp.toLp 2 (fun p => Real.sqrt (m : ℝ) * mdsA fh y p.1 p.2)

/-- `g_ij = √m (N̂_ij − c_ij)/d_ij`. -/
noncomputable def mdsG (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) : EuclideanSpace ℝ (Fin n × Fin J) :=
  WithLp.toLp 2 (fun p => Real.sqrt (m : ℝ) * (Nh p.1 p.2 - mdsC fh p.1 p.2) / mdsD Nh y p.1 p.2)

end Defs

section OpAux

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

variable {P : Measure Ω}

theorem LittleOP.of_ae_abs_le {X Y : ℕ → Ω → ℝ} (hY : LittleOP P Y)
    (h : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε)
    (fun _ => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [h n] with ω hω h1
  exact le_trans h1 hω

theorem LittleOP.congr_ae {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X)
    (h : ∀ n, X n =ᵐ[P] Y n) : LittleOP P Y :=
  hX.of_ae_abs_le fun n => (h n).mono fun ω hω => by rw [hω]

theorem LittleOP.eq_zero_of_const [IsProbabilityMeasure P] {c : ℝ}
    (h : LittleOP P (fun _ _ => c)) : c = 0 := by
  by_contra hc
  have h1 : Tendsto (fun _ : ℕ => P {ω : Ω | |c| ≤ |c|}) atTop (𝓝 0) := h |c| (abs_pos.2 hc)
  have he : {ω : Ω | |c| ≤ |c|} = Set.univ := by ext; simp
  rw [he, measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

theorem BigOP.of_littleOP_sub_const [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (h : LittleOP P (fun n ω => X n ω - c)) : BigOP P X := by
  intro ε hε
  refine ⟨|c| + 1, (eventually_le_ofReal_of_tendsto_zero (h 1 one_pos) hε).mono fun n hn => ?_⟩
  refine (measure_mono ?_).trans hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := abs_sub_abs_le_abs_sub (X n ω) c
  linarith

/-- Bounded convergence in probability: `0 ≤ f ≤ C` and `f →_p 0` give `E f → 0`. -/
theorem tendsto_integral_of_littleOP [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {C : ℝ}
    (hf : ∀ n, Measurable (f n)) (h0 : ∀ n ω, 0 ≤ f n ω) (hC : ∀ n ω, f n ω ≤ C) (hC0 : 0 ≤ C)
    (hop : LittleOP P f) : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / 2 := half_pos hε
  have hr : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_le_ofReal_of_tendsto_zero (hop (ε / 2) hη) hr)
  refine ⟨N, fun n hn => ?_⟩
  set A := {ω | ε / 2 ≤ |f n ω|} with hAdef
  have hAm : MeasurableSet A := measurableSet_le measurable_const (hf n).abs
  have hpt : ∀ ω, f n ω ≤ ε / 2 + A.indicator (fun _ => C) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; linarith [hC n ω]
    · rw [Set.indicator_of_notMem hω, add_zero]
      simp only [hAdef, Set.mem_ofPred_eq, not_le, abs_of_nonneg (h0 n ω)] at hω
      exact hω.le
  have hPA : P.real A ≤ ε / (2 * (C + 1)) := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hr.le (hN n hn)
  have hi2 : Integrable (A.indicator fun _ => C) P := (integrable_const C).indicator hAm
  have hI : ∫ ω, f n ω ∂P ≤ ε / 2 + P.real A * C := by
    calc ∫ ω, f n ω ∂P ≤ ∫ ω, (ε / 2 + A.indicator (fun _ => C) ω) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall (h0 n)) ((integrable_const _).add hi2)
            (Eventually.of_forall hpt)
      _ = ε / 2 + P.real A * C := by
          rw [integral_add (integrable_const _) hi2, integral_const, integral_indicator_const C hAm]
          simp [smul_eq_mul]
  have hCA : P.real A * C < ε / 2 := by
    calc P.real A * C ≤ ε / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right hPA hC0
      _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (h0 n))]
  linarith

/-- `x_t² ≤ ε² + ∑_s x_s² 1{ε < |x_s|}`. -/
lemma sq_le_sq_add_lind {ι : Type*} (s : Finset ι) (x : ι → ℝ) (ε : ℝ) {t : ι} (ht : t ∈ s) :
    x t ^ 2 ≤ ε ^ 2 + ∑ r ∈ s, (if ε < |x r| then x r ^ 2 else 0) := by
  have hnn : ∀ r ∈ s, 0 ≤ (if ε < |x r| then x r ^ 2 else 0) := fun r _ => by
    split_ifs <;> positivity
  by_cases h : ε < |x t|
  · have := Finset.single_le_sum hnn ht
    simp only [h, ite_true] at this
    nlinarith [sq_nonneg ε]
  · have h' : |x t| ≤ ε := le_of_not_gt h
    have h1 : x t ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h' 2
    have h2 := Finset.sum_nonneg hnn
    linarith

/-- `exp(−·/2)` is `1/2`-Lipschitz on `[0, ∞)`. -/
lemma abs_exp_neg_half_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a / 2) - Real.exp (-b / 2)| ≤ |a - b| / 2 := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b / 2) ≤ Real.exp (-a / 2) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 hab)]
  have h2 := Real.add_one_le_exp (-(b - a) / 2)
  have h3 : Real.exp (-a / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : Real.exp (-b / 2) = Real.exp (-a / 2) * Real.exp (-(b - a) / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : Real.exp (-(b - a) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h4]
  nlinarith [Real.exp_pos (-a / 2), Real.exp_pos (-(b - a) / 2),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5)]

/-- The cos product of a Lindeberg array converges: if `∑ x_t² − q →_p 0` (`q ≥ 0`) and
`∑ x_t² 1{ε < |x_t|} →_p 0` for every `ε > 0`, then `∏ cos x_t − exp(−q/2) →_p 0`. -/
theorem prod_cos_littleOP [IsProbabilityMeasure P] {N : ℕ → ℕ}
    (x : (k : ℕ) → Ω → Fin (N k) → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hQ : LittleOP P (fun k ω => ∑ t, x k ω t ^ 2 - q))
    (hL : ∀ ε : ℝ, 0 < ε →
      LittleOP P (fun k ω => ∑ t, if ε < |x k ω t| then x k ω t ^ 2 else 0)) :
    LittleOP P (fun k ω => ∏ t, Real.cos (x k ω t) - Real.exp (-q / 2)) := by
  intro η hη
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.sqrt (η / (8 * (q + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = η / (8 * (q + 1)) := hεd ▸ Real.sq_sqrt (by positivity)
  have hQO : BigOP P (fun k ω => ∑ t, x k ω t ^ 2) := BigOP.of_littleOP_sub_const hQ
  have hW : LittleOP P (fun k ω => 2 * ((∑ t, if ε < |x k ω t| then x k ω t ^ 2 else 0) *
      ∑ t, x k ω t ^ 2) + 1 / 2 * abs (∑ t, x k ω t ^ 2 - q)) := by
    have h1 := ((hL ε hε).mul_bigOP hQO).const_mul 2
    have h2 := (hQ.of_abs_le (X := fun k ω => |∑ t, x k ω t ^ 2 - q|)
      (fun k ω => by rw [abs_abs])).const_mul (1 / 2)
    exact h1.add h2
  have hbound : ∀ k ω, |∏ t, Real.cos (x k ω t) - Real.exp (-q / 2)|
      ≤ 2 * ε ^ 2 * (∑ t, x k ω t ^ 2) + (2 * ((∑ t, if ε < |x k ω t| then x k ω t ^ 2 else 0) *
        ∑ t, x k ω t ^ 2) + 1 / 2 * abs (∑ t, x k ω t ^ 2 - q)) := by
    intro k ω
    have hQ0 : 0 ≤ ∑ t, x k ω t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    have h1 := abs_prod_cos_sub_exp_le Finset.univ (x k ω)
      (M := ε ^ 2 + ∑ t, if ε < |x k ω t| then x k ω t ^ 2 else 0)
      (fun t _ => sq_le_sq_add_lind Finset.univ (x k ω) ε (Finset.mem_univ t))
    have h2 := abs_exp_neg_half_sub_le hQ0 hq
    have h3 := abs_sub_le (∏ t, Real.cos (x k ω t)) (Real.exp (-(∑ t, x k ω t ^ 2) / 2))
      (Real.exp (-q / 2))
    nlinarith
  have hsub : ∀ k, {ω | η ≤ |∏ t, Real.cos (x k ω t) - Real.exp (-q / 2)|}
      ⊆ {ω | 1 ≤ |∑ t, x k ω t ^ 2 - q|} ∪ {ω | η / 2 ≤ |2 * ((∑ t, if ε < |x k ω t| then
        x k ω t ^ 2 else 0) * ∑ t, x k ω t ^ 2) + 1 / 2 * abs (∑ t, x k ω t ^ 2 - q)|} := by
    intro k ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hb := hbound k ω
    have hQ0 : 0 ≤ ∑ t, x k ω t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    have hQle : ∑ t, x k ω t ^ 2 < q + 1 := by
      have := (abs_lt.1 hc1).2; linarith
    have h8 : 2 * ε ^ 2 * (∑ t, x k ω t ^ 2) ≤ η / 4 := by
      rw [hε2]
      have : η / (8 * (q + 1)) * (∑ t, x k ω t ^ 2) ≤ η / (8 * (q + 1)) * (q + 1) :=
        mul_le_mul_of_nonneg_left hQle.le (by positivity)
      have e : η / (8 * (q + 1)) * (q + 1) = η / 8 := by field_simp
      nlinarith
    have h9 := le_abs_self (2 * ((∑ t, if ε < |x k ω t| then x k ω t ^ 2 else 0) *
        ∑ t, x k ω t ^ 2) + 1 / 2 * abs (∑ t, x k ω t ^ 2 - q))
    linarith
  have hlim := (hQ 1 one_pos).add (hW (η / 2) (half_pos hη))
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun k => (measure_mono (hsub k)).trans (measure_union_le _ _)

end OpAux

section QVApp

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma sum_range_dite_eq {M : ℕ} (f : Fin M → ℝ) :
    ∑ i ∈ Finset.range M, (if h : i < M then f ⟨i, h⟩ else 0) = ∑ t, f t := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < M then f ⟨i, h⟩ else 0) M]
  simp

/-- Linearity of `condExp` on a square of a linear combination. -/
lemma condExp_sq_sum_ae {P : Measure Ω} {ι : Type*} [Fintype ι] (m : MeasurableSpace Ω)
    (f : ι → Ω → ℝ) (v : ι → ℝ) (hint : ∀ p q, Integrable (fun ω => f p ω * f q ω) P) :
    P[fun ω => (∑ p, v p * f p ω) ^ 2 | m] =ᵐ[P]
      fun ω => ∑ p, ∑ q, v p * v q * P[fun ω => f p ω * f q ω | m] ω := by
  have e : (fun ω => (∑ p, v p * f p ω) ^ 2) =
      ∑ p, ∑ q, (v p * v q) • (fun ω => f p ω * f q ω) := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  have h1 := condExp_finsetSum (μ := P) (s := Finset.univ)
    (fun p _ => integrable_finsetSum' Finset.univ fun q _ => (hint p q).smul (v p * v q)) m
  have h3 : ∀ p, P[∑ q, (v p * v q) • (fun ω => f p ω * f q ω) | m] =ᵐ[P]
      ∑ q, P[(v p * v q) • (fun ω => f p ω * f q ω) | m] := fun p =>
    condExp_finsetSum (fun q _ => (hint p q).smul _) m
  have h2 : ∀ p q, P[(v p * v q) • (fun ω => f p ω * f q ω) | m] =ᵐ[P]
      (v p * v q) • P[fun ω => f p ω * f q ω | m] := fun p q => condExp_smul _ _ _
  filter_upwards [h1, ae_all_iff.2 h3, ae_all_iff.2 fun p => ae_all_iff.2 (h2 p)] with ω e1 e3 e2
  rw [e1]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e3 p]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [e2 p q]
  simp [smul_eq_mul]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {m : ℕ → ℕ}

/-- The Lindeberg variable `‖ψ‖² 1{η√m < ‖ψ‖}`. -/
noncomputable def lindVar (m : ℕ → ℕ) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ) (η : ℝ) (k : ℕ)
    (t : Fin (m k)) (ω : Ω) : ℝ :=
  if η * Real.sqrt (m k : ℝ) < Real.sqrt (∑ p, ψ k ω t p ^ 2) then ∑ p, ψ k ω t p ^ 2 else 0

omit mΩ in
lemma lindVar_nonneg (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ) (η : ℝ) (k : ℕ) (t : Fin (m k))
    (ω : Ω) : 0 ≤ lindVar m ψ η k t ω := by
  unfold lindVar; split_ifs
  · exact Finset.sum_nonneg fun p _ => sq_nonneg _
  · exact le_rfl

omit mΩ in
lemma lindVar_le (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ) (η : ℝ) (k : ℕ) (t : Fin (m k))
    (ω : Ω) : lindVar m ψ η k t ω ≤ ∑ p, ψ k ω t p ^ 2 := by
  unfold lindVar; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun p _ => sq_nonneg _

/-- Realized Lindeberg (by Lenglart's inequality): conditional Lindeberg implies
`E_OOS[‖ψ‖² 1{‖ψ‖ > ε√m}] →_p 0`. -/
theorem realized_lindeberg (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ k t, F k t ≤ mΩ)
    (hF_mono : ∀ k t, F k t ≤ F k (t + 1)) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ)
    (hψ : ∀ k (t : Fin (m k)) p, Measurable (fun ω => ψ k ω t p))
    (hψint : ∀ k (t : Fin (m k)), Integrable (fun ω => ∑ p, ψ k ω t p ^ 2) P)
    {ε : ℝ} (hlind : LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[lindVar m ψ ε k t | F k t]) ω))) :
    LittleOP P (fun k ω => avgO (fun t : Fin (m k) => lindVar m ψ ε k t ω)) := by
  have hSm : ∀ k t, Measurable (fun ω => ∑ p, ψ k ω t p ^ 2) := fun k t =>
    Finset.measurable_sum _ fun p _ => (hψ k t p).pow_const 2
  have hGm : ∀ k t, Measurable (lindVar m ψ ε k t) := fun k t =>
    Measurable.ite (measurableSet_lt measurable_const (hSm k t).sqrt) (hSm k t) measurable_const
  have hGint : ∀ k t, Integrable (lindVar m ψ ε k t) P := fun k t =>
    (hψint k t).mono' (hGm k t).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lindVar_nonneg ψ ε k t ω)]
      exact lindVar_le ψ ε k t ω)
  let a : (k : ℕ) → Ω → Fin (m k) → ℝ := fun k ω t =>
    (1 / (m k : ℝ)) * max (P[lindVar m ψ ε k t | F k t] ω) 0
  let x : (k : ℕ) → Ω → Fin (m k) → ℝ := fun k ω t => (1 / (m k : ℝ)) * lindVar m ψ ε k t ω
  let X : ℕ → ℕ → Ω → ℝ := fun k i ω => if h : i < m k then x k ω ⟨i, h⟩ else 0
  let A : ℕ → ℕ → Ω → ℝ := fun k i ω => if h : i < m k then a k ω ⟨i, h⟩ else 0
  have key := LittleOP.of_lenglart (P := P) hF_le hF_mono m (X := X) (A := A)
    (fun k i => by
      by_cases h : i < m k
      · simp only [X, h, ↓reduceDIte, x]; exact (hGm k _).const_mul _
      · simp only [X, h, ↓reduceDIte]; exact measurable_const)
    (fun k i ω => by
      by_cases h : i < m k
      · simp only [X, h, ↓reduceDIte, x]; exact mul_nonneg (by positivity) (lindVar_nonneg ψ ε k _ ω)
      · simp only [X, h, ↓reduceDIte]; exact le_rfl)
    (fun k i => by
      by_cases h : i < m k
      · simp only [A, h, ↓reduceDIte, a]
        exact (stronglyMeasurable_condExp.measurable.max measurable_const).const_mul _
      · simp only [A, h, ↓reduceDIte]; exact measurable_const)
    (fun k i ω => by
      by_cases h : i < m k
      · simp only [A, h, ↓reduceDIte, a]; exact mul_nonneg (by positivity) (le_max_right _ _)
      · simp only [A, h, ↓reduceDIte]; exact le_rfl)
    (fun k i => by
      by_cases h : i < m k
      · have hce := condEq_max_condExp (hF_le k i) (hGint k ⟨i, h⟩)
          (Eventually.of_forall (lindVar_nonneg ψ ε k ⟨i, h⟩))
        have := (hce.mul_left (hF_le k i) (hGm k _)
          ((stronglyMeasurable_condExp.measurable.max measurable_const).mono (hF_le k i) le_rfl)
          (g := fun _ => 1 / (m k : ℝ)) measurable_const (fun _ => by positivity)).condLE
        simpa only [X, A, h, ↓reduceDIte, x, a] using this
      · simp only [X, A, h, ↓reduceDIte]
        exact fun _ _ => le_rfl)
    (by
      refine hlind.congr_ae fun k => ?_
      filter_upwards [ae_all_iff.2 fun t : Fin (m k) =>
        condExp_nonneg (m := F k t) (μ := P) (ae_of_all _ (lindVar_nonneg ψ ε k t))] with ω hω
      simp only [A]
      rw [sum_range_dite_eq (fun t => a k ω t)]
      simp only [a, avgO, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 := hω t
      simp only [Pi.zero_apply] at h0
      rw [max_eq_left h0]
      ring)
  refine key.congr_ae fun k => ae_of_all _ fun ω => ?_
  simp only [X]
  rw [sum_range_dite_eq (fun t => x k ω t)]
  simp only [x, avgO, Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma sum_range_dite_eq' {M : ℕ} (f : Fin M → ℝ) (g : ℝ → ℝ) (_hg : g 0 = 0) :
    ∑ i ∈ Finset.range M, g (if h : i < M then f ⟨i, h⟩ else 0) = ∑ t, g (f t) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => g (if h : i < M then f ⟨i, h⟩ else 0)) M]
  simp

/-- `x_t = ∑_p u_p ψ_{t,p} / √m` (so `∑_t x_t² = u' E_OOS[ψψ'] u`). -/
noncomputable def linComb (m : ℕ → ℕ) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ) (u : ι → ℝ)
    (k : ℕ) (ω : Ω) (t : Fin (m k)) : ℝ :=
  ∑ p, u p / Real.sqrt (m k) * ψ k ω t p

omit mΩ in
lemma linComb_sq_le (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ) (u : ι → ℝ) (k : ℕ) (ω : Ω)
    (t : Fin (m k)) :
    linComb m ψ u k ω t ^ 2 ≤ (∑ p, u p ^ 2 + 1) / m k * ∑ p, ψ k ω t p ^ 2 := by
  have hm : (0 : ℝ) < m k := by exact_mod_cast t.pos
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => u p / Real.sqrt (m k))
    (fun p => ψ k ω t p)
  have e : ∑ p, (u p / Real.sqrt (m k)) ^ 2 = (∑ p, u p ^ 2) / m k := by
    simp only [div_pow, Real.sq_sqrt hm.le, Finset.sum_div]
  unfold linComb
  rw [e] at hCS
  refine hCS.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun p _ => sq_nonneg _))
  exact div_le_div_of_nonneg_right (by linarith) hm.le

omit mΩ in
lemma lind_linComb_le (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ) (u : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (ω : Ω) (t : Fin (m k)) :
    (if ε < |linComb m ψ u k ω t| then linComb m ψ u k ω t ^ 2 else 0) ≤
      (∑ p, u p ^ 2 + 1) / m k * lindVar m ψ (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t ω := by
  have hC : 0 < ∑ p, u p ^ 2 + 1 := by positivity
  have hm : (0 : ℝ) < m k := by exact_mod_cast t.pos
  have hx := linComb_sq_le ψ u k ω t
  have hS : 0 ≤ ∑ p, ψ k ω t p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  split_ifs with h
  · have h1 : ε ^ 2 < linComb m ψ u k ω t ^ 2 := by
      rw [← sq_abs (linComb m ψ u k ω t)]; exact pow_lt_pow_left₀ h hε.le two_ne_zero
    have hlt : ε / Real.sqrt (∑ p, u p ^ 2 + 1) * Real.sqrt (m k) <
        Real.sqrt (∑ p, ψ k ω t p ^ 2) := by
      rw [Real.lt_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt hC.le,
        Real.sq_sqrt hm.le]
      have h2 : ε ^ 2 < (∑ p, u p ^ 2 + 1) / m k * ∑ p, ψ k ω t p ^ 2 := h1.trans_le hx
      rw [div_mul_eq_mul_div, lt_div_iff₀ hm] at h2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
      linarith
    unfold lindVar
    simp only [hlt, ↓reduceIte]
    exact hx
  · exact mul_nonneg (div_nonneg hC.le hm.le) (lindVar_nonneg ψ _ k t ω)

/-- The quadratic-variation step: `u' E_OOS[ψψ'] u →_p u'Σu`, from the
quadratic-variation lemma applied to `x_t = u'ψ_t/√m`, linearity of `condExp` and (ii). -/
theorem qv_quadForm (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ k t, F k t ≤ mΩ)
    (hF_mono : ∀ k t, F k t ≤ F k (t + 1)) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ)
    (hψ : ∀ k (t : Fin (m k)) p, Measurable[F k ((t : ℕ) + 1)] (fun ω => ψ k ω t p))
    (hψint : ∀ k (t : Fin (m k)), Integrable (fun ω => ∑ p, ψ k ω t p ^ 2) P)
    (Sig : Matrix ι ι ℝ)
    (hcov : ∀ p q, LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[fun ω' => ψ k ω' t p * ψ k ω' t q | F k t]) ω) - Sig p q))
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[lindVar m ψ ε k t | F k t]) ω)))
    (u : ι → ℝ) :
    LittleOP P (fun k ω => ∑ t, linComb m ψ u k ω t ^ 2 - u ⬝ᵥ Sig *ᵥ u) := by
  have hψg : ∀ k t p, Measurable (fun ω => ψ k ω t p) := fun k t p =>
    (hψ k t p).mono (hF_le _ _) le_rfl
  have hSm : ∀ k t, Measurable (fun ω => ∑ p, ψ k ω t p ^ 2) := fun k t =>
    Finset.measurable_sum _ fun p _ => (hψg k t p).pow_const 2
  have hxm : ∀ k (t : Fin (m k)), Measurable[F k ((t : ℕ) + 1)]
      (fun ω => linComb m ψ u k ω t) := fun k t =>
    Finset.measurable_sum _ fun p _ => (hψ k t p).const_mul _
  have hxg : ∀ k t, Measurable (fun ω => linComb m ψ u k ω t) := fun k t =>
    (hxm k t).mono (hF_le _ _) le_rfl
  have hC : 0 < ∑ p, u p ^ 2 + 1 := by positivity
  have hx2int : ∀ k t, Integrable (fun ω => linComb m ψ u k ω t ^ 2) P := fun k t =>
    ((hψint k t).const_mul ((∑ p, u p ^ 2 + 1) / m k)).mono'
      ((hxg k t).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact linComb_sq_le ψ u k ω t)
  let ind : ℝ → (k : ℕ) → Fin (m k) → Ω → ℝ := fun ε k t ω =>
    if ε < |linComb m ψ u k ω t| then linComb m ψ u k ω t ^ 2 else 0
  have hindm : ∀ ε k t, Measurable (ind ε k t) := fun ε k t =>
    Measurable.ite (measurableSet_lt measurable_const (hxg k t).abs) ((hxg k t).pow_const 2)
      measurable_const
  have hind0 : ∀ ε k t ω, 0 ≤ ind ε k t ω := fun ε k t ω => by
    simp only [ind]; split_ifs <;> positivity
  have hindint : ∀ ε k t, Integrable (ind ε k t) P := fun ε k t =>
    (hx2int k t).mono' (hindm ε k t).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hind0 ε k t ω)]
      simp only [ind]; split_ifs
      · exact le_rfl
      · exact sq_nonneg _)
  have hlvm : ∀ η k t, Measurable (lindVar m ψ η k t) := fun η k t =>
    Measurable.ite (measurableSet_lt measurable_const (hSm k t).sqrt) (hSm k t) measurable_const
  have hlvint : ∀ η k t, Integrable (lindVar m ψ η k t) P := fun η k t =>
    (hψint k t).mono' (hlvm η k t).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lindVar_nonneg ψ η k t ω)]
      exact lindVar_le ψ η k t ω)
  have hpsiint : ∀ k t p q, Integrable (fun ω => ψ k ω t p * ψ k ω t q) P := fun k t p q =>
    ((hψint k t).const_mul 2).mono' ((hψg k t p).mul (hψg k t q)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        have hp := Finset.single_le_sum (f := fun p => ψ k ω t p ^ 2)
          (fun p _ => sq_nonneg _) (Finset.mem_univ p)
        have hq := Finset.single_le_sum (f := fun p => ψ k ω t p ^ 2)
          (fun p _ => sq_nonneg _) (Finset.mem_univ q)
        nlinarith [sq_abs (ψ k ω t p), sq_abs (ψ k ω t q),
          sq_nonneg (|ψ k ω t p| - |ψ k ω t q|)])
  -- the arrays of `qv_littleOP`
  let X : ℕ → ℕ → Ω → ℝ := fun k i ω => if h : i < m k then linComb m ψ u k ω ⟨i, h⟩ else 0
  let v : (k : ℕ) → Ω → Fin (m k) → ℝ := fun k ω t =>
    max (P[fun ω => linComb m ψ u k ω t ^ 2 | F k t] ω) 0
  let V : ℕ → ℕ → Ω → ℝ := fun k i ω => if h : i < m k then v k ω ⟨i, h⟩ else 0
  let l : ℝ → (k : ℕ) → Ω → Fin (m k) → ℝ := fun ε k ω t => max (P[ind ε k t | F k t] ω) 0
  let L : ℕ → ℝ → ℕ → Ω → ℝ := fun k ε i ω => if h : i < m k then l ε k ω ⟨i, h⟩ else 0
  have hq : u ⬝ᵥ Sig *ᵥ u = ∑ p, ∑ q, u p * u q * Sig p q := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  -- (I1) `∑ V − u'Σu →_p 0`
  have hI1 : LittleOP P (fun k ω => ∑ i ∈ Finset.range (m k), V k i ω - u ⬝ᵥ Sig *ᵥ u) := by
    have hlin : LittleOP P (fun k ω => ∑ p, ∑ q, u p * u q * (avgO (fun t : Fin (m k) =>
        (P[fun ω' => ψ k ω' t p * ψ k ω' t q | F k t]) ω) - Sig p q)) :=
      LittleOP.finset_sum _ fun p _ => LittleOP.finset_sum _ fun q _ => (hcov p q).const_mul _
    refine hlin.congr_ae fun k => ?_
    filter_upwards [ae_all_iff.2 fun t : Fin (m k) =>
        condExp_nonneg (m := F k t) (μ := P)
          (ae_of_all _ fun ω => sq_nonneg (linComb m ψ u k ω t)),
      ae_all_iff.2 fun t : Fin (m k) => condExp_sq_sum_ae (P := P) (F k t)
        (fun p ω => ψ k ω t p) (fun p => u p / Real.sqrt (m k)) (hpsiint k t)] with ω h0 hlinω
    simp only [V]
    rw [sum_range_dite_eq (fun t => v k ω t)]
    have e1 : ∀ t : Fin (m k), v k ω t =
        ∑ p, ∑ q, u p * u q / m k * P[fun ω => ψ k ω t p * ψ k ω t q | F k t] ω := by
      intro t
      simp only [v]
      have h0t := h0 t
      simp only [Pi.zero_apply] at h0t
      rw [max_eq_left h0t]
      have := hlinω t
      simp only [linComb] at this ⊢
      rw [this]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp_rw [e1]
    rw [hq]
    calc ∑ p, ∑ q, u p * u q * (avgO (fun t : Fin (m k) =>
          (P[fun ω' => ψ k ω' t p * ψ k ω' t q | F k t]) ω) - Sig p q)
        = ∑ p, (∑ q, ∑ t : Fin (m k), u p * u q / m k *
            P[fun ω => ψ k ω t p * ψ k ω t q | F k t] ω - ∑ q, u p * u q * Sig p q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [mul_sub, avgO, Finset.sum_div, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ p, (∑ t : Fin (m k), ∑ q, u p * u q / m k *
            P[fun ω => ψ k ω t p * ψ k ω t q | F k t] ω - ∑ q, u p * u q * Sig p q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ t : Fin (m k), ∑ p, ∑ q, u p * u q / m k *
            P[fun ω => ψ k ω t p * ψ k ω t q | F k t] ω - ∑ p, ∑ q, u p * u q * Sig p q := by
          rw [Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_comm
  -- (I2) `∑ L_ε →_p 0`
  have hLsum : ∀ ε : ℝ, 0 < ε →
      LittleOP P (fun k ω => ∑ i ∈ Finset.range (m k), L k ε i ω) := by
    intro ε hε
    have hε' : 0 < ε / Real.sqrt (∑ p, u p ^ 2 + 1) := div_pos hε (Real.sqrt_pos.2 hC)
    refine ((hlind _ hε').const_mul (∑ p, u p ^ 2 + 1)).of_ae_abs_le fun k => ?_
    filter_upwards [
      ae_all_iff.2 fun t : Fin (m k) => condExp_mono (m := F k t) (hindint ε k t)
        ((hlvint (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t).smul ((∑ p, u p ^ 2 + 1) / m k))
        (ae_of_all _ fun ω => lind_linComb_le ψ u hε k ω t),
      ae_all_iff.2 fun t : Fin (m k) => condExp_smul (μ := P) ((∑ p, u p ^ 2 + 1) / m k)
        (lindVar m ψ (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t) (F k t),
      ae_all_iff.2 fun t : Fin (m k) => condExp_nonneg (m := F k t) (μ := P)
        (ae_of_all _ (lindVar_nonneg ψ (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t))]
      with ω hmono hsmul h0'
    simp only [L]
    rw [sum_range_dite_eq (fun t => l ε k ω t)]
    have hge : 0 ≤ ∑ t, l ε k ω t := Finset.sum_nonneg fun t _ => le_max_right _ _
    have hle : ∑ t, l ε k ω t ≤ (∑ p, u p ^ 2 + 1) * avgO (fun t : Fin (m k) =>
        (P[lindVar m ψ (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t | F k t]) ω) := by
      calc ∑ t, l ε k ω t ≤ ∑ t : Fin (m k), (∑ p, u p ^ 2 + 1) / m k *
            P[lindVar m ψ (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t | F k t] ω := by
            refine Finset.sum_le_sum fun t _ => max_le ?_ ?_
            · have h1 := hmono t
              rw [hsmul t] at h1
              simpa [ind, smul_eq_mul] using h1
            · exact mul_nonneg (div_nonneg hC.le (Nat.cast_nonneg _)) (h0' t)
        _ = _ := by
            rw [avgO, Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
    rw [abs_of_nonneg hge]
    exact hle.trans (le_abs_self _)
  have hqv := qv_littleOP (P := P) F hF_le hF_mono m X V L
    (fun k i => by
      by_cases h : i < m k
      · simp only [X, h, ↓reduceDIte]; exact hxm k ⟨i, h⟩
      · simp only [X, h, ↓reduceDIte]; exact measurable_const)
    (fun k i => by
      by_cases h : i < m k
      · simp only [V, h, ↓reduceDIte, v]; exact stronglyMeasurable_condExp.measurable.max measurable_const
      · simp only [V, h, ↓reduceDIte]; exact measurable_const)
    (fun k i ω => by
      by_cases h : i < m k
      · simp only [V, h, ↓reduceDIte, v]; exact le_max_right _ _
      · simp only [V, h, ↓reduceDIte]; exact le_rfl)
    (fun k i => by
      by_cases h : i < m k
      · have := condEq_max_condExp (hF_le k i) (hx2int k ⟨i, h⟩) (ae_of_all _ fun ω => sq_nonneg _)
        simpa only [X, V, h, ↓reduceDIte, v] using this
      · simp only [X, V, h, ↓reduceDIte]; intro A _; simp)
    (fun k ε i _ => by
      by_cases h : i < m k
      · simp only [L, h, ↓reduceDIte, l]; exact stronglyMeasurable_condExp.measurable.max measurable_const
      · simp only [L, h, ↓reduceDIte]; exact measurable_const)
    (fun k ε i ω _ => by
      by_cases h : i < m k
      · simp only [L, h, ↓reduceDIte, l]; exact le_max_right _ _
      · simp only [L, h, ↓reduceDIte]; exact le_rfl)
    (fun k ε i _ => by
      by_cases h : i < m k
      · have := (condEq_max_condExp (hF_le k i) (hindint ε k ⟨i, h⟩)
          (ae_of_all _ (hind0 ε k _))).condLE
        simpa only [X, L, h, ↓reduceDIte, l, ind] using this
      · simp only [X, L, h, ↓reduceDIte]; intro A _; simp)
    (BigOP.of_littleOP_sub_const hI1) hLsum
  refine (hqv.add hI1).congr_ae fun k => ae_of_all _ fun ω => ?_
  simp only [Pi.add_apply]
  rw [show ∑ i ∈ Finset.range (m k), X k i ω ^ 2 = ∑ t, linComb m ψ u k ω t ^ 2 from
    sum_range_dite_eq' (fun t => linComb m ψ u k ω t) (fun x => x ^ 2) (by norm_num)]
  ring

end QVApp

/-- `d →_p d̄ > 0` gives `1/d →_p 1/d̄`. -/
theorem LittleOP.inv_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 < c) (h : LittleOP P (fun n ω => X n ω - c)) :
    LittleOP P (fun n ω => (X n ω)⁻¹ - c⁻¹) := by
  intro ε hε
  have hδ : 0 < min (c / 2) (ε * c ^ 2 / 2) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ hδ) (fun _ => zero_le)
    fun n => measure_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have h1 := min_le_left (c / 2) (ε * c ^ 2 / 2)
  have h2 := min_le_right (c / 2) (ε * c ^ 2 / 2)
  have hX : c / 2 < X n ω := by have := (abs_lt.1 hlt).1; linarith
  have hXpos : 0 < X n ω := by linarith
  have e : (X n ω)⁻¹ - c⁻¹ = (c - X n ω) / (X n ω * c) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hXpos hc), le_div_iff₀ (mul_pos hXpos hc),
    abs_sub_comm] at hω
  have h3 : ε * (c / 2 * c) < ε * (X n ω * c) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hX hc) hε
  nlinarith

theorem sig_posSemidef {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {m : ℕ → ℕ}
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ k t, F k t ≤ mΩ)
    (hF_mono : ∀ k t, F k t ≤ F k (t + 1)) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ)
    (hψ : ∀ k (t : Fin (m k)) p, Measurable[F k ((t : ℕ) + 1)] (fun ω => ψ k ω t p))
    (hψint : ∀ k (t : Fin (m k)), Integrable (fun ω => ∑ p, ψ k ω t p ^ 2) P)
    (Sig : Matrix ι ι ℝ)
    (hcov : ∀ p q, LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[fun ω' => ψ k ω' t p * ψ k ω' t q | F k t]) ω) - Sig p q))
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[lindVar m ψ ε k t | F k t]) ω))) :
    Sig.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have hfun : ∀ k ω, avgO (fun t : Fin (m k) =>
        (P[fun ω' => ψ k ω' t q * ψ k ω' t p | F k t]) ω) =
        avgO (fun t : Fin (m k) => (P[fun ω' => ψ k ω' t p * ψ k ω' t q | F k t]) ω) := by
      intro k ω
      congr 1
      funext t
      congr 2
      funext ω'
      ring
    have h3 : LittleOP P (fun _ _ => Sig p q - Sig q p) :=
      ((hcov q p).sub (hcov p q)).congr_ae fun k => ae_of_all _ fun ω => by
        simp only [Pi.sub_apply]; rw [hfun k ω]; ring
    linarith [LittleOP.eq_zero_of_const h3]
  · rw [star_trivial]
    by_contra hneg
    push Not at hneg
    have h := qv_quadForm F hF_le hF_mono ψ hψ hψint Sig hcov hlind u
    have h1 := h (-(u ⬝ᵥ Sig *ᵥ u)) (by linarith)
    have hall : ∀ k, {ω | -(u ⬝ᵥ Sig *ᵥ u) ≤
        |∑ t, linComb m ψ u k ω t ^ 2 - u ⬝ᵥ Sig *ᵥ u|} = Set.univ := by
      intro k
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 : 0 ≤ ∑ t, linComb m ψ u k ω t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
      rw [abs_of_nonneg (by linarith)]
      linarith
    simp only [hall, measure_univ] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

theorem lind_linComb {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {m : ℕ → ℕ}
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ k t, F k t ≤ mΩ)
    (hF_mono : ∀ k t, F k t ≤ F k (t + 1)) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ)
    (hψ : ∀ k (t : Fin (m k)) p, Measurable (fun ω => ψ k ω t p))
    (hψint : ∀ k (t : Fin (m k)), Integrable (fun ω => ∑ p, ψ k ω t p ^ 2) P)
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[lindVar m ψ ε k t | F k t]) ω)))
    (u : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    LittleOP P (fun k ω => ∑ t, if ε < |linComb m ψ u k ω t| then linComb m ψ u k ω t ^ 2
      else 0) := by
  have hC : 0 < ∑ p, u p ^ 2 + 1 := by positivity
  have hε' : 0 < ε / Real.sqrt (∑ p, u p ^ 2 + 1) := div_pos hε (Real.sqrt_pos.2 hC)
  have hR := realized_lindeberg F hF_le hF_mono ψ hψ hψint (hlind _ hε')
  refine (hR.const_mul (∑ p, u p ^ 2 + 1)).of_abs_le fun k ω => ?_
  have h0 : 0 ≤ ∑ t, (if ε < |linComb m ψ u k ω t| then linComb m ψ u k ω t ^ 2 else 0) :=
    Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
  rw [abs_of_nonneg h0]
  refine le_trans ?_ (le_abs_self _)
  calc ∑ t, (if ε < |linComb m ψ u k ω t| then linComb m ψ u k ω t ^ 2 else 0)
      ≤ ∑ t, (∑ p, u p ^ 2 + 1) / m k *
          lindVar m ψ (ε / Real.sqrt (∑ p, u p ^ 2 + 1)) k t ω :=
        Finset.sum_le_sum fun t _ => lind_linComb_le ψ u hε k ω t
    _ = _ := by
        rw [avgO, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- Step 2 of the proof outline: `∏_t cos(u'ψ_t/√m) →_p exp(−u'Σu/2)`. -/
theorem cos_prod_littleOP {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {m : ℕ → ℕ}
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ k t, F k t ≤ mΩ)
    (hF_mono : ∀ k t, F k t ≤ F k (t + 1)) (ψ : (k : ℕ) → Ω → Fin (m k) → ι → ℝ)
    (hψ : ∀ k (t : Fin (m k)) p, Measurable[F k ((t : ℕ) + 1)] (fun ω => ψ k ω t p))
    (hψint : ∀ k (t : Fin (m k)), Integrable (fun ω => ∑ p, ψ k ω t p ^ 2) P)
    (Sig : Matrix ι ι ℝ)
    (hcov : ∀ p q, LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[fun ω' => ψ k ω' t p * ψ k ω' t q | F k t]) ω) - Sig p q))
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun k ω => avgO (fun t : Fin (m k) =>
      (P[lindVar m ψ ε k t | F k t]) ω)))
    (u : ι → ℝ) :
    LittleOP P (fun k ω => ∏ t, Real.cos (linComb m ψ u k ω t) -
      Real.exp (-(u ⬝ᵥ Sig *ᵥ u) / 2)) :=
  prod_cos_littleOP (fun k ω t => linComb m ψ u k ω t)
    ((sig_posSemidef F hF_le hF_mono ψ hψ hψint Sig hcov hlind).dotProduct_mulVec_nonneg u |>.trans_eq
      (by rw [star_trivial]))
    (qv_quadForm F hF_le hF_mono ψ hψ hψint Sig hcov hlind u)
    (fun ε hε => lind_linComb F hF_le hF_mono ψ
      (fun k t p => (hψ k t p).mono (hF_le _ _) le_rfl) hψint hlind u hε)


section FlipAlgebra

variable {m n J : ℕ}

lemma flipSign_sq (b : Bool) : flipSign b ^ 2 = 1 := by cases b <;> norm_num [flipSign]

lemma signAct_false {J : ℕ} (y : Fin m → Fin J → ℝ) : signAct (fun _ => false) y = y := by
  funext t j; simp [signAct, flipSign]

lemma mdsD_signAct (Nh : Fin n → Fin J → ℝ) (y : Fin m → Fin n → ℝ) (s : Fin m → Bool) :
    mdsD Nh (signAct s y) = mdsD Nh y := by
  funext i j
  simp only [mdsD, signAct, mul_pow, flipSign_sq, one_mul]

/-- The statistic `φ(e, g, z) = n⁻¹ ∑_i max_j (2 z_ij e_ij + g_ij)` (used with `e = 1/d`). -/
noncomputable def flipPhi (e g z : Fin n × Fin J → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, ⨆ j, (2 * z (i, j) * e (i, j) + g (i, j))

/-- `√m R̂(s·y) = φ(1/d, g, Z(s·y))` (exact; `d` and `g` are flip invariant). -/
lemma sqrt_mul_pooledStat (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) (s : Fin m → Bool) :
    Real.sqrt m * pooledStat fh Nh (signAct s y) =
      flipPhi (fun p => (mdsD Nh y p.1 p.2)⁻¹) (mdsG fh Nh y) (mdsZ fh (signAct s y)) := by
  unfold pooledStat flipPhi
  rw [mdsD_signAct, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  funext j
  simp only [mdsG, mdsZ, PiLp.toLp_apply, div_eq_mul_inv]
  ring

lemma pooledStat_le_iff (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) (s s' : Fin m → Bool) :
    pooledStat fh Nh (signAct s y) ≤ pooledStat fh Nh (signAct s' y) ↔
      flipPhi (fun p => (mdsD Nh y p.1 p.2)⁻¹) (mdsG fh Nh y) (mdsZ fh (signAct s y)) ≤
        flipPhi (fun p => (mdsD Nh y p.1 p.2)⁻¹) (mdsG fh Nh y) (mdsZ fh (signAct s' y)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : signAct s y = signAct s' y := Subsingleton.elim _ _
    rw [this]
    simp
  · rw [← sqrt_mul_pooledStat, ← sqrt_mul_pooledStat]
    exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.2 (by exact_mod_cast hm))).symm

end FlipAlgebra

section Rank

/-- Weak ranks of distinct values: exactly `K` positions have `#{c' : R c ≤ R c'} ≤ K`. -/
lemma card_filter_rank_eq {B : ℕ} (R : Fin (B + 1) → ℝ) (hR : Function.Injective R) {K : ℕ}
    (hK : K ≤ B + 1) :
    (Finset.univ.filter
      (fun c => (Finset.univ.filter (fun c' => R c ≤ R c')).card ≤ K)).card = K := by
  classical
  set rk : Fin (B + 1) → ℕ := fun c => (Finset.univ.filter (fun c' => R c ≤ R c')).card
  have hrk_inj : Function.Injective rk := by
    intro a b hab
    by_contra hne
    have hRne : R a ≠ R b := fun h => hne (hR h)
    rcases lt_or_gt_of_ne hRne with h | h
    · have hss : Finset.univ.filter (fun c' => R b ≤ R c') ⊂
          Finset.univ.filter (fun c' => R a ≤ R c') := by
        refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2 ⟨a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; linarith
        · simp
        · simp [not_le.2 h]
      exact absurd hab (Finset.card_lt_card hss).ne'
    · have hss : Finset.univ.filter (fun c' => R a ≤ R c') ⊂
          Finset.univ.filter (fun c' => R b ≤ R c') := by
        refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2 ⟨b, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; linarith
        · simp
        · simp [not_le.2 h]
      exact absurd hab (Finset.card_lt_card hss).ne
  have himg : Finset.univ.image rk = Finset.Icc 1 (B + 1) := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
      refine Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨c, by simp⟩, ?_⟩
      calc rk c ≤ (Finset.univ : Finset (Fin (B + 1))).card := Finset.card_filter_le _ _
        _ = B + 1 := by simp
    · rw [Finset.card_image_of_injective _ hrk_inj]; simp
  calc (Finset.univ.filter (fun c => rk c ≤ K)).card
      = ((Finset.univ.filter (fun c => rk c ≤ K)).image rk).card :=
        (Finset.card_image_of_injective _ hrk_inj).symm
    _ = ((Finset.univ.image rk).filter (fun r => r ≤ K)).card := by
        congr 1; ext r
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
        · rintro ⟨⟨c, rfl⟩, hc⟩; exact ⟨c, hc, rfl⟩
    _ = ((Finset.Icc 1 (B + 1)).filter (fun r => r ≤ K)).card := by rw [himg]
    _ = (Finset.Icc 1 K).card := by
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
    _ = K := by simp

/-- The frontier of a rank event of continuous statistics lies in the tie set. -/
lemma frontier_rank_subset {X : Type*} [TopologicalSpace X] {B : ℕ} (T : X → Fin (B + 1) → ℝ)
    (hT : ∀ c, Continuous fun v => T v c) (K : ℕ) :
    frontier {v | (Finset.univ.filter fun c => T v 0 ≤ T v c).card ≤ K}
      ⊆ ⋃ c : Fin (B + 1), {v | c ≠ 0 ∧ T v 0 = T v c} := by
  intro v hv
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_and] at hcon
  have hev : ∀ᶠ v' in 𝓝 v, (Finset.univ.filter fun c => T v' 0 ≤ T v' c) =
      (Finset.univ.filter fun c => T v 0 ≤ T v c) := by
    have h : ∀ c, ∀ᶠ v' in 𝓝 v, (T v' 0 ≤ T v' c ↔ T v 0 ≤ T v c) := by
      intro c
      by_cases hc : c = 0
      · subst hc; exact Eventually.of_forall fun v' => by simp
      · rcases lt_or_gt_of_ne (hcon c hc) with h | h
        · filter_upwards [(hT 0).continuousAt.eventually_lt (hT c).continuousAt h] with v' hv'
          exact ⟨fun _ => h.le, fun _ => hv'.le⟩
        · filter_upwards [(hT c).continuousAt.eventually_lt (hT 0).continuousAt h] with v' hv'
          exact ⟨fun h' => absurd h' (not_le.2 hv'), fun h' => absurd h' (not_le.2 h)⟩
    filter_upwards [Filter.eventually_all.2 h] with v' hv'
    ext c; simp [hv' c]
  rw [frontier, Set.mem_sdiff] at hv
  obtain ⟨hcl, hint⟩ := hv
  by_cases hS : (Finset.univ.filter fun c => T v 0 ≤ T v c).card ≤ K
  · apply hint
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hev] with v' hv'
    show (Finset.univ.filter fun c => T v' 0 ≤ T v' c).card ≤ K
    rw [hv']; exact hS
  · obtain ⟨v', hv'1, hv'2⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually hev).exists
    exact hS (hv'2 ▸ hv'1)

end Rank

section Limit

variable {n J B : ℕ}

lemma continuous_coord {ι : Type*} [Fintype ι] (q : ι) :
    Continuous fun v : EuclideanSpace ℝ ι => v q := by fun_prop

lemma continuous_flipPhi_comp {X : Type*} [TopologicalSpace X] (hJ : 0 < J)
    {e g z : X → Fin n × Fin J → ℝ} (he : ∀ p, Continuous fun x => e x p)
    (hg : ∀ p, Continuous fun x => g x p) (hz : ∀ p, Continuous fun x => z x p) :
    Continuous fun x => flipPhi (e x) (g x) (z x) := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  unfold flipPhi
  refine continuous_const.mul (continuous_finsetSum
    (f := fun i x => ⨆ j, (2 * z x (i, j) * e x (i, j) + g x (i, j))) Finset.univ fun i _ => ?_)
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have e1 : (fun x => ⨆ j, (2 * z x (i, j) * e x (i, j) + g x (i, j))) =
      fun x => Finset.univ.sup' hne (fun j => 2 * z x (i, j) * e x (i, j) + g x (i, j)) := by
    funext x; rw [Finset.sup'_univ_eq_ciSup]
  rw [e1]
  exact Continuous.finset_sup'_apply hne fun j _ =>
    ((continuous_const.mul (hz _)).mul (he _)).add (hg _)

lemma inner_euclidean_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ p, x p * y p := by
  simp [PiLp.inner_apply, mul_comm]

/-- Level sets of `φ(e, g, ·)` are null under `N(0, Σ)` for nonsingular `Σ ⪰ 0` and `e ≠ 0`:
the maximum is attained, so the level set lies in finitely many hyperplanes `⟪ℓ_σ, z⟫ = r'`
with `ℓ_σ ≠ 0`. -/
lemma gaussian_level_null (hn : 0 < n) (hJ : 0 < J)
    {Sig : Matrix (Fin n × Fin J) (Fin n × Fin J) ℝ} (hSig : Sig.det ≠ 0) (hpsd : Sig.PosSemidef)
    {e : Fin n × Fin J → ℝ} (he : ∀ p, e p ≠ 0) (g : Fin n × Fin J → ℝ) (r : ℝ) :
    multivariateGaussian 0 Sig {z | flipPhi e g (fun p => z p) = r} = 0 := by
  classical
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hpd : Sig.PosDef := hpsd.posDef_iff_det_ne_zero.2 hSig
  let ℓ : (Fin n → Fin J) → EuclideanSpace ℝ (Fin n × Fin J) :=
    fun σ => WithLp.toLp 2 (fun p => if p.2 = σ p.1 then 2 * e p / n else 0)
  have hsub : {z : EuclideanSpace ℝ (Fin n × Fin J) | flipPhi e g (fun p => z p) = r} ⊆
      ⋃ σ : Fin n → Fin J, (fun z => ⟪ℓ σ, z⟫) ⁻¹' {r - (1 / n) * ∑ i, g (i, σ i)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, flipPhi] at hz
    have hex : ∀ i, ∃ j, (2 * z (i, j) * e (i, j) + g (i, j)) =
        ⨆ j, (2 * z (i, j) * e (i, j) + g (i, j)) := fun i => exists_eq_ciSup_of_finite
    choose σ hσ using hex
    refine Set.mem_iUnion.2 ⟨σ, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have hin : ⟪ℓ σ, z⟫ = (1 / n) * ∑ i, 2 * z (i, σ i) * e (i, σ i) := by
      rw [inner_euclidean_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ℓ, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ (σ i)]
      simp only [Finset.mem_univ, ite_true]
      ring
    rw [hin, ← hz]
    simp_rw [← hσ]
    rw [Finset.sum_add_distrib]
    ring
  refine measure_mono_null hsub (measure_iUnion_null fun σ => ?_)
  have hℓ : (ℓ σ : Fin n × Fin J → ℝ) ≠ 0 := by
    intro h
    have := congrFun h (⟨0, hn⟩, σ ⟨0, hn⟩)
    simp only [ℓ, ite_true, Pi.zero_apply] at this
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact he _ (by field_simp at this; linarith)
  have hpos : 0 < (ℓ σ : Fin n × Fin J → ℝ) ⬝ᵥ Sig *ᵥ (ℓ σ : Fin n × Fin J → ℝ) := by
    simpa using hpd.dotProduct_mulVec_pos hℓ
  have hmp := measurePreserving_inner_multivariateGaussian (μ := 0) hpsd (ℓ σ)
  rw [hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  have := nullSingletonClass_gaussianReal (μ := ⟪ℓ σ, (0 : EuclideanSpace ℝ (Fin n × Fin J))⟫)
    (Real.toNNReal_pos.2 hpos).ne'
  exact measure_singleton _

/-- Ties between two coordinates of an i.i.d. vector are null when the law of `f` has no atoms. -/
lemma pi_tie_null {E : Type*} [MeasurableSpace E] (N : Measure E) [IsProbabilityMeasure N]
    (f : E → ℝ) (hf : Measurable f) (hN : ∀ r, N (f ⁻¹' {r}) = 0) {i j : Fin (B + 1)}
    (hij : i ≠ j) : Measure.pi (fun _ : Fin (B + 1) => N) {y | f (y i) = f (y j)} = 0 := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) => N) i
  have hs : MeasurableSet {p : E × (Fin B → E) | f p.1 = f (p.2 j')} :=
    measurableSet_eq_fun (hf.comp measurable_fst)
      (hf.comp ((measurable_pi_apply j').comp measurable_snd))
  have hset : {y : Fin (B + 1) → E | f (y i) = f (y (i.succAbove j'))} =
      (MeasurableEquiv.piFinSuccAbove (fun _ => E) i) ⁻¹' {p | f p.1 = f (p.2 j')} := by
    ext y; simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth]
  rw [hset, hmp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm hs]
  refine (lintegral_congr fun w => ?_).trans lintegral_zero
  exact hN (f (w j'))


/-- Index set of the stacked vector `(e, g, z_0, …, z_B)`: `inl false` is `e = 1/d`, `inl true`
is `g`, `inr c` is `z_c`. -/
abbrev FlipIdx (n J B : ℕ) := (Bool ⊕ Fin (B + 1)) × (Fin n × Fin J)

/-- The stacked vector `(e, g, z_0, …, z_B)`. -/
noncomputable def flipVec (e g : Fin n × Fin J → ℝ) (z : Fin (B + 1) → Fin n × Fin J → ℝ) :
    EuclideanSpace ℝ (FlipIdx n J B) :=
  WithLp.toLp 2 (fun q => Sum.elim (fun a => cond a (g q.2) (e q.2)) (fun c => z c q.2) q.1)

/-- The `c`-th statistic `φ(e, g, z_c)` of a stacked vector. -/
noncomputable def flipT (v : EuclideanSpace ℝ (FlipIdx n J B)) (c : Fin (B + 1)) : ℝ :=
  flipPhi (fun p => v (Sum.inl false, p)) (fun p => v (Sum.inl true, p))
    (fun p => v (Sum.inr c, p))

/-- The event `#{c : φ_0 ≤ φ_c} ≤ K` (the rank event of `p ≤ α`, `K = ⌊α(B+1)⌋`). -/
def flipSet (K : ℕ) : Set (EuclideanSpace ℝ (FlipIdx n J B)) :=
  {v | (Finset.univ.filter fun c => flipT v 0 ≤ flipT v c).card ≤ K}

lemma continuous_flipT (hJ : 0 < J) (c : Fin (B + 1)) :
    Continuous fun v : EuclideanSpace ℝ (FlipIdx n J B) => flipT v c :=
  continuous_flipPhi_comp hJ (fun _ => continuous_coord _) (fun _ => continuous_coord _)
    (fun _ => continuous_coord _)

lemma measurableSet_rank {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → Fin (B + 1) → ℝ) (hT : ∀ c, Continuous fun v => T v c)
    (a : Fin (B + 1)) (K : ℕ) :
    MeasurableSet {v | (Finset.univ.filter fun c => T v a ≤ T v c).card ≤ K} := by
  have hm : Measurable fun v => ((Finset.univ.filter fun c => T v a ≤ T v c).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun c _ => Measurable.ite
      (measurableSet_le (hT a).measurable (hT c).measurable) measurable_const measurable_const
  have e : {v | (Finset.univ.filter fun c => T v a ≤ T v c).card ≤ K} =
      (fun v => ((Finset.univ.filter fun c => T v a ≤ T v c).card : ℝ)) ⁻¹' Set.Iic (K : ℝ) := by
    ext v; simp
  rw [e]; exact hm measurableSet_Iic

variable {Sig : Matrix (Fin n × Fin J) (Fin n × Fin J) ℝ}
  (μg : Measure (EuclideanSpace ℝ (Fin n × Fin J))) [IsProbabilityMeasure μg]

/-- The limit map `(x, y) ↦ (ē, x, y_0, …, y_B)`. -/
noncomputable def flipLimMap (ebar : Fin n × Fin J → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin J) × (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)) →
      EuclideanSpace ℝ (FlipIdx n J B) :=
  fun p => flipVec ebar (fun q => p.1 q) (fun c q => p.2 c q)

lemma measurable_flipLimMap (ebar : Fin n × Fin J → ℝ) :
    Measurable (flipLimMap (B := B) ebar) := by
  unfold flipLimMap flipVec
  refine (WithLp.measurable_toLp _ _).comp (measurable_pi_iff.2 fun q => ?_)
  rcases q with ⟨a | c, r⟩
  · cases a
    · exact measurable_const
    · exact (measurable_pi_apply r).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)
  · exact (measurable_pi_apply r).comp ((WithLp.measurable_ofLp _ _).comp
      ((measurable_pi_apply c).comp measurable_snd))

lemma continuous_flipT_limMap (hJ : 0 < J) (ebar : Fin n × Fin J → ℝ) (c : Fin (B + 1)) :
    Continuous fun p : EuclideanSpace ℝ (Fin n × Fin J) ×
      (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)) => flipT (flipLimMap ebar p) c :=
  continuous_flipPhi_comp hJ (fun _ => continuous_const)
    (fun q => (continuous_coord q).comp continuous_fst)
    (fun q => (continuous_coord q).comp ((continuous_apply c).comp continuous_snd))

lemma continuous_flipPhi_euclid (hJ : 0 < J) (e g : Fin n × Fin J → ℝ) :
    Continuous fun z : EuclideanSpace ℝ (Fin n × Fin J) => flipPhi e g (fun q => z q) :=
  continuous_flipPhi_comp hJ (fun _ => continuous_const) (fun _ => continuous_const)
    (fun q => continuous_coord q)

omit [IsProbabilityMeasure μg] in
/-- Ties are null under the limit law `μ_g ⊗ N(0, Σ)^{⊗(B+1)}`. -/
lemma limit_tie_null (hn : 0 < n) (hJ : 0 < J) (hSig : Sig.det ≠ 0) (hpsd : Sig.PosSemidef)
    {ebar : Fin n × Fin J → ℝ} (hebar : ∀ p, ebar p ≠ 0) {a c : Fin (B + 1)} (hac : a ≠ c) :
    (μg.prod (Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig))
      {p | flipT (flipLimMap ebar p) a = flipT (flipLimMap ebar p) c} = 0 := by
  rw [show {p : EuclideanSpace ℝ (Fin n × Fin J) × (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)) |
      flipT (flipLimMap ebar p) a = flipT (flipLimMap ebar p) c} =
      {p | flipPhi ebar (fun q => p.1 q) (fun q => p.2 a q) =
        flipPhi ebar (fun q => p.1 q) (fun q => p.2 c q)} from rfl]
  have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin n × Fin J) ×
      (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)) |
        flipPhi ebar (fun q => p.1 q) (fun q => p.2 a q) =
          flipPhi ebar (fun q => p.1 q) (fun q => p.2 c q)} :=
    measurableSet_eq_fun (continuous_flipT_limMap hJ ebar a).measurable
      (continuous_flipT_limMap hJ ebar c).measurable
  rw [Measure.prod_apply hs]
  have h0 : ∀ x : EuclideanSpace ℝ (Fin n × Fin J),
      (Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig)
        {y | flipPhi ebar (fun q => x q) (fun q => y a q) =
          flipPhi ebar (fun q => x q) (fun q => y c q)} = 0 := by
    intro x
    exact pi_tie_null _ _ (continuous_flipPhi_euclid hJ ebar (fun q => x q)).measurable
      (fun r => gaussian_level_null hn hJ hSig hpsd hebar _ r) hac
  exact (lintegral_congr fun x => h0 x).trans lintegral_zero

lemma piCongrLeft_swap_apply {E : Type*} [MeasurableSpace E] (c i : Fin (B + 1))
    (y : Fin (B + 1) → E) :
    MeasurableEquiv.piCongrLeft (fun _ => E) (Equiv.swap 0 c) y i = y (Equiv.swap 0 c i) := by
  conv_lhs => rw [show i = Equiv.swap 0 c (Equiv.swap 0 c i) from (Equiv.swap_apply_self _ _ _).symm]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => E) (Equiv.swap 0 c) y
    (Equiv.swap 0 c i)

/-- The limit probability of the rank event: `ν(#{c : φ_0 ≤ φ_c} ≤ K) = K/(B+1)` (exchangeable,
a.s. distinct limits), and its frontier is null. -/
lemma limit_flipSet (hn : 0 < n) (hJ : 0 < J) (hSig : Sig.det ≠ 0) (hpsd : Sig.PosSemidef)
    {ebar : Fin n × Fin J → ℝ} (hebar : ∀ p, ebar p ≠ 0) {K : ℕ} (hK : K ≤ B + 1) :
    ((μg.prod (Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig)).map
        (flipLimMap ebar)) (flipSet K) = (K : ℝ≥0∞) / ((B : ℝ≥0∞) + 1) ∧
    ((μg.prod (Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig)).map
        (flipLimMap ebar)) (frontier (flipSet K)) = 0 := by
  classical
  set N := multivariateGaussian 0 Sig
  set Q := μg.prod (Measure.pi fun _ : Fin (B + 1) => N) with hQ
  set T : EuclideanSpace ℝ (Fin n × Fin J) × (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)) →
    Fin (B + 1) → ℝ := fun p c => flipT (flipLimMap ebar p) c with hT
  have hTc : ∀ c, Continuous fun p => T p c := continuous_flipT_limMap hJ ebar
  set A : Fin (B + 1) → Set _ := fun a => {p | (Finset.univ.filter fun c => T p a ≤ T p c).card ≤ K}
  have hAm : ∀ a, MeasurableSet (A a) := fun a => measurableSet_rank T hTc a K
  have hS : MeasurableSet (flipSet (n := n) (J := J) (B := B) K) :=
    measurableSet_rank (fun v c => flipT v c) (continuous_flipT hJ) 0 K
  constructor
  · rw [Measure.map_apply (measurable_flipLimMap ebar) hS]
    change Q (A 0) = _
    -- exchangeability
    have hperm : ∀ c, Q (A c) = Q (A 0) := by
      intro c
      have hmp : MeasurePreserving
          (Prod.map id (MeasurableEquiv.piCongrLeft (fun _ => EuclideanSpace ℝ (Fin n × Fin J))
            (Equiv.swap 0 c))) Q Q :=
        (MeasurePreserving.id μg).prod (measurePreserving_piCongrLeft (fun _ => N) (Equiv.swap 0 c))
      have hpre : Prod.map id (MeasurableEquiv.piCongrLeft (fun _ => EuclideanSpace ℝ (Fin n × Fin J))
          (Equiv.swap 0 c)) ⁻¹' A 0 = A c := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Prod.map_apply, id, A, Set.mem_ofPred_eq, hT]
        have hy : ∀ i, flipT (flipLimMap ebar (x, MeasurableEquiv.piCongrLeft
            (fun _ => EuclideanSpace ℝ (Fin n × Fin J)) (Equiv.swap 0 c) y)) i =
            flipT (flipLimMap ebar (x, y)) (Equiv.swap 0 c i) := fun i => by
          simp only [flipLimMap, flipT, flipVec, piCongrLeft_swap_apply]
          rfl
        simp only [hy, Equiv.swap_apply_left]
        rw [card_filter_comp_perm (Equiv.swap 0 c)
          (fun c'' => flipT (flipLimMap ebar (x, y)) c ≤ flipT (flipLimMap ebar (x, y)) c'')]
      rw [← hpre, hmp.measure_preimage (hAm 0).nullMeasurableSet]
    -- counting: `∑_c Q(A_c) = K`
    have hinj : ∀ᵐ p ∂Q, Function.Injective (T p) := by
      rw [ae_iff]
      refine measure_mono_null (t := ⋃ a, ⋃ c, {p | a ≠ c ∧ T p a = T p c}) ?_ ?_
      · intro p hp
        simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hp
        obtain ⟨a, c, hac, hne⟩ := hp
        exact Set.mem_iUnion₂.2 ⟨a, c, hne, hac⟩
      · refine measure_iUnion_null fun a => measure_iUnion_null fun c => ?_
        by_cases hac : a = c
        · simp [hac]
        · exact measure_mono_null (fun p hp => hp.2) (limit_tie_null μg hn hJ hSig hpsd hebar hac)
    have hsum : ∑ c, Q (A c) = K := by
      have e1 : ∑ c, Q (A c) = ∫⁻ p, ∑ c, (A c).indicator (fun _ => (1 : ℝ≥0∞)) p ∂Q := by
        rw [lintegral_finsetSum _ (fun c _ => measurable_const.indicator (hAm c))]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [lintegral_indicator_const (hAm c), one_mul]
      have hae : ∀ᵐ p ∂Q, ∑ c, (A c).indicator (fun _ => (1 : ℝ≥0∞)) p = K := by
        filter_upwards [hinj] with p hp
        have hcard := card_filter_rank_eq (T p) hp hK
        simp only [Set.indicator_apply]
        rw [Finset.sum_boole]
        simp only [A, Set.mem_ofPred_eq]
        rw [hcard]
      rw [e1, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    have hB0 : ((B : ℝ≥0∞) + 1) ≠ 0 := by simp
    have hBt : ((B : ℝ≥0∞) + 1) ≠ ⊤ := by simp
    rw [ENNReal.eq_div_iff hB0 hBt, ← hsum, Finset.sum_congr rfl fun c _ => hperm c,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine measure_mono_null (frontier_rank_subset (fun v c => flipT v c) (continuous_flipT hJ) K)
      (measure_iUnion_null fun c => ?_)
    by_cases hc : c = 0
    · simp [hc]
    · have hs : MeasurableSet {v : EuclideanSpace ℝ (FlipIdx n J B) | c ≠ 0 ∧ flipT v 0 = flipT v c} := by
        have : {v : EuclideanSpace ℝ (FlipIdx n J B) | c ≠ 0 ∧ flipT v 0 = flipT v c} =
            {v | flipT v 0 = flipT v c} := by ext v; simp [hc]
        rw [this]
        exact measurableSet_eq_fun (continuous_flipT hJ 0).measurable (continuous_flipT hJ c).measurable
      rw [Measure.map_apply (measurable_flipLimMap ebar) hs]
      exact measure_mono_null (fun p hp => hp.2) (limit_tie_null μg hn hJ hSig hpsd hebar (Ne.symm hc))

end Limit

section CharFun

/-- `2^{-m} ∑_s exp(i ∑_t s_t x_t) = ∏_t cos x_t`: the conditional characteristic function of a
sign-flipped sum (step 3 of the proof outline). -/
lemma avg_exp_flip_eq_prod_cos {M : ℕ} (x : Fin M → ℝ) :
    ((2 : ℂ) ^ M)⁻¹ * ∑ s : Fin M → Bool,
        Complex.exp (↑(∑ t, flipSign (s t) * x t) * Complex.I) =
      ↑(∏ t, Real.cos (x t)) := by
  classical
  have h1 : ∀ s : Fin M → Bool, Complex.exp (↑(∑ t, flipSign (s t) * x t) * Complex.I) =
      ∏ t, Complex.exp (↑(flipSign (s t) * x t) * Complex.I) := by
    intro s; rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun t (b : Bool) => Complex.exp (↑(flipSign b * x t) * Complex.I))]
  have h2 : ∀ t, ∑ b : Bool, Complex.exp (↑(flipSign b * x t) * Complex.I) =
      2 * ↑(Real.cos (x t)) := by
    intro t
    rw [Fintype.sum_bool]
    simp only [flipSign, ite_true, Bool.false_eq_true, ite_false, neg_one_mul, one_mul,
      Complex.ofReal_neg, Complex.ofReal_cos]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_prod, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

lemma sum_mdsZ_mul_eq {m n J : ℕ} (fh : Fin m → Fin n → Fin J → ℝ) (y : Fin m → Fin n → ℝ)
    (s : Fin m → Bool) (u : Fin n × Fin J → ℝ) :
    ∑ p, mdsZ fh (signAct s y) p * u p =
      ∑ t, flipSign (s t) * ∑ p, u p / Real.sqrt m * mdsPsi fh y t p := by
  have key : ∀ a : ℝ, Real.sqrt m * (a / m) = a / Real.sqrt m := by
    intro a
    rw [mul_div_assoc', mul_comm, mul_div_assoc, Real.sqrt_div_self', mul_one_div]
  simp only [mdsZ, mdsA, avgO, signAct, mdsPsi, PiLp.toLp_apply, key, Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by ring

/-- Independence: `∫ 1_A G = P(A) ∫ G` for `A ∈ m₂` and `G` `m₁`-measurable, `m₁ ⫫ m₂`. -/
lemma integral_indicator_indep {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P) {A : Set Ω} (hA : MeasurableSet[m₂] A) {G : Ω → ℂ}
    (hG : StronglyMeasurable[m₁] G) (hGi : Integrable G P) :
    ∫ ω, A.indicator G ω ∂P = ((P A).toReal : ℂ) * ∫ ω, G ω ∂P := by
  have : IsFiniteMeasure (P.trim hm₂) := isFiniteMeasure_trim hm₂
  rw [integral_indicator (hm₂ A hA), ← setIntegral_condExp hm₂ hGi hA,
    setIntegral_congr_ae (hm₂ A hA) ((condExp_indep_eq hm₁ hm₂ hG hind).mono fun ω h _ => h),
    setIntegral_const, Complex.real_smul, measureReal_def]

/-- Averaging over independent uniform sign draws: for `m₁`-measurable bounded
`F, H_b`, `E[F ∏_b H_b(ξ_b)] = E[F ∏_b 2^{-M} ∑_s H_b(s)]`. -/
lemma integral_prod_flip {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M B : ℕ} (m₁ : MeasurableSpace Ω) (hm₁ : m₁ ≤ mΩ)
    (ξv : Ω → Fin B → Fin M → Bool) (hξv : Measurable[mΩ] ξv)
    (hind : Indep m₁ (MeasurableSpace.comap ξv inferInstance) P)
    (hunif : ∀ s, P {ω | ξv ω = s} = ((2 : ℝ≥0∞) ^ M)⁻¹ ^ B)
    (F : Ω → ℂ) (H : Fin B → (Fin M → Bool) → Ω → ℂ)
    (hF : StronglyMeasurable[m₁] F) (hH : ∀ b s, StronglyMeasurable[m₁] (H b s))
    (hFb : ∀ ω, ‖F ω‖ ≤ 1) (hHb : ∀ b s ω, ‖H b s ω‖ ≤ 1) :
    ∫ ω, F ω * ∏ b, H b (ξv ω b) ω ∂P =
      ∫ ω, F ω * ∏ b, (((2 : ℂ) ^ M)⁻¹ * ∑ s, H b s ω) ∂P := by
  classical
  set G : (Fin B → Fin M → Bool) → Ω → ℂ := fun s ω => F ω * ∏ b, H b (s b) ω with hGdef
  have hGm : ∀ s, StronglyMeasurable[m₁] (G s) := fun s => by
    have hp : StronglyMeasurable[m₁] (∏ b, H b (s b)) :=
      Finset.stronglyMeasurable_prod _ fun b _ => hH b (s b)
    have e : G s = F * ∏ b, H b (s b) := by funext ω; simp [hGdef, Finset.prod_apply]
    rw [e]; exact hF.mul hp
  have hGb : ∀ s ω, ‖G s ω‖ ≤ 1 := fun s ω => by
    simp only [hGdef, norm_mul, norm_prod]
    have hp : ∏ b, ‖H b (s b) ω‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun b _ => norm_nonneg _) fun b _ => hHb b (s b) ω
    calc ‖F ω‖ * ∏ b, ‖H b (s b) ω‖ ≤ 1 * 1 := mul_le_mul (hFb ω) hp (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hGi : ∀ s, Integrable (G s) P := fun s =>
    Integrable.of_bound ((hGm s).mono hm₁).aestronglyMeasurable 1 (ae_of_all _ (hGb s))
  have hA : ∀ s, MeasurableSet[MeasurableSpace.comap ξv inferInstance] {ω | ξv ω = s} :=
    fun s => ⟨{s}, measurableSet_singleton s, rfl⟩
  have hpt : ∀ ω, F ω * ∏ b, H b (ξv ω b) ω = ∑ s, {ω | ξv ω = s}.indicator (G s) ω := by
    intro ω
    rw [Finset.sum_eq_single (ξv ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | ξv ω' = ξv ω} from rfl)]
    · intro s _ hs
      exact Set.indicator_of_notMem (fun (h : ξv ω = s) => hs h.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc : ((((2 : ℝ≥0∞) ^ M)⁻¹ ^ B).toReal : ℂ) = ((2 : ℂ) ^ M)⁻¹ ^ B := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_pow]
    push_cast
    simp
  have hrhs : ∀ ω, F ω * ∏ b, (((2 : ℂ) ^ M)⁻¹ * ∑ s, H b s ω) =
      ∑ s : Fin B → Fin M → Bool, ((2 : ℂ) ^ M)⁻¹ ^ B * G s ω := by
    intro ω
    simp_rw [Finset.mul_sum]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hGdef, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  simp_rw [hpt, hrhs]
  rw [integral_finsetSum _ (fun s _ => (hGi s).indicator
      (show MeasurableSet[mΩ] {ω | ξv ω = s} from hξv (measurableSet_singleton s))),
    integral_finsetSum _ (fun s _ => (hGi s).const_mul _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_indicator_indep (mΩ := mΩ) hm₁ hξv.comap_le hind (hA s) (hGm s) (hGi s),
    hunif s, hc, integral_const_mul]

end CharFun

section FlipData
variable {n J B : ℕ}

/-- The sign vector of position `c`: `0` is the observed panel, `b+1` the `b`-th draw. -/
def flipSgn {m B : ℕ} (ξs : Fin B → Fin m → Bool) : Fin (B + 1) → Fin m → Bool :=
  Fin.cons (fun _ => false) ξs

/-- The stacked data vector `(1/d, g, Z^{(0)}, …, Z^{(B)})`. -/
noncomputable def flipVecData {m : ℕ} (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) (ξs : Fin B → Fin m → Bool) : EuclideanSpace ℝ (FlipIdx n J B) :=
  flipVec (fun p => (mdsD Nh y p.1 p.2)⁻¹) (fun p => mdsG fh Nh y p)
    (fun c p => mdsZ fh (signAct (flipSgn ξs c) y) p)

lemma inner_flipVec (e g : Fin n × Fin J → ℝ) (z : Fin (B + 1) → Fin n × Fin J → ℝ)
    (w : EuclideanSpace ℝ (FlipIdx n J B)) :
    ⟪flipVec e g z, w⟫ = ∑ p, e p * w (Sum.inl false, p) + ∑ p, g p * w (Sum.inl true, p) +
      ∑ c, ∑ p, z c p * w (Sum.inr c, p) := by
  rw [inner_euclidean_eq_sum, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [flipVec, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false]
  ring

@[fun_prop]
lemma measurable_flipSign : Measurable flipSign := measurable_of_countable _

lemma measurable_flipVecData {m : ℕ} :
    Measurable fun q : ((Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ))
      × (Fin B → Fin m → Bool) => flipVecData q.1.2.1 q.1.2.2 q.1.1 q.2 := by
  unfold flipVecData flipVec
  refine (WithLp.measurable_toLp _ _).comp (measurable_pi_iff.2 fun q => ?_)
  rcases q with ⟨a | c, r⟩
  · cases a
    · simp only [Sum.elim_inl, Bool.cond_false]
      unfold mdsD avgO; fun_prop
    · simp only [Sum.elim_inl, Bool.cond_true]
      unfold mdsG mdsD mdsC avgO; fun_prop
  · simp only [Sum.elim_inr]
    refine Fin.cases ?_ (fun b => ?_) c
    · simp only [flipSgn, Fin.cons_zero, signAct_false]
      unfold mdsZ mdsA avgO; fun_prop
    · simp only [flipSgn, Fin.cons_succ]
      unfold mdsZ mdsA signAct avgO; fun_prop

/-- `∫ exp(i⟪z, u⟫) dN(0, Σ) = exp(−u'Σu/2)`. -/
lemma integral_exp_gaussian {Sig : Matrix (Fin n × Fin J) (Fin n × Fin J) ℝ}
    (hpsd : Sig.PosSemidef) (u : Fin n × Fin J → ℝ) :
    ∫ z, Complex.exp (↑(∑ p, z p * u p) * Complex.I) ∂(multivariateGaussian 0 Sig) =
      ↑(Real.exp (-(u ⬝ᵥ Sig *ᵥ u) / 2)) := by
  have h := charFun_multivariateGaussian (μ := 0) hpsd (WithLp.toLp 2 u)
  rw [charFun_apply] at h
  simp only [inner_euclidean_eq_sum, inner_zero_right] at h
  rw [h, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The characteristic function of the limit `(ē, x, y_0, …, y_B)`, `x ~ μ_g`,
`y_c ~ N(0, Σ)` i.i.d. independent of `x`. -/
lemma charFun_flipLim {Sig : Matrix (Fin n × Fin J) (Fin n × Fin J) ℝ} (hpsd : Sig.PosSemidef)
    (μg : Measure (EuclideanSpace ℝ (Fin n × Fin J))) [IsProbabilityMeasure μg]
    (ebar : Fin n × Fin J → ℝ) (w : EuclideanSpace ℝ (FlipIdx n J B)) :
    charFun ((μg.prod (Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig)).map
        (flipLimMap ebar)) w =
      Complex.exp (↑(∑ p, ebar p * w (Sum.inl false, p)) * Complex.I) *
        (∫ x, Complex.exp (↑(∑ p, x p * w (Sum.inl true, p)) * Complex.I) ∂μg) *
        ∏ c : Fin (B + 1), (↑(Real.exp (-((fun p => w (Sum.inr c, p)) ⬝ᵥ
          Sig *ᵥ (fun p => w (Sum.inr c, p))) / 2)) : ℂ) := by
  rw [charFun_apply, integral_map (measurable_flipLimMap ebar).aemeasurable
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (FlipIdx n J B) =>
      Complex.exp (↑⟪v, w⟫ * Complex.I)).aestronglyMeasurable]
  let f : EuclideanSpace ℝ (Fin n × Fin J) → ℂ := fun x =>
    Complex.exp (↑(∑ q, ebar q * w (Sum.inl false, q)) * Complex.I) *
      Complex.exp (↑(∑ q, x q * w (Sum.inl true, q)) * Complex.I)
  let g : (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)) → ℂ := fun y =>
    ∏ c, Complex.exp (↑(∑ q, y c q * w (Sum.inr c, q)) * Complex.I)
  have hpt : ∀ p : EuclideanSpace ℝ (Fin n × Fin J) ×
      (Fin (B + 1) → EuclideanSpace ℝ (Fin n × Fin J)),
      Complex.exp (↑⟪flipLimMap ebar p, w⟫ * Complex.I) = f p.1 * g p.2 := by
    intro p
    simp only [f, g]
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [flipLimMap, inner_flipVec]
    push_cast
    simp only [add_mul, Finset.sum_mul]
  simp_rw [hpt]
  rw [integral_prod_mul f g]
  have hg : ∫ y, g y ∂(Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig) =
      ∏ c : Fin (B + 1), (↑(Real.exp (-((fun p => w (Sum.inr c, p)) ⬝ᵥ
          Sig *ᵥ (fun p => w (Sum.inr c, p))) / 2)) : ℂ) := by
    simp only [g]
    rw [integral_fintype_prod_eq_prod (fun c (z : EuclideanSpace ℝ (Fin n × Fin J)) =>
      Complex.exp (↑(∑ q, z q * w (Sum.inr c, q)) * Complex.I))]
    exact Finset.prod_congr rfl fun c _ => integral_exp_gaussian hpsd _
  rw [hg]
  simp only [f]
  rw [integral_const_mul]

lemma inner_flipVecData_eq {m : ℕ} (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) (ξs : Fin B → Fin m → Bool) (w : EuclideanSpace ℝ (FlipIdx n J B)) :
    ⟪flipVecData fh Nh y ξs, w⟫ = (∑ p, (mdsD Nh y p.1 p.2)⁻¹ * w (Sum.inl false, p) +
      ∑ p, mdsG fh Nh y p * w (Sum.inl true, p) + ∑ p, mdsZ fh y p * w (Sum.inr 0, p)) +
      ∑ b, ∑ p, mdsZ fh (signAct (ξs b) y) p * w (Sum.inr b.succ, p) := by
  rw [flipVecData, inner_flipVec, Fin.sum_univ_succ]
  simp only [flipSgn, Fin.cons_zero, Fin.cons_succ, signAct_false]
  ring

/-- Bridge: the probability that the uniform i.i.d. draws equal `s`. -/
lemma prob_draws_eq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (ξ : Fin B → Ω → Fin m → Bool)
    (hunif : ∀ (b : Fin B) (g : Fin m → Bool), P {ω | ξ b ω = g} = ((2 : ℝ≥0∞) ^ m)⁻¹)
    (hiid : iIndepFun ξ P) (s : Fin B → Fin m → Bool) :
    P {ω | (fun b => ξ b ω) = s} = ((2 : ℝ≥0∞) ^ m)⁻¹ ^ B := by
  have hs : {ω | (fun b => ξ b ω) = s} = ⋂ b ∈ (Finset.univ : Finset (Fin B)), ξ b ⁻¹' {s b} := by
    ext ω; simp [funext_iff]
  rw [hs, hiid.measure_inter_preimage_eq_mul Finset.univ (fun b _ => measurableSet_singleton _)]
  refine (Finset.prod_congr rfl (fun b _ => hunif b (s b))).trans ?_
  simp

lemma measurable_sum_invD {m : ℕ} (u : Fin n × Fin J → ℝ) :
    Measurable fun q : (Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ) =>
      ∑ p, (mdsD q.2.2 q.1 p.1 p.2)⁻¹ * u p := by
  unfold mdsD avgO; fun_prop

lemma measurable_sum_G {m : ℕ} (u : Fin n × Fin J → ℝ) :
    Measurable fun q : (Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ) =>
      ∑ p, mdsG q.2.1 q.2.2 q.1 p * u p := by
  unfold mdsG mdsD mdsC avgO; fun_prop

lemma measurable_sum_Z {m : ℕ} (u : Fin n × Fin J → ℝ) :
    Measurable fun q : (Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ) =>
      ∑ p, mdsZ q.2.1 q.1 p * u p := by
  unfold mdsZ mdsA avgO; fun_prop

lemma measurable_sum_Zflip {m : ℕ} (s : Fin m → Bool) (u : Fin n × Fin J → ℝ) :
    Measurable fun q : (Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ) =>
      ∑ p, mdsZ q.2.1 (signAct s q.1) p * u p := by
  unfold mdsZ mdsA signAct avgO; fun_prop

/-- The characteristic function of the stacked data vector given the draws are independent
uniform signs: the flipped sums contribute `∏_t cos(u'ψ_t/√m)`. -/
lemma charFun_flipVecData_eq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ}
    (Y : Ω → Fin m → Fin n → ℝ) (fh : Ω → Fin m → Fin n → Fin J → ℝ) (Nh : Ω → Fin n → Fin J → ℝ)
    (hYm : Measurable Y) (hfhm : Measurable fh) (hNhm : Measurable Nh)
    (ξ : Fin B → Ω → Fin m → Bool) (hξ : ∀ b, Measurable (ξ b))
    (hunif : ∀ (b : Fin B) (g : Fin m → Bool), P {ω | ξ b ω = g} = ((2 : ℝ≥0∞) ^ m)⁻¹)
    (hiid : iIndepFun ξ P)
    (hindep : Indep (MeasurableSpace.comap (fun ω b => ξ b ω) inferInstance)
      (MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap fh inferInstance
        ⊔ MeasurableSpace.comap Nh inferInstance) P)
    (w : EuclideanSpace ℝ (FlipIdx n J B)) :
    charFun (P.map fun ω => flipVecData (fh ω) (Nh ω) (Y ω) (fun b => ξ b ω)) w =
      ∫ ω, Complex.exp (↑(∑ p, (mdsD (Nh ω) (Y ω) p.1 p.2)⁻¹ * w (Sum.inl false, p) +
          ∑ p, mdsG (fh ω) (Nh ω) (Y ω) p * w (Sum.inl true, p) +
          ∑ p, mdsZ (fh ω) (Y ω) p * w (Sum.inr 0, p)) * Complex.I) *
        ∏ b : Fin B, (↑(∏ t, Real.cos (∑ p, w (Sum.inr b.succ, p) / Real.sqrt m *
          mdsPsi (fh ω) (Y ω) t p)) : ℂ) ∂P := by
  classical
  have hξv : Measurable fun ω (b : Fin B) => ξ b ω := measurable_pi_iff.2 fun b => hξ b
  have hV0 := (measurable_flipVecData (m := m) (n := n) (J := J) (B := B)).comp
    ((hYm.prodMk (hfhm.prodMk hNhm)).prodMk hξv)
  have hV : Measurable fun ω => flipVecData (fh ω) (Nh ω) (Y ω) (fun b => ξ b ω) := hV0
  rw [charFun_apply, integral_map hV.aemeasurable
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (FlipIdx n J B) =>
      Complex.exp (↑⟪v, w⟫ * Complex.I)).aestronglyMeasurable]
  have hm₁ : MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap fh inferInstance
      ⊔ MeasurableSpace.comap Nh inferInstance ≤ mΩ :=
    sup_le (sup_le hYm.comap_le hfhm.comap_le) hNhm.comap_le
  have hD : Measurable[MeasurableSpace.comap Y inferInstance ⊔
      MeasurableSpace.comap fh inferInstance ⊔ MeasurableSpace.comap Nh inferInstance]
      (fun ω => (Y ω, fh ω, Nh ω)) :=
    ((comap_measurable Y).mono (le_sup_left.trans le_sup_left) le_rfl).prodMk
      (((comap_measurable fh).mono (le_sup_right.trans le_sup_left) le_rfl).prodMk
        ((comap_measurable Nh).mono le_sup_right le_rfl))
  let ΦF : (Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ) → ℝ :=
    fun q => ∑ p, (mdsD q.2.2 q.1 p.1 p.2)⁻¹ * w (Sum.inl false, p) +
      ∑ p, mdsG q.2.1 q.2.2 q.1 p * w (Sum.inl true, p) + ∑ p, mdsZ q.2.1 q.1 p * w (Sum.inr 0, p)
  let ΦH : Fin B → (Fin m → Bool) →
      (Fin m → Fin n → ℝ) × (Fin m → Fin n → Fin J → ℝ) × (Fin n → Fin J → ℝ) → ℝ :=
    fun b s q => ∑ p, mdsZ q.2.1 (signAct s q.1) p * w (Sum.inr b.succ, p)
  have hΦF : Measurable ΦF := by
    have h := ((measurable_sum_invD (m := m) (fun p => w (Sum.inl false, p))).add
      (measurable_sum_G (m := m) (fun p => w (Sum.inl true, p)))).add
      (measurable_sum_Z (m := m) (fun p => w (Sum.inr 0, p)))
    exact h
  have hΦH : ∀ b s, Measurable (ΦH b s) := fun b s => by
    have h := measurable_sum_Zflip (m := m) s (fun p => w (Sum.inr b.succ, p))
    exact h
  let F : Ω → ℂ := fun ω => Complex.exp (↑(ΦF (Y ω, fh ω, Nh ω)) * Complex.I)
  let H : Fin B → (Fin m → Bool) → Ω → ℂ := fun b s ω =>
    Complex.exp (↑(ΦH b s (Y ω, fh ω, Nh ω)) * Complex.I)
  have hF : StronglyMeasurable[MeasurableSpace.comap Y inferInstance ⊔
      MeasurableSpace.comap fh inferInstance ⊔ MeasurableSpace.comap Nh inferInstance] F := by
    have h0 := (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (hΦF.comp hD)).mul_const
      Complex.I)).stronglyMeasurable
    exact h0
  have hH : ∀ b s, StronglyMeasurable[MeasurableSpace.comap Y inferInstance ⊔
      MeasurableSpace.comap fh inferInstance ⊔ MeasurableSpace.comap Nh inferInstance] (H b s) :=
    fun b s => by
      have h0 := (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        ((hΦH b s).comp hD)).mul_const Complex.I)).stronglyMeasurable
      exact h0
  have hnorm : ∀ r : ℝ, ‖Complex.exp (↑r * Complex.I)‖ ≤ 1 := fun r =>
    (Complex.norm_exp_ofReal_mul_I r).le
  have hpt : ∀ ω, Complex.exp (↑⟪flipVecData (fh ω) (Nh ω) (Y ω) (fun b => ξ b ω), w⟫ *
      Complex.I) = F ω * ∏ b, H b (ξ b ω) ω := by
    intro ω
    simp only [F, H, ΦF, ΦH]
    rw [inner_flipVecData_eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  simp_rw [hpt]
  rw [integral_prod_flip _ hm₁ (fun ω b => ξ b ω) hξv hindep.symm
    (prob_draws_eq ξ hunif hiid) F H hF hH (fun ω => hnorm _) (fun b s ω => hnorm _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [F, H, ΦF, ΦH]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  simp_rw [sum_mdsZ_mul_eq]
  exact avg_exp_flip_eq_prod_cos _

end FlipData

lemma flip_card_iff {m n J B : ℕ} (fh : Fin m → Fin n → Fin J → ℝ) (Nh : Fin n → Fin J → ℝ)
    (y : Fin m → Fin n → ℝ) (ξs : Fin B → Fin m → Bool) (K : ℕ) :
    1 + (Finset.univ.filter fun b : Fin B =>
        pooledStat fh Nh y ≤ pooledStat fh Nh (signAct (ξs b) y)).card ≤ K ↔
      flipVecData fh Nh y ξs ∈ flipSet K := by
  have hcard : (Finset.univ.filter fun c => flipT (flipVecData fh Nh y ξs) 0 ≤
      flipT (flipVecData fh Nh y ξs) c).card = 1 + (Finset.univ.filter fun b : Fin B =>
        pooledStat fh Nh y ≤ pooledStat fh Nh (signAct (ξs b) y)).card := by
    rw [Fin.card_filter_univ_succ']
    simp only [le_refl, ite_true]
    congr 1
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := pooledStat_le_iff fh Nh y (flipSgn ξs 0) (flipSgn ξs b.succ)
    have e0 : pooledStat fh Nh (signAct (flipSgn ξs 0) y) = pooledStat fh Nh y := by
      simp only [flipSgn, Fin.cons_zero, signAct_false]
    have es : flipSgn ξs b.succ = ξs b := Fin.cons_succ _ _ _
    rw [← e0, ← es]
    exact h.symm
  show _ ↔ (Finset.univ.filter fun c => flipT (flipVecData fh Nh y ξs) 0 ≤
      flipT (flipVecData fh Nh y ξs) c).card ≤ K
  rw [hcard]

/-- Step 3 of the proof outline: the characteristic function of the stacked data vector
converges to that of `(ē, g_∞, G_0, …, G_B)`. -/
theorem flip_charFun_tendsto {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n J B : ℕ} (m : ℕ → ℕ) (F : ℕ → ℕ → MeasurableSpace Ω)
    (hF_le : ∀ k t, F k t ≤ mΩ) (hF_mono : ∀ k t, F k t ≤ F k (t + 1))
    (Y : (k : ℕ) → Ω → Fin (m k) → Fin n → ℝ)
    (fh : (k : ℕ) → Ω → Fin (m k) → Fin n → Fin J → ℝ)
    (Nh : ℕ → Ω → Fin n → Fin J → ℝ) (hNh : ∀ k, Measurable (Nh k))
    (hYm : ∀ k, Measurable (Y k)) (hfhm : ∀ k, Measurable (fh k))
    (hψ : ∀ k (t : Fin (m k)) (p : Fin n × Fin J),
      Measurable[F k ((t : ℕ) + 1)] (fun ω => mdsPsi (fh k ω) (Y k ω) t p))
    (hpsi : ∀ k (t : Fin (m k)),
      Integrable (fun ω => ∑ p, mdsPsi (fh k ω) (Y k ω) t p ^ 2) P)
    (Sig : Matrix (Fin n × Fin J) (Fin n × Fin J) ℝ) (hpsd : Sig.PosSemidef)
    (hcov : ∀ p q, LittleOP P (fun k ω =>
      avgO (fun t : Fin (m k) =>
        (P[fun ω' => mdsPsi (fh k ω') (Y k ω') t p * mdsPsi (fh k ω') (Y k ω') t q
          | F k t]) ω) - Sig p q))
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun k ω =>
      avgO (fun t : Fin (m k) =>
        (P[fun ω' => if ε * Real.sqrt (m k : ℝ)
              < Real.sqrt (∑ p, mdsPsi (fh k ω') (Y k ω') t p ^ 2)
            then ∑ p, mdsPsi (fh k ω') (Y k ω') t p ^ 2 else 0
          | F k t]) ω)))
    (dbar : Fin n → Fin J → ℝ) (hdbar : ∀ i j, 0 < dbar i j)
    (hd : ∀ i j, LittleOP P (fun k ω => mdsD (Nh k ω) (Y k ω) i j - dbar i j))
    (μg : Measure (EuclideanSpace ℝ (Fin n × Fin J))) [IsProbabilityMeasure μg]
    (hgZ : TendstoInDistribution
      (fun k ω => (mdsG (fh k ω) (Nh k ω) (Y k ω), mdsZ (fh k ω) (Y k ω))) atTop id
      (fun _ => P) (μg.prod (multivariateGaussian 0 Sig)))
    (w : EuclideanSpace ℝ (FlipIdx n J B)) :
    Tendsto (fun k => ∫ ω, Complex.exp (↑(∑ p, (mdsD (Nh k ω) (Y k ω) p.1 p.2)⁻¹ *
          w (Sum.inl false, p) +
          ∑ p, mdsG (fh k ω) (Nh k ω) (Y k ω) p * w (Sum.inl true, p) +
          ∑ p, mdsZ (fh k ω) (Y k ω) p * w (Sum.inr 0, p)) * Complex.I) *
        ∏ b : Fin B, (↑(∏ t, Real.cos (∑ p, w (Sum.inr b.succ, p) / Real.sqrt (m k) *
          mdsPsi (fh k ω) (Y k ω) t p)) : ℂ) ∂P) atTop
      (𝓝 (Complex.exp (↑(∑ p, (dbar p.1 p.2)⁻¹ * w (Sum.inl false, p)) * Complex.I) *
        (∫ x, Complex.exp (↑(∑ p, x p * w (Sum.inl true, p)) * Complex.I) ∂μg) *
        ∏ c : Fin (B + 1), (↑(Real.exp (-((fun p => w (Sum.inr c, p)) ⬝ᵥ
          Sig *ᵥ (fun p => w (Sum.inr c, p))) / 2)) : ℂ))) := by
  classical
  have hψg : ∀ k t p, Measurable fun ω => mdsPsi (fh k ω) (Y k ω) t p := fun k t p =>
    (hψ k t p).mono (hF_le _ _) le_rfl
  have hD : ∀ k, Measurable fun ω => (Y k ω, fh k ω, Nh k ω) := fun k =>
    (hYm k).prodMk ((hfhm k).prodMk (hNh k))
  let aE : ℕ → Ω → ℝ := fun k ω => ∑ p, (mdsD (Nh k ω) (Y k ω) p.1 p.2)⁻¹ * w (Sum.inl false, p)
  let aGZ : ℕ → Ω → ℝ := fun k ω => ∑ p, mdsG (fh k ω) (Nh k ω) (Y k ω) p * w (Sum.inl true, p) +
    ∑ p, mdsZ (fh k ω) (Y k ω) p * w (Sum.inr 0, p)
  let AE : ℝ := ∑ p, (dbar p.1 p.2)⁻¹ * w (Sum.inl false, p)
  let C : ℕ → Fin B → Ω → ℝ := fun k b ω => ∏ t, Real.cos (∑ p, w (Sum.inr b.succ, p) /
    Real.sqrt (m k) * mdsPsi (fh k ω) (Y k ω) t p)
  let r : Fin (B + 1) → ℝ := fun c => Real.exp (-((fun p => w (Sum.inr c, p)) ⬝ᵥ
    Sig *ᵥ (fun p => w (Sum.inr c, p))) / 2)
  let Φg : ℂ := ∫ x, Complex.exp (↑(∑ p, x p * w (Sum.inl true, p)) * Complex.I) ∂μg
  let Fk : ℕ → Ω → ℂ := fun k ω => Complex.exp (↑(aE k ω) * Complex.I) *
    Complex.exp (↑(aGZ k ω) * Complex.I)
  have hgoal : ∀ k ω, Complex.exp (↑(∑ p, (mdsD (Nh k ω) (Y k ω) p.1 p.2)⁻¹ *
          w (Sum.inl false, p) +
          ∑ p, mdsG (fh k ω) (Nh k ω) (Y k ω) p * w (Sum.inl true, p) +
          ∑ p, mdsZ (fh k ω) (Y k ω) p * w (Sum.inr 0, p)) * Complex.I) = Fk k ω := by
    intro k ω
    simp only [Fk, aE, aGZ]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnorm1 : ∀ x : ℝ, ‖Complex.exp (↑x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have haE : ∀ k, Measurable (aE k) := fun k => by
    have h0 := (measurable_sum_invD (m := m k) (fun p => w (Sum.inl false, p))).comp (hD k)
    exact h0
  have haGZ : ∀ k, Measurable (aGZ k) := fun k => by
    have h0 := ((measurable_sum_G (m := m k) (fun p => w (Sum.inl true, p))).add
      (measurable_sum_Z (m := m k) (fun p => w (Sum.inr 0, p)))).comp (hD k)
    exact h0
  have hexpm : ∀ f : Ω → ℝ, Measurable f → Measurable fun ω => Complex.exp (↑(f ω) * Complex.I) :=
    fun f hf => by
      have h0 := Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hf).mul_const Complex.I)
      exact h0
  have hCm : ∀ k b, Measurable (C k b) := fun k b => by
    have h0 := Finset.measurable_prod (Finset.univ : Finset (Fin (m k))) fun t _ =>
      Real.measurable_cos.comp (Finset.measurable_sum (Finset.univ : Finset (Fin n × Fin J))
        fun p _ => (hψg k t p).const_mul (w (Sum.inr b.succ, p) / Real.sqrt (m k)))
    exact h0
  have hCle : ∀ k b ω, |C k b ω| ≤ 1 := fun k b ω => by
    simp only [C, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun t _ => abs_nonneg _) fun t _ => Real.abs_cos_le_one _
  have hr0 : ∀ c, 0 < r c := fun c => Real.exp_pos _
  have hr1 : ∀ c, r c ≤ 1 := fun c => by
    refine Real.exp_le_one_iff.2 ?_
    have := hpsd.dotProduct_mulVec_nonneg (fun p => w (Sum.inr c, p))
    rw [star_trivial] at this
    linarith
  have hint : ∀ (f : Ω → ℂ) (c : ℝ), Measurable f → (∀ ω, ‖f ω‖ ≤ c) → Integrable f P :=
    fun f c hf hb => Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ hb)
  -- (T1a) the joint limit `(g, Z) →_d μ_g ⊗ N(0, Σ)`
  have hT1a : Tendsto (fun k => ∫ ω, Complex.exp (↑(aGZ k ω) * Complex.I) ∂P) atTop
      (𝓝 (Φg * ↑(r 0))) := by
    let φ : EuclideanSpace ℝ (Fin n × Fin J) × EuclideanSpace ℝ (Fin n × Fin J) → ℂ := fun z =>
      Complex.exp (↑(∑ p, z.1 p * w (Sum.inl true, p) + ∑ p, z.2 p * w (Sum.inr 0, p)) *
        Complex.I)
    have hφ : Continuous φ := by simp only [φ]; fun_prop
    let f : EuclideanSpace ℝ (Fin n × Fin J) × EuclideanSpace ℝ (Fin n × Fin J) →ᵇ ℂ :=
      BoundedContinuousFunction.mkOfBound ⟨φ, hφ⟩ 2 (fun a b => by
        refine (dist_le_norm_add_norm _ _).trans ?_
        simp only [ContinuousMap.coe_mk, φ, hnorm1]
        norm_num)
    have hf : ∀ z, f z = φ z := fun z => rfl
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ
      hgZ.forall_aemeasurable hgZ.aemeasurable_limit).1 hgZ f
    simp only [hf, id] at h
    have hlim : ∫ z, φ z ∂(μg.prod (multivariateGaussian 0 Sig)) = Φg * ↑(r 0) := by
      let f1 : EuclideanSpace ℝ (Fin n × Fin J) → ℂ := fun x =>
        Complex.exp (↑(∑ p, x p * w (Sum.inl true, p)) * Complex.I)
      let f2 : EuclideanSpace ℝ (Fin n × Fin J) → ℂ := fun y =>
        Complex.exp (↑(∑ p, y p * w (Sum.inr 0, p)) * Complex.I)
      have e : ∀ z : EuclideanSpace ℝ (Fin n × Fin J) × EuclideanSpace ℝ (Fin n × Fin J),
          φ z = f1 z.1 * f2 z.2 := fun z => by
        simp only [φ, f1, f2]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [integral_congr_ae (ae_of_all _ e), integral_prod_mul f1 f2]
      simp only [f1, f2, Φg, r]
      rw [integral_exp_gaussian hpsd]
    rw [hlim] at h
    exact h
  -- (T1b) `1/d →_p 1/d̄`
  have hT1b : Tendsto (fun k => ∫ ω, ‖Complex.exp (↑(aE k ω) * Complex.I) -
      Complex.exp (↑AE * Complex.I)‖ ∂P) atTop (𝓝 0) := by
    have hop : LittleOP P (fun k ω => ∑ p, w (Sum.inl false, p) *
        ((mdsD (Nh k ω) (Y k ω) p.1 p.2)⁻¹ - (dbar p.1 p.2)⁻¹)) :=
      LittleOP.finset_sum _ fun p _ =>
        (LittleOP.inv_sub (hdbar p.1 p.2) (hd p.1 p.2)).const_mul _
    refine tendsto_integral_of_littleOP (C := 2)
      (fun k => ((hexpm _ (haE k)).sub measurable_const).norm) (fun k ω => norm_nonneg _)
      (fun k ω => (norm_sub_le _ _).trans (by rw [hnorm1, hnorm1]; norm_num)) (by norm_num)
      (hop.of_abs_le fun k ω => ?_)
    rw [abs_norm]
    refine (norm_exp_mul_I_sub_exp_mul_I_le _ _).trans ((min_le_right _ _).trans (le_of_eq ?_))
    congr 1
    simp only [aE, AE]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  -- (T1)
  have hT1 : Tendsto (fun k => ∫ ω, Fk k ω ∂P) atTop
      (𝓝 (Complex.exp (↑AE * Complex.I) * (Φg * ↑(r 0)))) := by
    have hsplit : ∀ k, ∫ ω, Fk k ω ∂P = Complex.exp (↑AE * Complex.I) *
        ∫ ω, Complex.exp (↑(aGZ k ω) * Complex.I) ∂P +
        ∫ ω, (Complex.exp (↑(aE k ω) * Complex.I) - Complex.exp (↑AE * Complex.I)) *
          Complex.exp (↑(aGZ k ω) * Complex.I) ∂P := by
      intro k
      rw [← integral_const_mul, ← integral_add]
      · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [Fk]
        ring
      · exact (hint _ 1 (hexpm _ (haGZ k)) fun ω => (hnorm1 _).le).const_mul _
      · refine hint _ 2 (((hexpm _ (haE k)).sub measurable_const).mul (hexpm _ (haGZ k)))
          fun ω => ?_
        rw [norm_mul, hnorm1, mul_one]
        exact (norm_exp_mul_I_sub_exp_mul_I_le _ _).trans (min_le_left _ _)
    simp_rw [hsplit]
    rw [show 𝓝 (Complex.exp (↑AE * Complex.I) * (Φg * ↑(r 0))) =
      𝓝 (Complex.exp (↑AE * Complex.I) * (Φg * ↑(r 0)) + 0) by rw [add_zero]]
    refine (hT1a.const_mul _).add (squeeze_zero_norm (fun k => ?_) hT1b)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [norm_mul, hnorm1, mul_one]
  -- (T2) the flipped sums: `∏ cos → exp(−u'Σu/2)`
  have hT2 : Tendsto (fun k => ∫ ω, Fk k ω * (∏ b, (↑(C k b ω) : ℂ) -
      ∏ b : Fin B, (↑(r b.succ) : ℂ)) ∂P) atTop (𝓝 0) := by
    have hb : ∀ b : Fin B, Tendsto (fun k => ∫ ω, |C k b ω - r b.succ| ∂P) atTop (𝓝 0) := by
      intro b
      have hop := cos_prod_littleOP F hF_le hF_mono
        (fun k ω t p => mdsPsi (fh k ω) (Y k ω) t p) hψ hpsi Sig hcov hlind
        (fun p => w (Sum.inr b.succ, p))
      refine tendsto_integral_of_littleOP (C := 2) (fun k => ((hCm k b).sub measurable_const).abs)
        (fun k ω => abs_nonneg _) (fun k ω => ?_) (by norm_num)
        (hop.of_abs_le fun k ω => by rw [abs_abs]; exact le_rfl)
      have h1 := hCle k b ω
      have h2 := hr0 b.succ
      have h3 := hr1 b.succ
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin B)) fun b _ => hb b
    rw [Finset.sum_const_zero] at hsum
    refine squeeze_zero_norm (fun k => ?_) hsum
    have hbi : ∀ b, Integrable (fun ω => |C k b ω - r b.succ|) P := fun b =>
      Integrable.of_bound ((hCm k b).sub measurable_const).abs.aestronglyMeasurable 2
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_abs]
          have h1 := hCle k b ω
          have h2 := hr0 b.succ
          have h3 := hr1 b.succ
          rw [abs_le] at h1 ⊢
          constructor <;> linarith)
    rw [← integral_finsetSum _ fun b _ => hbi b]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun ω => norm_nonneg _) (integrable_finsetSum _ fun b _ => hbi b)
      (ae_of_all _ fun ω => ?_))
    simp only [Fk, norm_mul, hnorm1, one_mul]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_prod_sub_prod_le Finset.univ _ _ (fun b _ => hCle k b ω)
      (fun b _ => by rw [abs_of_pos (hr0 _)]; exact hr1 _)
  -- combine
  have hcomb : ∀ k, ∫ ω, Fk k ω * ∏ b, (↑(C k b ω) : ℂ) ∂P =
      ∫ ω, Fk k ω * (∏ b, (↑(C k b ω) : ℂ) - ∏ b : Fin B, (↑(r b.succ) : ℂ)) ∂P +
        (∏ b : Fin B, (↑(r b.succ) : ℂ)) * ∫ ω, Fk k ω ∂P := by
    intro k
    have hFm : Measurable (Fk k) := (hexpm _ (haE k)).mul (hexpm _ (haGZ k))
    have hFb : ∀ ω, ‖Fk k ω‖ ≤ 1 := fun ω =>
      le_of_eq (by simp only [Fk, norm_mul, hnorm1, mul_one])
    have hPm : Measurable fun ω => ∏ b, (↑(C k b ω) : ℂ) :=
      Finset.measurable_prod _ fun b _ => Complex.measurable_ofReal.comp (hCm k b)
    have hPb : ∀ ω, ‖∏ b, (↑(C k b ω) : ℂ)‖ ≤ 1 := fun ω => by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun b _ => norm_nonneg _) fun b _ => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hCle k b ω
    have hcb : ‖∏ b : Fin B, (↑(r b.succ) : ℂ)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun b _ => norm_nonneg _) fun b _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 _)]; exact hr1 _
    rw [← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      ring
    · refine hint _ 2 (hFm.mul (hPm.sub measurable_const)) fun ω => ?_
      rw [norm_mul]
      calc ‖Fk k ω‖ * ‖∏ b, (↑(C k b ω) : ℂ) - ∏ b : Fin B, (↑(r b.succ) : ℂ)‖ ≤ 1 * 2 :=
            mul_le_mul (hFb ω) ((norm_sub_le _ _).trans (by linarith [hPb ω, hcb])) (norm_nonneg _)
              zero_le_one
        _ = 2 := one_mul 2
    · exact (hint _ 1 hFm hFb).const_mul _
  have hlimit : Tendsto (fun k => ∫ ω, Fk k ω * ∏ b, (↑(C k b ω) : ℂ) ∂P) atTop
      (𝓝 (0 + (∏ b : Fin B, (↑(r b.succ) : ℂ)) *
        (Complex.exp (↑AE * Complex.I) * (Φg * ↑(r 0))))) := by
    simp_rw [hcomb]
    exact hT2.add (hT1.const_mul _)
  have hval : (0 : ℂ) + (∏ b : Fin B, (↑(r b.succ) : ℂ)) *
      (Complex.exp (↑AE * Complex.I) * (Φg * ↑(r 0))) =
      Complex.exp (↑AE * Complex.I) * Φg * ∏ c : Fin (B + 1), (↑(r c) : ℂ) := by
    rw [Fin.prod_univ_succ]; ring
  rw [hval] at hlimit
  refine hlimit.congr fun k => integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [hgoal k ω]

/-- Proposition C.2. Let `n, J, B` be fixed, with `n, J ≥ 1`. Hypotheses:
* (i) `f̂_{ij,t}` is `ℱ_t`-measurable, `y_{i,t+1}` is `ℱ_{t+1}`-measurable and `E‖ψ_{t+1}‖² < ∞`;
* (ii) `Σ` nonsingular, `E_OOS[E[ψψ' | ℱ_t]] →_p Σ` entrywise, and the conditional Lindeberg
  condition `E_OOS[E[‖ψ‖² 1{‖ψ‖ > ε√m} | ℱ_t]] →_p 0` for every `ε > 0`;
* (iii) `d_ij →_p d̄_ij > 0` (non-random) and `(g, Z) →_d μ_g ⊗ N(0, Σ)`;
* the `B` sign vectors are i.i.d. uniform on `{±1}^m` and independent of `(Y, f̂, N̂)`.
Conclusion: for every `α ∈ [0, 1]`, `P(p ≤ α) → ⌊α(B+1)⌋/(B+1)`, and
`⌊α(B+1)⌋/(B+1) ≤ α`.

The paper's `m = T_OOS → ∞` is not assumed; the proof does not use it. As in the paper, the
martingale-difference null `E[y_{i,t+1} | ℱ_t] = 0` is not a hypothesis. -/
theorem paper_prop_flip_mds {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n J B : ℕ} (hn : 0 < n) (hJ : 0 < J)
    (m : ℕ → ℕ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF_le : ∀ k t, F k t ≤ mΩ)
    (hF_mono : ∀ k t, F k t ≤ F k (t + 1))
    (Y : (k : ℕ) → Ω → Fin (m k) → Fin n → ℝ)
    (fh : (k : ℕ) → Ω → Fin (m k) → Fin n → Fin J → ℝ)
    (Nh : ℕ → Ω → Fin n → Fin J → ℝ) (hNh : ∀ k, Measurable (Nh k))
    -- (i)
    (hfh : ∀ k (t : Fin (m k)) i j, Measurable[F k t] (fun ω => fh k ω t i j))
    (hY : ∀ k (t : Fin (m k)) i, Measurable[F k ((t : ℕ) + 1)] (fun ω => Y k ω t i))
    (hpsi : ∀ k (t : Fin (m k)),
      Integrable (fun ω => ∑ p, mdsPsi (fh k ω) (Y k ω) t p ^ 2) P)
    -- (ii)
    (Sig : Matrix (Fin n × Fin J) (Fin n × Fin J) ℝ) (hSig : Sig.det ≠ 0)
    (hcov : ∀ p q, LittleOP P (fun k ω =>
      avgO (fun t : Fin (m k) =>
        (P[fun ω' => mdsPsi (fh k ω') (Y k ω') t p * mdsPsi (fh k ω') (Y k ω') t q
          | F k t]) ω) - Sig p q))
    (hlind : ∀ ε : ℝ, 0 < ε → LittleOP P (fun k ω =>
      avgO (fun t : Fin (m k) =>
        (P[fun ω' => if ε * Real.sqrt (m k : ℝ)
              < Real.sqrt (∑ p, mdsPsi (fh k ω') (Y k ω') t p ^ 2)
            then ∑ p, mdsPsi (fh k ω') (Y k ω') t p ^ 2 else 0
          | F k t]) ω)))
    -- (iii)
    (dbar : Fin n → Fin J → ℝ) (hdbar : ∀ i j, 0 < dbar i j)
    (hd : ∀ i j, LittleOP P (fun k ω => mdsD (Nh k ω) (Y k ω) i j - dbar i j))
    (μg : Measure (EuclideanSpace ℝ (Fin n × Fin J))) [IsProbabilityMeasure μg]
    (hgZ : TendstoInDistribution
      (fun k ω => (mdsG (fh k ω) (Nh k ω) (Y k ω), mdsZ (fh k ω) (Y k ω))) atTop id
      (fun _ => P) (μg.prod (multivariateGaussian 0 Sig)))
    -- the sign draws: i.i.d. uniform, independent of `(Y, f̂, N̂)`
    (ξ : (k : ℕ) → Fin B → Ω → Fin (m k) → Bool) (hξ : ∀ k b, Measurable (ξ k b))
    (hunif : ∀ k (b : Fin B) (g : Fin (m k) → Bool),
      P {ω | ξ k b ω = g} = ((2 : ℝ≥0∞) ^ m k)⁻¹)
    (hiid : ∀ k, iIndepFun (ξ k) P)
    (hindep : ∀ k, Indep (MeasurableSpace.comap (fun ω b => ξ k b ω) inferInstance)
      (MeasurableSpace.comap (Y k) inferInstance ⊔ MeasurableSpace.comap (fh k) inferInstance
        ⊔ MeasurableSpace.comap (Nh k) inferInstance) P) :
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      Tendsto (fun k => P {ω |
          flipPValue (fun y ω => pooledStat (fh k ω) (Nh k ω) y) (Y k) (ξ k) ω ≤ α}) atTop
        (𝓝 (ENNReal.ofReal ((⌊α * ((B : ℝ) + 1)⌋ : ℝ) / ((B : ℝ) + 1)))) ∧
      (⌊α * ((B : ℝ) + 1)⌋ : ℝ) / ((B : ℝ) + 1) ≤ α := by
  intro α hα0 hα1
  classical
  have hB : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  refine ⟨?_, (div_le_iff₀ hB).2 (Int.floor_le _)⟩
  rw [← natCast_floor_eq_intCast_floor (by positivity : 0 ≤ α * ((B : ℝ) + 1))]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊α * ((B : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
  rw [← hK]
  have hKB : K ≤ B + 1 := by
    rw [hK]; exact Nat.floor_le_of_le (by push_cast; nlinarith [mul_le_mul_of_nonneg_right hα1 hB.le])
  -- (i): measurability of `ψ`, and `Σ ⪰ 0` from (ii)
  have hψ : ∀ k (t : Fin (m k)) (p : Fin n × Fin J), Measurable[F k ((t : ℕ) + 1)]
      (fun ω => mdsPsi (fh k ω) (Y k ω) t p) := fun k t p =>
    (hY k t p.1).mul ((hfh k t p.1 p.2).mono (hF_mono k t) le_rfl)
  have hpsd : Sig.PosSemidef :=
    sig_posSemidef F hF_le hF_mono (fun k ω t p => mdsPsi (fh k ω) (Y k ω) t p) hψ hpsi Sig
      hcov hlind
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun i => (hY k t i).mono (hF_le _ _) le_rfl
  have hfhm : ∀ k, Measurable (fh k) := fun k =>
    measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      (hfh k t i j).mono (hF_le _ _) le_rfl
  have hξv : ∀ k, Measurable fun ω (b : Fin B) => ξ k b ω := fun k =>
    measurable_pi_iff.2 fun b => hξ k b
  have hV : ∀ k, Measurable fun ω => flipVecData (fh k ω) (Nh k ω) (Y k ω) (fun b => ξ k b ω) := by
    intro k
    have h0 := (measurable_flipVecData (m := m k) (n := n) (J := J) (B := B)).comp
      (((hYm k).prodMk ((hfhm k).prodMk (hNh k))).prodMk (hξv k))
    exact h0
  have hebar : ∀ p : Fin n × Fin J, (fun p : Fin n × Fin J => (dbar p.1 p.2)⁻¹) p ≠ 0 :=
    fun p => inv_ne_zero (hdbar p.1 p.2).ne'
  -- Step 3: joint convergence of `(1/d, g, Z^{(0)}, …, Z^{(B)})` (Lévy continuity)
  have hconv : TendstoInDistribution
      (fun k ω => flipVecData (fh k ω) (Nh k ω) (Y k ω) (fun b => ξ k b ω)) atTop
      (flipLimMap (fun p : Fin n × Fin J => (dbar p.1 p.2)⁻¹)) (fun _ => P)
      (μg.prod (Measure.pi fun _ : Fin (B + 1) => multivariateGaussian 0 Sig)) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun k => (hV k).aemeasurable)
      (measurable_flipLimMap _).aemeasurable fun w => ?_
    rw [charFun_flipLim hpsd μg _ w]
    refine Tendsto.congr (fun k => (charFun_flipVecData_eq (Y k) (fh k) (Nh k) (hYm k) (hfhm k)
      (hNh k) (ξ k) (hξ k) (hunif k) (hiid k) (hindep k) w).symm) ?_
    exact flip_charFun_tendsto m F hF_le hF_mono Y fh Nh hNh hYm hfhm hψ hpsi Sig hpsd hcov hlind
      dbar hdbar hd μg hgZ w
  -- Step 4: no ties in the limit, exchangeability, portmanteau
  obtain ⟨hlimS, hlimF⟩ := limit_flipSet μg hn hJ hSig hpsd hebar hKB
  have hS : MeasurableSet (flipSet (n := n) (J := J) (B := B) K) :=
    measurableSet_rank (fun v c => flipT v c) (continuous_flipT hJ) 0 K
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv.tendsto
    (E := flipSet K) (by rw [Measure.coe_toProbabilityMeasure]; exact hlimF)
  simp only [Measure.coe_toProbabilityMeasure] at hport
  rw [hlimS] at hport
  have hev : ∀ k, P {ω | flipPValue (fun y ω => pooledStat (fh k ω) (Nh k ω) y) (Y k) (ξ k) ω
      ≤ α} = (P.map fun ω => flipVecData (fh k ω) (Nh k ω) (Y k ω) (fun b => ξ k b ω))
        (flipSet K) := by
    intro k
    rw [Measure.map_apply (hV k) hS]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [flipPValue_eq_flipPValueAt, flipPValueAt_le_iff _ _ _ _ hα0, ← hK]
    exact flip_card_iff (fh k ω) (Nh k ω) (Y k ω) (fun b => ξ k b ω) K
  simp_rw [hev]
  have hofReal : ENNReal.ofReal ((K : ℝ) / ((B : ℝ) + 1)) = (K : ℝ≥0∞) / ((B : ℝ≥0∞) + 1) := by
    rw [ENNReal.ofReal_div_of_pos hB, ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hofReal]
  exact hport

end LimitsToLearning
