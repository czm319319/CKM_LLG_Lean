import Mathlib

/-!
# Asymptotic notation in probability

`o_p`, `O_p` (also relative to a random scale), `liminf` in probability, boundedness away from
zero in probability, the uniform-in-`J` order `O_p^u` used for Theorem G.3, and their calculus.

One probability space `(Ω, P)` carries every experiment. A sequence of experiments is indexed by
`n : ℕ`; a random quantity is a function `ℕ → Ω → ℝ`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `X n = o_p(1)`. -/
def LittleOP (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω|}) atTop (𝓝 0)

/-- `X n = O_p(1)`. -/
def BigOP (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, P {ω | M < |X n ω|} ≤ ENNReal.ofReal ε

/-- `X n = o_p(R n)` for a random scale `R ≥ 0`, without division. -/
def LittleOPScale (P : Measure Ω) (X R : ℕ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ * R n ω < |X n ω|}) atTop (𝓝 0)

/-- `X n = O_p(R n)` for a random scale `R ≥ 0`, without division. -/
def BigOPScale (P : Measure Ω) (X R : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, P {ω | M * R n ω < |X n ω|} ≤ ENNReal.ofReal ε

/-- `liminf X ≥ Y in probability` (footnote to Theorem 1). Also used for
"`X ≥ Y − o_p(1)`". -/
def LiminfGeInProb (P : Measure Ω) (X Y : ℕ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | X n ω < Y n ω - δ}) atTop (𝓝 0)

/-- Bounded away from zero in probability (as in Assumption 11). -/
def AwayFromZeroInProb (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => P {ω | X n ω < c}) atTop (𝓝 0)

/-- A deterministic sequence is `O(1)`. -/
def BigO1 (a : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ C

section Lemmas
variable {P : Measure Ω} {X Y R : ℕ → Ω → ℝ}

/-- A sequence in `[0, ∞]` dominated by a null sequence is null. -/
private lemma tendsto_zero_of_le {f g : ℕ → ENNReal} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n, f n ≤ g n) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) h

/-- A null sequence in `[0, ∞]` is eventually below any positive real level. -/
lemma eventually_le_ofReal_of_tendsto_zero {f : ℕ → ENNReal} (hf : Tendsto f atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal r :=
  (hf.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hr))).mono fun _ h => h.le

/-- A sequence in `[0, ∞]` that is eventually below every positive real level is null. -/
lemma tendsto_zero_of_forall_eventually_le_ofReal {f : ℕ → ENNReal}
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal r) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  filter_upwards [h r (ENNReal.ofReal_pos.1 hr1)] with n hn
  exact hn.trans hr2.le

/-- `r/2 + r/2 = r` in `[0, ∞]`. -/
lemma ofReal_half_add_half {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) = ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem LittleOP.add (hX : LittleOP P X) (hY : LittleOP P Y) : LittleOP P (X + Y) := by
  intro ε hε
  have h := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_zero_of_le h fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  linarith [abs_add_le (X n ω) (Y n ω)]

theorem LittleOP.neg (hX : LittleOP P X) : LittleOP P (-X) := by
  intro ε hε
  simpa only [Pi.neg_apply, abs_neg] using hX ε hε

theorem LittleOP.sub (hX : LittleOP P X) (hY : LittleOP P Y) : LittleOP P (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem LittleOP.const_mul (c : ℝ) (hX : LittleOP P X) : LittleOP P (fun n ω => c * X n ω) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_zero_of_le (hX (ε / (|c| + 1)) (div_pos hε hc)) fun n => measure_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq, abs_mul] at hω ⊢
  rw [div_le_iff₀ hc]
  nlinarith [abs_nonneg (X n ω)]

theorem LittleOP.mul_bigOP [IsFiniteMeasure P] (hX : LittleOP P X) (hY : BigOP P Y) :
    LittleOP P (X * Y) := by
  intro ε hε
  refine tendsto_zero_of_forall_eventually_le_ofReal fun r hr => ?_
  obtain ⟨M, hM⟩ := hY (r / 2) (half_pos hr)
  have hc : 0 < |M| + 1 := by positivity
  filter_upwards [hM, eventually_le_ofReal_of_tendsto_zero
    (hX (ε / (|M| + 1)) (div_pos hε hc)) (half_pos hr)] with n h1 h2
  calc P {ω | ε ≤ |(X * Y) n ω|}
      ≤ P {ω | ε / (|M| + 1) ≤ |X n ω|} + P {ω | M < |Y n ω|} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.mul_apply, Set.mem_union, abs_mul] at hω ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨h3, h4⟩ := hcon
        rw [lt_div_iff₀ hc] at h3
        have h5 : |Y n ω| ≤ |M| + 1 := by linarith [le_abs_self M]
        have h6 : |X n ω| * |Y n ω| ≤ |X n ω| * (|M| + 1) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
        linarith
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h2 h1
    _ = ENNReal.ofReal r := ofReal_half_add_half hr

theorem LittleOP.bigOP [IsFiniteMeasure P] (hX : LittleOP P X) : BigOP P X := by
  intro ε hε
  refine ⟨1, (eventually_le_ofReal_of_tendsto_zero (hX 1 one_pos) hε).mono fun n hn => ?_⟩
  refine (measure_mono ?_).trans hn
  intro ω hω
  exact le_of_lt (show 1 < |X n ω| from hω)

theorem LittleOP.of_abs_le (hY : LittleOP P Y) (h : ∀ n ω, |X n ω| ≤ |Y n ω|) :
    LittleOP P X := by
  intro ε hε
  refine tendsto_zero_of_le (hY ε hε) fun n => measure_mono ?_
  intro ω hω
  exact le_trans hω (h n ω)

theorem LittleOP.of_lintegral_sq [IsProbabilityMeasure P] (hm : ∀ n, AEMeasurable (X n) P)
    (h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P) atTop (𝓝 0)) :
    LittleOP P X := by
  intro ε hε
  have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h' := ENNReal.Tendsto.div_const h (Or.inr hε2)
  rw [ENNReal.zero_div] at h'
  refine tendsto_zero_of_le h' fun n => ?_
  refine (measure_mono ?_).trans
    (meas_ge_le_lintegral_div ((hm n).pow_const 2).ennreal_ofReal hε2 ENNReal.ofReal_ne_top)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  apply ENNReal.ofReal_le_ofReal
  rw [← sq_abs (X n ω)]
  exact pow_le_pow_left₀ hε.le hω 2

theorem BigOP.add [IsFiniteMeasure P] (hX : BigOP P X) (hY : BigOP P Y) : BigOP P (X + Y) := by
  intro ε hε
  obtain ⟨M1, h1⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M2, h2⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M1 + M2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  calc P {ω | M1 + M2 < |(X + Y) n ω|}
      ≤ P {ω | M1 < |X n ω|} + P {ω | M2 < |Y n ω|} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨h3, h4⟩ := hc
        linarith [abs_add_le (X n ω) (Y n ω)]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn1 hn2
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

theorem BigOP.mul [IsFiniteMeasure P] (hX : BigOP P X) (hY : BigOP P Y) : BigOP P (X * Y) := by
  intro ε hε
  obtain ⟨M1, h1⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M2, h2⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M1 * M2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  calc P {ω | M1 * M2 < |(X * Y) n ω|}
      ≤ P {ω | M1 < |X n ω|} + P {ω | M2 < |Y n ω|} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.mul_apply, Set.mem_union, abs_mul] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨h3, h4⟩ := hc
        have := mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
        linarith
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn1 hn2
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

theorem LiminfGeInProb.of_littleOP_sub (h : LittleOP P (X - Y)) : LiminfGeInProb P X Y := by
  intro δ hδ
  refine tendsto_zero_of_le (h δ hδ) fun n => measure_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq, Pi.sub_apply] at hω ⊢
  linarith [neg_abs_le (X n ω - Y n ω)]

theorem LiminfGeInProb.add_littleOP (h : LiminfGeInProb P X Y) (hR : LittleOP P R) :
    LiminfGeInProb P (X + R) Y := by
  intro δ hδ
  have h' := (h (δ / 2) (half_pos hδ)).add (hR (δ / 2) (half_pos hδ))
  rw [add_zero] at h'
  refine tendsto_zero_of_le h' fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  linarith [neg_abs_le (R n ω)]

/-! #### Further `O_p` / `o_p` helpers -/

/-- `X = o_p(1)` gives `|X| = o_p(1)`. -/
theorem LittleOP.abs' (hX : LittleOP P X) : LittleOP P (fun n ω => |X n ω|) :=
  LittleOP.of_abs_le hX fun _ _ => (abs_abs _).le

/-- `O_p(1)` from an eventual pointwise domination `|X_n| ≤ |Y_n|`. -/
theorem BigOP.of_abs_le_ev (hY : BigOP P Y) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ |Y n ω|) :
    BigOP P X := fun ε hε =>
  (hY ε hε).imp fun M hM => (hM.and h).mono fun n hn =>
    (measure_mono (show {ω | M < |X n ω|} ⊆ {ω | M < |Y n ω|} from
      fun ω (hω : M < |X n ω|) => lt_of_lt_of_le hω (hn.2 ω))).trans hn.1

/-- `o_p(1)` from an eventual pointwise domination `|X_n| ≤ |Y_n|`. -/
theorem LittleOP.of_abs_le_ev (hY : LittleOP P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ => by simp) ?_
  filter_upwards [h] with n hn
  exact measure_mono (fun ω (hω : ε ≤ |X n ω|) => show ε ≤ |Y n ω| from hω.trans (hn ω))

/-- `O_p(1)` is invariant under pointwise equality. -/
theorem BigOP.congr' (hY : BigOP P Y) (he : ∀ n ω, X n ω = Y n ω) : BigOP P X :=
  hY.of_abs_le_ev (Eventually.of_forall fun n ω => le_of_eq (by rw [he n ω]))

/-- `c X = O_p(1)` for `X = O_p(1)` and a constant `c`. -/
theorem BigOP.const_mul (c : ℝ) (hX : BigOP P X) : BigOP P (fun n ω => c * X n ω) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hX ε hε
  refine ⟨|c| * max M 0, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  have h1 : |c| * max M 0 < |c * X n ω| := hω
  rw [abs_mul] at h1
  exact (le_max_left M 0).trans_lt (lt_of_mul_lt_mul_left h1 (abs_nonneg c))
end Lemmas

/-! ### Deterministic real inequalities -/

/-- `|a'/(1 + L') − a/(1 + L)| ≤ |a' − a| + |a||L' − L|` for `L, L' ≥ 0`. -/
lemma abs_div_one_add_sub_le {a a' L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L') :
    |a' / (1 + L') - a / (1 + L)| ≤ |a' - a| + |a| * |L' - L| := by
  have h1 : 0 < 1 + L := by linarith
  have h2 : 0 < 1 + L' := by linarith
  have e : a' / (1 + L') - a / (1 + L)
      = (a' - a) / (1 + L') + a * ((L - L') / ((1 + L) * (1 + L'))) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos h2]
    exact div_le_self (abs_nonneg _) (by linarith)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + L) * (1 + L')), abs_sub_comm L L']
    exact div_le_self (abs_nonneg _) (by nlinarith)

/-- `|⨅ a − ⨅ b| ≤ ∑_u |a_u − b_u|` over a finite nonempty index type. -/
lemma abs_ciInf_sub_ciInf_le {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) :
    |(⨅ u, a u) - ⨅ u, b u| ≤ ∑ u, |a u - b u| := by
  have hS : ∀ u, |a u - b u| ≤ ∑ v, |a v - b v| := fun u =>
    Finset.single_le_sum (f := fun v => |a v - b v|) (fun v _ => abs_nonneg _) (Finset.mem_univ u)
  have h1 : (⨅ u, a u) ≤ (⨅ u, b u) + ∑ v, |a v - b v| := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun u => ?_
    have := ciInf_le (Set.finite_range a).bddBelow u
    linarith [hS u, le_abs_self (a u - b u)]
  have h2 : (⨅ u, b u) ≤ (⨅ u, a u) + ∑ v, |a v - b v| := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun u => ?_
    have := ciInf_le (Set.finite_range b).bddBelow u
    linarith [hS u, neg_abs_le (a u - b u)]
  rw [abs_le]; constructor <;> linarith

/-! ### Uniform-in-`J` stochastic order

Theorem G.3 indexes its objects by the number `J ≥ 1` of leading
feedback directions; a `J`-indexed random quantity is a function `ℕ → ℕ → Ω → ℝ`
(`θ J n ω`). -/

/-- `ϑ_J = O_p^u(d_J)`, as defined before Theorem G.3: `|ϑ_J| ≤ C̄_J d_J + r_J` for every
`J ≥ 1`, where `C̄_J ≥ 0` satisfies `lim_{κ→∞} sup_{J≥1} limsup_n P(C̄_J > κ) = 0` (stated as: for every
`ε > 0` some `κ` gives `limsup_n P(C̄_J > κ) ≤ ε` for all `J ≥ 1`; the left side is
antitone in `κ`) and `r_J = o_p(1)` for each fixed `J ≥ 1`. -/
def BigOPu (P : Measure Ω) (θ d : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∃ Cb r : ℕ → ℕ → Ω → ℝ,
    (∀ J n ω, 0 ≤ Cb J n ω) ∧
    (∀ J, 1 ≤ J → ∀ n ω, |θ J n ω| ≤ Cb J n ω * d J n ω + r J n ω) ∧
    (∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, ∀ J, 1 ≤ J →
      limsup (fun n => P {ω | κ < Cb J n ω}) atTop ≤ ENNReal.ofReal ε) ∧
    (∀ J, 1 ≤ J → LittleOP P (r J))

section UniformLemmas
variable {P : Measure Ω}

-- helpers for the `O_p^u` calculus

/-- From `limsup_n f_n ≤ a` to `f_n ≤ b` eventually, for `a < b`. -/
lemma eventually_le_of_limsup_le {f : ℕ → ENNReal} {a b : ℝ} (h : limsup f atTop ≤ ENNReal.ofReal a)
    (hab : a < b) (hb : 0 < b) : ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal b := by
  have hlt : limsup f atTop < ENNReal.ofReal b :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).2 hab)
  exact (eventually_lt_of_limsup_lt hlt).mono fun n hn => hn.le

/-- Uniform tightness of `C̄₁ + C̄₂` and of `C̄ Ȳ`: the two-set union bound. -/
lemma limsup_le_of_union {A B C : ℕ → Set Ω} (hsub : ∀ n, C n ⊆ A n ∪ B n) {ε : ℝ} (hε : 0 < ε)
    (hA : limsup (fun n => P (A n)) atTop ≤ ENNReal.ofReal (ε / 4))
    (hB : ∀ᶠ n in atTop, P (B n) ≤ ENNReal.ofReal (ε / 2)) :
    limsup (fun n => P (C n)) atTop ≤ ENNReal.ofReal ε := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_le_of_limsup_le (b := ε / 2) hA (by linarith) (by positivity), hB]
    with n h1 h2
  calc P (C n) ≤ P (A n) + P (B n) := (measure_mono (hsub n)).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

/-- `|√a − √b| ≤ √|a − b|` for all reals. -/
lemma abs_sqrt_sub_sqrt_le_sqrt_abs (a b : ℝ) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
    intro x y hx hy
    rw [← Real.sqrt_sq (abs_nonneg (Real.sqrt x - Real.sqrt y))]
    refine Real.sqrt_le_sqrt ?_
    have hsx := Real.sqrt_nonneg x
    have hsy := Real.sqrt_nonneg y
    have ex := Real.sq_sqrt hx
    have ey := Real.sq_sqrt hy
    rw [sq_abs]
    rcases le_total (Real.sqrt x) (Real.sqrt y) with hxy | hxy
    · have : x ≤ y := by nlinarith
      rw [abs_of_nonpos (by linarith)]
      nlinarith
    · have : y ≤ x := by nlinarith
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  have hx : Real.sqrt a = Real.sqrt (max a 0) := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero'.2 h]
    · rw [max_eq_left h]
  have hy : Real.sqrt b = Real.sqrt (max b 0) := by
    rcases le_total b 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero'.2 h]
    · rw [max_eq_left h]
  rw [hx, hy]
  refine (key _ _ (le_max_right _ _) (le_max_right _ _)).trans (Real.sqrt_le_sqrt ?_)
  exact abs_max_sub_max_le_abs a b 0

/-- `O_p^u(d₁) + O_p^u(d₂) = O_p^u(d₁ + d₂)` for nonnegative scales.
Used to assemble (G.7) in the proof of Theorem G.3, and in case (b) of Theorem 1. -/
theorem BigOPu.add {θ₁ θ₂ d₁ d₂ : ℕ → ℕ → Ω → ℝ} (h₁ : BigOPu P θ₁ d₁) (h₂ : BigOPu P θ₂ d₂)
    (hd₁ : ∀ J n ω, 0 ≤ d₁ J n ω) (hd₂ : ∀ J n ω, 0 ≤ d₂ J n ω) :
    BigOPu P (θ₁ + θ₂) (d₁ + d₂) := by
  obtain ⟨C₁, r₁, hC₁, hb₁, ht₁, hr₁⟩ := h₁
  obtain ⟨C₂, r₂, hC₂, hb₂, ht₂, hr₂⟩ := h₂
  refine ⟨C₁ + C₂, r₁ + r₂, fun J n ω => add_nonneg (hC₁ J n ω) (hC₂ J n ω), ?_, ?_, ?_⟩
  · intro J hJ n ω
    simp only [Pi.add_apply]
    have e1 := hb₁ J hJ n ω
    have e2 := hb₂ J hJ n ω
    have k1 := mul_nonneg (hC₁ J n ω) (hd₂ J n ω)
    have k2 := mul_nonneg (hC₂ J n ω) (hd₁ J n ω)
    calc |θ₁ J n ω + θ₂ J n ω| ≤ |θ₁ J n ω| + |θ₂ J n ω| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  · intro ε hε
    obtain ⟨κ₁, hκ₁⟩ := ht₁ (ε / 4) (by positivity)
    obtain ⟨κ₂, hκ₂⟩ := ht₂ (ε / 4) (by positivity)
    refine ⟨2 * max κ₁ κ₂, fun J hJ => ?_⟩
    have hsub : ∀ n, {ω | 2 * max κ₁ κ₂ < (C₁ + C₂) J n ω}
        ⊆ {ω | κ₁ < C₁ J n ω} ∪ {ω | κ₂ < C₂ J n ω} := by
      intro n ω hω
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hω ⊢
      by_contra hc
      push Not at hc
      linarith [le_max_left κ₁ κ₂, le_max_right κ₁ κ₂]
    refine limsup_le_of_union hsub hε (hκ₁ J hJ) ?_
    exact eventually_le_of_limsup_le (hκ₂ J hJ) (by linarith) (by positivity)
  · intro J hJ
    exact (hr₁ J hJ).add (hr₂ J hJ)

/-- Monotonicity: a smaller quantity at a larger scale. -/
theorem BigOPu.mono {θ θ' d d' : ℕ → ℕ → Ω → ℝ} (h : BigOPu P θ d)
    (hθ : ∀ J n ω, |θ' J n ω| ≤ |θ J n ω|) (hd : ∀ J n ω, d J n ω ≤ d' J n ω) :
    BigOPu P θ' d' := by
  obtain ⟨C, r, hC, hb, ht, hr⟩ := h
  refine ⟨C, r, hC, fun J hJ n ω => ?_, ht, hr⟩
  have := mul_le_mul_of_nonneg_left (hd J n ω) (hC J n ω)
  exact (hθ J n ω).trans ((hb J hJ n ω).trans (by linarith))

/-- `O_p^u(d)` times a factor dominated, uniformly in `J`, by one `O_p(1)` sequence is
`O_p^u(d)`.
Used in the proof of Theorem G.3 for factors such as `‖M^{(J)−1}‖ ≤ 1/z` and `‖ψ_f^{(J)}‖`,
bounded free of `J`. -/
theorem BigOPu.mul_bigOP [IsFiniteMeasure P] {θ d : ℕ → ℕ → Ω → ℝ} (h : BigOPu P θ d)
    {Y : ℕ → ℕ → Ω → ℝ} {Yb : ℕ → Ω → ℝ} (hYb : BigOP P Yb)
    (hY : ∀ J n ω, |Y J n ω| ≤ Yb n ω) :
    BigOPu P (fun J n ω => θ J n ω * Y J n ω) d := by
  obtain ⟨C, r, hC, hb, ht, hr⟩ := h
  have hYb0 : ∀ n ω, 0 ≤ Yb n ω := fun n ω => (abs_nonneg _).trans (hY 0 n ω)
  refine ⟨fun J n ω => C J n ω * Yb n ω, fun J n ω => r J n ω * Yb n ω,
    fun J n ω => mul_nonneg (hC J n ω) (hYb0 n ω), ?_, ?_, ?_⟩
  · intro J hJ n ω
    have h1 := hb J hJ n ω
    calc |θ J n ω * Y J n ω| = |θ J n ω| * |Y J n ω| := abs_mul _ _
      _ ≤ |θ J n ω| * Yb n ω := mul_le_mul_of_nonneg_left (hY J n ω) (abs_nonneg _)
      _ ≤ (C J n ω * d J n ω + r J n ω) * Yb n ω := mul_le_mul_of_nonneg_right h1 (hYb0 n ω)
      _ = C J n ω * Yb n ω * d J n ω + r J n ω * Yb n ω := by ring
  · intro ε hε
    obtain ⟨κ, hκ⟩ := ht (ε / 4) (by positivity)
    obtain ⟨M, hM⟩ := hYb (ε / 2) (half_pos hε)
    refine ⟨max κ 0 * max M 0, fun J hJ => ?_⟩
    have hsub : ∀ n, {ω | max κ 0 * max M 0 < C J n ω * Yb n ω}
        ⊆ {ω | κ < C J n ω} ∪ {ω | M < |Yb n ω|} := by
      intro n ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      rw [abs_of_nonneg (hYb0 n ω)] at h2
      have := mul_le_mul (h1.trans (le_max_left κ 0)) (h2.trans (le_max_left M 0)) (hYb0 n ω)
        (le_max_right κ 0)
      linarith
    exact limsup_le_of_union hsub hε (hκ J hJ) hM
  · intro J hJ
    exact (hr J hJ).mul_bigOP hYb

/-- **Diagonal lemma**: if `X = O_p^u(d_J)` with
`|d_J| ≤ d̄_J` deterministic and `d̄_J → 0`, then `X = o_p(1)`
(`limsup_n P(|X_n| ≥ ς) ≤ sup_J limsup_n P(C̄_J > ς/(2d̄_J))` for every `J`).
Used in the proofs of Theorem G.3(i) and of case (b) of Theorem 1. -/
theorem LittleOP.of_bigOPu {X : ℕ → Ω → ℝ} {d : ℕ → ℕ → Ω → ℝ}
    (h : BigOPu P (fun _ => X) d) (dbar : ℕ → ℝ) (hd : ∀ J n ω, |d J n ω| ≤ dbar J)
    (hdbar : Tendsto dbar atTop (𝓝 0)) : LittleOP P X := by
  obtain ⟨C, r, hC, hb, ht, hr⟩ := h
  intro ς hς
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  obtain ⟨κ, hκ⟩ := ht (ε / 4) (by positivity)
  set κ' : ℝ := max κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- a `J ≥ 1` with `κ' d̄_J < ς / 2`
  have hev : ∀ᶠ J in atTop, κ' * dbar J < ς / 2 := by
    have : Tendsto (fun J => κ' * dbar J) atTop (𝓝 0) := by
      simpa using hdbar.const_mul κ'
    exact this.eventually (gt_mem_nhds (half_pos hς))
  obtain ⟨J, hJ, hJ1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hκJ : limsup (fun n => P {ω | κ' < C J n ω}) atTop ≤ ENNReal.ofReal (ε / 4) := by
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => measure_mono ?_)
      (by isBoundedDefault) (by isBoundedDefault)) (hκ J hJ1)
    intro ω hω
    exact lt_of_le_of_lt (le_max_left κ 1) hω
  have hsub : ∀ n, {ω | ς ≤ |X n ω|} ⊆ {ω | κ' < C J n ω} ∪ {ω | ς / 2 ≤ |r J n ω|} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have hb' := hb J hJ1 n ω
    have h3 : C J n ω * d J n ω ≤ κ' * dbar J := by
      calc C J n ω * d J n ω ≤ C J n ω * |d J n ω| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hC J n ω)
        _ ≤ κ' * dbar J := mul_le_mul h1 (hd J n ω) (abs_nonneg _) hκ'0.le
    linarith [le_abs_self (r J n ω)]
  filter_upwards [eventually_le_of_limsup_le hκJ (by linarith : ε / 4 < ε / 2) (by positivity),
    eventually_le_ofReal_of_tendsto_zero (hr J hJ1 (ς / 2) (half_pos hς)) (half_pos hε)]
    with n h1 h2
  calc P {ω | ς ≤ |X n ω|}
      ≤ P {ω | κ' < C J n ω} + P {ω | ς / 2 ≤ |r J n ω|} :=
        (measure_mono (hsub n)).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

/-- `√a − √b = o_p(1)` when `a − b = o_p(1)` (from `|√a − √b| ≤ √|a − b|`, valid for all reals
with `√x = 0` for `x ≤ 0`).
Used in the proofs of Theorem I.1(b) (for `σ_{R²} − σ_{R²,⊥}` and `σ̂(f̂) − σ̂(f̂_⊥)`), of the
last sentence of Proposition G.2, and of Lemmas G.3(ii) and G.4. -/
theorem LittleOP.sqrt_sub {X Y : ℕ → Ω → ℝ} (h : LittleOP P (X - Y)) :
    LittleOP P (fun n ω => Real.sqrt (X n ω) - Real.sqrt (Y n ω)) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε ^ 2) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.sub_apply] at hω ⊢
  have h1 := hω.trans (abs_sqrt_sub_sqrt_le_sqrt_abs (X n ω) (Y n ω))
  have h2 := pow_le_pow_left₀ hε.le h1 2
  rwa [Real.sq_sqrt (abs_nonneg _)] at h2

end UniformLemmas

end LimitsToLearning
