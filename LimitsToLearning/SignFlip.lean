import Mathlib

/-!
# Proposition C.1: evaluation-only randomization

`paper_prop_eval_only_flips` proves Proposition C.1: under joint sign invariance given `𝒞`, the
sign-flip `p`-value (38) satisfies `P(p ≤ α | 𝒞) ≤ ⌊α(B+1)⌋/(B+1) ≤ α`. The proof follows the
randomization argument of Hemerik and Goeman (2018).

Formulation choices:
* Evaluation labels form a panel `Y : Ω → (Fin m → Fin J → ℝ)` (months × series).
* A sign draw is `g : Fin m → Bool` (`true` = flip month `t`); it acts by
  `(g·y) t j = ±y t j`, one sign per month shared by all series. This is the group of diagonal
  sign matrices of the proof, written additively.
* The statistic of a fixed specification is one function `Φ (y) (ω)` of the label panel `y` and
  of the information in `𝒞` (signal path, training labels, fitting randomness held fixed).
  "Recomputed in every draw" means the same `Φ` is applied to every flipped panel. `Φ` may
  contain any maximum over feature maps or average across series.
  Joint measurability is with respect to `Borel ⊗ 𝒞`, i.e. `Φ(y, ω) = φ(y, c(ω))` for a
  `𝒞`-measurable `c` and a jointly measurable `φ`.
* Joint sign invariance given `𝒞`: for every sign vector `g`, the pair
  `(g·Y, 1_A)` has the law of `(Y, 1_A)` for every `A ∈ 𝒞`, i.e.
  `P(A ∩ {g·Y ∈ S}) = P(A ∩ {Y ∈ S})`. This is equivalent to
  `∫_A h(g·Y) dP = ∫_A h(Y) dP` for every bounded measurable `h` (indicators suffice).
* The conclusion `P(p ≤ α | 𝒞) ≤ ⌊α(B+1)⌋/(B+1)` a.s. is stated in the equivalent set form
  `P(A ∩ {p ≤ α}) ≤ (⌊α(B+1)⌋/(B+1)) P(A)` for every `A ∈ 𝒞` (no `condExp`).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The sign of a month in a flip draw: `true` flips (`−1`), `false` keeps (`+1`). -/
def flipSign (b : Bool) : ℝ := if b then -1 else 1

/-- `(g·y) t j = g_t · y_{t,j}`: every label of evaluation month `t` is multiplied by the same
sign `g_t`, shared across the `J` series. -/
def signAct {m J : ℕ} (g : Fin m → Bool) (y : Fin m → Fin J → ℝ) : Fin m → Fin J → ℝ :=
  fun t j => flipSign (g t) * y t j

/-- The sign-flip `p`-value (38):
`p = (1 + #{b ≤ B : Φ(ξ_b·Y) ≥ Φ(Y)}) / (1 + B)`, with `R̂ = Φ(Y)` and `R̂^{(b)} = Φ(ξ_b·Y)`.
The denominator is at least `1`. -/
noncomputable def flipPValue {Ω : Type} {m J B : ℕ} (Φ : (Fin m → Fin J → ℝ) → Ω → ℝ)
    (Y : Ω → Fin m → Fin J → ℝ) (ξ : Fin B → Ω → Fin m → Bool) (ω : Ω) : ℝ :=
  (1 + ((Finset.univ.filter (fun b : Fin B => Φ (Y ω) ω ≤ Φ (signAct (ξ b ω) (Y ω)) ω)).card : ℝ))
    / (1 + (B : ℝ))

/-! ### Helpers for `paper_prop_eval_only_flips`

Proof route. Write `G = {±1}^m` additively as `Fin m → Bool` with `xor`.
1. Independence of the draws from `(Y, 𝒞)` and their uniformity: the probability of
   `A ∩ {p ≤ α}` is the average over all `s ∈ G^B` of `P(A ∩ {p(s, Y) ≤ α})`, where `p(s, y)`
   is the `p`-value with the draws fixed at `s` (`flipPValueAt`).
2. Joint sign invariance, extended from rectangles to `Borel ⊗ 𝒞` by a π-λ argument
   (`measure_preimage_prod_eq`): each such term is unchanged when `Y` is replaced by `g·Y`, so
   one may also average over `g ∈ G` (the group average over the orbit `𝒪(Y)` in the paper).
3. Pointwise counting: for fixed `(y, ω)` the map `(g, s) ↦ (g, s_1 + g, …, s_B + g)` is a
   bijection `G × G^B ≃ G^{B+1}`, and the `B+1` positions are exchangeable under coordinate
   swaps; at most `⌊α(B+1)⌋` positions of any list have weak rank `≤ ⌊α(B+1)⌋`
   (`card_filter_rank_le`). Hence the average is `≤ ⌊α(B+1)⌋/(B+1)`. -/

/-- The sign of a product of two sign draws is the sign of their `xor`. -/
lemma flipSign_mul_flipSign (a b : Bool) : flipSign a * flipSign b = flipSign (xor a b) := by
  cases a <;> cases b <;> norm_num [flipSign]

/-- Composition of two monthly sign flips is the flip by the `xor` of the sign vectors. -/
lemma signAct_signAct {m J : ℕ} (a b : Fin m → Bool) (y : Fin m → Fin J → ℝ) :
    signAct a (signAct b y) = signAct (fun t => xor (a t) (b t)) y := by
  funext t j
  simp only [signAct, ← mul_assoc, flipSign_mul_flipSign]

lemma measurable_signAct {m J : ℕ} (g : Fin m → Bool) :
    Measurable (signAct (J := J) g) := by
  refine measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun j => ?_
  show Measurable fun x : Fin m → Fin J → ℝ => flipSign (g t) * x t j
  fun_prop

/-- The `p`-value (38) for a fixed label panel `y`, fixed draws `s`, and fixed `ω`. -/
noncomputable def flipPValueAt {Ω : Type} {m J B : ℕ} (Φ : (Fin m → Fin J → ℝ) → Ω → ℝ)
    (s : Fin B → Fin m → Bool) (y : Fin m → Fin J → ℝ) (ω : Ω) : ℝ :=
  (1 + ((Finset.univ.filter (fun b : Fin B => Φ y ω ≤ Φ (signAct (s b) y) ω)).card : ℝ))
    / (1 + (B : ℝ))

lemma flipPValue_eq_flipPValueAt {Ω : Type} {m J B : ℕ} (Φ : (Fin m → Fin J → ℝ) → Ω → ℝ)
    (Y : Ω → Fin m → Fin J → ℝ) (ξ : Fin B → Ω → Fin m → Bool) (ω : Ω) :
    flipPValue Φ Y ξ ω = flipPValueAt Φ (fun b => ξ b ω) (Y ω) ω := rfl

/-- `p ≤ α` iff `1 + #{b : R̂^{(b)} ≥ R̂} ≤ ⌊α(B+1)⌋` (`α ≥ 0`). -/
lemma flipPValueAt_le_iff {Ω : Type} {m J B : ℕ} (Φ : (Fin m → Fin J → ℝ) → Ω → ℝ)
    (s : Fin B → Fin m → Bool) (y : Fin m → Fin J → ℝ) (ω : Ω) {α : ℝ} (hα : 0 ≤ α) :
    flipPValueAt Φ s y ω ≤ α ↔
      1 + (Finset.univ.filter (fun b : Fin B => Φ y ω ≤ Φ (signAct (s b) y) ω)).card
        ≤ ⌊α * ((B : ℝ) + 1)⌋₊ := by
  unfold flipPValueAt
  rw [div_le_iff₀ (by positivity), Nat.le_floor_iff (by positivity)]
  push_cast
  rw [add_comm (1 : ℝ) (B : ℝ)]

/-- Weak ranks: for any `n` reals, at most `K` of them have
`#{c : R_c ≥ R_k} ≤ K`. Take the smallest such `R_k`; every such entry is `≥ R_k`. -/
lemma card_filter_rank_le {n : ℕ} (R : Fin n → ℝ) (K : ℕ) :
    (Finset.univ.filter
      (fun k => (Finset.univ.filter (fun c => R k ≤ R c)).card ≤ K)).card ≤ K := by
  set S := Finset.univ.filter
      (fun k => (Finset.univ.filter (fun c => R k ≤ R c)).card ≤ K) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image R h
  calc S.card ≤ (Finset.univ.filter (fun c => R k ≤ R c)).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hmin c hc⟩
    _ ≤ K := (Finset.mem_filter.1 hk).2

lemma card_filter_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun c => p (σ c))).card = (Finset.univ.filter p).card :=
  Finset.card_equiv σ (by simp)

/-- Exchangeability of the `B+1` positions, in counting form: over all
`h : Fin (B+1) → G`, position `0` has weak rank `≤ K` for at most a fraction `K/(B+1)`. -/
lemma card_rank_zero_le {G : Type*} [Fintype G] {B : ℕ} (r : G → ℝ) (K : ℕ) :
    (B + 1) * (Finset.univ.filter (fun h : Fin (B + 1) → G =>
        (Finset.univ.filter (fun c => r (h 0) ≤ r (h c))).card ≤ K)).card
      ≤ K * Fintype.card G ^ (B + 1) := by
  classical
  let N : Fin (B + 1) → ℕ := fun k => (Finset.univ.filter (fun h : Fin (B + 1) → G =>
        (Finset.univ.filter (fun c => r (h k) ≤ r (h c))).card ≤ K)).card
  have hN : ∀ k, N k = N 0 := by
    intro k
    let e : (Fin (B + 1) → G) ≃ (Fin (B + 1) → G) :=
      Equiv.arrowCongr (Equiv.swap 0 k) (Equiv.refl G)
    apply Finset.card_equiv e
    intro h
    have he : ∀ c, e h c = h (Equiv.swap 0 k c) := fun c => by
      simp [e, Equiv.arrowCongr_apply, Equiv.symm_swap]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he, Equiv.swap_apply_left]
    rw [card_filter_comp_perm (Equiv.swap 0 k) (fun c => r (h k) ≤ r (h c))]
  have hsum : (B + 1) * N 0 = ∑ h : Fin (B + 1) → G,
      (Finset.univ.filter
        (fun k => (Finset.univ.filter (fun c => r (h k) ≤ r (h c))).card ≤ K)).card := by
    calc (B + 1) * N 0 = ∑ k : Fin (B + 1), N k := by
          rw [Finset.sum_congr rfl (fun k _ => hN k), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ = _ := by
          simp only [N, Finset.card_filter]
          exact Finset.sum_comm
  change (B + 1) * N 0 ≤ _
  rw [hsum]
  calc _ ≤ ∑ _h : Fin (B + 1) → G, K :=
        Finset.sum_le_sum fun h _ => card_filter_rank_le (fun c => r (h c)) K
    _ = K * Fintype.card G ^ (B + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
          mul_comm]

/-- Counting form of the group average: summing over all draws `s ∈ G^B`
and all re-randomizations `g ∈ G`, the observed statistic `r g` has weak rank `≤ K` in at most
a fraction `K/(B+1)` of the `|G|^{B+1}` cases. Here `r g` is the statistic at `g·y`, and the
`b`-th flipped panel of `g·y` is `(s_b + g)·y`. -/
lemma sum_flip_count_le {m B : ℕ} (r : (Fin m → Bool) → ℝ) (K : ℕ) :
    (B + 1) * ∑ s : Fin B → Fin m → Bool, ∑ g : Fin m → Bool,
      (if 1 + (Finset.univ.filter (fun b => r g ≤ r (fun t => xor (s b t) (g t)))).card ≤ K
        then 1 else 0)
      ≤ K * (2 ^ m) ^ (B + 1) := by
  classical
  have hG : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  rw [← hG]
  refine le_trans (le_of_eq ?_) (card_rank_zero_le r K)
  congr 1
  rw [Finset.sum_comm, Finset.card_filter,
    ← (Fin.consEquiv (fun _ : Fin (B + 1) => Fin m → Bool)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  let e : (Fin B → Fin m → Bool) ≃ (Fin B → Fin m → Bool) :=
    { toFun := fun s b t => xor (s b t) (g t)
      invFun := fun s b t => xor (s b t) (g t)
      left_inv := fun s => by funext b t; simp
      right_inv := fun s => by funext b t; simp }
  rw [← e.sum_comp (fun s => if (Finset.univ.filter
      (fun c => r ((Fin.consEquiv (fun _ : Fin (B + 1) => Fin m → Bool)) (g, s) 0) ≤
        r ((Fin.consEquiv (fun _ : Fin (B + 1) => Fin m → Bool)) (g, s) c))).card ≤ K
      then 1 else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.consEquiv_apply, Fin.card_filter_univ_succ, Fin.cons_zero, Fin.cons_succ,
    le_refl, ite_true]
  rw [add_comm]
  rfl

/-- Joint sign invariance on rectangles `S × A` (`A ∈ 𝒞`) extends to every set of
`Borel ⊗ 𝒞` (π-λ): the pairs `(U, ω)` and `(V, ω)` have the same law on `E × (Ω, 𝒞)`. -/
lemma measure_preimage_prod_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] (𝒞 : MeasurableSpace Ω) (h𝒞 : 𝒞 ≤ mΩ)
    (U V : Ω → E) (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (h : ∀ (S : Set E) (A : Set Ω), MeasurableSet S → MeasurableSet[𝒞] A →
      P (A ∩ U ⁻¹' S) = P (A ∩ V ⁻¹' S))
    (T : Set (E × Ω)) (hT : MeasurableSet[MeasurableSpace.prod mE 𝒞] T) :
    P ((fun ω => (U ω, ω)) ⁻¹' T) = P ((fun ω => (V ω, ω)) ⁻¹' T) := by
  have hmeas : ∀ W : Ω → E, Measurable[mΩ] W →
      @Measurable Ω (E × Ω) mΩ (MeasurableSpace.prod mE 𝒞) (fun ω => (W ω, ω)) :=
    fun W hW => @Measurable.prodMk Ω mΩ E Ω mE 𝒞 W id hW (measurable_id'' h𝒞)
  refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.prod mE 𝒞)
    (C := fun T _ => P ((fun ω => (U ω, ω)) ⁻¹' T) = P ((fun ω => (V ω, ω)) ⁻¹' T))
    (@generateFrom_prod E Ω mE 𝒞).symm (@isPiSystem_prod E Ω mE 𝒞) ?_ ?_ ?_ ?_ T hT
  · simp
  · rintro _ ⟨S, hS, A, hA, rfl⟩
    have e : ∀ W : Ω → E, (fun ω => (W ω, ω)) ⁻¹' (S ×ˢ A) = A ∩ W ⁻¹' S := by
      intro W; ext ω; simp [and_comm]
    rw [e, e]
    exact h S A hS hA
  · intro t htm ih
    rw [Set.preimage_compl, Set.preimage_compl, measure_compl (hmeas U hU htm) (measure_ne_top _ _),
      measure_compl (hmeas V hV htm) (measure_ne_top _ _), ih]
  · intro f hdisj hfm ih
    rw [Set.preimage_iUnion, Set.preimage_iUnion,
      measure_iUnion (fun i j hij => (hdisj hij).preimage _) (fun i => hmeas U hU (hfm i)),
      measure_iUnion (fun i j hij => (hdisj hij).preimage _) (fun i => hmeas V hV (hfm i))]
    exact tsum_congr ih

/-- Proposition C.1. Let `𝒞` contain the signal path, training labels and fixed fitting
randomness. Suppose
* joint sign invariance holds given `𝒞` (`hinv`);
* the complete statistic `Φ` of a fixed specification is recomputed in every draw, with one sign
  per month shared across series (`Φ`, `signAct`, `hΦ`);
* the `B` sign vectors `ξ_b` are i.i.d. uniform on `{±1}^m` (`hξ`, `hunif`, `hiid`) and, jointly,
  independent of the evaluation labels and `𝒞` (`hindep`).
Then for `0 ≤ α ≤ 1`, `P(p ≤ α | 𝒞) ≤ ⌊α(B+1)⌋/(B+1) ≤ α`, stated in set form. The explicit
`𝒞 : MeasurableSpace Ω` would otherwise be picked up as the ambient instance, so `mΩ` is
written wherever it is meant. -/
theorem paper_prop_eval_only_flips {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (𝒞 : MeasurableSpace Ω) (h𝒞 : 𝒞 ≤ mΩ) {m J B : ℕ}
    (Y : Ω → Fin m → Fin J → ℝ) (hY : Measurable[mΩ] Y)
    (Φ : (Fin m → Fin J → ℝ) → Ω → ℝ)
    (hΦ : Measurable[MeasurableSpace.prod inferInstance 𝒞] (Function.uncurry Φ))
    (hinv : ∀ (g : Fin m → Bool) (S : Set (Fin m → Fin J → ℝ)) (A : Set Ω),
      MeasurableSet S → MeasurableSet[𝒞] A →
        P (A ∩ (fun ω => signAct g (Y ω)) ⁻¹' S) = P (A ∩ Y ⁻¹' S))
    (ξ : Fin B → Ω → Fin m → Bool) (hξ : ∀ b, Measurable[mΩ] (ξ b))
    (hunif : ∀ (b : Fin B) (g : Fin m → Bool), P {ω | ξ b ω = g} = ((2 : ℝ≥0∞) ^ m)⁻¹)
    (hiid : iIndepFun (_mΩ := mΩ) ξ P)
    (hindep : Indep (_mΩ := mΩ) (MeasurableSpace.comap (fun ω b => ξ b ω) inferInstance)
      (MeasurableSpace.comap Y inferInstance ⊔ 𝒞) P) :
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ A : Set Ω, MeasurableSet[𝒞] A →
      P (A ∩ {ω | flipPValue Φ Y ξ ω ≤ α})
          ≤ ENNReal.ofReal ((⌊α * ((B : ℝ) + 1)⌋ : ℝ) / ((B : ℝ) + 1)) * P A ∧
        (⌊α * ((B : ℝ) + 1)⌋ : ℝ) / ((B : ℝ) + 1) ≤ α := by
  classical
  intro α hα0 _hα1 A hA
  let _ : MeasurableSpace Ω := mΩ
  have hB : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  refine ⟨?_, (div_le_iff₀ hB).2 (Int.floor_le _)⟩
  rw [← natCast_floor_eq_intCast_floor (by positivity : 0 ≤ α * ((B : ℝ) + 1))]
  set K : ℕ := ⌊α * ((B : ℝ) + 1)⌋₊ with hK
  -- `Borel ⊗ 𝒞` on (label panel) × Ω, and the event `A ∩ {p ≤ α}` with the draws fixed at `s`
  let mp : MeasurableSpace ((Fin m → Fin J → ℝ) × Ω) := MeasurableSpace.prod inferInstance 𝒞
  let T : (Fin B → Fin m → Bool) → Set ((Fin m → Fin J → ℝ) × Ω) :=
    fun s => {q | q.2 ∈ A ∧ flipPValueAt Φ s q.1 q.2 ≤ α}
  have hAm : MeasurableSet[mΩ] A := h𝒞 _ hA
  have hT : ∀ s, MeasurableSet[mp] (T s) := by
    intro s
    have hΦ0 : Measurable[mp] (fun q : (Fin m → Fin J → ℝ) × Ω => Φ q.1 q.2) := hΦ
    have hΦb : ∀ b, Measurable[mp]
        (fun q : (Fin m → Fin J → ℝ) × Ω => Φ (signAct (s b) q.1) q.2) := by
      intro b
      have h1 : @Measurable _ _ mp mp
          (fun q : (Fin m → Fin J → ℝ) × Ω => (signAct (s b) q.1, q.2)) :=
        @Measurable.prodMk _ mp _ _ _ 𝒞 _ _
          ((measurable_signAct (s b)).comp (@measurable_fst _ _ _ 𝒞))
          (@measurable_snd _ _ _ 𝒞)
      exact hΦ.comp h1
    have hcard : Measurable[mp] (fun q : (Fin m → Fin J → ℝ) × Ω => (((Finset.univ.filter
        (fun b : Fin B => Φ q.1 q.2 ≤ Φ (signAct (s b) q.1) q.2)).card : ℕ) : ℝ)) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.measurable_sum _ fun b _ =>
        Measurable.ite (measurableSet_le hΦ0 (hΦb b)) measurable_const measurable_const
    change MeasurableSet[mp] ({q : (Fin m → Fin J → ℝ) × Ω | q.2 ∈ A} ∩
      {q | flipPValueAt Φ s q.1 q.2 ≤ α})
    refine MeasurableSet.inter ?_ ?_
    · exact @measurable_snd _ _ _ 𝒞 _ hA
    · exact measurableSet_le ((hcard.const_add 1).div_const _) measurable_const
  -- measurability of `ω ↦ (g·Y ω, ω)`
  let ξv : Ω → Fin B → Fin m → Bool := fun ω b => ξ b ω
  have hξv : Measurable[mΩ] ξv := by
    let _ : MeasurableSpace Ω := mΩ
    exact measurable_pi_iff.2 hξ
  have hfY : ∀ g : Fin m → Bool,
      @Measurable Ω _ mΩ mp (fun ω => (signAct g (Y ω), ω)) := fun g =>
    @Measurable.prodMk Ω mΩ _ Ω _ 𝒞 _ id ((measurable_signAct g).comp hY) (measurable_id'' h𝒞)
  have hfY0 : @Measurable Ω _ mΩ mp (fun ω => (Y ω, ω)) :=
    @Measurable.prodMk Ω mΩ _ Ω _ 𝒞 _ id hY (measurable_id'' h𝒞)
  have hfYc : @Measurable Ω _ (MeasurableSpace.comap Y inferInstance ⊔ 𝒞) mp
      (fun ω => (Y ω, ω)) :=
    @Measurable.prodMk Ω _ _ Ω _ 𝒞 _ id ((comap_measurable Y).mono le_sup_left le_rfl)
      (measurable_id'' le_sup_right)
  -- the draws are uniform on `G^B` (`hunif`, `hiid`)
  have hprob : ∀ s : Fin B → Fin m → Bool, P {ω | ξv ω = s} = ((2 : ℝ≥0∞) ^ m)⁻¹ ^ B := by
    intro s
    have hs : {ω | ξv ω = s} = ⋂ b ∈ (Finset.univ : Finset (Fin B)), ξ b ⁻¹' {s b} := by
      ext ω; simp [ξv, funext_iff]
    rw [hs, hiid.measure_inter_preimage_eq_mul Finset.univ (fun b _ => measurableSet_singleton _)]
    refine (Finset.prod_congr rfl (fun b _ => hunif b (s b))).trans ?_
    simp
  -- Step 1 (independence): average over the draws `s`
  have hset : A ∩ {ω | flipPValue Φ Y ξ ω ≤ α} =
      ⋃ s ∈ (Finset.univ : Finset (Fin B → Fin m → Bool)),
        ({ω | ξv ω = s} ∩ (fun ω => (Y ω, ω)) ⁻¹' T s) := by
    ext ω
    constructor
    · rintro ⟨hω, hp⟩
      exact Set.mem_iUnion₂.2 ⟨ξv ω, Finset.mem_univ _, rfl, hω, hp⟩
    · intro h
      obtain ⟨s, -, hs, hω, hp⟩ := Set.mem_iUnion₂.1 h
      have hs' : ξv ω = s := hs
      subst hs'
      exact ⟨hω, hp⟩
  have hstep1 : P (A ∩ {ω | flipPValue Φ Y ξ ω ≤ α}) =
      ∑ s, ((2 : ℝ≥0∞) ^ m)⁻¹ ^ B * P ((fun ω => (Y ω, ω)) ⁻¹' T s) := by
    rw [hset, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [(Indep_iff _ _ P).1 hindep {ω | ξv ω = s} ((fun ω => (Y ω, ω)) ⁻¹' T s)
        (MeasurableSpace.measurableSet_comap.2 ⟨{s}, measurableSet_singleton s, rfl⟩)
        (hfYc (hT s)), hprob s]
    · intro s _ s' _ hss'
      exact Set.disjoint_left.2 fun ω h1 h2 => hss' (h1.1.symm.trans h2.1)
    · intro s _
      exact (hξv (measurableSet_singleton s)).inter (hfY0 (hT s))
  -- Step 2 (joint sign invariance): average also over `g ∈ G`
  have hstep2 : ∀ s, (2 : ℝ≥0∞) ^ m * P ((fun ω => (Y ω, ω)) ⁻¹' T s) =
      ∑ g : Fin m → Bool, P ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s) := by
    intro s
    rw [show ∑ g : Fin m → Bool, P ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s) =
        ∑ _g : Fin m → Bool, P ((fun ω => (Y ω, ω)) ⁻¹' T s) from
      Finset.sum_congr rfl fun g _ => measure_preimage_prod_eq (mΩ := mΩ) 𝒞 h𝒞
        (fun ω => signAct g (Y ω)) Y ((measurable_signAct g).comp hY) hY (hinv g) (T s) (hT s)]
    simp
  -- Step 3 (counting): pointwise bound on the group average
  have hF : ∀ s (g : Fin m → Bool),
      MeasurableSet[mΩ] ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s) :=
    fun s g => hfY g (hT s)
  have hstep3 : ((B : ℝ≥0∞) + 1) * ∑ s, ∑ g : Fin m → Bool,
      P ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s)
        ≤ (K : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m) ^ (B + 1) * P A := by
    have hmeasF : ∀ s, Measurable (fun ω => ∑ g : Fin m → Bool,
        ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s).indicator (1 : Ω → ℝ≥0∞) ω) :=
      fun s => Finset.measurable_sum _ fun g _ => measurable_one.indicator (hF s g)
    have hsum : ∑ s, ∑ g : Fin m → Bool, P ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s)
        = ∫⁻ ω, ∑ s, ∑ g : Fin m → Bool,
          ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
      rw [lintegral_finsetSum _ (fun s _ => hmeasF s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [lintegral_finsetSum _ (fun g _ => measurable_one.indicator (hF s g))]
      exact Finset.sum_congr rfl fun g _ => (lintegral_indicator_one (hF s g)).symm
    rw [hsum, ← lintegral_const_mul _ (Finset.measurable_sum _ fun s _ => hmeasF s),
      ← lintegral_indicator_const hAm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      let r : (Fin m → Bool) → ℝ := fun g => Φ (signAct g (Y ω)) ω
      have hterm : ∀ s (g : Fin m → Bool),
          ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s).indicator (1 : Ω → ℝ≥0∞) ω
            = (((if 1 + (Finset.univ.filter
                (fun b => r g ≤ r (fun t => xor (s b t) (g t)))).card ≤ K
                then 1 else 0 : ℕ)) : ℝ≥0∞) := by
        intro s g
        have hmem : ω ∈ (fun ω => (signAct g (Y ω), ω)) ⁻¹' T s ↔
            1 + (Finset.univ.filter (fun b => r g ≤ r (fun t => xor (s b t) (g t)))).card
              ≤ K := by
          change (ω ∈ A ∧ flipPValueAt Φ s (signAct g (Y ω)) ω ≤ α) ↔ _
          rw [flipPValueAt_le_iff _ _ _ _ hα0]
          simp only [hω, true_and, signAct_signAct, r, ← hK]
        rw [Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact if_congr hmem rfl rfl
      calc ((B : ℝ≥0∞) + 1) * ∑ s, ∑ g : Fin m → Bool,
            ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s).indicator (1 : Ω → ℝ≥0∞) ω
          = (((B + 1) * ∑ s : Fin B → Fin m → Bool, ∑ g : Fin m → Bool,
              (if 1 + (Finset.univ.filter
                (fun b => r g ≤ r (fun t => xor (s b t) (g t)))).card ≤ K
                then 1 else 0) : ℕ) : ℝ≥0∞) := by
            simp only [hterm]
            push_cast
            rfl
        _ ≤ ((K * (2 ^ m) ^ (B + 1) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (sum_flip_count_le r K)
        _ = (K : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m) ^ (B + 1) := by push_cast; ring
    · rw [Set.indicator_of_notMem hω]
      have h0 : ∀ s (g : Fin m → Bool),
          ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s).indicator (1 : Ω → ℝ≥0∞) ω = 0 :=
        fun s g => Set.indicator_of_notMem
          (fun h : ω ∈ (fun ω => (signAct g (Y ω), ω)) ⁻¹' T s => hω h.1) _
      simp [h0]
  -- combine
  have ha0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hatop : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hQ : (2 : ℝ≥0∞) ^ m * ∑ s, P ((fun ω => (Y ω, ω)) ⁻¹' T s) =
      ∑ s, ∑ g : Fin m → Bool, P ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => hstep2 s
  have hcan : ((2 : ℝ≥0∞) ^ m) ^ B * ((2 : ℝ≥0∞) ^ m)⁻¹ ^ B = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel ha0 hatop, one_pow]
  have hmain : P (A ∩ {ω | flipPValue Φ Y ξ ω ≤ α}) * ((B : ℝ≥0∞) + 1) ≤ (K : ℝ≥0∞) * P A := by
    refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero (B + 1) ha0)
      (ENNReal.pow_ne_top hatop)).1 ?_
    rw [hstep1, ← Finset.mul_sum]
    calc _ = (((2 : ℝ≥0∞) ^ m) ^ B * ((2 : ℝ≥0∞) ^ m)⁻¹ ^ B) * (((B : ℝ≥0∞) + 1) *
          ((2 : ℝ≥0∞) ^ m * ∑ s, P ((fun ω => (Y ω, ω)) ⁻¹' T s))) := by ring
      _ = ((B : ℝ≥0∞) + 1) * ∑ s, ∑ g : Fin m → Bool,
          P ((fun ω => (signAct g (Y ω), ω)) ⁻¹' T s) := by rw [hcan, one_mul, hQ]
      _ ≤ (K : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m) ^ (B + 1) * P A := hstep3
      _ = _ := by ring
  have hb0 : ((B : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hbtop : ((B : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have hofReal : ENNReal.ofReal ((K : ℝ) / ((B : ℝ) + 1)) = (K : ℝ≥0∞) * ((B : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hB, ENNReal.ofReal_natCast, div_eq_mul_inv,
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hofReal]
  calc _ = P (A ∩ {ω | flipPValue Φ Y ξ ω ≤ α}) * ((B : ℝ≥0∞) + 1) * ((B : ℝ≥0∞) + 1)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hb0 hbtop, mul_one]
    _ ≤ (K : ℝ≥0∞) * P A * ((B : ℝ≥0∞) + 1)⁻¹ := by gcongr
    _ = _ := by ring

end LimitsToLearning
