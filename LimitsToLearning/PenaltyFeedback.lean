import LimitsToLearning.FeedbackSetup
import LimitsToLearning.FeedbackInterfaces
import LimitsToLearning.FeedbackPerturbation
import LimitsToLearning.MartingaleTools
import LimitsToLearning.Pivotal
import LimitsToLearning.GarchInference

/-!
# Lemma G.3: the penalty (53) under feedback

Lemma G.3 (Appendix G; the rate (G.15), the penalty (53), and the conclusions (I.2) and (I.3)
of Theorem I.1). The signals follow a general design `D n` (G.6):
`S_t = Z_t + ∑_{j<t} φ_j ε_{t−j}`, with `(E n).H = 𝓗_Z` and `(E n).G t = 𝒢_t^Z`.
`Ψ̂ = S'S/T` and `Ψ̌ = Z'Z/T` (training rows); `ẑ(u) = u tr(Ψ̂)/P`, `ž(u) = u tr(Ψ̌)/P`,
`δ_z = |tr Ψ̂ − tr Ψ̌|/P`; `K̂(z)` (`Kpen`) are the evaluation weights of ridge regression (12)
on `S` at penalty `z`.

This module proves the rate (G.15) (`paper_lem_penalty_feedback_rate`) and the transfer steps of
parts (i) and (ii). The transfers take the *conclusions* of the case-(b) theorems at the
penalties `ž` as hypotheses and give the same conclusions at `ẑ`. Part (i)'s conclusion forms
are those of the case-(a) theorems `paper_llg1_case_a` and `paper_thm_robust_llg_case_a_i/_ii`,
with the sample `E.sampleK (K̂(z))` in place of `E.sample` (κ fixed). Part (ii) consumes
`CaseBPivotalFacts` for the experiment `E.withK (K̂(ž(z_ref)))` with grid `K̂(ž(u))`, and gives
the two conclusions of `paper_main_th_main_text_case_a` on the `ẑ`-grid, for `α < 0` and
`γ ∈ (0, 1/2)`. Lemma G.3(i) and (ii) from the hypotheses of case (b) are
`paper_lem_penalty_feedback_i`, `paper_lem_penalty_feedback_i_robust`,
`paper_lem_penalty_feedback_ii_lowrank` and `paper_lem_penalty_feedback_ii_tc` (MainCaseB.lean).
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

namespace GeneralDesign

variable {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)

/-- `Ψ̂ = S'S/T` of the actual (feedback) training signals. -/
noncomputable def penPsiHat (ω : Ω) : Matrix (Fin Pd) (Fin Pd) ℝ :=
  psiHat (sigTrain (fun t => D.sig E t ω) E.T)

/-- `Ψ̌ = Z'Z/T` of the exogenous training signals (`𝓗_Z`-measurable). -/
noncomputable def penPsiCheck (ω : Ω) : Matrix (Fin Pd) (Fin Pd) ℝ :=
  psiHat (sigTrain (fun t => D.Z t ω) E.T)

/-- `ẑ(u) = u tr(Ψ̂)/P` (the penalty (53) with multiplier `u`). -/
noncomputable def zHat (u : ℝ) (ω : Ω) : ℝ := u * (D.penPsiHat E ω).trace / Pd

/-- `ž(u) = u tr(Ψ̌)/P`. -/
noncomputable def zCheck (u : ℝ) (ω : Ω) : ℝ := u * (D.penPsiCheck E ω).trace / Pd

/-- `δ_z = |tr(Ψ̂) − tr(Ψ̌)|/P` (G.15). -/
noncomputable def deltaZ (ω : Ω) : ℝ := |(D.penPsiHat E ω).trace - (D.penPsiCheck E ω).trace| / Pd

/-- `K̂(z)`: evaluation weights of ridge regression (12) on the signals `S_t` at the (random)
penalty `z`. -/
noncomputable def Kpen (z : Ω → ℝ) : Ω → Matrix (Fin E.m) (Fin E.T) ℝ :=
  fun ω => ridgeKernel (fun t => D.sig E t ω) (z ω) E.T E.m

/-- The realized sample of `E` with the weights `K̂(z)`. -/
noncomputable def penSample (z : Ω → ℝ) (ω : Ω) : Sample E.T E.m := E.sampleK (D.Kpen E z) ω

/-- The experiment `E` with the weights `K̂(z)` (same `T, m, 𝓗_Z, f, ε, σ²`). -/
noncomputable def penExp (z : Ω → ℝ) : Experiment Ω := E.withK (D.Kpen E z)

end GeneralDesign

/-- The hypotheses of Lemma G.3 for experiments `E n` and general
designs `D n` (`(E n).H = 𝓗_Z`):
* the signals follow (G.6) (by construction, `GeneralDesign.sig`), `Z_t`
  `𝓗_Z`-measurable, with `φ̄ = sup_T ∑_j ‖φ_j‖ < ∞`;
* `E[ε_s | 𝒢_{s−1}^Z] = 0` (localized on `{σ̄_Z² ≤ M}`) and `E[ε_s² | 𝓗_Z] ≤ σ̄_Z²` for all
  `s`, with `σ̄_Z²` (`sigZ`) `𝓗_Z`-measurable and `O_p(1)`;
* `m/T` bounded away from zero and infinity; `D = E_OOS[y²]` bounded away from zero in
  probability; `tr(Ψ̌)/P` bounded away from zero in probability;
* `‖Z‖²_op/T = ‖Z'Z/T‖`, `‖S_O‖²_op/m`, `‖y‖²/T`, `‖y_OOS‖²/m`, `‖f‖²/T`,
  `‖f_OOS‖²/m` are `O_p(1)`.
`H_le`, `eps_meas` are the standing measurability conventions (as in `AssHetInnov`). -/
structure PenaltyHyp (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ) : Prop where
  H_le : ∀ n, (E n).H ≤ mΩ
  eps_meas : ∀ n t, Measurable ((E n).eps t)
  Z_meas : ∀ n t i, Measurable[(E n).H] (fun ω => (D n).Z t ω i)
  phibar : ∃ B : ℝ, ∀ n, Summable (fun j => vnorm ((D n).φ j))
    ∧ ∑' j, vnorm ((D n).φ j) ≤ B
  sigZ_meas : ∀ n, Measurable[(E n).H] (sigZ n)
  sigZ_bigOP : BigOP P sigZ
  mds : ∀ n t, CondMeanZeroLoc P ((E n).G t) ((E n).eps (t + 1)) (sigZ n)
  var : ∀ n t, CondLE P (E n).H (fun ω => (E n).eps (t + 1) ω ^ 2) (sigZ n)
  ratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c ≤ ((E n).m : ℝ) / (E n).T ∧ ((E n).m : ℝ) / (E n).T ≤ C
  D_away : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D)
  trZ_away : AwayFromZeroInProb P (fun n ω => ((D n).penPsiCheck (E n) ω).trace / Pd n)
  Z_op : BigOP P (fun n ω => opNorm ((D n).penPsiCheck (E n) ω))
  SO_op : BigOP P (fun n ω =>
    opNorm (psiHat (sigEval (fun t => (D n).sig (E n) t ω) (E n).T (E n).m)))
  y2 : BigOP P (fun n ω => ((E n).sample ω).yIS ⬝ᵥ ((E n).sample ω).yIS / (E n).T)
  yO2 : BigOP P (fun n ω => ((E n).sample ω).yO ⬝ᵥ ((E n).sample ω).yO / (E n).m)
  f2 : BigOP P (fun n ω => ((E n).sample ω).fIS ⬝ᵥ ((E n).sample ω).fIS / (E n).T)
  fO2 : BigOP P (fun n ω => ((E n).sample ω).fO ⬝ᵥ ((E n).sample ω).fO / (E n).m)

/-! ## Proof helpers -/

section PenVec

/-- `|‖a‖² − ‖b‖²| ≤ ‖a − b‖(‖a‖ + ‖b‖)`. -/
lemma abs_vnorm_sq_sub_le {n : ℕ} (a b : Fin n → ℝ) :
    |vnorm a ^ 2 - vnorm b ^ 2| ≤ vnorm (a - b) * (vnorm a + vnorm b) := by
  have e : vnorm a ^ 2 - vnorm b ^ 2 = (a - b) ⬝ᵥ (a + b) := by
    rw [vnorm_sq, vnorm_sq, sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a]
    ring
  rw [e]
  exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (vnorm_add_le _ _) (vnorm_nonneg _))

lemma vnorm_single' {n : ℕ} (i : Fin n) : vnorm (Pi.single i (1 : ℝ) : Fin n → ℝ) = 1 := by
  simp [vnorm, dotProduct, Pi.single_apply]

/-- Rows of a matrix with `‖M‖ ≤ c` have norm `≤ c`. -/
lemma OpBound.row_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (h : OpBound M c)
    (i : Fin m) : vnorm (M i) ≤ c := by
  have h1 := h.transpose.2 (Pi.single i 1)
  rw [Matrix.mulVec_single_one, vnorm_single', mul_one] at h1
  exact h1

/-- Columns of a matrix with `‖M‖ ≤ c` have norm `≤ c`. -/
lemma OpBound.col_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (h : OpBound M c)
    (j : Fin n) : vnorm (fun i => M i j) ≤ c := by
  have h1 := h.2 (Pi.single j 1)
  rw [Matrix.mulVec_single_one, vnorm_single', mul_one] at h1
  exact h1

/-- `tr(K'K) = ∑ᵢ ‖Kᵢ‖²` (rows). -/
lemma trace_transpose_mul_self_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    (Kᵀ * K).trace = ∑ i, vnorm (K i) ^ 2 := by
  simp only [vnorm_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct]
  exact Finset.sum_comm

/-- `tr((K'K)²) = ∑ᵢ ‖K Kᵢ‖²` (rows). -/
lemma trace_sq_transpose_mul_self_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    (Kᵀ * K * (Kᵀ * K)).trace = ∑ i, vnorm (K *ᵥ K i) ^ 2 := by
  have h1 : (Kᵀ * K * (Kᵀ * K)).trace = (K * Kᵀ * (K * Kᵀ)).trace := by
    have := Matrix.trace_mul_comm Kᵀ (K * (Kᵀ * K))
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  rw [h1]
  simp only [vnorm_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end PenVec

/-! ### `O_p(δ)` bounds with explicit factors (Step 3 bookkeeping) -/

section LipCalc

variable {P : Measure Ω}

lemma tendsto_measure_union_zero {A B : ℕ → Set Ω}
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 0)) (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => P (A n ∪ B n)) atTop (𝓝 0) := by
  have h := hA.add hB
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_union_le _ _

/-- `o_p(1)` transfer off null events, with the bound holding eventually. -/
lemma LittleOP.of_abs_le_off_ev {X Y : ℕ → Ω → ℝ} {Bad : ℕ → Set Ω} (hY : LittleOP P Y)
    (hB : Tendsto (fun n => P (Bad n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω, ω ∉ Bad n → |X n ω| ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  have h2 := (hY ε hε).add hB
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hb : ω ∈ Bad n
  · exact Or.inr hb
  · exact Or.inl ((show ε ≤ |X n ω| from hω).trans (hn ω hb))

/-- `O_p(1)` transfer off null events, with the bound holding eventually. -/
lemma BigOP.of_abs_le_off_ev {X Y : ℕ → Ω → ℝ} {Bad : ℕ → Set Ω} (hY : BigOP P Y)
    (hB : Tendsto (fun n => P (Bad n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω, ω ∉ Bad n → |X n ω| ≤ |Y n ω|) : BigOP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M, ?_⟩
  filter_upwards [hM, eventually_le_ofReal_of_tendsto_zero hB (half_pos hε), h] with n h1 h2 h3
  calc P {ω | M < |X n ω|} ≤ P {ω | M < |Y n ω|} + P (Bad n) := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hb : ω ∈ Bad n
        · exact Or.inr hb
        · exact Or.inl (lt_of_lt_of_le hω (h3 ω hb))
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

/-- `X n = O_p(δ n)` with an explicit `O_p(1)` factor `B` off events of vanishing probability
(the bookkeeping of Step 3 of the proof of Lemma G.3). -/
def LipOP (P : Measure Ω) (X δ : ℕ → Ω → ℝ) : Prop :=
  ∃ B : ℕ → Ω → ℝ, ∃ Bad : ℕ → Set Ω, BigOP P B ∧ Tendsto (fun n => P (Bad n)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ ω, ω ∉ Bad n → |X n ω| ≤ δ n ω * |B n ω|

variable {X Y δ : ℕ → Ω → ℝ}

lemma LipOP.of_le (h : LipOP P X δ) {Bad' : ℕ → Set Ω}
    (hB : Tendsto (fun n => P (Bad' n)) atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ ω, ω ∉ Bad' n → |Y n ω| ≤ |X n ω|) : LipOP P Y δ := by
  obtain ⟨B, Bad, hBo, hBad, hX⟩ := h
  refine ⟨B, fun n => Bad n ∪ Bad' n, hBo, tendsto_measure_union_zero hBad hB, ?_⟩
  filter_upwards [hX, hle] with n h1 h2 ω hω
  simp only [Set.mem_union, not_or] at hω
  exact (h2 ω hω.2).trans (h1 ω hω.1)

lemma LipOP.of_eq (h : LipOP P X δ) (hle : ∀ n ω, Y n ω = X n ω) : LipOP P Y δ :=
  h.of_le (Bad' := fun _ => ∅) (by simp)
    (Eventually.of_forall fun n ω _ => le_of_eq (by rw [hle n ω]))

variable [IsFiniteMeasure P]

lemma LipOP.add (hX : LipOP P X δ) (hY : LipOP P Y δ) :
    LipOP P (fun n ω => X n ω + Y n ω) δ := by
  obtain ⟨B1, Bad1, hB1, hBad1, h1⟩ := hX
  obtain ⟨B2, Bad2, hB2, hBad2, h2⟩ := hY
  refine ⟨fun n ω => |B1 n ω| + |B2 n ω|, fun n => Bad1 n ∪ Bad2 n, hB1.abs.add' hB2.abs,
    tendsto_measure_union_zero hBad1 hBad2, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 ω hω
  simp only [Set.mem_union, not_or] at hω
  have a1 := h1 ω hω.1
  have a2 := h2 ω hω.2
  rw [abs_of_nonneg (by positivity : 0 ≤ |B1 n ω| + |B2 n ω|), mul_add]
  exact (abs_add_le _ _).trans (add_le_add a1 a2)

lemma LipOP.mul_bigOP (hX : LipOP P X δ) (hY : BigOP P Y) :
    LipOP P (fun n ω => X n ω * Y n ω) δ := by
  obtain ⟨B, Bad, hB, hBad, h⟩ := hX
  refine ⟨fun n ω => B n ω * Y n ω, Bad, hB.mul' hY, hBad, ?_⟩
  filter_upwards [h] with n h ω hω
  rw [abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ω hω) (abs_nonneg _)

lemma LipOP.bigOP_mul (hY : BigOP P Y) (hX : LipOP P X δ) :
    LipOP P (fun n ω => Y n ω * X n ω) δ :=
  (hX.mul_bigOP hY).of_eq fun _ _ => mul_comm _ _

lemma LipOP.const_mul (c : ℝ) (hX : LipOP P X δ) : LipOP P (fun n ω => c * X n ω) δ :=
  hX.bigOP_mul (BigOP.const' c)

lemma LipOP.neg (hX : LipOP P X δ) : LipOP P (fun n ω => -X n ω) δ :=
  (hX.const_mul (-1)).of_eq fun n ω => by ring

lemma LipOP.sub (hX : LipOP P X δ) (hY : LipOP P Y δ) :
    LipOP P (fun n ω => X n ω - Y n ω) δ :=
  (hX.add hY.neg).of_eq fun n ω => by ring

/-- Product rule: `x̂ŷ − x̌y̌ = (x̂ − x̌)ŷ + x̌(ŷ − y̌)`. -/
lemma LipOP.mul_sub {a a' b b' : ℕ → Ω → ℝ} (ha : LipOP P (fun n ω => a n ω - a' n ω) δ)
    (hb : LipOP P (fun n ω => b n ω - b' n ω) δ) (hb0 : BigOP P b) (ha0 : BigOP P a') :
    LipOP P (fun n ω => a n ω * b n ω - a' n ω * b' n ω) δ :=
  ((ha.mul_bigOP hb0).add (hb.bigOP_mul ha0)).of_eq fun n ω => by ring

/-- `s δ = o_p(1)` and `X = O_p(δ)` give `s X = o_p(1)` (`s ≥ 0` deterministic). -/
lemma LipOP.littleOP (h : LipOP P X δ) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    (hδ : LittleOP P (fun n ω => s n * δ n ω)) : LittleOP P (fun n ω => s n * X n ω) := by
  obtain ⟨B, Bad, hB, hBad, hX⟩ := h
  refine LittleOP.of_abs_le_off_ev (hδ.mulB hB.abs) hBad ?_
  filter_upwards [hX] with n hn ω hω
  have h1 := hn ω hω
  have h0 : 0 ≤ δ n ω * |B n ω| := (abs_nonneg _).trans h1
  calc |s n * X n ω| = s n * |X n ω| := by rw [abs_mul, abs_of_nonneg (hs n)]
    _ ≤ s n * (δ n ω * |B n ω|) := mul_le_mul_of_nonneg_left h1 (hs n)
    _ ≤ |s n * δ n ω| * |B n ω| := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = abs (s n * δ n ω * |B n ω|) := by rw [abs_mul (s n * δ n ω), abs_abs]

lemma LipOP.littleOP_one (h : LipOP P X δ) (hδ : LittleOP P δ) : LittleOP P X :=
  (h.littleOP (fun _ => 1) (fun _ => zero_le_one)
    (hδ.of_abs_le fun n ω => le_of_eq (by rw [one_mul]))).of_abs_le
    fun n ω => le_of_eq (by rw [one_mul])

lemma bigOP_of_lip {X Y : ℕ → Ω → ℝ} (hY : BigOP P Y)
    (h : LipOP P (fun n ω => X n ω - Y n ω) δ) (hδ : LittleOP P δ) : BigOP P X :=
  ((h.littleOP_one hδ).bigOP.add' hY).of_abs_le' fun n ω => le_of_eq (by ring_nf)

end LipCalc

/-- Second-moment form of `mds_linear_condLE` with `𝓗`-measurable coefficients: if
`E[ε_{t+1} | 𝒢_t] = 0` (localized on `{C ≤ M}`) and `E[ε²_{t+1} | 𝓗] ≤ C` with `C`
`𝓗`-measurable, then `E[(∑_{i∈s} ε_{i+1} c_i)² | 𝓗] ≤ C⁺ ∑_{i∈s} c_i²` for `𝓗`-measurable
`c_i` (Step 1 of the proof of Lemma G.3). -/
theorem mds_linear_condLE_sq {P : Measure Ω} [IsFiniteMeasure P] (E : Experiment Ω)
    (hH : E.H ≤ mΩ) (heps : ∀ t, Measurable (E.eps t)) {C : Ω → ℝ} (hC : Measurable[E.H] C)
    (hmds : ∀ t, CondMeanZeroLoc P (E.G t) (E.eps (t + 1)) C)
    (hvar : ∀ t, CondLE P E.H (fun ω => E.eps (t + 1) ω ^ 2) C)
    (s : Finset ℕ) (c : ℕ → Ω → ℝ) (hc : ∀ i ∈ s, Measurable[E.H] (c i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, E.eps (i + 1) ω * c i ω) ^ 2)
      (fun ω => max (C ω) 0 * ∑ i ∈ s, c i ω ^ 2) := by
  have hGle : ∀ t, E.G t ≤ mΩ := fun t => sup_le hH (iSup₂_le fun i _ => (heps i).comap_le)
  have hcm : ∀ i ∈ s, Measurable (c i) := fun i hi => (hc i hi).mono hH le_rfl
  have hCm : Measurable C := hC.mono hH le_rfl
  have hF : Measurable[E.H] fun ω => max (C ω) 0 + ∑ i ∈ s, |c i ω| :=
    (hC.max measurable_const).add
      (Finset.measurable_sum _ fun i hi => continuous_abs.measurable.comp (hc i hi))
  refine CondLE.of_localize hF fun K A hA hAK => ?_
  have hAm : MeasurableSet A := hH _ hA
  have hCK : ∀ ω ∈ A, C ω ≤ K := fun ω hω =>
    ((le_max_left _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (hAK ω hω)
  have hcK : ∀ i ∈ s, ∀ ω ∈ A, |c i ω| ≤ K := fun i hi ω hω =>
    ((Finset.single_le_sum (f := fun i => |c i ω|)
      (fun _ _ => abs_nonneg _) hi).trans (le_add_of_nonneg_left (le_max_right _ _))).trans
      (hAK ω hω)
  have hε2 : ∀ t, Integrable (fun ω => E.eps (t + 1) ω ^ 2) (P.restrict A) := fun t =>
    (hvar t).integrable_restrict ((heps _).pow_const 2) (fun ω => sq_nonneg _) hA hCK
  have hζ : ∀ i ∈ s, MemLp (fun ω => E.eps (i + 1) ω * c i ω) 2 (P.restrict A) := by
    intro i hi
    have hm : Measurable fun ω => E.eps (i + 1) ω * c i ω := (heps _).mul (hcm i hi)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine ((hε2 i).const_mul ((K : ℝ) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem hAm fun ω hω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have h1 : c i ω ^ 2 ≤ (K : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcK i hi ω hω) 2
    calc E.eps (i + 1) ω ^ 2 * c i ω ^ 2 ≤ E.eps (i + 1) ω ^ 2 * (K : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (K : ℝ) ^ 2 * E.eps (i + 1) ω ^ 2 := mul_comm _ _
  have horth : ∀ i ∈ s, ∀ k ∈ s, i < k →
      ∫ ω, (E.eps (i + 1) ω * c i ω) * (E.eps (k + 1) ω * c k ω) ∂(P.restrict A) = 0 := by
    intro i hi k hk hik
    have hg : Measurable[E.G k] fun ω => E.eps (i + 1) ω * c i ω * c k ω :=
      ((E.measurable_eps_G (i := i + 1) (t := k) (by omega) (by omega)).mul
        ((hc i hi).mono (E.H_le_G k) le_rfl)).mul ((hc k hk).mono (E.H_le_G k) le_rfl)
    have hint : Integrable (fun ω => E.eps (i + 1) ω * c i ω * c k ω * E.eps (k + 1) ω)
        (P.restrict A) :=
      ((hζ i hi).integrable_mul (hζ k hk)).congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
    have h0 := CondMeanZeroLoc.setIntegral_mul_eq_zero (hGle k) (hmds k) (E.H_le_G k _ hA)
      hCK hg hint
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans h0
    ring
  have hsum := lintegral_sq_sum_of_orth s (fun i ω => E.eps (i + 1) ω * c i ω) hζ horth
  rw [hsum]
  have hterm : ∀ i ∈ s, CondLE P E.H (fun ω => (E.eps (i + 1) ω * c i ω) ^ 2)
      (fun ω => c i ω ^ 2 * max (C ω) 0) := fun i hi =>
    (((hvar i).mono (fun ω => le_rfl) (fun ω => le_max_left (C ω) 0)).mul_left hH
      ((heps (i + 1)).pow_const 2) (hCm.max measurable_const) ((hc i hi).pow_const 2)
      (fun ω => sq_nonneg (c i ω))).mono (fun ω => le_of_eq (by ring)) (fun ω => le_rfl)
  refine (Finset.sum_le_sum fun i hi => hterm i hi A hA).trans (le_of_eq ?_)
  rw [← lintegral_finsetSum _ fun i hi =>
    (show Measurable fun ω => ENNReal.ofReal (c i ω ^ 2 * max (C ω) 0) from
      ((hcm i hi).pow_const 2 |>.mul (hCm.max measurable_const)).ennreal_ofReal)]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (sq_nonneg _) (le_max_right _ _)), ← Finset.sum_mul, mul_comm]

/-! ### Step 1: the rate (G.15) -/

section Rate

/-- `tr Ψ̂ = T⁻¹ ∑_t ‖S_t‖²`. -/
lemma trace_psiHat_sigTrain {p : ℕ} (g : ℕ → Fin p → ℝ) (T : ℕ) :
    (psiHat (sigTrain g T)).trace = (1 / (T : ℝ)) * ∑ t : Fin T, g t ⬝ᵥ g t := by
  rw [psiHat, Matrix.trace_smul, smul_eq_mul, trace_transpose_mul_self_eq]
  simp only [vnorm_sq]
  rfl

/-- `(∑ aⱼbⱼ)² ≤ (∑ aⱼ)(∑ aⱼbⱼ²)` for `aⱼ ≥ 0`. -/
lemma sq_sum_mul_le_weighted {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) :
    (∑ j ∈ s, a j * b j) ^ 2 ≤ (∑ j ∈ s, a j) * ∑ j ∈ s, a j * b j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (a j))
    (fun j => Real.sqrt (a j) * b j)
  have e1 : ∀ j ∈ s, Real.sqrt (a j) * (Real.sqrt (a j) * b j) = a j * b j := fun j hj => by
    rw [← mul_assoc, Real.mul_self_sqrt (ha j hj)]
  have e2 : ∀ j ∈ s, Real.sqrt (a j) ^ 2 = a j := fun j hj => Real.sq_sqrt (ha j hj)
  have e3 : ∀ j ∈ s, (Real.sqrt (a j) * b j) ^ 2 = a j * b j ^ 2 := fun j hj => by
    rw [mul_pow, Real.sq_sqrt (ha j hj)]
  rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h

/-- Reindexing of the lag double sum: `∑_{t<T} ∑_{j<t} g(t, j) = ∑_{j<T} ∑_{i<T−j−1} g(j+1+i, j)`. -/
lemma sum_range_lag_eq {β : Type*} [AddCommMonoid β] (T : ℕ) (g : ℕ → ℕ → β) :
    ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range t, g t j
      = ∑ j ∈ Finset.range T, ∑ i ∈ Finset.range (T - (j + 1)), g (j + 1 + i) j := by
  rw [Finset.sum_comm' (t' := Finset.range T) (s' := fun j => Finset.Ico (j + 1) T)]
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_Ico_eq_sum_range _ _ _
  · intro t j
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

/-- `∑_{i<T−j−1} f(j+1+i) ≤ ∑_{t<T} f t` for `f ≥ 0`. -/
lemma sum_range_shift_le (T j : ℕ) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ i ∈ Finset.range (T - (j + 1)), f (j + 1 + i) ≤ ∑ t ∈ Finset.range T, f t := by
  rw [← Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun t ht => by simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega)
    (fun t _ _ => hf t)

variable {P : Measure Ω}

/-- Step 1: `tr(Ψ̂) − tr(Ψ̌) = O_p(1)`, from `T(tr Ψ̂ − tr Ψ̌) = 2tr(Z'F) + ‖F‖_F²`,
`E[‖F‖_F² | 𝓗_Z] ≤ T φ̄² σ̄_Z²` and `E[|tr(Z'F)| | 𝓗_Z] ≤ φ̄ σ̄_Z ‖Z‖_op` (orthogonality of the
`ε_s` given `𝓗_Z`, lag by lag). -/
theorem penalty_trace_diff_bigOP [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ) (h : PenaltyHyp P E D sigZ) :
    BigOP P (fun n ω =>
      ((D n).penPsiHat (E n) ω).trace - ((D n).penPsiCheck (E n) ω).trace) := by
  obtain ⟨B, hB⟩ := h.phibar
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  -- `F_t = ∑_{j<t} ε_{t−j} φ_j`, `a_j = ‖φ_j‖`
  set F : (n : ℕ) → ℕ → Ω → Fin (Pd n) → ℝ :=
    fun n t ω => ∑ j ∈ Finset.range t, (E n).eps (t - j) ω • (D n).φ j with hF
  set a : ℕ → ℕ → ℝ := fun n j => vnorm ((D n).φ j) with ha
  have ha0 : ∀ n j, 0 ≤ a n j := fun n j => vnorm_nonneg _
  have hsumA : ∀ n t, ∑ j ∈ Finset.range t, a n j ≤ B' := fun n t =>
    ((hB n).1.sum_le_tsum _ fun j _ => vnorm_nonneg _).trans ((hB n).2.trans (le_max_left _ _))
  set σp : ℕ → Ω → ℝ := fun n ω => max (sigZ n ω) 0 with hσp
  have hσp0 : ∀ n ω, 0 ≤ σp n ω := fun n ω => le_max_right _ _
  have hσpm : ∀ n, Measurable[(E n).H] (σp n) := fun n => (h.sigZ_meas n).max measurable_const
  have hσpB : BigOP P σp := BigOP.of_abs_le' h.sigZ_bigOP fun n ω => by
    rw [abs_of_nonneg (hσp0 n ω)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hHle := h.H_le
  have hvar : ∀ n t, CondLE P (E n).H (fun ω => (E n).eps (t + 1) ω ^ 2) (σp n) := fun n t =>
    (h.var n t).mono (fun _ => le_rfl) (fun _ => le_max_left _ _)
  have hZm : ∀ n t (v : Fin (Pd n) → ℝ), Measurable[(E n).H] (fun ω => (D n).Z t ω ⬝ᵥ v) :=
    fun n t v => Finset.measurable_sum _ fun i _ => (h.Z_meas n t i).mul_const _
  -- the identity
  have hid : ∀ n ω, ((D n).penPsiHat (E n) ω).trace - ((D n).penPsiCheck (E n) ω).trace
      = 2 * ((1 / ((E n).T : ℝ)) * ∑ t : Fin (E n).T, (D n).Z t ω ⬝ᵥ F n t ω)
        + (1 / ((E n).T : ℝ)) * ∑ t : Fin (E n).T, F n t ω ⬝ᵥ F n t ω := by
    intro n ω
    simp only [GeneralDesign.penPsiHat, GeneralDesign.penPsiCheck, trace_psiHat_sigTrain]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have e : ∀ t : Fin (E n).T, (D n).sig (E n) t ω ⬝ᵥ (D n).sig (E n) t ω
        - (D n).Z t ω ⬝ᵥ (D n).Z t ω
        = 2 * ((D n).Z t ω ⬝ᵥ F n t ω) + F n t ω ⬝ᵥ F n t ω := fun t => by
      show ((D n).Z t ω + F n t ω) ⬝ᵥ ((D n).Z t ω + F n t ω) - _ = _
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (F n t ω)]
      ring
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- `‖F‖_F²/T = O_p(1)`
  set U2 : ℕ → Ω → ℝ := fun n ω => ∑ t : Fin (E n).T, ∑ j ∈ Finset.range t,
    (1 / ((E n).T : ℝ)) * (B' * a n j) * (E n).eps (t - j) ω ^ 2 with hU2
  have hFF : ∀ n ω, (1 / ((E n).T : ℝ)) * ∑ t : Fin (E n).T, F n t ω ⬝ᵥ F n t ω ≤ U2 n ω := by
    intro n ω
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 : vnorm (F n t ω) ≤ ∑ j ∈ Finset.range t, a n j * |(E n).eps (t - j) ω| := by
      refine (vnorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [vnorm_smul, mul_comm]
    have h2 := sq_sum_mul_le_weighted (Finset.range t) (a n) (fun j => |(E n).eps (t - j) ω|)
      (fun j _ => ha0 n j)
    have hbd : F n t ω ⬝ᵥ F n t ω
        ≤ ∑ j ∈ Finset.range t, B' * a n j * (E n).eps (t - j) ω ^ 2 := by
      rw [← vnorm_sq]
      calc vnorm (F n t ω) ^ 2 ≤ (∑ j ∈ Finset.range t, a n j * |(E n).eps (t - j) ω|) ^ 2 :=
            pow_le_pow_left₀ (vnorm_nonneg _) h1 2
        _ ≤ _ := h2
        _ ≤ B' * ∑ j ∈ Finset.range t, a n j * |(E n).eps (t - j) ω| ^ 2 :=
            mul_le_mul_of_nonneg_right (hsumA n t)
              (Finset.sum_nonneg fun j _ => mul_nonneg (ha0 n j) (sq_nonneg _))
        _ = ∑ j ∈ Finset.range t, B' * a n j * (E n).eps (t - j) ω ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [sq_abs]; ring
    calc (1 / ((E n).T : ℝ)) * (F n t ω ⬝ᵥ F n t ω)
        ≤ (1 / ((E n).T : ℝ)) * ∑ j ∈ Finset.range t, B' * a n j * (E n).eps (t - j) ω ^ 2 :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hU2m : ∀ n, Measurable (U2 n) := fun n =>
    Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((h.eps_meas n _).pow_const 2)
  have hU20 : ∀ n ω, 0 ≤ U2 n ω := fun n ω =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB'0 (ha0 n j))) (sq_nonneg _)
  have hU2c : ∀ n, CondLE P (E n).H (U2 n) (fun ω => B' ^ 2 * σp n ω) := by
    intro n
    have hterm : ∀ t : Fin (E n).T, ∀ j ∈ Finset.range t, CondLE P (E n).H
        (fun ω => (1 / ((E n).T : ℝ)) * (B' * a n j) * (E n).eps (t - j) ω ^ 2)
        (fun ω => (1 / ((E n).T : ℝ)) * (B' * a n j) * σp n ω) := by
      intro t j hj
      have hj' : j < (t : ℕ) := Finset.mem_range.1 hj
      have e : (t : ℕ) - j = ((t : ℕ) - j - 1) + 1 := by omega
      have := (hvar n ((t : ℕ) - j - 1)).mul_left (hHle n) ((h.eps_meas n _).pow_const 2)
        ((hσpm n).mono (hHle n) le_rfl)
        (measurable_const (a := (1 / ((E n).T : ℝ)) * (B' * a n j)))
        (fun _ => mul_nonneg (by positivity) (mul_nonneg hB'0 (ha0 n j)))
      rw [← e] at this
      exact this
    have hs := CondLE.finset_sum (Finset.univ : Finset (Fin (E n).T))
      (fun (t : Fin (E n).T) _ => CondLE.finset_sum (Finset.range t)
      (hterm t)
      (fun j _ => measurable_const.mul ((h.eps_meas n _).pow_const 2))
      (fun j _ => measurable_const.mul ((hσpm n).mono (hHle n) le_rfl))
      (fun j _ ω => mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB'0 (ha0 n j)))
        (sq_nonneg _))
      (fun j _ ω => mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB'0 (ha0 n j)))
        (hσp0 n ω)))
      (fun t _ => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((h.eps_meas n _).pow_const 2))
      (fun t _ => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((hσpm n).mono (hHle n) le_rfl))
      (fun t _ ω => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB'0 (ha0 n j))) (sq_nonneg _))
      (fun t _ ω => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB'0 (ha0 n j))) (hσp0 n ω))
    refine hs.mono (fun ω => le_rfl) fun ω => ?_
    calc ∑ t : Fin (E n).T, ∑ j ∈ Finset.range t,
          (1 / ((E n).T : ℝ)) * (B' * a n j) * σp n ω
        = ∑ t : Fin (E n).T, (1 / ((E n).T : ℝ)) * B' * σp n ω
            * ∑ j ∈ Finset.range t, a n j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ _t : Fin (E n).T, (1 / ((E n).T : ℝ)) * B' * σp n ω * B' :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsumA n t)
            (mul_nonneg (mul_nonneg (by positivity) hB'0) (hσp0 n ω))
      _ ≤ B' ^ 2 * σp n ω := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (E n).T with hT | hT
          · rw [hT]; simp only [Nat.cast_zero, zero_mul]; positivity
          · have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
            apply le_of_eq; field_simp
  have hU2B : BigOP P U2 :=
    BigOP.of_condLE (fun n => hHle n) hU2m hU20
      (fun n => measurable_const.mul (hσpm n)) hU2c ((BigOP.const' (B' ^ 2)).mul' hσpB)
  -- `tr(Z'F)/T = O_p(1)`: lag by lag, `X_j = ∑_i ε_{i+1} (Z_{j+1+i}'φ_j)`
  set c : (n : ℕ) → ℕ → ℕ → Ω → ℝ := fun n j i ω => (D n).Z (j + 1 + i) ω ⬝ᵥ (D n).φ j with hc
  set X : (n : ℕ) → ℕ → Ω → ℝ := fun n j ω =>
    ∑ i ∈ Finset.range ((E n).T - (j + 1)), (E n).eps (i + 1) ω * c n j i ω with hX
  have hZF : ∀ n ω, ∑ t : Fin (E n).T, (D n).Z t ω ⬝ᵥ F n t ω
      = ∑ j ∈ Finset.range (E n).T, X n j ω := by
    intro n ω
    have e1 : ∀ t : Fin (E n).T, (D n).Z t ω ⬝ᵥ F n t ω
        = ∑ j ∈ Finset.range t, (E n).eps (t - j) ω * ((D n).Z t ω ⬝ᵥ (D n).φ j) := fun t => by
      simp only [hF, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun t _ => e1 t]
    rw [Fin.sum_univ_eq_sum_range (fun t => ∑ j ∈ Finset.range t,
      (E n).eps (t - j) ω * ((D n).Z t ω ⬝ᵥ (D n).φ j)), sum_range_lag_eq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    congr 2
    omega
  set V : (n : ℕ) → ℕ → Ω → ℝ := fun n j ω =>
    σp n ω * ∑ i ∈ Finset.range ((E n).T - (j + 1)), c n j i ω ^ 2 with hV
  have hcm : ∀ n j i, Measurable[(E n).H] (c n j i) := fun n j i => hZm n _ _
  have hVm : ∀ n j, Measurable[(E n).H] (V n j) := fun n j =>
    (hσpm n).mul (Finset.measurable_sum _ fun i _ => (hcm n j i).pow_const 2)
  have hXm : ∀ n j, Measurable (X n j) := fun n j =>
    Finset.measurable_sum _ fun i _ =>
      (h.eps_meas n _).mul ((hcm n j i).mono (hHle n) le_rfl)
  have hX2 : ∀ n j, CondLE P (E n).H (fun ω => |X n j ω| ^ 2) (V n j) := fun n j =>
    (mds_linear_condLE_sq (E n) (hHle n) (h.eps_meas n) (h.sigZ_meas n) (h.mds n) (h.var n)
      _ (c n j) (fun i _ => hcm n j i)).mono (fun ω => le_of_eq (sq_abs _)) (fun ω => le_rfl)
  have hX1 : ∀ n j, CondLE P (E n).H (fun ω => |X n j ω|) (fun ω => Real.sqrt (V n j ω)) := by
    intro n j
    have h1 := CondLE.mul_sqrt (hHle n) (X := fun ω => |X n j ω|) (Z := fun _ => (1 : ℝ))
      (a := V n j) (b := fun _ => 1) (continuous_abs.measurable.comp (hXm n j))
      measurable_const (hVm n j) measurable_const (hX2 n j) (fun A _ => by simp)
    exact h1.mono (fun ω => le_of_eq (mul_one _).symm)
      (fun ω => le_of_eq (by simp only [Real.sqrt_one, mul_one]))
  set V1 : ℕ → Ω → ℝ := fun n ω =>
    ∑ j ∈ Finset.range (E n).T, (1 / ((E n).T : ℝ)) * |X n j ω| with hV1
  set U1 : ℕ → Ω → ℝ := fun n ω =>
    ∑ j ∈ Finset.range (E n).T, (1 / ((E n).T : ℝ)) * Real.sqrt (V n j ω) with hU1
  have hV1c : ∀ n, CondLE P (E n).H (V1 n) (U1 n) := fun n =>
    CondLE.finset_sum _ (fun j _ => (hX1 n j).mul_left (hHle n)
        (continuous_abs.measurable.comp (hXm n j)) ((hVm n j).mono (hHle n) le_rfl).sqrt
        (measurable_const (a := 1 / ((E n).T : ℝ))) (fun _ => by positivity))
      (fun j _ => measurable_const.mul (continuous_abs.measurable.comp (hXm n j)))
      (fun j _ => measurable_const.mul ((hVm n j).mono (hHle n) le_rfl).sqrt)
      (fun j _ ω => mul_nonneg (by positivity) (abs_nonneg _))
      (fun j _ ω => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  -- `√V_j ≤ ‖φ_j‖ √(σ̄² T ‖Ψ̌‖)`
  have hVle : ∀ n j ω, Real.sqrt (V n j ω)
      ≤ Real.sqrt (σp n ω * (E n).T * opNorm ((D n).penPsiCheck (E n) ω)) * a n j := by
    intro n j ω
    have hZop := (opBound_of_psiHat (sigTrain (fun t => (D n).Z t ω) (E n).T)).2 ((D n).φ j)
    have hsq : ∑ t ∈ Finset.range (E n).T, ((D n).Z t ω ⬝ᵥ (D n).φ j) ^ 2
        = vnorm (sigTrain (fun t => (D n).Z t ω) (E n).T *ᵥ (D n).φ j) ^ 2 := by
      rw [vnorm_sq, ← Fin.sum_univ_eq_sum_range (fun t => ((D n).Z t ω ⬝ᵥ (D n).φ j) ^ 2)]
      simp only [dotProduct, sq]
      rfl
    have h1 : V n j ω ≤ σp n ω * ((E n).T * opNorm ((D n).penPsiCheck (E n) ω) * a n j ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (hσp0 n ω)
      refine (sum_range_shift_le (E n).T j (fun t => ((D n).Z t ω ⬝ᵥ (D n).φ j) ^ 2)
        (fun t => sq_nonneg _)).trans ?_
      rw [hsq]
      refine (pow_le_pow_left₀ (vnorm_nonneg _) hZop 2).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (opNorm_nonneg _)]
      rfl
    have hN0 : 0 ≤ σp n ω * (E n).T * opNorm ((D n).penPsiCheck (E n) ω) :=
      mul_nonneg (mul_nonneg (hσp0 n ω) (Nat.cast_nonneg _)) (opNorm_nonneg _)
    calc Real.sqrt (V n j ω)
        ≤ Real.sqrt (σp n ω * ((E n).T * opNorm ((D n).penPsiCheck (E n) ω) * a n j ^ 2)) :=
          Real.sqrt_le_sqrt h1
      _ = _ := by
          rw [show σp n ω * ((E n).T * opNorm ((D n).penPsiCheck (E n) ω) * a n j ^ 2)
            = σp n ω * (E n).T * opNorm ((D n).penPsiCheck (E n) ω) * a n j ^ 2 by ring,
            Real.sqrt_mul hN0, Real.sqrt_sq (ha0 n j)]
  have hU1le : ∀ n ω, |U1 n ω|
      ≤ |B' * Real.sqrt (σp n ω * opNorm ((D n).penPsiCheck (E n) ω))| := by
    intro n ω
    have hN0 : 0 ≤ σp n ω * opNorm ((D n).penPsiCheck (E n) ω) :=
      mul_nonneg (hσp0 n ω) (opNorm_nonneg _)
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
      (Real.sqrt_nonneg _)), abs_of_nonneg (mul_nonneg hB'0 (Real.sqrt_nonneg _))]
    rcases Nat.eq_zero_or_pos (E n).T with hT | hT
    · simp only [hT, Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg hB'0 (Real.sqrt_nonneg _)
    have hT' : (1 : ℝ) ≤ (E n).T := by exact_mod_cast hT
    have hT0 : (0 : ℝ) < (E n).T := by linarith
    set R := Real.sqrt (σp n ω * (E n).T * opNorm ((D n).penPsiCheck (E n) ω))
    have key : (1 / ((E n).T : ℝ)) * R
        ≤ Real.sqrt (σp n ω * opNorm ((D n).penPsiCheck (E n) ω)) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hT0]
      calc R ≤ Real.sqrt (σp n ω * opNorm ((D n).penPsiCheck (E n) ω) * (E n).T ^ 2) :=
            Real.sqrt_le_sqrt (by
              have := mul_nonneg hN0 (mul_nonneg hT0.le (sub_nonneg.2 hT'))
              nlinarith)
        _ = _ := by rw [Real.sqrt_mul hN0, Real.sqrt_sq hT0.le]
    calc U1 n ω ≤ ∑ j ∈ Finset.range (E n).T, (1 / ((E n).T : ℝ)) * (R * a n j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVle n j ω) (by positivity)
      _ = (1 / ((E n).T : ℝ)) * R * ∑ j ∈ Finset.range (E n).T, a n j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Real.sqrt (σp n ω * opNorm ((D n).penPsiCheck (E n) ω)) * B' :=
          mul_le_mul key (hsumA n _) (Finset.sum_nonneg fun j _ => ha0 n j) (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have hU1B : BigOP P U1 := BigOP.of_abs_le'
    ((BigOP.const' B').mul' (hσpB.mul' h.Z_op).sqrt) hU1le
  have hV1B : BigOP P V1 :=
    BigOP.of_condLE (fun n => hHle n)
      (fun n => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (continuous_abs.measurable.comp (hXm n j)))
      (fun n ω => Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (abs_nonneg _))
      (fun n => Finset.measurable_sum _ fun j _ => measurable_const.mul (hVm n j).sqrt)
      hV1c hU1B
  -- assemble
  refine BigOP.of_abs_le' (((BigOP.const' 2).mul' hV1B).add' hU2B) fun n ω => ?_
  rw [hid n ω, hZF n ω]
  have hW1 : |(1 / ((E n).T : ℝ)) * ∑ j ∈ Finset.range (E n).T, X n j ω| ≤ V1 n ω := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((E n).T : ℝ))]
  have hW2 : 0 ≤ (1 / ((E n).T : ℝ)) * ∑ t : Fin (E n).T, F n t ω ⬝ᵥ F n t ω :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => dot_self_nonneg' _)
  have hV10 : 0 ≤ V1 n ω := (abs_nonneg _).trans hW1
  rw [abs_of_nonneg (add_nonneg (mul_nonneg zero_le_two hV10) (hU20 n ω))]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hW1 zero_le_two
  · rw [abs_of_nonneg hW2]; exact hFF n ω

end Rate

/-- Lemma G.3, the rate (G.15): under the hypotheses of the lemma (`PenaltyHyp`),
`δ_z = O_p(P⁻¹)` (Step 1 of the proof). -/
theorem paper_lem_penalty_feedback_rate [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ) :
    BigOPScale P (fun n ω => (D n).deltaZ (E n) ω) (fun n _ => 1 / (Pd n : ℝ)) := by
  have hX := penalty_trace_diff_bigOP E D sigZ h
  intro ε hε
  obtain ⟨M, hM⟩ := hX ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [Set.mem_ofPred_eq, GeneralDesign.deltaZ] at hω ⊢
  rcases Nat.eq_zero_or_pos (Pd n) with h0 | hpos
  · have hp0 : ((Pd n : ℕ) : ℝ) = 0 := by rw [h0, Nat.cast_zero]
    rw [hp0, div_zero, mul_zero, div_zero, abs_zero] at hω
    exact absurd hω (lt_irrefl 0)
  · have hp : (0 : ℝ) < Pd n := by exact_mod_cast hpos
    rw [abs_div, abs_abs, abs_of_pos hp, mul_one_div, div_lt_div_iff_of_pos_right hp] at hω
    exact hω

/-! ### Step 2: Lipschitz bound for the weights -/

section Step2

/-- Step 2 at one `ω`: `‖K̂(z)‖ ≤ √((m/T)‖Ψ̂_O‖/(4z₀))` for `z ≥ z₀ > 0`. -/
private lemma ridgeKernel_opBound_psiHat {p : ℕ} (Sg : ℕ → Fin p → ℝ) (T m : ℕ) {z z₀ : ℝ} (hz₀ : 0 < z₀)
    (hz : z₀ ≤ z) :
    OpBound (ridgeKernel Sg z T m)
      (Real.sqrt ((m : ℝ) / T * opNorm (psiHat (sigEval Sg T m)) / (4 * z₀))) := by
  set ρ := opNorm (psiHat (sigEval Sg T m)) with hρd
  have hρ : 0 ≤ ρ := opNorm_nonneg _
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    have : ridgeKernel Sg z 0 m = 0 := by simp [ridgeKernel]
    rw [this]; exact OpBound.zero (Real.sqrt_nonneg _)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hz0 : 0 < z := hz₀.trans_le hz
  have h1 := ((opBound_of_psiHat (sigEval Sg T m)).mul
    (resolvent_mul_transpose_opBound (sigTrain Sg T) hz0)).smul (1 / (T : ℝ))
  have e : ridgeKernel Sg z T m = (1 / (T : ℝ)) • (sigEval Sg T m
      * (ridgeResolvent z (psiHat (sigTrain Sg T)) * (sigTrain Sg T)ᵀ)) := by
    rw [ridgeKernel, Matrix.mul_assoc]
  rw [e]
  refine h1.mono ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / T), ← hρd]
  have hx : 0 ≤ 1 / (T : ℝ) * (Real.sqrt m * Real.sqrt ρ * Real.sqrt (T / (4 * z))) := by
    positivity
  calc 1 / (T : ℝ) * (Real.sqrt m * Real.sqrt ρ * Real.sqrt (T / (4 * z)))
      = Real.sqrt ((1 / (T : ℝ) * (Real.sqrt m * Real.sqrt ρ * Real.sqrt (T / (4 * z)))) ^ 2) :=
        (Real.sqrt_sq hx).symm
    _ ≤ _ := by
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hρ,
          Real.sq_sqrt (by positivity)]
        have e1 : (1 / (T : ℝ)) ^ 2 * (m * ρ * (T / (4 * z))) = m * ρ / (4 * z * T) := by
          field_simp
        have e2 : (m : ℝ) / T * ρ / (4 * z₀) = m * ρ / (4 * z₀ * T) := by
          field_simp
        rw [e1, e2]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- Step 2 at one `ω`: `‖K̂(z) − K̂(z')‖ ≤ |z − z'| √((m/T)‖Ψ̂_O‖)/(2z₀√z₀)` for `z, z' ≥ z₀ > 0`
(paper: `|z − z'| ‖S_O‖_op/(2z₀^{3/2}√T)`). -/
lemma ridgeKernel_sub_opBound {p : ℕ} (Sg : ℕ → Fin p → ℝ) (T m : ℕ) {z z' z₀ : ℝ}
    (hz₀ : 0 < z₀) (hz : z₀ ≤ z) (hz' : z₀ ≤ z') :
    OpBound (ridgeKernel Sg z T m - ridgeKernel Sg z' T m)
      (|z - z'| * Real.sqrt ((m : ℝ) / T * opNorm (psiHat (sigEval Sg T m)))
        / (2 * z₀ * Real.sqrt z₀)) := by
  set ρ := opNorm (psiHat (sigEval Sg T m)) with hρd
  have hρ : 0 ≤ ρ := opNorm_nonneg _
  have h := ridgeKernelM_sub_opBound (sigTrain Sg T) (sigEval Sg T m) hz₀ hz hz'
    (opBound_of_psiHat (sigEval Sg T m))
  refine h.mono (le_of_eq ?_)
  rw [← hρd]
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hT'.le), Real.sqrt_div' _ hT'.le]
  have hsT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT'
  have hsz : 0 < Real.sqrt z₀ := Real.sqrt_pos.2 hz₀
  field_simp

end Step2

/-! ### Step 3: deterministic bounds on the statistics -/

namespace Sample

variable {T m : ℕ} (x : Sample T m)

lemma Lhat_eq_rows : x.Lhat = (1 / (m : ℝ)) * ∑ i, vnorm (x.K i) ^ 2 := by
  rw [Lhat, A, Matrix.trace_smul, smul_eq_mul, trace_transpose_mul_self_eq]

lemma Nhat_eq_cols : x.Nhat = (1 / (m : ℝ)) * ∑ s, vnorm (fun i => x.K i s) ^ 2 * x.yIS s ^ 2 := by
  rw [Nhat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [w_eq, vnorm_sq]
  simp only [dotProduct, sq]
  ring

lemma q_eq_cols : x.q = (1 / (m : ℝ)) * ∑ s, vnorm (fun i => x.K i s) ^ 2 * x.fIS s ^ 2 := by
  rw [q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [w_eq, vnorm_sq]
  simp only [dotProduct, sq]
  ring

lemma mse_eq_vnorm : x.mse = vnorm (x.yO - x.K *ᵥ x.yIS) ^ 2 / m := by
  rw [mse, avgO, vnorm_sq]
  simp only [dotProduct, fhat, Pi.sub_apply, sq]

lemma yf_eq_dot : avgO (fun t => x.yO t * x.fhat t) = x.yO ⬝ᵥ (x.K *ᵥ x.yIS) / m := rfl

end Sample

section Det

variable {m T : ℕ} {K K' : Matrix (Fin m) (Fin T) ℝ} {k d : ℝ}

lemma abs_sum_sq_sub_le {ι : Type*} (s : Finset ι) {v v' : ι → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, |v i - v' i| ≤ c) : |∑ i ∈ s, v i - ∑ i ∈ s, v' i| ≤ s.card * c := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |v i - v' i| ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `L̂`: `|(1/m)∑‖Kᵢ‖² − (1/m)∑‖K'ᵢ‖²| ≤ 2kd`, `(1/m)∑‖Kᵢ‖² ≤ k²`. -/
lemma det_L (hK : OpBound K k) (hK' : OpBound K' k) (hd : OpBound (K - K') d)
    (hm : (0 : ℝ) < m) :
    |(1 / (m : ℝ)) * ∑ i, vnorm (K i) ^ 2 - (1 / (m : ℝ)) * ∑ i, vnorm (K' i) ^ 2| ≤ 2 * k * d ∧
    (1 / (m : ℝ)) * ∑ i, vnorm (K i) ^ 2 ≤ k ^ 2 := by
  constructor
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    have h := abs_sum_sq_sub_le Finset.univ (v := fun i => vnorm (K i) ^ 2)
      (v' := fun i => vnorm (K' i) ^ 2) (c := 2 * k * d) fun i _ => by
        refine (abs_vnorm_sq_sub_le _ _).trans ?_
        have h1 : vnorm (K i - K' i) ≤ d := hd.row_le i
        have := mul_le_mul h1 (add_le_add (hK.row_le i) (hK'.row_le i))
          (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) hd.1
        linarith
    rw [Finset.card_univ, Fintype.card_fin] at h
    calc 1 / (m : ℝ) * |∑ i, vnorm (K i) ^ 2 - ∑ i, vnorm (K' i) ^ 2|
        ≤ 1 / m * (m * (2 * k * d)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * k * d := by field_simp
  · calc (1 / (m : ℝ)) * ∑ i, vnorm (K i) ^ 2 ≤ 1 / m * ∑ _i : Fin m, k ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (vnorm_nonneg _) (hK.row_le i) 2) (by positivity)
      _ = k ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- `N̂`-type sums `(1/m)∑_s ‖K_{·s}‖² v_s²`: difference `≤ 2kd n²`, value in `[0, k²n²]`, where
`‖v‖ = n√m`. -/
lemma det_N (hK : OpBound K k) (hK' : OpBound K' k) (hd : OpBound (K - K') d)
    (hm : (0 : ℝ) < m) (v : Fin T → ℝ) {nv : ℝ} (hv : vnorm v = nv * Real.sqrt m) :
    |(1 / (m : ℝ)) * ∑ s, vnorm (fun i => K i s) ^ 2 * v s ^ 2
        - (1 / (m : ℝ)) * ∑ s, vnorm (fun i => K' i s) ^ 2 * v s ^ 2| ≤ 2 * k * d * nv ^ 2 ∧
    0 ≤ (1 / (m : ℝ)) * ∑ s, vnorm (fun i => K i s) ^ 2 * v s ^ 2 ∧
    (1 / (m : ℝ)) * ∑ s, vnorm (fun i => K i s) ^ 2 * v s ^ 2 ≤ k ^ 2 * nv ^ 2 := by
  have hsm : Real.sqrt (m : ℝ) * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hvv : ∑ s, v s ^ 2 = nv ^ 2 * m := by
    have := vnorm_sq v
    rw [hv] at this
    rw [show ∑ s, v s ^ 2 = v ⬝ᵥ v by simp [dotProduct, sq], ← this]
    linear_combination nv ^ 2 * hsm
  have hcol : ∀ s, |vnorm (fun i => K i s) ^ 2 - vnorm (fun i => K' i s) ^ 2| ≤ 2 * k * d :=
    fun s => by
      refine (abs_vnorm_sq_sub_le _ _).trans ?_
      have h1 : vnorm ((fun i => K i s) - fun i => K' i s) ≤ d := hd.col_le s
      have := mul_le_mul h1 (add_le_add (hK.col_le s) (hK'.col_le s))
        (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) hd.1
      linarith
  refine ⟨?_, by positivity, ?_⟩
  · rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    calc 1 / (m : ℝ) * |∑ s, (vnorm (fun i => K i s) ^ 2 * v s ^ 2
          - vnorm (fun i => K' i s) ^ 2 * v s ^ 2)|
        ≤ 1 / m * ∑ s, 2 * k * d * v s ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ => ?_)) (by positivity)
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (v s))]
          exact mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _)
      _ = 2 * k * d * nv ^ 2 := by rw [← Finset.mul_sum, hvv]; field_simp
  · calc (1 / (m : ℝ)) * ∑ s, vnorm (fun i => K i s) ^ 2 * v s ^ 2
        ≤ 1 / m * ∑ s, k ^ 2 * v s ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          fun s _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (vnorm_nonneg _) (hK.col_le s) 2) (sq_nonneg _)) (by positivity)
      _ = k ^ 2 * nv ^ 2 := by rw [← Finset.mul_sum, hvv]; field_simp

/-- `MSE_OOS`-type: `‖y_O − Ky‖²/m`. -/
lemma det_mse (hK : OpBound K k) (hK' : OpBound K' k) (hd : OpBound (K - K') d)
    (hm : (0 : ℝ) < m) (y : Fin T → ℝ) (yO : Fin m → ℝ) {ny nyO : ℝ}
    (hy : vnorm y = ny * Real.sqrt m) (hyO : vnorm yO = nyO * Real.sqrt m) :
    |vnorm (yO - K *ᵥ y) ^ 2 / m - vnorm (yO - K' *ᵥ y) ^ 2 / m|
        ≤ 2 * d * ny * (nyO + k * ny) ∧
    vnorm (yO - K *ᵥ y) ^ 2 / m ≤ (nyO + k * ny) ^ 2 := by
  have hsm : Real.sqrt (m : ℝ) * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hb : ∀ {M : Matrix (Fin m) (Fin T) ℝ}, OpBound M k →
      vnorm (yO - M *ᵥ y) ≤ vnorm yO + k * vnorm y := fun hM =>
    (vnorm_sub_le' _ _).trans (add_le_add le_rfl (hM.2 y))
  constructor
  · rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm, abs_sub_comm]
    refine (abs_vnorm_sq_sub_le _ _).trans ?_
    have e : (yO - K' *ᵥ y) - (yO - K *ᵥ y) = (K - K') *ᵥ y := by
      rw [Matrix.sub_mulVec]; abel
    rw [e]
    have h1 := hd.2 y
    have := mul_le_mul h1 (add_le_add (hb hK') (hb hK))
      (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) (mul_nonneg hd.1 (vnorm_nonneg _))
    refine this.trans (le_of_eq ?_)
    rw [hy, hyO]; linear_combination (2 * d * ny * (nyO + k * ny)) * hsm
  · rw [div_le_iff₀ hm]
    have h1 := pow_le_pow_left₀ (vnorm_nonneg _) (hb hK) 2
    refine h1.trans (le_of_eq ?_)
    rw [hy, hyO]; linear_combination (nyO + k * ny) ^ 2 * hsm

/-- `E_OOS[y f̂]`-type: `y_O'Ky/m`. -/
lemma det_yf (hK : OpBound K k) (hd : OpBound (K - K') d) (hm : (0 : ℝ) < m)
    (y : Fin T → ℝ) (yO : Fin m → ℝ) {ny nyO : ℝ}
    (hy : vnorm y = ny * Real.sqrt m) (hyO : vnorm yO = nyO * Real.sqrt m) :
    |yO ⬝ᵥ (K *ᵥ y) / m - yO ⬝ᵥ (K' *ᵥ y) / m| ≤ d * ny * nyO ∧
    |yO ⬝ᵥ (K *ᵥ y) / m| ≤ k * ny * nyO := by
  have hsm : Real.sqrt (m : ℝ) * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  constructor
  · rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm, ← dotProduct_sub, ← Matrix.sub_mulVec]
    refine (abs_dot_le _ _).trans ((mul_le_mul_of_nonneg_left (hd.2 y) (vnorm_nonneg _)).trans
      (le_of_eq ?_))
    rw [hy, hyO]; linear_combination (d * ny * nyO) * hsm
  · rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    refine (abs_dot_le _ _).trans ((mul_le_mul_of_nonneg_left (hK.2 y) (vnorm_nonneg _)).trans
      (le_of_eq ?_))
    rw [hy, hyO]; linear_combination (k * ny * nyO) * hsm

/-- `σ_V²`-type: `2T m⁻² ∑ᵢ ‖K Kᵢ‖²`. -/
lemma det_V (hK : OpBound K k) (hK' : OpBound K' k) (hd : OpBound (K - K') d)
    (hm : (0 : ℝ) < m) :
    |2 * (T : ℝ) / (m : ℝ) ^ 2 * ∑ i, vnorm (K *ᵥ K i) ^ 2
        - 2 * (T : ℝ) / (m : ℝ) ^ 2 * ∑ i, vnorm (K' *ᵥ K' i) ^ 2|
      ≤ (T : ℝ) / m * (8 * k ^ 3 * d) ∧
    2 * (T : ℝ) / (m : ℝ) ^ 2 * ∑ i, vnorm (K *ᵥ K i) ^ 2 ≤ (T : ℝ) / m * (2 * k ^ 4) := by
  have hk := hK.1
  have hrow : ∀ {M : Matrix (Fin m) (Fin T) ℝ}, OpBound M k → ∀ i, vnorm (M *ᵥ M i) ≤ k * k :=
    fun hM i => (hM.2 _).trans (mul_le_mul_of_nonneg_left (hM.row_le i) hk)
  have hc0 : (0 : ℝ) ≤ 2 * T / m ^ 2 := by positivity
  constructor
  · rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    have h := abs_sum_sq_sub_le Finset.univ (v := fun i => vnorm (K *ᵥ K i) ^ 2)
      (v' := fun i => vnorm (K' *ᵥ K' i) ^ 2) (c := (2 * k * d) * (k * k + k * k)) fun i _ => by
        refine (abs_vnorm_sq_sub_le _ _).trans ?_
        have e : K *ᵥ K i - K' *ᵥ K' i = (K - K') *ᵥ K i + K' *ᵥ (K i - K' i) := by
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
        have h1 : vnorm (K *ᵥ K i - K' *ᵥ K' i) ≤ 2 * k * d := by
          rw [e]
          refine (vnorm_add_le _ _).trans ?_
          have a1 := (hd.2 (K i)).trans (mul_le_mul_of_nonneg_left (hK.row_le i) hd.1)
          have a2 := (hK'.2 (K i - K' i)).trans
            (mul_le_mul_of_nonneg_left (show vnorm (K i - K' i) ≤ d from hd.row_le i) hk)
          linarith
        exact mul_le_mul h1 (add_le_add (hrow hK i) (hrow hK' i))
          (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) (mul_nonneg (mul_nonneg zero_le_two hk) hd.1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (mul_le_mul_of_nonneg_left h hc0).trans (le_of_eq ?_)
    field_simp; ring
  · calc 2 * (T : ℝ) / (m : ℝ) ^ 2 * ∑ i, vnorm (K *ᵥ K i) ^ 2
        ≤ 2 * T / m ^ 2 * ∑ _i : Fin m, (k * k) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (vnorm_nonneg _) (hrow hK i) 2) hc0
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

/-- `T T_OOS⁻² ‖q̂‖²`-type: `T m⁻² ‖K'(Ky − y_O)‖²`. -/
lemma det_Q (hK : OpBound K k) (hK' : OpBound K' k) (hd : OpBound (K - K') d)
    (hm : (0 : ℝ) < m) (y : Fin T → ℝ) (yO : Fin m → ℝ) {ny nyO : ℝ}
    (hy : vnorm y = ny * Real.sqrt m) (hyO : vnorm yO = nyO * Real.sqrt m) (hny : 0 ≤ ny)
    (hnyO : 0 ≤ nyO) :
    |(T : ℝ) / (m : ℝ) ^ 2 * vnorm (Kᵀ *ᵥ (K *ᵥ y - yO)) ^ 2
        - (T : ℝ) / (m : ℝ) ^ 2 * vnorm (K'ᵀ *ᵥ (K' *ᵥ y - yO)) ^ 2|
      ≤ (T : ℝ) / m * ((d * (k * ny + nyO) + k * (d * ny)) * (2 * (k * (k * ny + nyO)))) ∧
    (T : ℝ) / (m : ℝ) ^ 2 * vnorm (Kᵀ *ᵥ (K *ᵥ y - yO)) ^ 2
      ≤ (T : ℝ) / m * (k * (k * ny + nyO)) ^ 2 := by
  have hk := hK.1
  have hsm : Real.sqrt (m : ℝ) * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hs0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hr : ∀ {M : Matrix (Fin m) (Fin T) ℝ}, OpBound M k →
      vnorm (M *ᵥ y - yO) ≤ (k * ny + nyO) * Real.sqrt m := fun hM => by
    refine (vnorm_sub_le' _ _).trans ((add_le_add (hM.2 y) le_rfl).trans (le_of_eq ?_))
    rw [hy, hyO]; ring
  have hq : ∀ {M : Matrix (Fin m) (Fin T) ℝ}, OpBound M k →
      vnorm (Mᵀ *ᵥ (M *ᵥ y - yO)) ≤ k * (k * ny + nyO) * Real.sqrt m := fun hM =>
    (hM.transpose.2 _).trans ((mul_le_mul_of_nonneg_left (hr hM) hk).trans (le_of_eq (by ring)))
  have hc0 : (0 : ℝ) ≤ T / m ^ 2 := by positivity
  have hTm : (T : ℝ) / m ^ 2 * (Real.sqrt m * Real.sqrt m) = T / m := by
    rw [hsm]; field_simp
  constructor
  · rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    refine (mul_le_mul_of_nonneg_left (abs_vnorm_sq_sub_le _ _) hc0).trans ?_
    have e : Kᵀ *ᵥ (K *ᵥ y - yO) - K'ᵀ *ᵥ (K' *ᵥ y - yO)
        = (K - K')ᵀ *ᵥ (K *ᵥ y - yO) + K'ᵀ *ᵥ ((K - K') *ᵥ y) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    have h1 : vnorm (Kᵀ *ᵥ (K *ᵥ y - yO) - K'ᵀ *ᵥ (K' *ᵥ y - yO))
        ≤ (d * (k * ny + nyO) + k * (d * ny)) * Real.sqrt m := by
      rw [e]
      refine (vnorm_add_le _ _).trans ?_
      have a1 := (hd.transpose.2 _).trans (mul_le_mul_of_nonneg_left (hr hK) hd.1)
      have a2 := (hK'.transpose.2 _).trans (mul_le_mul_of_nonneg_left (hd.2 y) hk)
      rw [hy] at a2
      nlinarith
    have h2 := mul_le_mul h1 (add_le_add (hq hK) (hq hK'))
      (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
      (mul_nonneg (add_nonneg (mul_nonneg hd.1 (add_nonneg (mul_nonneg hk hny) hnyO))
        (mul_nonneg hk (mul_nonneg hd.1 hny))) hs0)
    refine (mul_le_mul_of_nonneg_left h2 hc0).trans (le_of_eq ?_)
    rw [← hTm]; ring
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vnorm_nonneg _) (hq hK) 2) hc0).trans
      (le_of_eq ?_)
    rw [← hTm]; ring

end Det

/-! ### Step 3: the statistics move by `O_p(δ_z)` -/

namespace GeneralDesign

variable {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)

/-- `ρ = (m/T)‖Ψ̂_O‖` (so `‖S_O‖²_op/T = ρ`). -/
noncomputable def penRho (ω : Ω) : ℝ :=
  (E.m : ℝ) / E.T * opNorm (psiHat (sigEval (fun t => D.sig E t ω) E.T E.m))

omit mΩ in
lemma penSample_Lhat (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).Lhat = (1 / (E.m : ℝ)) * ∑ i, vnorm (D.Kpen E z ω i) ^ 2 :=
  Sample.Lhat_eq_rows _

omit mΩ in
lemma penSample_mse (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).mse
      = vnorm ((E.sample ω).yO - D.Kpen E z ω *ᵥ (E.sample ω).yIS) ^ 2 / E.m :=
  Sample.mse_eq_vnorm _

omit mΩ in
lemma penSample_yf (z : Ω → ℝ) (ω : Ω) :
    avgO (fun t => (D.penSample E z ω).yO t * (D.penSample E z ω).fhat t)
      = (E.sample ω).yO ⬝ᵥ (D.Kpen E z ω *ᵥ (E.sample ω).yIS) / E.m := rfl

omit mΩ in
lemma penSample_Nhat (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).Nhat = (1 / (E.m : ℝ))
      * ∑ s, vnorm (fun i => D.Kpen E z ω i s) ^ 2 * (E.sample ω).yIS s ^ 2 :=
  Sample.Nhat_eq_cols _

omit mΩ in
lemma penSample_q (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).q = (1 / (E.m : ℝ))
      * ∑ s, vnorm (fun i => D.Kpen E z ω i s) ^ 2 * (E.sample ω).fIS s ^ 2 :=
  Sample.q_eq_cols _

omit mΩ in
lemma penExp_sigV2 (z : Ω → ℝ) (ω : Ω) :
    (D.penExp E z).sigV2 ω
      = 2 * (E.T : ℝ) / (E.m : ℝ) ^ 2 * ∑ i, vnorm (D.Kpen E z ω *ᵥ D.Kpen E z ω i) ^ 2 := by
  rw [Experiment.sigV2, ← trace_sq_transpose_mul_self_eq]
  rfl

omit mΩ in
lemma penExp_Qhat (z : Ω → ℝ) (ω : Ω) :
    (D.penExp E z).Qhat ω = (E.T : ℝ) / (E.m : ℝ) ^ 2
      * vnorm ((D.Kpen E z ω)ᵀ *ᵥ (D.Kpen E z ω *ᵥ (E.sample ω).yIS - (E.sample ω).yO)) ^ 2 := by
  rw [Experiment.Qhat, Experiment.eucSq_eq_dot, ← vnorm_sq]
  rfl

end GeneralDesign

/-- The conclusions of Step 3 for one multiplier `u`: with `x̂ = Ŝ(ẑ(u))`, `x̌ = Ŝ(ž(u))`, the
differences of `L̂`, `MSE_OOS`, `E_OOS[y f̂]`, `N̂`, `∑ w_s f_{s−1}²`, `σ_V²` and
`T T_OOS⁻²‖q̂_OOS‖²` are `O_p(δ_z)`, and these statistics are `O_p(1)` at `ž(u)`. -/
structure PenStep3 (P : Measure Ω) (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (u : ℝ) : Prop where
  dL : LipOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) u) ω).Lhat
      - ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).Lhat) (fun n ω => (D n).deltaZ (E n) ω)
  dmse : LipOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) u) ω).mse
      - ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).mse) (fun n ω => (D n).deltaZ (E n) ω)
  dyf : LipOP P (fun n ω =>
      avgO (fun t => ((D n).penSample (E n) ((D n).zHat (E n) u) ω).yO t
        * ((D n).penSample (E n) ((D n).zHat (E n) u) ω).fhat t)
      - avgO (fun t => ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).yO t
        * ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).fhat t))
      (fun n ω => (D n).deltaZ (E n) ω)
  dN : LipOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) u) ω).Nhat
      - ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).Nhat) (fun n ω => (D n).deltaZ (E n) ω)
  dq : LipOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) u) ω).q
      - ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).q) (fun n ω => (D n).deltaZ (E n) ω)
  dV : LipOP P (fun n ω => ((D n).penExp (E n) ((D n).zHat (E n) u)).sigV2 ω
      - ((D n).penExp (E n) ((D n).zCheck (E n) u)).sigV2 ω) (fun n ω => (D n).deltaZ (E n) ω)
  dQ : LipOP P (fun n ω => ((D n).penExp (E n) ((D n).zHat (E n) u)).Qhat ω
      - ((D n).penExp (E n) ((D n).zCheck (E n) u)).Qhat ω) (fun n ω => (D n).deltaZ (E n) ω)
  bL : BigOP P (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).Lhat)
  bmse : BigOP P (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).mse)
  byf : BigOP P (fun n ω => avgO (fun t => ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).yO t
        * ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).fhat t))
  bN : BigOP P (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).Nhat)
  bV : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) u)).sigV2 ω)
  bQ : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) u)).Qhat ω)

section Step3

variable {P : Measure Ω}

lemma OpBound.sub_self' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : OpBound (M - M) 0 := by
  rw [sub_self]; exact OpBound.zero le_rfl

lemma le_mul_abs_of {x δ b : ℝ} (h : x ≤ δ * b) (hb : 0 ≤ b) : x ≤ δ * |b| := by
  rwa [abs_of_nonneg hb]

/-- `‖v‖/√m = O_p(1)` from `‖v‖²/T = O_p(1)` and `m/T ≥ c > 0`. -/
lemma bigOP_nrm_T [IsFiniteMeasure P] {T m : ℕ → ℕ} {v : (n : ℕ) → Ω → Fin (T n) → ℝ} {c : ℝ} (hc : 0 < c)
    (hrat : ∀ᶠ n in atTop, c ≤ (m n : ℝ) / T n)
    (hv : BigOP P (fun n ω => v n ω ⬝ᵥ v n ω / T n)) :
    BigOP P (fun n ω => vnorm (v n ω) / Real.sqrt (m n)) := by
  refine BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) ((BigOP.const' (1 / c)).mul' hv).sqrt (by simp) ?_
  filter_upwards [hrat] with n hn ω _
  have hT : (0 : ℝ) < T n := by
    rcases Nat.eq_zero_or_pos (T n) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at hn; linarith
    · exact_mod_cast h0
  have hm : (0 : ℝ) < m n := by
    have := (div_pos_iff.1 (hc.trans_le hn)).resolve_right (by intro h; linarith [h.2])
    exact this.1
  have hvv := dot_self_nonneg' (v n ω)
  rw [abs_of_nonneg (div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.sqrt_nonneg _), vnorm, ← Real.sqrt_div' _ (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hm]
  rw [le_div_iff₀ hT] at hn
  have : v n ω ⬝ᵥ v n ω * (c * T n) ≤ v n ω ⬝ᵥ v n ω * m n := mul_le_mul_of_nonneg_left hn hvv
  calc v n ω ⬝ᵥ v n ω = 1 / c * (v n ω ⬝ᵥ v n ω / T n) * (c * T n) := by field_simp
    _ ≤ 1 / c * (v n ω ⬝ᵥ v n ω / T n) * m n := by
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT]
        exact this

/-- `‖v‖/√m = O_p(1)` from `‖v‖²/m = O_p(1)`. -/
lemma bigOP_nrm_m {m : ℕ → ℕ} {v : (n : ℕ) → Ω → Fin (m n) → ℝ}
    (hv : BigOP P (fun n ω => v n ω ⬝ᵥ v n ω / m n)) :
    BigOP P (fun n ω => vnorm (v n ω) / Real.sqrt (m n)) :=
  hv.sqrt.of_abs_le' fun n ω => le_of_eq (by
    rw [vnorm, ← Real.sqrt_div' _ (Nat.cast_nonneg _)])

lemma vnorm_eq_nrm {k : ℕ} (v : Fin k → ℝ) {m : ℕ} (hm : (0 : ℝ) < m) :
    vnorm v = vnorm v / Real.sqrt m * Real.sqrt m :=
  (div_mul_cancel₀ _ (Real.sqrt_pos.2 hm).ne').symm

/-- Step 3 for one multiplier `u ≥ u₀ > 0`, given `δ_z = o_p(1)`. -/
theorem penStep3 [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ) (h : PenaltyHyp P E D sigZ)
    (hδ : LittleOP P (fun n ω => (D n).deltaZ (E n) ω)) {u₀ u : ℝ} (hu₀ : 0 < u₀)
    (hu : u₀ ≤ u) : PenStep3 P E D u := by
  obtain ⟨c, hc, hcP⟩ := h.trZ_away
  obtain ⟨cr, Cr, hcr, hrat⟩ := h.ratio
  have hu0 : 0 < u := hu₀.trans_le hu
  set z₀ := u₀ * c / 2 with hz₀d
  have hz₀ : 0 < z₀ := by positivity
  -- the bad event
  set Bad : ℕ → Set Ω := fun n => {ω | ((D n).penPsiCheck (E n) ω).trace / Pd n < c}
    ∪ {ω | c / 2 ≤ |(D n).deltaZ (E n) ω|} with hBadd
  have hBad : Tendsto (fun n => P (Bad n)) atTop (𝓝 0) :=
    tendsto_measure_union_zero hcP (hδ (c / 2) (half_pos hc))
  -- penalties on the good event
  have hgood : ∀ n ω, ω ∉ Bad n → z₀ ≤ (D n).zHat (E n) u ω ∧ z₀ ≤ (D n).zCheck (E n) u ω ∧
      |(D n).zHat (E n) u ω - (D n).zCheck (E n) u ω| = u * (D n).deltaZ (E n) ω := by
    intro n ω hω
    simp only [hBadd, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
    obtain ⟨h1, h2⟩ := hω
    set a := ((D n).penPsiHat (E n) ω).trace
    set b := ((D n).penPsiCheck (E n) ω).trace
    have hP0 : (0 : ℝ) ≤ Pd n := Nat.cast_nonneg _
    have hδ0 : 0 ≤ (D n).deltaZ (E n) ω := div_nonneg (abs_nonneg _) hP0
    rw [abs_of_nonneg hδ0] at h2
    have hab : b / Pd n - (D n).deltaZ (E n) ω ≤ a / Pd n := by
      have : -|a - b| / Pd n ≤ (a - b) / Pd n :=
        div_le_div_of_nonneg_right (neg_abs_le _) hP0
      simp only [GeneralDesign.deltaZ] at *
      rw [neg_div, sub_div] at this
      linarith
    have ez : ∀ x : ℝ, u * x / Pd n = u * (x / Pd n) := fun x => mul_div_assoc _ _ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [GeneralDesign.zHat, ez]
      have : c / 2 ≤ a / Pd n := by linarith
      calc z₀ = u₀ * (c / 2) := by rw [hz₀d]; ring
        _ ≤ u * (a / Pd n) := mul_le_mul hu this (by positivity) hu0.le
    · simp only [GeneralDesign.zCheck, ez]
      calc z₀ ≤ u₀ * c := by rw [hz₀d]; linarith [mul_pos hu₀ hc]
        _ ≤ u * (b / Pd n) := mul_le_mul hu (show c ≤ b / Pd n from h1) hc.le hu0.le
    · simp only [GeneralDesign.zHat, GeneralDesign.zCheck, GeneralDesign.deltaZ]
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hu0, abs_of_nonneg hP0,
        mul_div_assoc]
  -- eventually `T, m > 0` and `m/T ≤ C`
  have hev : ∀ᶠ n in atTop, (0 : ℝ) < (E n).T ∧ (0 : ℝ) < (E n).m ∧
      ((E n).m : ℝ) / (E n).T ≤ Cr ∧ ((E n).T : ℝ) / (E n).m ≤ 1 / cr := by
    filter_upwards [hrat] with n hn
    have hT : (0 : ℝ) < (E n).T := by
      rcases Nat.eq_zero_or_pos (E n).T with h0 | h0
      · have := hn.1; rw [h0, Nat.cast_zero, div_zero] at this; linarith
      · exact_mod_cast h0
    have hm : (0 : ℝ) < (E n).m := by
      have := hcr.trans_le hn.1
      rwa [div_pos_iff_of_pos_right hT] at this
    refine ⟨hT, hm, hn.2, ?_⟩
    rw [div_le_div_iff₀ hm hcr, one_mul]
    have := hn.1
    rw [le_div_iff₀ hT] at this
    linarith
  have hCr : 0 ≤ Cr := by
    obtain ⟨n, hn⟩ := (hev.and hrat).exists
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hn.1.2.2.1
  -- `ρ = (m/T)‖Ψ̂_O‖ = O_p(1)`, `k = √(ρ/(4z₀))`, the Lipschitz factor
  have hρ0 : ∀ n ω, 0 ≤ (D n).penRho (E n) ω := fun n ω =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (opNorm_nonneg _)
  have hρB : BigOP P (fun n ω => (D n).penRho (E n) ω) := by
    refine BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) ((BigOP.const' Cr).mul' h.SO_op) (by simp) ?_
    filter_upwards [hev] with n hn ω _
    rw [abs_of_nonneg (hρ0 n ω), abs_mul, abs_of_nonneg hCr, abs_of_nonneg (opNorm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hn.2.2.1 (opNorm_nonneg _)
  set k : ℕ → Ω → ℝ := fun n ω => Real.sqrt ((D n).penRho (E n) ω / (4 * z₀)) with hkd
  have hk0 : ∀ n ω, 0 ≤ k n ω := fun n ω => Real.sqrt_nonneg _
  have hkB : BigOP P k := (hρB.mul' (BigOP.const' (1 / (4 * z₀)))).sqrt.of_abs_le'
    fun n ω => le_of_eq (by simp only [hkd, div_eq_mul_one_div ((D n).penRho (E n) ω)])
  set df : ℕ → Ω → ℝ := fun n ω =>
    u * Real.sqrt ((D n).penRho (E n) ω) / (2 * z₀ * Real.sqrt z₀) with hdfd
  have hdf0 : ∀ n ω, 0 ≤ df n ω := fun n ω => by
    simp only [hdfd]; have := Real.sqrt_nonneg z₀; positivity
  have hdfB : BigOP P df := ((BigOP.const' u).mul' hρB.sqrt).mul' (BigOP.const' (1 / (2 * z₀ * Real.sqrt z₀)))
    |>.of_abs_le' fun n ω => le_of_eq (by simp only [hdfd]; ring_nf)
  -- operator bounds on the good event
  have hops : ∀ n ω, ω ∉ Bad n →
      OpBound ((D n).Kpen (E n) ((D n).zHat (E n) u) ω) (k n ω) ∧
      OpBound ((D n).Kpen (E n) ((D n).zCheck (E n) u) ω) (k n ω) ∧
      OpBound ((D n).Kpen (E n) ((D n).zHat (E n) u) ω
        - (D n).Kpen (E n) ((D n).zCheck (E n) u) ω) ((D n).deltaZ (E n) ω * df n ω) := by
    intro n ω hω
    obtain ⟨g1, g2, g3⟩ := hgood n ω hω
    refine ⟨ridgeKernel_opBound_psiHat _ _ _ hz₀ g1, ridgeKernel_opBound_psiHat _ _ _ hz₀ g2, ?_⟩
    refine (ridgeKernel_sub_opBound _ _ _ hz₀ g1 g2).mono (le_of_eq ?_)
    rw [g3]
    simp only [hdfd, GeneralDesign.penRho]
    ring
  -- normalized data norms
  have hny : BigOP P (fun n ω => vnorm ((E n).sample ω).yIS / Real.sqrt (E n).m) :=
    bigOP_nrm_T hcr (hrat.mono fun n hn => hn.1) h.y2
  have hnf : BigOP P (fun n ω => vnorm ((E n).sample ω).fIS / Real.sqrt (E n).m) :=
    bigOP_nrm_T hcr (hrat.mono fun n hn => hn.1) h.f2
  have hnyO : BigOP P (fun n ω => vnorm ((E n).sample ω).yO / Real.sqrt (E n).m) :=
    bigOP_nrm_m h.yO2
  have hTmB : BigOP P (fun n (_ : Ω) => ((E n).T : ℝ) / (E n).m) :=
    BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) (BigOP.const' (1 / cr)) (by simp) (by
      filter_upwards [hev] with n hn ω _
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        abs_of_pos (by positivity)]
      exact hn.2.2.2)
  set ny : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).yIS / Real.sqrt (E n).m with hnyd
  set nf : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).fIS / Real.sqrt (E n).m with hnfd
  set nyO : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).yO / Real.sqrt (E n).m with hnyOd
  have hny0 : ∀ n ω, 0 ≤ ny n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  have hnf0 : ∀ n ω, 0 ≤ nf n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  have hnyO0 : ∀ n ω, 0 ≤ nyO n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  -- assemble
  refine ⟨?dL, ?dmse, ?dyf, ?dN, ?dq, ?dV, ?dQ, ?bL, ?bmse, ?byf, ?bN, ?bV, ?bQ⟩
  case dL =>
    refine ⟨fun n ω => 2 * k n ω * df n ω, Bad, (BigOP.const' 2).mul' hkB |>.mul' hdfB, hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_Lhat, GeneralDesign.penSample_Lhat]
    refine le_mul_abs_of ((det_L hK hK' hd hn.2.1).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; positivity)
  case dmse =>
    refine ⟨fun n ω => 2 * df n ω * ny n ω * (nyO n ω + k n ω * ny n ω), Bad,
      (((BigOP.const' 2).mul' hdfB).mul' hny).mul' (hnyO.add' (hkB.mul' hny)), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_mse, GeneralDesign.penSample_mse]
    refine le_mul_abs_of ((det_mse hK hK' hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; have := hny0 n ω; have := hnyO0 n ω; positivity)
  case dyf =>
    refine ⟨fun n ω => df n ω * ny n ω * nyO n ω, Bad, (hdfB.mul' hny).mul' hnyO, hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_yf, GeneralDesign.penSample_yf]
    refine le_mul_abs_of ((det_yf hK hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).1.trans (le_of_eq (by ring)))
      (by have := hdf0 n ω; have := hny0 n ω; have := hnyO0 n ω; positivity)
  case dN =>
    refine ⟨fun n ω => 2 * k n ω * df n ω * ny n ω ^ 2, Bad,
      (((BigOP.const' 2).mul' hkB).mul' hdfB).mul' (hny.mul' hny) |>.of_abs_le'
        fun n ω => le_of_eq (by ring_nf), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_Nhat, GeneralDesign.penSample_Nhat]
    refine le_mul_abs_of ((det_N hK hK' hd hn.2.1 _ (vnorm_eq_nrm _ hn.2.1)).1.trans
      (le_of_eq (by ring))) (by have := hk0 n ω; have := hdf0 n ω; positivity)
  case dq =>
    refine ⟨fun n ω => 2 * k n ω * df n ω * nf n ω ^ 2, Bad,
      (((BigOP.const' 2).mul' hkB).mul' hdfB).mul' (hnf.mul' hnf) |>.of_abs_le'
        fun n ω => le_of_eq (by ring_nf), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_q, GeneralDesign.penSample_q]
    refine le_mul_abs_of ((det_N hK hK' hd hn.2.1 _ (vnorm_eq_nrm _ hn.2.1)).1.trans
      (le_of_eq (by ring))) (by have := hk0 n ω; have := hdf0 n ω; positivity)
  case dV =>
    refine ⟨fun n ω => ((E n).T : ℝ) / (E n).m * (8 * k n ω ^ 3 * df n ω), Bad,
      hTmB.mul' (((BigOP.const' 8).mul' ((hkB.mul' hkB).mul' hkB)).mul' hdfB |>.of_abs_le'
        fun n ω => le_of_eq (by ring_nf)), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penExp_sigV2, GeneralDesign.penExp_sigV2]
    refine le_mul_abs_of ((det_V hK hK' hd hn.2.1).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; positivity)
  case dQ =>
    refine ⟨fun n ω => ((E n).T : ℝ) / (E n).m * ((df n ω * (k n ω * ny n ω + nyO n ω)
        + k n ω * (df n ω * ny n ω)) * (2 * (k n ω * (k n ω * ny n ω + nyO n ω)))), Bad,
      hTmB.mul' (((hdfB.mul' ((hkB.mul' hny).add' hnyO)).add' (hkB.mul' (hdfB.mul' hny))).mul'
        ((BigOP.const' 2).mul' (hkB.mul' ((hkB.mul' hny).add' hnyO)))), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penExp_Qhat, GeneralDesign.penExp_Qhat]
    refine le_mul_abs_of ((det_Q hK hK' hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1) (hny0 n ω) (hnyO0 n ω)).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; have := hny0 n ω; have := hnyO0 n ω; positivity)
  case bL =>
    refine BigOP.of_abs_le_off_ev (hkB.mul' hkB) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_Lhat, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact (det_L hK' hK' (OpBound.sub_self' _) hn.2.1).2.trans
      (le_trans (le_of_eq (sq _)) (le_abs_self _))
  case bmse =>
    refine BigOP.of_abs_le_off_ev ((hnyO.add' (hkB.mul' hny)).mul'
      (hnyO.add' (hkB.mul' hny))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_mse, abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    exact (det_mse hK' hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).2.trans (le_trans (le_of_eq (sq _)) (le_abs_self _))
  case byf =>
    refine BigOP.of_abs_le_off_ev ((hkB.mul' hny).mul' hnyO) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_yf]
    exact (det_yf hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).2.trans (le_abs_self _)
  case bN =>
    refine BigOP.of_abs_le_off_ev ((hkB.mul' hkB).mul' (hny.mul' hny)) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penSample_Nhat]
    have h3 := det_N hK' hK' (OpBound.sub_self' _) hn.2.1 ((E n).sample ω).yIS
      (vnorm_eq_nrm _ hn.2.1)
    rw [abs_of_nonneg h3.2.1]
    exact h3.2.2.trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  case bV =>
    refine BigOP.of_abs_le_off_ev (hTmB.mul' ((BigOP.const' 2).mul'
      ((hkB.mul' hkB).mul' (hkB.mul' hkB)))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penExp_sigV2, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact (det_V hK' hK' (OpBound.sub_self' _) hn.2.1).2.trans
      (le_trans (le_of_eq (by ring)) (le_abs_self _))
  case bQ =>
    refine BigOP.of_abs_le_off_ev (hTmB.mul' ((hkB.mul' ((hkB.mul' hny).add' hnyO)).mul'
      (hkB.mul' ((hkB.mul' hny).add' hnyO)))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [GeneralDesign.penExp_Qhat, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact (det_Q hK' hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1) (hny0 n ω) (hnyO0 n ω)).2.trans
      (le_trans (le_of_eq (by ring)) (le_abs_self _))

end Step3

/-! ### Transfer lemmas (Parts (i) and (ii)) -/

section Transfer

variable {P : Measure Ω}

/-- `δ = O_p(r)` with `s r → 0` gives `s δ = o_p(1)` (deterministic `r, s ≥ 0`). -/
lemma littleOP_of_bigOPScale {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ}
    (hX : BigOPScale P X (fun n _ => r n)) (hs : ∀ n, 0 ≤ s n) (hr : ∀ n, 0 ≤ r n)
    (hsr : Tendsto (fun n => s n * r n) atTop (𝓝 0)) : LittleOP P (fun n ω => s n * X n ω) := by
  intro ε hε
  refine tendsto_zero_of_forall_eventually_le_ofReal fun η hη => ?_
  obtain ⟨M, hM⟩ := hX η hη
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev : ∀ᶠ n in atTop, s n * r n * M' < ε := by
    have := (hsr.mul_const M').eventually (gt_mem_nhds (by rw [zero_mul]; exact hε))
    exact this
  filter_upwards [hM, hev] with n h1 h2
  refine (measure_mono fun ω hω => ?_).trans h1
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_mul, abs_of_nonneg (hs n)] at hω
  have hsp : 0 < s n := by
    rcases (hs n).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hω; linarith
    · exact h0
  have h3 : s n * (r n * M') < s n * |X n ω| := by nlinarith
  have h4 : r n * M' < |X n ω| := lt_of_mul_lt_mul_left h3 hsp.le
  calc M * r n ≤ M' * r n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hr n)
    _ = r n * M' := mul_comm _ _
    _ < |X n ω| := h4

/-- If `liminf X ≥ Y` in probability and `X' − X`, `Y' − Y` are `o_p(1)`, then
`liminf X' ≥ Y'` in probability. -/
lemma LiminfGeInProb.of_littleOP_sub' {X Y X' Y' : ℕ → Ω → ℝ} (h : LiminfGeInProb P X Y)
    (hX : LittleOP P (fun n ω => X' n ω - X n ω)) (hY : LittleOP P (fun n ω => Y' n ω - Y n ω)) :
    LiminfGeInProb P X' Y' := by
  intro δ hδ
  have h3 := ((h (δ / 3) (by positivity)).add (hX (δ / 3) (by positivity))).add
    (hY (δ / 3) (by positivity))
  rw [add_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h1, h2⟩, h4⟩ := hcon
  have a := (abs_lt.1 h2).1
  have b := (abs_lt.1 h4).2
  linarith

/-- `X/D = o_p(1)` if `X = o_p(1)` and `D` is bounded away from zero. -/
lemma LittleOP.div_away {X Dv : ℕ → Ω → ℝ} (hX : LittleOP P X) (hD : AwayFromZeroInProb P Dv) :
    LittleOP P (fun n ω => X n ω / Dv n ω) := by
  obtain ⟨c, hc, hDc⟩ := hD
  refine LittleOP.of_abs_le_off_ev (Bad := fun n => {ω | Dv n ω < c}) (hX.const_mul (1 / c))
    hDc (Eventually.of_forall fun n ω hω => ?_)
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  rw [abs_div, abs_of_pos (hc.trans_le hω), abs_mul, abs_of_pos (by positivity : 0 < 1 / c),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hω

/-- `X/D = O_p(1)` if `X = O_p(1)` and `D` is bounded away from zero. -/
lemma BigOP.div_away [IsFiniteMeasure P] {X Dv : ℕ → Ω → ℝ} (hX : BigOP P X)
    (hD : AwayFromZeroInProb P Dv) : BigOP P (fun n ω => X n ω / Dv n ω) := by
  obtain ⟨c, hc, hDc⟩ := hD
  refine BigOP.of_abs_le_off_ev (Bad := fun n => {ω | Dv n ω < c})
    ((BigOP.const' (1 / c)).mul' hX) hDc (Eventually.of_forall fun n ω hω => ?_)
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  rw [abs_div, abs_of_pos (hc.trans_le hω), abs_mul, abs_of_pos (by positivity : 0 < 1 / c),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hω

omit mΩ in
lemma penSample_D' {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω) (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).D = (E.sample ω).D := rfl

omit mΩ in
lemma penSample_a' {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω) (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).a = (E.sample ω).a := rfl

omit mΩ in
lemma sample_a_eq (E : Experiment Ω) (ω : Ω) :
    (E.sample ω).a = (E.sample ω).fO ⬝ᵥ (E.sample ω).fO / E.m := by
  simp only [Sample.a, avgO, dotProduct, sq]

omit mΩ in
lemma sample_D_eq (E : Experiment Ω) (ω : Ω) :
    (E.sample ω).D = (E.sample ω).yO ⬝ᵥ (E.sample ω).yO / E.m := by
  simp only [Sample.D, avgO, dotProduct, sq]

/-- `δ_z = o_p(1)` when `P → ∞`. -/
lemma deltaZ_littleOP [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {Pd : ℕ → ℕ}
    (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ) (h : PenaltyHyp P E D sigZ)
    (hP : Tendsto Pd atTop atTop) : LittleOP P (fun n ω => (D n).deltaZ (E n) ω) := by
  have h1 := littleOP_of_bigOPScale (s := fun _ => 1) (paper_lem_penalty_feedback_rate E D sigZ h)
    (fun _ => zero_le_one) (fun n => by positivity) (by
      simp only [one_mul, one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hP))
  exact h1.of_abs_le fun n ω => le_of_eq (by rw [one_mul])

/-- `MSE_OOS/(1 + L̂)` moves by `o_p(1)`. -/
lemma ratio_littleOP [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ}
    {D : (n : ℕ) → GeneralDesign Ω (Pd n)} {u : ℝ} (S3 : PenStep3 P E D u)
    (hδ : LittleOP P (fun n ω => (D n).deltaZ (E n) ω)) :
    LittleOP P (fun n ω =>
      ((D n).penSample (E n) ((D n).zHat (E n) u) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zHat (E n) u) ω).Lhat)
        - ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zCheck (E n) u) ω).Lhat)) := by
  refine LittleOP.of_abs_le ((S3.dmse.littleOP_one hδ).abs'.add'
    ((S3.dL.littleOP_one hδ).abs'.mulB S3.bmse.abs)) fun n ω => ?_
  refine (abs_div_one_add_sub_le (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)).trans
    (le_trans (le_of_eq (by ring)) (le_abs_self _))

end Transfer

/-! ### Part (ii) helpers -/

section PartII

variable {P : Measure Ω}

lemma LittleOP.congr' {X Y : ℕ → Ω → ℝ} (h : LittleOP P Y) (he : ∀ n ω, X n ω = Y n ω) :
    LittleOP P X :=
  h.of_abs_le fun n ω => le_of_eq (by rw [he n ω])

lemma LipOP.abs' [IsFiniteMeasure P] {X δ : ℕ → Ω → ℝ} (h : LipOP P X δ) :
    LipOP P (fun n ω => |X n ω|) δ :=
  h.of_le (Bad' := fun _ => ∅) (by simp) (Eventually.of_forall fun n ω _ => le_of_eq (abs_abs _))

lemma LipOP.finset_sum [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    {δ : ℕ → Ω → ℝ} (h : ∀ i ∈ s, LipOP P (X i) δ) :
    LipOP P (fun n ω => ∑ i ∈ s, X i n ω) δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0, fun _ => ∅, BigOP.const' 0, by simp,
      Eventually.of_forall fun n ω _ => by simp⟩
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h1.of_eq fun n ω => Finset.sum_insert ha

omit mΩ in
/-- One side of the continuity of `max_{0 ≤ x ≤ x̄} max{0, A₂x² + A₁x}`. -/
lemma iSup_poly_le {A2 A1 xb A2' A1' xb' : ℝ} (hxb : 0 ≤ xb) (hxb' : 0 ≤ xb') :
    (⨆ y : Set.Icc (0 : ℝ) xb', max 0 (A2' * (y : ℝ) ^ 2 + A1' * y))
      ≤ (⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y))
        + |A2' - A2| * xb' ^ 2 + |A1' - A1| * xb' + |xb' - xb| * (2 * xb' * |A2| + |A1|) := by
  have hS0 : 0 ≤ ⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y) :=
    Real.iSup_nonneg fun _ => le_max_left _ _
  have : Nonempty (Set.Icc (0 : ℝ) xb') := ⟨⟨0, le_rfl, hxb'⟩⟩
  refine ciSup_le fun ⟨y, hy0, hy1⟩ => max_le (by positivity) ?_
  have hp := poly_le_iSup_add (A1 := A1) (A2 := A2) hy0 hxb
  have e1 : max 0 (y - xb) ≤ |xb' - xb| :=
    max_le (abs_nonneg _) ((sub_le_sub_right hy1 xb).trans (le_abs_self _))
  have e2 : 2 * y * |A2| + |A1| ≤ 2 * xb' * |A2| + |A1| := by
    have := mul_le_mul_of_nonneg_right hy1 (abs_nonneg A2); nlinarith
  have e3 : max 0 (y - xb) * (2 * y * |A2| + |A1|) ≤ |xb' - xb| * (2 * xb' * |A2| + |A1|) :=
    mul_le_mul e1 e2 (by positivity) (abs_nonneg _)
  have e4 : (A2' - A2) * y ^ 2 ≤ |A2' - A2| * xb' ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2)
                                (abs_nonneg _))
  have e5 : (A1' - A1) * y ≤ |A1' - A1| * xb' :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                              exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
  have e : A2' * y ^ 2 + A1' * y = (A2 * y ^ 2 + A1 * y) + (A2' - A2) * y ^ 2 + (A1' - A1) * y := by
    ring
  show A2' * y ^ 2 + A1' * y ≤ _
  rw [e]
  linarith

omit mΩ in
/-- Continuity of the estimator `σ̂²_{R²}` of (I.41) in its inputs (proof of part (ii)): with
`S = max_{0≤x≤x̄} max{0, A₂x² + A₁x}`,
`|S/((1 + L)²D⁴) − S'/((1 + L')²D⁴)| ≤ (|ΔA₂|(x̄² + x̄'²) + |ΔA₁|(x̄ + x̄')
  + |Δx̄|(2x̄|A₂'| + |A₁'| + 2x̄'|A₂| + |A₁|))/c⁴ + S'|ΔL|(2 + L + L')/c⁴` for `D ≥ c > 0`. -/
lemma abs_sigHat2_sub_le {A2 A1 xb L A2' A1' xb' L' Dv c : ℝ} (hxb : 0 ≤ xb) (hxb' : 0 ≤ xb')
    (hL : 0 ≤ L) (hL' : 0 ≤ L') (hc : 0 < c) (hD : c ≤ Dv) :
    |(⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)) / ((1 + L) ^ 2 * Dv ^ 4)
      - (⨆ y : Set.Icc (0 : ℝ) xb', max 0 (A2' * (y : ℝ) ^ 2 + A1' * y))
        / ((1 + L') ^ 2 * Dv ^ 4)|
      ≤ 1 / c ^ 4 * (|A2 - A2'| * (xb ^ 2 + xb' ^ 2) + |A1 - A1'| * (xb + xb')
          + |xb - xb'| * (2 * xb * |A2'| + |A1'| + 2 * xb' * |A2| + |A1|))
        + 1 / c ^ 4 * ((⨆ y : Set.Icc (0 : ℝ) xb', max 0 (A2' * (y : ℝ) ^ 2 + A1' * y))
          * (|L - L'| * (2 + L + L'))) := by
  set S := ⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)
  set S' := ⨆ y : Set.Icc (0 : ℝ) xb', max 0 (A2' * (y : ℝ) ^ 2 + A1' * y)
  have hS' : 0 ≤ S' := Real.iSup_nonneg fun _ => le_max_left _ _
  have h1 := iSup_poly_le (A2 := A2') (A1 := A1') (A2' := A2) (A1' := A1) hxb' hxb
  have h2 := iSup_poly_le (A2 := A2) (A1 := A1) (A2' := A2') (A1' := A1') hxb hxb'
  have hSS : |S - S'| ≤ |A2 - A2'| * (xb ^ 2 + xb' ^ 2) + |A1 - A1'| * (xb + xb')
      + |xb - xb'| * (2 * xb * |A2'| + |A1'| + 2 * xb' * |A2| + |A1|) := by
    rw [abs_sub_comm A2' A2, abs_sub_comm A1' A1, abs_sub_comm xb' xb] at h2
    rw [abs_sub_le_iff]
    have := abs_nonneg (A2 - A2'); have := abs_nonneg (A1 - A1'); have := abs_nonneg (xb - xb')
    have := abs_nonneg A2; have := abs_nonneg A1; have := abs_nonneg A2'; have := abs_nonneg A1'
    constructor
    · nlinarith [mul_nonneg (abs_nonneg (A2 - A2')) (sq_nonneg xb'),
        mul_nonneg (abs_nonneg (A1 - A1')) hxb',
        mul_nonneg (abs_nonneg (xb - xb')) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hxb')
          (abs_nonneg A2)) (abs_nonneg A1))]
    · nlinarith [mul_nonneg (abs_nonneg (A2 - A2')) (sq_nonneg xb),
        mul_nonneg (abs_nonneg (A1 - A1')) hxb,
        mul_nonneg (abs_nonneg (xb - xb')) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hxb)
          (abs_nonneg A2')) (abs_nonneg A1'))]
  have hD0 : 0 < Dv := hc.trans_le hD
  have hc4 : c ^ 4 ≤ Dv ^ 4 := pow_le_pow_left₀ hc.le hD 4
  have hL1 : 1 ≤ (1 + L) ^ 2 := by nlinarith
  have hL1' : 1 ≤ (1 + L') ^ 2 := by nlinarith
  have hden : c ^ 4 ≤ (1 + L) ^ 2 * Dv ^ 4 := by nlinarith [pow_pos hD0 4]
  have hden' : c ^ 4 ≤ (1 + L') ^ 2 * Dv ^ 4 := by nlinarith [pow_pos hD0 4]
  have hc4p : 0 < c ^ 4 := by positivity
  have e : S / ((1 + L) ^ 2 * Dv ^ 4) - S' / ((1 + L') ^ 2 * Dv ^ 4)
      = (S - S') / ((1 + L) ^ 2 * Dv ^ 4)
        + S' * ((L' - L) * (2 + L + L')) / ((1 + L) ^ 2 * (1 + L') ^ 2 * Dv ^ 4) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (hc4p.trans_le hden)]
    calc |S - S'| / ((1 + L) ^ 2 * Dv ^ 4) ≤ |S - S'| / c ^ 4 :=
          div_le_div_of_nonneg_left (abs_nonneg _) hc4p hden
      _ ≤ _ := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hSS hc4p.le
  · have hd2 : c ^ 4 ≤ (1 + L) ^ 2 * (1 + L') ^ 2 * Dv ^ 4 := by
      nlinarith [pow_pos hD0 4, mul_le_mul hL1 hL1' zero_le_one (by positivity)]
    rw [abs_div, abs_of_pos (hc4p.trans_le hd2), abs_mul, abs_of_nonneg hS', abs_mul,
      abs_sub_comm L' L, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 + L + L'),
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) hc4p hd2

/-- The confidence-bound step of `liminf_conf_of_limsup` for `γ < 1/2`, from the limsup bound
for `α < 0` only. -/
theorem liminf_conf_of_limsup_neg [IsProbabilityMeasure P]
    (Rt RLB σh : ℕ → Ω → ℝ) (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 0 < m n)
    (hσh0 : ∀ n ω, 0 ≤ σh n ω)
    (hlim : ∀ α : ℝ, α < 0 → limsup (fun n => P {ω | σh n ω = 0 ∨
        Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < α}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) :
    ∀ γ zq : ℝ, 0 < γ → γ < 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          RLB n ω - zq * σh n ω / Real.sqrt (m n : ℝ) ≤ Rt n ω}) atTop := by
  intro γ zq hγ hγ2 hzq
  have hz0 : 0 < zq := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h1 | h1
    · have := gaussian_cdf_lt_half h1
      linarith
    · rw [h1, gaussian_cdf_zero] at hzq
      linarith
  have hneg : cdf (gaussianReal 0 1) (-zq) = γ := by rw [gaussian_cdf_neg, hzq]; ring
  have hbad := hlim (-zq) (neg_lt_zero.2 hz0)
  rw [hneg] at hbad
  have hle : ∀ᶠ n in atTop, 1 - P {ω | σh n ω = 0 ∨
      Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < -zq}
      ≤ P {ω | RLB n ω - zq * σh n ω / Real.sqrt (m n : ℝ) ≤ Rt n ω} := by
    filter_upwards [hm] with n hn
    rw [tsub_le_iff_right]
    set G := {ω | RLB n ω - zq * σh n ω / Real.sqrt (m n : ℝ) ≤ Rt n ω}
    calc (1 : ENNReal) = P (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P G + P Gᶜ := measure_union_le _ _
      _ ≤ _ := by
        refine add_le_add le_rfl (measure_mono fun ω hω => ?_)
        simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hsq : 0 < Real.sqrt (m n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
        rcases (hσh0 n ω).eq_or_lt with h0 | hpos
        · exact Or.inl h0.symm
        · right
          rw [div_lt_iff₀ hpos]
          have : Rt n ω - RLB n ω < -(zq * σh n ω / Real.sqrt (m n : ℝ)) := by linarith
          have h2 := mul_lt_mul_of_pos_left this hsq
          have h3 : Real.sqrt (m n : ℝ) * -(zq * σh n ω / Real.sqrt (m n : ℝ))
              = -zq * σh n ω := by field_simp
          rw [h3] at h2
          exact h2
  calc ENNReal.ofReal (1 - γ) = 1 - ENNReal.ofReal γ := by
        rw [ENNReal.ofReal_sub _ hγ.le, ENNReal.ofReal_one]
    _ ≤ 1 - limsup (fun n => P {ω | σh n ω = 0 ∨
        Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < -zq}) atTop := tsub_le_tsub_left hbad 1
    _ = liminf (fun n => 1 - P {ω | σh n ω = 0 ∨
        Real.sqrt (m n : ℝ) * (Rt n ω - RLB n ω) / σh n ω < -zq}) atTop :=
        (ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top).symm
    _ ≤ _ := liminf_le_liminf hle

end PartII

namespace GeneralDesign

variable {Pd : ℕ} (D : GeneralDesign Ω Pd) (E : Experiment Ω)

omit mΩ in
lemma penExp_pivA2 (z : Ω → ℝ) (ω : Ω) :
    (D.penExp E z).pivA2 ω = (E.sample ω).D ^ 2 * (2 - (E.m : ℝ) / E.T * (D.penExp E z).sigV2 ω
        - 4 * (1 + (D.penSample E z ω).Lhat))
      - 2 * (D.penSample E z ω).mse ^ 2 + 4 * (E.sample ω).D * (D.penSample E z ω).mse := rfl

omit mΩ in
lemma penExp_pivA1 (z : Ω → ℝ) (ω : Ω) :
    (D.penExp E z).pivA1 ω = (E.sample ω).D ^ 2 * (4 * ((E.m : ℝ) / E.T) * (D.penExp E z).Qhat ω
        + 4 * (D.penSample E z ω).mse)
      + 4 * (D.penSample E z ω).mse ^ 2 * (E.sample ω).D
      - 8 * (E.sample ω).D * (D.penSample E z ω).mse * ((E.sample ω).D
        - avgO (fun t => (D.penSample E z ω).yO t * (D.penSample E z ω).fhat t)) := rfl

omit mΩ in
lemma penExp_xbar {ι : Type} (zf : ι → Ω → ℝ) (z : Ω → ℝ) (ω : Ω) :
    (D.penExp E z).xbar (fun u => D.Kpen E (zf u)) ω
      = ⨅ u, (D.penSample E (zf u) ω).mse / (1 + (D.penSample E (zf u) ω).Lhat) := rfl

omit mΩ in
lemma penExp_sigHat2 {ι : Type} (zf : ι → Ω → ℝ) (z : Ω → ℝ) (ω : Ω) :
    (D.penExp E z).sigHat2 (fun u => D.Kpen E (zf u)) ω
      = (⨆ x : Set.Icc (0 : ℝ) ((D.penExp E z).xbar (fun u => D.Kpen E (zf u)) ω),
          max 0 ((D.penExp E z).pivA2 ω * (x : ℝ) ^ 2 + (D.penExp E z).pivA1 ω * x))
        / ((1 + (D.penSample E z ω).Lhat) ^ 2 * (E.sample ω).D ^ 4) := rfl

omit mΩ in
lemma penExp_RLB (z : Ω → ℝ) (ω : Ω) :
    ((D.penExp E z).sample ω).RLB = (D.penSample E z ω).RLB := rfl

omit mΩ in
lemma penExp_Rtilde2 (z : Ω → ℝ) (s : ℝ) (ω : Ω) :
    (D.penExp E z).Rtilde2 s ω = E.Rtilde2 s ω := rfl

omit mΩ in
lemma penSample_RLB_eq (z : Ω → ℝ) (ω : Ω) :
    (D.penSample E z ω).RLB
      = 1 - (D.penSample E z ω).mse / (E.sample ω).D / (1 + (D.penSample E z ω).Lhat) := by
  have hL : 1 + (D.penSample E z ω).Lhat ≠ 0 := by
    have := (D.penSample E z ω).Lhat_nonneg; positivity
  rw [Sample.RLB, Sample.R2]
  change (1 - (D.penSample E z ω).mse / (E.sample ω).D + _) / _ = _
  field_simp
  ring

end GeneralDesign

section PartIIForms

variable {P : Measure Ω} [IsFiniteMeasure P]

lemma bigOP_pivA2_form {Dv r V L M : ℕ → Ω → ℝ} (hD : BigOP P Dv) (hr : BigOP P r)
    (hV : BigOP P V) (hL : BigOP P L) (hM : BigOP P M) :
    BigOP P (fun n ω => Dv n ω ^ 2 * (2 - r n ω * V n ω - 4 * (1 + L n ω))
      - 2 * M n ω ^ 2 + 4 * Dv n ω * M n ω) :=
  ((((hD.mul' hD).mul' (((BigOP.const' 2).add' ((hr.mul' hV).mul' (BigOP.const' (-1)))).add'
    ((BigOP.const' (-4)).mul' ((BigOP.const' 1).add' hL)))).add'
    ((BigOP.const' (-2)).mul' (hM.mul' hM))).add' ((BigOP.const' 4).mul' (hD.mul' hM))).congr'
    fun n ω => by ring

lemma bigOP_pivA1_form {Dv r Q M Y : ℕ → Ω → ℝ} (hD : BigOP P Dv) (hr : BigOP P r)
    (hQ : BigOP P Q) (hM : BigOP P M) (hY : BigOP P Y) :
    BigOP P (fun n ω => Dv n ω ^ 2 * (4 * r n ω * Q n ω + 4 * M n ω)
      + 4 * M n ω ^ 2 * Dv n ω - 8 * Dv n ω * M n ω * (Dv n ω - Y n ω)) :=
  ((((hD.mul' hD).mul' (((BigOP.const' 4).mul' (hr.mul' hQ)).add' ((BigOP.const' 4).mul' hM))).add'
    ((BigOP.const' 4).mul' ((hM.mul' hM).mul' hD))).add'
    ((BigOP.const' (-8)).mul' ((hD.mul' hM).mul' (hD.add' (hY.mul' (BigOP.const' (-1))))))).congr'
    fun n ω => by ring

end PartIIForms

omit mΩ in
lemma iSup_poly_le_bound {A2 A1 xb : ℝ} (hxb : 0 ≤ xb) :
    (⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)) ≤ |A2| * xb ^ 2 + |A1| * xb := by
  refine Real.iSup_le (fun ⟨y, hy0, hy1⟩ => max_le (by positivity) ?_) (by positivity)
  have h1 : A2 * y ^ 2 ≤ |A2| * xb ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2)
                                (abs_nonneg _))
  have h2 : A1 * y ≤ |A1| * xb :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                              exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
  show A2 * y ^ 2 + A1 * y ≤ _
  linarith

/-- **Transfer step of Lemma G.3(i)** for case (b) of Theorem 1: if `P → ∞` and the
conclusions of Theorem 1(b) hold at the penalty `ž(u_ref)` (`u_ref > 0` the reporting
multiplier), namely `liminf MSE_OOS/(1 + 𝓛̂) ≥ σ_ε²` in probability and its exactness up to
`o_p(1)` when `f_t = 0` for all `t`, then they hold at `ẑ(u_ref)`. `paper_lem_penalty_feedback_i`
(in `MainCaseB`) derives the hypothesis from Assumption 7 at `ž(u_ref)`. -/
theorem lem_penalty_feedback_i_llg_transfer [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ) (hP : Tendsto Pd atTop atTop)
    (uref : ℝ) (huref : 0 < uref) (sigEps : ℝ)
    (hb : LiminfGeInProb P
        (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat))
        (fun _ _ => sigEps) ∧
      ((∀ n t ω, (E n).f t ω = 0) →
        LittleOP P (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat) - sigEps))) :
    LiminfGeInProb P
        (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat))
        (fun _ _ => sigEps) ∧
      ((∀ n t ω, (E n).f t ω = 0) →
        LittleOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).mse
          / (1 + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat) - sigEps)) := by
  have hδ := deltaZ_littleOP E D sigZ h hP
  have S3 := penStep3 E D sigZ h hδ huref le_rfl
  have hR := ratio_littleOP S3 hδ
  refine ⟨hb.1.of_littleOP_sub' hR ((hR.const_mul 0).congr' fun n ω => by ring), fun hf => ?_⟩
  exact ((hb.2 hf).add' hR).congr' fun n ω => by ring

/-- **Transfer step of Lemma G.3(i)** for case (b) of Theorem 2 with a fixed `κ ≥ 0`. If
`P → ∞` and the conclusions of Theorem 2(b) hold at the penalty `ž(z_ref)`, namely
* part (i): `R²_OOS + 𝓛̂_rob = o_p(1)` when `f_t = 0` for all `t`, and
* part (ii): whenever `∑_s w_s f_{s−1}² ≤ κ 𝓛̂ E_OOS[f²] + o_p(1)`, the robust bound
  `R̃²_* ≥ (R²_OOS + 𝓛̂_rob)/(1 + κ𝓛̂) − o_p(1)` holds,

then the same two conclusions hold at `ẑ(z_ref)`. As in Theorem 2(ii), there is no
premise `κ𝓛̂ = O_p(1)`: the transfer bounds the change of the ratio by `κ|Δ𝓛̂|` times the
`O_p(1)` numerator at `ž(z_ref)` (Step 3 of the proof), which needs no bound on `κ𝓛̂`.
`paper_lem_penalty_feedback_i_robust` (in `MainCaseB`) derives the hypothesis from Assumption 6
at `ž(z_ref)`. -/
theorem lem_penalty_feedback_i_robust_transfer [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ) (hP : Tendsto Pd atTop atTop)
    (uref : ℝ) (huref : 0 < uref) (κ : ℝ) (hκ : 0 ≤ κ)
    (hb : ((∀ n t ω, (E n).f t ω = 0) →
        LittleOP P (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).R2
          + ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lrob)) ∧
      (LiminfGeInProb P
          (fun n ω => κ * ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat
            * ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).a)
          (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).q) →
        LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
          (fun n ω => (((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).R2
              + ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lrob)
            / (1 + κ * ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat)))) :
    ((∀ n t ω, (E n).f t ω = 0) →
        LittleOP P (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).R2
          + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lrob)) ∧
      (LiminfGeInProb P
          (fun n ω => κ * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat
            * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).a)
          (fun n ω => ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).q) →
        LiminfGeInProb P (fun n ω => (E n).Rstar2 ω)
          (fun n ω => (((D n).penSample (E n) ((D n).zHat (E n) uref) ω).R2
              + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lrob)
            / (1 + κ * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat))) := by
  have hδ := deltaZ_littleOP E D sigZ h hP
  have S3 := penStep3 E D sigZ h hδ huref le_rfl
  have hmse := S3.dmse.littleOP_one hδ
  have hN := S3.dN.littleOP_one hδ
  have hL := S3.dL.littleOP_one hδ
  have hq := S3.dq.littleOP_one hδ
  -- `Δ(R²_OOS + L̂_rob) = (ΔN̂ − ΔMSE_OOS)/D`
  have hRL : LittleOP P (fun n ω =>
      (((D n).penSample (E n) ((D n).zHat (E n) uref) ω).R2
        + ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lrob)
      - (((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).R2
        + ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lrob)) :=
    ((hN.sub' hmse).div_away h.D_away).congr' fun n ω => by
      simp only [Sample.R2, Sample.Lrob, penSample_D']; ring
  have hRLc : BigOP P (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).R2
      + ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lrob) :=
    ((BigOP.const' 1).add' ((S3.bN.add' (S3.bmse.mul' (BigOP.const' (-1)))).div_away
      h.D_away)).congr' fun n ω => by
        simp only [Sample.R2, Sample.Lrob, penSample_D']; ring
  have ha : BigOP P (fun n ω => ((E n).sample ω).a) :=
    h.fO2.congr' fun n ω => sample_a_eq _ _
  have hκL : LittleOP P (fun n ω =>
      κ * ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat
        - κ * ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat) :=
    (hL.const_mul (-κ)).congr' fun n ω => by ring
  refine ⟨fun hf => ((hb.1 hf).add' hRL).congr' fun n ω => by ring, fun hLq => ?_⟩
  have hLq' : LiminfGeInProb P
      (fun n ω => κ * ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat
        * ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).a)
      (fun n ω => ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).q) :=
    hLq.of_littleOP_sub' ((hκL.mulB ha).congr' fun n ω => by
      simp only [penSample_a']; ring) (hq.neg.congr' fun n ω => by simp only [Pi.neg_apply]; ring)
  refine (hb.2 hLq').of_littleOP_sub' ((hRL.const_mul 0).congr' fun n ω => by ring) ?_
  refine LittleOP.of_abs_le (hRL.abs'.add' ((hL.abs'.mulB hRLc.abs).const_mul κ)) fun n ω => ?_
  have hl := mul_nonneg hκ ((D n).penSample (E n) ((D n).zHat (E n) uref) ω).Lhat_nonneg
  have hl' := mul_nonneg hκ ((D n).penSample (E n) ((D n).zCheck (E n) uref) ω).Lhat_nonneg
  refine (abs_div_one_add_sub_le hl' hl).trans (le_trans (le_of_eq ?_) (le_abs_self _))
  rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
  ring

/-- **Lemma G.3(ii) from the facts of the proof of Theorem I.1(b).** A finite multiplier set
`𝒰 = {mult u : u ∈ ι} ⊂ [u₀, ∞)`, `u₀ > 0`, contains the reporting multiplier `mult zref`.
Suppose `√T/P → 0` and the forecast at the penalties `ž(u)` satisfies the three facts that the
proof of Theorem I.1(b) establishes (`CaseBPivotalFacts`): the bound of Theorem I.2 with
`σ_{R²}`, Assumption 11 for `σ_{R²}`, and `σ̂_{R²} ≥ σ_{R²} − o_p(1)` on the grid `{ž(u)}`.
Then, with all quantities computed from the grid `{ẑ(u)}` and the reporting penalty
`ẑ(z_ref)`:
* (I.2) for every `α < 0`:
  `limsup P(σ̂_{R²} = 0 or √T_OOS (R̃²_* − R̂²_LB)/σ̂_{R²} < α) ≤ Φ(α)`;
* (I.3) is an asymptotic `(1 − γ)` lower confidence bound for every `γ ∈ (0, 1/2)`:
  `liminf P(R̃²_* ≥ R̂²_LB − z_{1−γ} σ̂_{R²}/√T_OOS) ≥ 1 − γ`.
`paper_lem_penalty_feedback_ii_lowrank` and `paper_lem_penalty_feedback_ii_tc` (in `MainCaseB`)
derive the facts from the case (b) hypotheses of Theorem I.1 and give Lemma G.3(ii) from the
hypotheses stated in the paper. -/
theorem lem_penalty_feedback_ii_of_facts [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {Pd : ℕ → ℕ} (D : (n : ℕ) → GeneralDesign Ω (Pd n)) (sigZ : ℕ → Ω → ℝ)
    (h : PenaltyHyp P E D sigZ)
    {ι : Type} [Fintype ι] (mult : ι → ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hmult : ∀ u, u₀ ≤ mult u)
    (zref : ι) (hTP : Tendsto (fun n => Real.sqrt ((E n).T : ℝ) / Pd n) atTop (𝓝 0))
    (sigEps : ℝ)
    (hb : CaseBPivotalFacts P
      (fun n => (D n).penExp (E n) ((D n).zCheck (E n) (mult zref))) sigEps
      (fun n u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u)))) :
    (∀ α : ℝ, α < 0 →
      limsup (fun n => P {ω |
          ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
              (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω = 0 ∨
            Real.sqrt ((E n).m : ℝ)
              * (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω
                - (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB)
              / ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                  (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ < 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB
            - zq * ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
                (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
              / Real.sqrt ((E n).m : ℝ)
            ≤ ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω}) atTop) := by
  classical
  have hne : Nonempty ι := ⟨zref⟩
  obtain ⟨cr, Cr, hcr, hrat⟩ := h.ratio
  have hrate := paper_lem_penalty_feedback_rate E D sigZ h
  have hev : ∀ᶠ n in atTop, (1 : ℝ) ≤ (E n).T ∧ 0 < (E n).m
      ∧ ((E n).m : ℝ) ≤ Cr * (E n).T ∧ ((E n).m : ℝ) / (E n).T ≤ Cr := by
    filter_upwards [hrat] with n hn
    have hTn : 0 < (E n).T := by
      rcases Nat.eq_zero_or_pos (E n).T with h0 | h0
      · have := hn.1; rw [h0, Nat.cast_zero, div_zero] at this; linarith
      · exact h0
    have hT : (0 : ℝ) < (E n).T := by exact_mod_cast hTn
    have hm : (0 : ℝ) < (E n).m := by
      have := hcr.trans_le hn.1
      rwa [div_pos_iff_of_pos_right hT] at this
    refine ⟨by exact_mod_cast hTn, by exact_mod_cast hm, ?_, hn.2⟩
    have := hn.2; rwa [div_le_iff₀ hT] at this
  have hCr : 0 ≤ Cr := by
    obtain ⟨n, hn⟩ := hev.exists
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hn.2.2.2
  -- `δ_z = o_p(1)` and `√T_OOS δ_z = o_p(1)` (`√T/P → 0`)
  have hδ : LittleOP P (fun n ω => (D n).deltaZ (E n) ω) := by
    have h1 := littleOP_of_bigOPScale (s := fun _ => 1) hrate (fun _ => zero_le_one)
      (fun n => by positivity) (by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTP
          (Eventually.of_forall fun n => by positivity) ?_
        filter_upwards [hev] with n hn
        rw [one_mul, one_div]
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.2 hn.1))
    exact h1.congr' fun n ω => by ring
  have hδm : LittleOP P (fun n ω => Real.sqrt ((E n).m : ℝ) * (D n).deltaZ (E n) ω) := by
    refine littleOP_of_bigOPScale (s := fun n => Real.sqrt ((E n).m : ℝ)) hrate
      (fun n => Real.sqrt_nonneg _) (fun n => by positivity) ?_
    have hup := hTP.const_mul (Real.sqrt Cr)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hev] with n hn
    rw [mul_one_div, ← mul_div_assoc, ← Real.sqrt_mul hCr]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hn.2.2.1) (Nat.cast_nonneg _)
  have S3 : ∀ u, PenStep3 P E D (mult u) := fun u => penStep3 E D sigZ h hδ hu₀ (hmult u)
  have Sz := S3 zref
  have hDaway := h.D_away
  obtain ⟨cD, hcD, hDc⟩ := h.D_away
  have hDB : BigOP P (fun n ω => ((E n).sample ω).D) := h.yO2.congr' fun n ω => sample_D_eq _ _
  have hmT : BigOP P (fun n (_ : Ω) => ((E n).m : ℝ) / (E n).T) :=
    BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) (BigOP.const' Cr) (by simp) (by
      filter_upwards [hev] with n hn ω _
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        abs_of_nonneg hCr]
      exact hn.2.2.2)
  have bmseh := bigOP_of_lip Sz.bmse Sz.dmse hδ
  have bLh := bigOP_of_lip Sz.bL Sz.dL hδ
  have bVh := bigOP_of_lip Sz.bV Sz.dV hδ
  have bQh := bigOP_of_lip Sz.bQ Sz.dQ hδ
  have byfh := bigOP_of_lip Sz.byf Sz.dyf hδ
  -- `p̂ivA₂`, `p̂ivA₁`: differences and bounds
  have dA2 : LipOP P (fun n ω =>
      ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).pivA2 ω
        - ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).pivA2 ω)
      (fun n ω => (D n).deltaZ (E n) ω) :=
    (((Sz.dV.mul_bigOP (((hDB.mul' hDB).mul' hmT).mul' (BigOP.const' (-1)))).add
      (Sz.dL.mul_bigOP ((BigOP.const' (-4)).mul' (hDB.mul' hDB)))).add
      (Sz.dmse.mul_bigOP (((BigOP.const' (-2)).mul' (bmseh.add' Sz.bmse)).add'
        ((BigOP.const' 4).mul' hDB)))).of_eq fun n ω => by
      rw [GeneralDesign.penExp_pivA2, GeneralDesign.penExp_pivA2]; ring
  have dA1 : LipOP P (fun n ω =>
      ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).pivA1 ω
        - ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).pivA1 ω)
      (fun n ω => (D n).deltaZ (E n) ω) :=
    (((Sz.dQ.mul_bigOP (((BigOP.const' 4).mul' (hDB.mul' hDB)).mul' hmT)).add
      (Sz.dmse.mul_bigOP ((((BigOP.const' 4).mul' (hDB.mul' hDB)).add'
        (((BigOP.const' 4).mul' hDB).mul' (bmseh.add' Sz.bmse))).add'
        (((BigOP.const' (-8)).mul' hDB).mul' (hDB.add' (byfh.mul' (BigOP.const' (-1)))))))).add
      (Sz.dyf.mul_bigOP (((BigOP.const' 8).mul' hDB).mul' Sz.bmse))).of_eq fun n ω => by
      rw [GeneralDesign.penExp_pivA1, GeneralDesign.penExp_pivA1]; ring
  have bA2c : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).pivA2 ω) :=
    (bigOP_pivA2_form hDB hmT Sz.bV Sz.bL Sz.bmse).congr' fun n ω =>
      GeneralDesign.penExp_pivA2 _ _ _ _
  have bA2h : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).pivA2 ω) :=
    (bigOP_pivA2_form hDB hmT bVh bLh bmseh).congr' fun n ω =>
      GeneralDesign.penExp_pivA2 _ _ _ _
  have bA1c : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).pivA1 ω) :=
    (bigOP_pivA1_form hDB hmT Sz.bQ Sz.bmse Sz.byf).congr' fun n ω =>
      GeneralDesign.penExp_pivA1 _ _ _ _
  have bA1h : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).pivA1 ω) :=
    (bigOP_pivA1_form hDB hmT bQh bmseh byfh).congr' fun n ω =>
      GeneralDesign.penExp_pivA1 _ _ _ _
  -- `x̄`: difference and bound
  have dx : LipOP P (fun n ω =>
      ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).xbar
          (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
        - ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).xbar
          (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω)
      (fun n ω => (D n).deltaZ (E n) ω) := by
    refine (LipOP.finset_sum Finset.univ fun u _ => (S3 u).dmse.abs'.add
      ((S3 u).dL.abs'.bigOP_mul (S3 u).bmse.abs)).of_le (Bad' := fun _ => ∅) (by simp)
      (Eventually.of_forall fun n ω _ => ?_)
    rw [GeneralDesign.penExp_xbar, GeneralDesign.penExp_xbar]
    refine (abs_ciInf_sub_ciInf_le _ _).trans (le_trans (Finset.sum_le_sum fun u _ =>
      abs_div_one_add_sub_le (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)) (le_abs_self _))
  have bxc : BigOP P (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).xbar
      (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω) := by
    refine Sz.bmse.of_abs_le' fun n ω => ?_
    have h0 := ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).xbar_nonneg
      (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω
    rw [abs_of_nonneg h0, GeneralDesign.penExp_xbar]
    refine (ciInf_le (Finite.bddBelow_range _) zref).trans ?_
    have hm0 : 0 ≤ ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).mse :=
      ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).mse_nonneg ω
    have hL0 := ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).Lhat_nonneg
    rw [abs_of_nonneg hm0]
    exact div_le_self hm0 (by linarith)
  have bxh := bigOP_of_lip bxc dx hδ
  -- `σ̂²_{R²}`: difference
  have bSc : BigOP P (fun n ω =>
      ⨆ y : Set.Icc (0 : ℝ) (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).xbar
          (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω),
        max 0 (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).pivA2 ω * (y : ℝ) ^ 2
          + ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).pivA1 ω * y)) := by
    refine ((bA2c.abs.mul' (bxc.mul' bxc)).add' (bA1c.abs.mul' bxc)).of_abs_le' fun n ω => ?_
    have h0 := ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).xbar_nonneg
      (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω
    rw [abs_of_nonneg (Real.iSup_nonneg fun _ => le_max_left _ _)]
    refine (iSup_poly_le_bound h0).trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  have dS2 : LipOP P (fun n ω =>
      ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat2
          (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
        - ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sigHat2
          (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω)
      (fun n ω => (D n).deltaZ (E n) ω) := by
    refine ((((dA2.abs'.mul_bigOP ((bxh.mul' bxh).add' (bxc.mul' bxc))).add
      (dA1.abs'.mul_bigOP (bxh.add' bxc))).add
      (dx.abs'.mul_bigOP (((((BigOP.const' 2).mul' bxh).mul' bA2c.abs).add' bA1c.abs).add'
        ((((BigOP.const' 2).mul' bxc).mul' bA2h.abs).add' bA1h.abs)))).const_mul
        (1 / cD ^ 4) |>.add (((Sz.dL.abs'.mul_bigOP (((BigOP.const' 2).add' bLh).add' Sz.bL)).bigOP_mul
          bSc).const_mul (1 / cD ^ 4))).of_le
      (Bad' := fun n => {ω | ((E n).sample ω).D < cD}) hDc
      (Eventually.of_forall fun n ω hω => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    rw [GeneralDesign.penExp_sigHat2, GeneralDesign.penExp_sigHat2]
    refine (abs_sigHat2_sub_le (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).xbar_nonneg _ ω)
      (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).xbar_nonneg _ ω)
      (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _) hcD hω).trans
      (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  have hσ : LittleOP P (fun n ω =>
      ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
          (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω
        - ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sigHat
          (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω) :=
    LittleOP.sqrt_sub (dS2.littleOP_one hδ)
  -- `√T_OOS (R̂²_LB − Ř²_LB) = o_p(1)`
  have dRLB : LipOP P (fun n ω =>
      ((D n).penSample (E n) ((D n).zHat (E n) (mult zref)) ω).RLB
        - ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).RLB)
      (fun n ω => (D n).deltaZ (E n) ω) := by
    refine ((Sz.dmse.abs'.const_mul (1 / cD)).add
      ((Sz.dL.abs'.bigOP_mul Sz.bmse.abs).const_mul (1 / cD))).of_le
      (Bad' := fun n => {ω | ((E n).sample ω).D < cD}) hDc
      (Eventually.of_forall fun n ω hω => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    have hDp : 0 < ((E n).sample ω).D := hcD.trans_le hω
    rw [GeneralDesign.penSample_RLB_eq, GeneralDesign.penSample_RLB_eq]
    set a := ((D n).penSample (E n) ((D n).zHat (E n) (mult zref)) ω).mse
    set b := ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).mse
    set Dv := ((E n).sample ω).D
    have e : 1 - a / Dv / (1 + ((D n).penSample (E n) ((D n).zHat (E n) (mult zref)) ω).Lhat)
        - (1 - b / Dv / (1 + ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).Lhat))
        = -(a / Dv / (1 + ((D n).penSample (E n) ((D n).zHat (E n) (mult zref)) ω).Lhat)
          - b / Dv / (1 + ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).Lhat)) := by
      ring
    rw [e, abs_neg]
    refine (abs_div_one_add_sub_le (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)).trans
      (le_trans ?_ (le_abs_self _))
    rw [← sub_div, abs_div, abs_div, abs_of_pos hDp]
    have h1 : |a - b| / Dv ≤ 1 / cD * |a - b| := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (abs_nonneg _) hcD hω
    have h2 : |b| / Dv ≤ 1 / cD * |b| := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (abs_nonneg _) hcD hω
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (((D n).penSample (E n)
      ((D n).zHat (E n) (mult zref)) ω).Lhat - ((D n).penSample (E n)
      ((D n).zCheck (E n) (mult zref)) ω).Lhat))
    have e2 : 1 / cD * |b| * |((D n).penSample (E n) ((D n).zHat (E n) (mult zref)) ω).Lhat
        - ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).Lhat|
        = 1 / cD * (|b| * |((D n).penSample (E n) ((D n).zHat (E n) (mult zref)) ω).Lhat
          - ((D n).penSample (E n) ((D n).zCheck (E n) (mult zref)) ω).Lhat|) := by ring
    linarith
  have hN : LittleOP P (fun n ω =>
      Real.sqrt ((E n).m : ℝ) * (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2
          sigEps ω - (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB)
        - Real.sqrt ((E n).m : ℝ) * (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).Rtilde2
          sigEps ω - (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sample ω).RLB)) :=
    ((dRLB.littleOP (fun n => Real.sqrt ((E n).m : ℝ)) (fun n => Real.sqrt_nonneg _) hδm).const_mul
      (-1)).congr' fun n ω => by
        rw [GeneralDesign.penExp_RLB, GeneralDesign.penExp_RLB, GeneralDesign.penExp_Rtilde2,
          GeneralDesign.penExp_Rtilde2]
        ring
  -- the limsup bound at `ž` with `σ̌` (`limsup_hat_le`), then the shift to `ẑ`
  obtain ⟨c, hc, hσc⟩ := hb.nondeg
  have hfirst := limsup_hat_le (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).Rtilde2 sigEps ω
        - (((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sample ω).RLB))
    (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sigR2 sigEps ω)
    (fun n ω => ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sigHat
      (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω)
    (fun n ω => Real.sqrt_nonneg _) hc hσc (fun η hη => hb.close η hη) hb.limsup_sig
  have hσc2 : Tendsto (fun n => P {ω | ((D n).penExp (E n) ((D n).zCheck (E n) (mult zref))).sigHat
      (fun u => (D n).Kpen (E n) ((D n).zCheck (E n) (mult u))) ω < c / 2}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_union_zero hσc (hb.close (c / 2) (half_pos hc))) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    linarith [hcon.1, hcon.2]
  have hsecond := limsup_hat_le_shift _ (fun n ω => Real.sqrt ((E n).m : ℝ)
      * (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).Rtilde2 sigEps ω
        - (((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sample ω).RLB)) _
    (fun n ω => ((D n).penExp (E n) ((D n).zHat (E n) (mult zref))).sigHat
      (fun u => (D n).Kpen (E n) ((D n).zHat (E n) (mult u))) ω)
    (half_pos hc) hσc2 hN hσ hfirst
  refine ⟨hsecond, liminf_conf_of_limsup_neg _ _ _ (fun n => (E n).m)
    (hev.mono fun n hn => hn.2.1) (fun n ω => Real.sqrt_nonneg _) hsecond⟩

end LimitsToLearning
