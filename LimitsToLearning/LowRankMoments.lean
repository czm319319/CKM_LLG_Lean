import LimitsToLearning.LowRankAlgebra
import LimitsToLearning.MartingaleTools
import LimitsToLearning.Feedback

/-!
# Theorem G.2, probabilistic part: conditional moments of `χ` and `ϱ`

Steps 2 and 4 of the proof of Theorem G.2 and the sequence-level bounds built on them, used in
the proofs of Theorems G.2 and G.3 and Propositions G.2 and G.3.

**Setting.** One experiment `E` with `E.H = 𝓗_Z` (so `E.G t = 𝒢_t^Z`), a feedback frame `F`,
a penalty `z : Ω → ℝ` and `C = C_Z`, under `LowRankFrameHyp` (below): the innovation conditions
`AssHetInnov` w.r.t. `𝒢^Z` (`AssFeedback` with `F_t = 𝒢_t^Z`, `C₀ = C_Z`, as in the first
paragraph of the proof of Theorem G.2), `Z_t`, `z` and `Λ^𝓗_t` `𝓗_Z`-measurable, `z > 0`, `U'U = I`
and `(I − UU')S_t = (I − UU')Z_t`.

**The response arrays** (Step 2 of the proof of Theorem G.2): for each feedback coordinate `i`,
`𝚯^{(i)}` (`thTr`, `T × T`), `𝚯_O^{(i)}` (`thO`, `m × T`) and `𝚯_OO^{(i)}` (`thOO`, `m × m`)
are the causal convolutions of `SpectralBounds.lean` with lag coefficients `Θ_{k,i}`, so that
`Λ = Λ^𝓗 + 𝚯ε` and `Λ_O = Λ_O^𝓗 + 𝚯_Oε + 𝚯_OOη` (`η` the evaluation innovations).

**Quantitative form.** The conditional second-moment bounds
`condLE_chi_add_gammaH`, `condLE_rho_add_gammaA` have explicit right-hand sides: universal
numerical constants times `𝓗_Z`-measurable norms. No constant depends on `J`: the `J`
coordinates enter only through Frobenius norms summed over `i`. The theorems that use these
bounds control the norms by `‖𝚯‖_F² ≤ Tθ²`, `‖𝚯_O‖_F² ≤ mθ_O²`, `‖𝚯_OO‖_op ≤ θ_OO√m` with
`frob_mul_le_left/right` (MatrixBounds.lean): Theorem G.2 with
`θ̄ = ∑_j‖Θ_j‖` through operator norms (`causalConv_opBound`), Theorem G.3 and
Proposition G.3 with `θ₂² = ∑_j‖Θ_j‖²` through Frobenius
norms (`causalConv_frob_sq_le`) and `‖A_⊥‖_op ≤ C̄/T`. Then `BigOP.of_condLE` gives
`χ = −γ_H + O_p(V_χ^{1/2})`, `ϱ = −γ_A + O_p(V_ϱ^{1/2})`; `V_χ, V_ϱ = O_p(J/T)` under the
assumptions of Propositions G.2 and G.3 (Step 1 of the proof of Proposition G.2, Step 2 of the
proof of Proposition G.3).

The sequence-level outputs (`lowrank_lam_bigOP`, `lowrank_xiPerp_littleOP`,
`lowrank_K_opBound_bigOP`) allow the number of directions `Jd n` to vary with `n`, as in
Proposition G.3.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

namespace FeedbackFrame

variable {P J : ℕ} (F : FeedbackFrame Ω P J) (E : Experiment Ω)

/-- `𝚯^{(i)}` (`T × T`): entry `(r, s)` is `Θ_{r−1−s, i}` for `s < r`. -/
def thTr (i : Fin J) : Matrix (Fin E.T) (Fin E.T) ℝ := causalConv (fun k => F.Θ k i) 0 E.T E.T

/-- `𝚯_O^{(i)}` (`m × T`): evaluation row `t` (date `T + t`) on training innovation `ε_{s+1}`,
entry `Θ_{T+t−1−s, i}`. -/
def thO (i : Fin J) : Matrix (Fin E.m) (Fin E.T) ℝ := causalConv (fun k => F.Θ k i) E.T E.m E.T

/-- `𝚯_OO^{(i)}` (`m × m`): evaluation row `t` on evaluation innovation `ε_{T+u+1}`, entry
`Θ_{t−1−u, i}` for `u < t`. -/
def thOO (i : Fin J) : Matrix (Fin E.m) (Fin E.m) ℝ := causalConv (fun k => F.Θ k i) 0 E.m E.m

end FeedbackFrame

/-- Hypotheses of the lowrank core for one experiment (first paragraph and Steps 1–2 of the
proof of Theorem G.2), with `E.H = 𝓗_Z`:
* `innov`: `E[ε_{t+1} | 𝒢_t^Z] = 0`, `σ²_{t+1} = E[ε²_{t+1} | 𝒢_t^Z] ≥ σ̲²`,
  `sup_t E[ε⁴_{t+1} | 𝓗_Z] ≤ C_Z`, `f`, `C_Z` `𝓗_Z`-measurable;
* `Z_t`, the feedback-free coordinates `Λ^𝓗_t` (`coordH`) and `z` are `𝓗_Z`-measurable;
  `z > 0` (ridge regression (12) is defined for `z > 0`);
* `U'U = I` and `(I − UU')S_t = (I − UU')Z_t` (the signals move only along `U`).
Holds for the frame of a lowrank design under `LowRankHyp`, and for the frame of `S^J` of a
general design under `GeneralHyp` or `GeneralHypRatio` (proofs of Theorems G.2 and G.3). -/
structure LowRankFrameHyp (P : Measure Ω) (E : Experiment Ω) {Pd J : ℕ}
    (F : FeedbackFrame Ω Pd J) (z C : Ω → ℝ) (sigLow : ℝ) : Prop where
  innov : AssHetInnov P E C sigLow
  Z_meas : ∀ t i, Measurable[E.H] (fun ω => F.Z t ω i)
  coordH_meas : ∀ t i, Measurable[E.H] (fun ω => F.coordH E t ω i)
  z_meas : Measurable[E.H] z
  z_pos : ∀ ω, 0 < z ω
  U_orth : F.Uᵀ * F.U = 1
  perp : ∀ t ω, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω

/-! ## Private helpers (measurability, `AssHetInnov` moment bounds, index algebra) -/

section MomHelpers

variable {P : Measure Ω}

/-- Entrywise `m`-measurability of a random matrix. -/
private def MeasM (m : MeasurableSpace Ω) {a b : ℕ} (A : Ω → Matrix (Fin a) (Fin b) ℝ) : Prop :=
  ∀ i j, Measurable[m] (fun ω => A ω i j)

private lemma MeasM.const {m : MeasurableSpace Ω} {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    MeasM m (fun _ => A) := fun _ _ => measurable_const

private lemma MeasM.mono {m m' : MeasurableSpace Ω} (hm : m ≤ m') {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) : MeasM m' A :=
  fun i j => (hA i j).mono hm le_rfl

private lemma MeasM.add {m : MeasurableSpace Ω} {a b : ℕ} {A B : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hA : MeasM m A) (hB : MeasM m B) : MeasM m (fun ω => A ω + B ω) := by
  letI := m
  intro i j
  simp only [Matrix.add_apply]
  exact (hA i j).add (hB i j)

private lemma MeasM.sub {m : MeasurableSpace Ω} {a b : ℕ} {A B : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hA : MeasM m A) (hB : MeasM m B) : MeasM m (fun ω => A ω - B ω) := by
  letI := m
  intro i j
  simp only [Matrix.sub_apply]
  exact (hA i j).sub (hB i j)

private lemma MeasM.mul {m : MeasurableSpace Ω} {a b c : ℕ} {A : Ω → Matrix (Fin a) (Fin b) ℝ}
    {B : Ω → Matrix (Fin b) (Fin c) ℝ} (hA : MeasM m A) (hB : MeasM m B) :
    MeasM m (fun ω => A ω * B ω) := by
  letI := m
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hB k j)

private lemma MeasM.smul {m : MeasurableSpace Ω} {a b : ℕ} {r : Ω → ℝ} (hr : Measurable[m] r)
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) : MeasM m (fun ω => r ω • A ω) := by
  letI := m
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hr.mul (hA i j)

private lemma MeasM.transpose {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) : MeasM m (fun ω => (A ω)ᵀ) :=
  fun i j => hA j i

private lemma MeasM.inv {m : MeasurableSpace Ω} {a : ℕ} {A : Ω → Matrix (Fin a) (Fin a) ℝ}
    (hA : MeasM m A) : MeasM m (fun ω => (A ω)⁻¹) := by
  letI := m
  have hinv : Measurable (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹) := by
    have : (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹) = fun B => (B.det)⁻¹ • B.adjugate := by
      funext B; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have h : Measurable fun ω => (A ω)⁻¹ := hinv.comp (Measurable.of_eval_matrix _ hA)
  exact fun i j => h.eval_matrix

private lemma MeasM.mulVec_apply {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) {v : Ω → Fin b → ℝ}
    (hv : ∀ j, Measurable[m] (fun ω => v ω j)) (i : Fin a) :
    Measurable[m] (fun ω => (A ω *ᵥ v ω) i) := by
  letI := m
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hv k)

private lemma measurable_vnorm_sq {a : ℕ} {v : Ω → Fin a → ℝ} (hv : ∀ j, Measurable (fun ω => v ω j)) :
    Measurable (fun ω => vnorm (v ω) ^ 2) := by
  simp only [vnorm_sq, dotProduct]
  exact Finset.measurable_sum _ fun k _ => (hv k).mul (hv k)

private lemma measurable_frob_sq {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : MeasM m A) :
    Measurable[m] (fun ω => frob (A ω) ^ 2) := by
  letI := m
  have : (fun ω => frob (A ω) ^ 2) = fun ω => ∑ i, ∑ j, A ω i j ^ 2 := by
    funext ω
    rw [frob, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg (A ω i j))]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hA i j).pow_const 2

private lemma sqrt_max_zero (x : ℝ) : Real.sqrt (max x 0) = Real.sqrt x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero'.2 h]
  · rw [max_eq_left h]

private lemma sqrt_mul_sqrt_max (x : ℝ) : Real.sqrt x * Real.sqrt x = max x 0 := by
  rw [← sqrt_max_zero x, Real.mul_self_sqrt (le_max_right _ _)]

/-- The experiment with the zero kernel. -/
private def withZeroK (E : Experiment Ω) : Experiment Ω := { E with K := fun _ => 0 }

/-- `AssHetInnov` gives `AssHet` for the experiment with the zero kernel. -/
private lemma toAssHet0 {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) : AssHet P (withZeroK E) C sigLow where
  H_le := h.H_le
  f_meas := h.f_meas
  K_meas := fun _ _ => measurable_const
  C_meas := h.C_meas
  eps_meas := h.eps_meas
  sig2_meas := h.sig2_meas
  sig2_nonneg := h.sig2_nonneg
  mds := h.mds
  sig2_def := h.sig2_def
  sigLow_pos := h.sigLow_pos
  sig2_low := h.sig2_low
  fourth := h.fourth

private lemma innov_G_le {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (t : ℕ) : E.G t ≤ mΩ :=
  (toAssHet0 h).G_le t

private lemma innov_cs_fin [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (a : ℕ) {n : ℕ} (s : Finset (Fin n)) (Y b : Fin n → Ω → ℝ)
    (hY : ∀ i ∈ s, Measurable[E.G (a + i)] (Y i)) (hb : ∀ i ∈ s, Measurable[E.H] (b i))
    (hYb : ∀ i ∈ s, CondLE P E.H (fun ω => Y i ω ^ 4) (b i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, E.eps (a + i + 1) ω * Y i ω) ^ 2)
      (fun ω => √(C ω) * ∑ i ∈ s, √(b i ω)) :=
  (toAssHet0 h).garch_cs_fin a s Y b hY hb hYb

private lemma innov_burkholder_fin [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ}
    {sigLow : ℝ} (h : AssHetInnov P E C sigLow) {n : ℕ} (s : Finset (Fin n))
    (c : Fin n → Ω → ℝ) (hc : ∀ i ∈ s, Measurable[E.H] (c i)) :
    CondLE P E.H (fun ω => (∑ i ∈ s, c i ω * E.eps ((i : ℕ) + 1) ω) ^ 4)
      (fun ω => 16 * C ω * (∑ i ∈ s, c i ω ^ 2) ^ 2) :=
  (toAssHet0 h).garch_burkholder_fin s c hc

private lemma innov_mds_sum_fin [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ}
    {sigLow : ℝ} (h : AssHetInnov P E C sigLow) {n : ℕ} (s : Finset (Fin n))
    (w : Fin n → Ω → ℝ) (hw : ∀ i ∈ s, Measurable[E.H] (w i)) :
    CondLE P E.H
      (fun ω => (∑ i ∈ s, w i ω * (E.eps (0 + i + 1) ω ^ 2 - E.sig2 (0 + i + 1) ω)) ^ 2)
      (fun ω => C ω * ∑ i ∈ s, w i ω ^ 2) :=
  (toAssHet0 h).garch_mds_sum_fin 0 s w hw

private lemma innov_sig4 [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (t : ℕ) :
    CondLE P E.H (fun ω => E.sig2 (t + 1) ω ^ 2) C :=
  (toAssHet0 h).garch_moment_sig4 t

/-- `∑_s ∑_r f_sr = ∑_s f_ss + ∑_s ∑_{r<s} (f_sr + f_rs)`. -/
private lemma sum_sq_split {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ s, ∑ r, f s r = ∑ s, f s s + ∑ s, ∑ r ∈ Finset.univ.filter (· < s), (f s r + f r s) := by
  have e3 : ∀ s, ∑ r, f s r = ∑ r, (if r < s then f s r else 0) + f s s
      + ∑ r, (if s < r then f s r else 0) := by
    intro s
    have : ∀ r, f s r = (if r < s then f s r else 0) + (if r = s then f s r else 0)
        + (if s < r then f s r else 0) := by
      intro r
      rcases lt_trichotomy r s with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
  have e1 : ∀ s, ∑ r ∈ Finset.univ.filter (· < s), (f s r + f r s)
      = ∑ r, (if r < s then f s r else 0) + ∑ r, (if r < s then f r s else 0) := by
    intro s
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  have e2 : ∑ s, ∑ r, (if r < s then f r s else 0) = ∑ s, ∑ r, (if s < r then f s r else 0) :=
    Finset.sum_comm
  rw [Finset.sum_congr rfl fun s _ => e3 s, Finset.sum_congr rfl fun s _ => e1 s]
  simp only [Finset.sum_add_distrib]
  rw [e2]
  ring

/-- Centred quadratic forms (Step 4 of the proof of Theorem G.2): for `𝓗`-measurable `B`,
`E[(ε'Bε − ∑_s σ²_{s+1} B_ss)² | 𝓗] ≤ 16 max(C,0) ‖B‖_F²` (diagonal part by `garch_mds_sum`,
off-diagonal part by `garch_cs` and Burkholder; `2 ≤ 16` absorbs the diagonal constant). -/
private lemma condLE_quad [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (B : Ω → Matrix (Fin E.T) (Fin E.T) ℝ)
    (hB : MeasM E.H B) :
    CondLE P E.H (fun ω => (E.epsV ω ⬝ᵥ (B ω *ᵥ E.epsV ω)
        - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * B ω s s) ^ 2)
      (fun ω => 16 * max (C ω) 0 * frob (B ω) ^ 2) := by
  have hBm : ∀ i j, Measurable (fun ω => B ω i j) := fun i j => (hB i j).mono h.H_le le_rfl
  have hCm : Measurable C := h.C_meas.mono h.H_le le_rfl
  let Y : Fin E.T → Ω → ℝ := fun s ω =>
    ∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) * E.eps ((r : ℕ) + 1) ω
  have hYG : ∀ s : Fin E.T, Measurable[E.G s] (Y s) := by
    intro s
    refine Finset.measurable_sum _ fun r hr => ?_
    have hrs : (r : ℕ) < s := by simpa using hr
    exact (((hB s r).add (hB r s)).mono (E.H_le_G _) le_rfl).mul
      (E.measurable_eps_G (by omega) (by omega))
  have hb : ∀ s : Fin E.T, Measurable[E.H] (fun ω => 16 * C ω *
      (∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2) ^ 2) := fun s =>
    (h.C_meas.const_mul 16).mul ((Finset.measurable_sum _ fun r _ =>
      ((hB s r).add (hB r s)).pow_const 2).pow_const 2)
  have hO := innov_cs_fin h 0 Finset.univ Y _ (fun s _ => by rw [zero_add]; exact hYG s)
    (fun s _ => hb s) (fun s _ => innov_burkholder_fin h _ (fun r ω => B ω s r + B ω r s)
      (fun r _ => (hB s r).add (hB r s)))
  have hD := (innov_mds_sum_fin h Finset.univ (fun s ω => B ω s s) (fun s _ => hB s s)).mono
    (fun _ => le_rfl) (fun ω => mul_le_mul_of_nonneg_right (le_max_left (C ω) 0)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hDm : Measurable (fun ω => ∑ s : Fin E.T, B ω s s *
      (E.eps (0 + s + 1) ω ^ 2 - E.sig2 (0 + s + 1) ω)) :=
    Finset.measurable_sum _ fun s _ => (hBm s s).mul
      (((h.eps_meas _).pow_const 2).sub ((h.sig2_meas _).mono (innov_G_le h _) le_rfl))
  have hOm : Measurable (fun ω => ∑ s : Fin E.T, E.eps (0 + s + 1) ω * Y s ω) :=
    Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul
      ((hYG s).mono (innov_G_le h _) le_rfl)
  have hsum := CondLE.sq_add h.H_le hD hO hDm hOm
    ((hCm.max measurable_const).mul (Finset.measurable_sum _ fun s _ => (hBm s s).pow_const 2))
    ((hCm.sqrt).mul (Finset.measurable_sum _ fun s _ => ((hb s).mono h.H_le le_rfl).sqrt))
    (fun ω => mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω => mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  refine CondLE.of_max_zero (hsum.mono (fun ω => le_of_eq ?_) (fun ω => ?_))
  · -- the algebraic identity `ε'Bε − ∑σ²B_ss = D + O`
    congr 1
    have h1 : E.epsV ω ⬝ᵥ (B ω *ᵥ E.epsV ω)
        = ∑ s, ∑ r, B ω s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Experiment.epsV]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h1, sum_sq_split]
    have h2 : ∑ s, ∑ r ∈ Finset.univ.filter (· < s),
        (B ω s r * E.eps ((s : ℕ) + 1) ω * E.eps ((r : ℕ) + 1) ω
          + B ω r s * E.eps ((r : ℕ) + 1) ω * E.eps ((s : ℕ) + 1) ω)
        = ∑ s : Fin E.T, E.eps (0 + s + 1) ω * Y s ω := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Y, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h3 : ∑ s : Fin E.T, B ω s s * (E.eps (0 + s + 1) ω ^ 2 - E.sig2 (0 + s + 1) ω)
        = ∑ s, B ω s s * E.eps ((s : ℕ) + 1) ω * E.eps ((s : ℕ) + 1) ω
          - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * B ω s s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by simp only [zero_add]; ring
    rw [h2, h3]
    ring
  · -- the bound
    have hC0 := le_max_right (C ω) 0
    have hF : frob (B ω) ^ 2 = ∑ s, B ω s s ^ 2
        + ∑ s, ∑ r ∈ Finset.univ.filter (· < s), (B ω s r ^ 2 + B ω r s ^ 2) := by
      rw [frob_sq, sum_sq_split (fun s r => B ω s r ^ 2)]
    have hsq : ∀ s : Fin E.T, √(16 * C ω *
        (∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2) ^ 2)
        ≤ 4 * √(C ω) * ∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2 := by
      intro s
      set x := ∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2
      have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc √(16 * C ω * x ^ 2) ≤ √(16 * max (C ω) 0 * x ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_max_left _ _) (by norm_num)) (sq_nonneg x))
        _ = 4 * √(C ω) * x := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq hx, sqrt_max_zero, show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hsym : ∀ s : Fin E.T, ∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2
        ≤ 2 * ∑ r ∈ Finset.univ.filter (· < s), (B ω s r ^ 2 + B ω r s ^ 2) := by
      intro s
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (B ω s r - B ω r s)]
    have hO' : √(C ω) * ∑ s, √(16 * C ω *
        (∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2) ^ 2)
        ≤ 8 * max (C ω) 0 * ∑ s, ∑ r ∈ Finset.univ.filter (· < s),
          (B ω s r ^ 2 + B ω r s ^ 2) := by
      calc _ ≤ √(C ω) * ∑ s, 4 * √(C ω) *
            ∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hsq s) (Real.sqrt_nonneg _)
        _ = 4 * (√(C ω) * √(C ω)) * ∑ s,
            ∑ r ∈ Finset.univ.filter (· < s), (B ω s r + B ω r s) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ ≤ 4 * max (C ω) 0 * ∑ s, 2 * ∑ r ∈ Finset.univ.filter (· < s),
            (B ω s r ^ 2 + B ω r s ^ 2) := by
            rw [sqrt_mul_sqrt_max]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hsym s)
              (by positivity)
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hS0 : 0 ≤ ∑ s, ∑ r ∈ Finset.univ.filter (· < s), (B ω s r ^ 2 + B ω r s ^ 2) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hD0 : 0 ≤ ∑ s, B ω s s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hF]
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [mul_nonneg hC0 hS0, mul_nonneg hC0 hD0]

/-- Measurability of a centred quadratic form. -/
private lemma measurable_quad {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (B : Ω → Matrix (Fin E.T) (Fin E.T) ℝ) (hB : MeasM mΩ B) :
    Measurable (fun ω => E.epsV ω ⬝ᵥ (B ω *ᵥ E.epsV ω)
      - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * B ω s s) := by
  have he : ∀ s : Fin E.T, Measurable (fun ω => E.epsV ω s) := fun s => h.eps_meas _
  simp only [dotProduct]
  exact (Finset.measurable_sum _ fun s _ => (he s).mul (MeasM.mulVec_apply hB he s)).sub
    (Finset.measurable_sum _ fun s _ =>
      ((h.sig2_meas _).mono (innov_G_le h _) le_rfl).mul (hB s s))

end MomHelpers

/-! ## Private helpers for a frame (measurability, the response arrays, diagonals) -/

section FrameHelpers

variable {P : Measure Ω} {E : Experiment Ω} {Pd J : ℕ} {F : FeedbackFrame Ω Pd J}
  {z C : Ω → ℝ} {sigLow : ℝ}

private lemma meas_Xmat (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => sigTrain (fun t => F.Zperp t ω) E.T) := by
  intro s i
  simp only [sigTrain, Matrix.of_apply, FeedbackFrame.Zperp, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (h.Z_meas _ k)

private lemma meas_XOmat (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => sigEval (fun t => F.Zperp t ω) E.T E.m) := by
  intro s i
  simp only [sigEval, Matrix.of_apply, FeedbackFrame.Zperp, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (h.Z_meas _ k)

private lemma meas_Rperp (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (fun t => F.Zperp t ω) E.T))) :=
  ((MeasM.smul h.z_meas (MeasM.const 1)).add (MeasM.smul (r := fun _ => 1 / (E.T : ℝ))
    measurable_const ((meas_Xmat h).transpose.mul (meas_Xmat h)))).inv

private lemma meas_Kperp (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => F.Kperp E (z ω) ω) :=
  MeasM.smul (r := fun _ => 1 / (E.T : ℝ)) measurable_const
    (((meas_XOmat h).mul (meas_Rperp h)).mul (meas_Xmat h).transpose)

private lemma meas_Hperp (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => F.Hperp E (z ω) ω) :=
  MeasM.smul (r := fun _ => 1 / (E.T : ℝ)) measurable_const
    (((meas_Xmat h).mul (meas_Rperp h)).mul (meas_Xmat h).transpose)

private lemma meas_Aperp (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => F.Aperp E (z ω) ω) :=
  MeasM.smul (r := fun _ => 1 / (E.m : ℝ)) measurable_const
    ((meas_Kperp h).transpose.mul (meas_Kperp h))

private lemma meas_LamH (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => F.LamH E ω) := fun s i => h.coordH_meas s i

private lemma meas_LamHO (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM E.H (fun ω => F.LamHO E ω) := fun t i => h.coordH_meas (E.T + t) i

/-- `(causalConv θ a r c) g` as a sum over `u < min(c, a + t)`. -/
theorem causalConv_mulVec_nat (θ : ℕ → ℝ) (a r c : ℕ) (g : ℕ → ℝ) (t : Fin r) :
    (causalConv θ a r c *ᵥ fun s : Fin c => g s) t
      = ∑ u ∈ Finset.range (min c (a + t)), θ (a + t - 1 - u) * g u := by
  simp only [Matrix.mulVec, dotProduct, causalConv, Matrix.of_apply, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun u => if u < a + t then θ (a + t - 1 - u) * g u else 0) c,
    ← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]

private lemma thetaEps_apply (E : Experiment Ω) (F : FeedbackFrame Ω Pd J) (t : ℕ) (i : Fin J)
    (ω : Ω) : F.thetaEps E t ω i = ∑ u ∈ Finset.range t, F.Θ (t - 1 - u) i * E.eps (u + 1) ω := by
  simp only [FeedbackFrame.thetaEps, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.1 hu
  rw [show t - (t - 1 - u) = u + 1 by omega]
  ring

/-- Training rows: `(𝚯ε)_s = ∑_{j<s} Θ_j ε_{s−j}` (row `s` of `thetaEps`). -/
private lemma thetaEps_train (E : Experiment Ω) (F : FeedbackFrame Ω Pd J) (s : Fin E.T)
    (i : Fin J) (ω : Ω) : F.thetaEps E s ω i = (F.thTr E i *ᵥ E.epsV ω) s := by
  rw [thetaEps_apply]
  have h := causalConv_mulVec_nat (fun k => F.Θ k i) 0 E.T E.T (fun n => E.eps (n + 1) ω) s
  rw [zero_add, min_eq_right s.isLt.le] at h
  exact h.symm

/-- Evaluation rows: training part `𝚯_Oε` plus evaluation part `𝚯_OOη`. -/
private lemma thetaEps_eval (E : Experiment Ω) (F : FeedbackFrame Ω Pd J) (t : Fin E.m)
    (i : Fin J) (ω : Ω) : F.thetaEps E (E.T + t) ω i = (F.thO E i *ᵥ E.epsV ω) t
      + (F.thOO E i *ᵥ fun u : Fin E.m => E.eps (E.T + u + 1) ω) t := by
  rw [thetaEps_apply, Finset.sum_range_add]
  have h1 := causalConv_mulVec_nat (fun k => F.Θ k i) E.T E.m E.T (fun n => E.eps (n + 1) ω) t
  have h2 := causalConv_mulVec_nat (fun k => F.Θ k i) 0 E.m E.m
    (fun n => E.eps (E.T + n + 1) ω) t
  rw [min_eq_left (Nat.le_add_right _ _)] at h1
  rw [zero_add, min_eq_right t.isLt.le] at h2
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1.symm h2.symm)
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_range.1 hx
  rw [show E.T + (t : ℕ) - 1 - (E.T + x) = t - 1 - x by omega]

private lemma Lam_apply (E : Experiment Ω) (F : FeedbackFrame Ω Pd J) (ω : Ω) (s : Fin E.T)
    (i : Fin J) : F.Lam E ω s i = F.LamH E ω s i + (F.thTr E i *ᵥ E.epsV ω) s := by
  rw [← thetaEps_train]
  simp only [FeedbackFrame.Lam, FeedbackFrame.LamH, sigTrain, Matrix.of_apply,
    FeedbackFrame.coordH, Pi.sub_apply]
  ring

private lemma LamO_apply (E : Experiment Ω) (F : FeedbackFrame Ω Pd J) (ω : Ω) (t : Fin E.m)
    (i : Fin J) : F.LamO E ω t i = F.LamHO E ω t i + (F.thO E i *ᵥ E.epsV ω) t
      + (F.thOO E i *ᵥ fun u : Fin E.m => E.eps (E.T + u + 1) ω) t := by
  rw [add_assoc, ← thetaEps_eval]
  simp only [FeedbackFrame.LamO, FeedbackFrame.LamHO, sigEval, Matrix.of_apply,
    FeedbackFrame.coordH, Pi.sub_apply]
  ring

/-- Diagonal of `𝚯^{(i)'}B`: `∑_{r>s} B_rs Θ_{r−s−1,i}`. -/
private lemma thTr_diag (E : Experiment Ω) (F : FeedbackFrame Ω Pd J)
    (B : Matrix (Fin E.T) (Fin E.T) ℝ) (i : Fin J) (s : Fin E.T) :
    ((F.thTr E i)ᵀ * B) s s
      = ∑ r ∈ Finset.univ.filter (s < ·), B r s * F.Θ ((r : ℕ) - (s : ℕ) - 1) i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, FeedbackFrame.thTr, causalConv,
    Matrix.of_apply, zero_add, ite_mul, zero_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : s < r
  · have h' : (s : ℕ) < r := h
    rw [if_pos h', if_pos h, show (r : ℕ) - 1 - s = r - s - 1 by omega]
    ring
  · have h' : ¬ (s : ℕ) < r := h
    rw [if_neg h', if_neg h]

private lemma thTr_diag_one_sub (E : Experiment Ω) (F : FeedbackFrame Ω Pd J)
    (B : Matrix (Fin E.T) (Fin E.T) ℝ) (i : Fin J) (s : Fin E.T) :
    ((F.thTr E i)ᵀ * (1 - B)) s s
      = -∑ r ∈ Finset.univ.filter (s < ·), B r s * F.Θ ((r : ℕ) - (s : ℕ) - 1) i := by
  rw [thTr_diag, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrs : r ≠ s := (ne_of_lt (Finset.mem_filter.1 hr).2).symm
  rw [Matrix.sub_apply, Matrix.one_apply_ne hrs]
  ring

/-- `(Mv) ⬝ w = v ⬝ (M'w)`. -/
private lemma mulVec_dot_eq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ)
    (w : Fin a → ℝ) : (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- `‖v + w‖² ≤ 2‖v‖² + 2‖w‖²`. -/
private lemma vnorm_add_sq_le {a : ℕ} (v w : Fin a → ℝ) :
    vnorm (v + w) ^ 2 ≤ 2 * vnorm v ^ 2 + 2 * vnorm w ^ 2 := by
  have h := vnorm_add_le v w
  have h0 := vnorm_nonneg (v + w)
  have h1 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (vnorm v - vnorm w)]

end FrameHelpers

/-- `(L'w)_i = (L₀'w)_i + v⬝w` when column `i` of `L` is column `i` of `L₀` plus `v`. -/
private lemma transpose_mulVec_split {a J : ℕ} (L L0 : Matrix (Fin a) (Fin J) ℝ)
    (v w : Fin a → ℝ) (i : Fin J) (hL : ∀ r, L r i = L0 r i + v r) :
    (Lᵀ *ᵥ w) i = (L0ᵀ *ᵥ w) i + v ⬝ᵥ w := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hL, add_mul, Finset.sum_add_distrib]


/-! ### Pieces of `ϱ + γ_A` -/

section RhoPieces

variable {P : Measure Ω}

/-- `∑_s σ²_{s+1} B_ss` (the conditional mean of `ε'Bε`). -/
private noncomputable def meanC (E : Experiment Ω) (B : Matrix (Fin E.T) (Fin E.T) ℝ) (ω : Ω) :
    ℝ := ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * B s s

/-- Evaluation innovations `η = (ε_{T+1}, …, ε_{T+m})'`. -/
private def etaV (E : Experiment Ω) (ω : Ω) : Fin E.m → ℝ := fun u => E.eps (E.T + u + 1) ω

private lemma measurable_meanC {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (B : Ω → Matrix (Fin E.T) (Fin E.T) ℝ) (hB : MeasM mΩ B) :
    Measurable (fun ω => meanC E (B ω) ω) :=
  Finset.measurable_sum _ fun s _ =>
    ((h.sig2_meas _).mono (innov_G_le h _) le_rfl).mul (hB s s)

/-- The mean term (Step 4 of the proof of Theorem G.2, `tr(𝚯_O'K_⊥D_σ)/m`): for `𝓗`-measurable
`D`, `K` (`q × T`), `E[(∑_s σ²_{s+1}(D'K)_ss)² | 𝓗] ≤ max(C,0)‖D‖_F²‖K‖_F²` (Cauchy–Schwarz over
`(s, t)` and `E[σ⁴ | 𝓗] ≤ C`). -/
private lemma condLE_meanC [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) {q : ℕ} (D K : Ω → Matrix (Fin q) (Fin E.T) ℝ)
    (hD : MeasM E.H D) (hK : MeasM E.H K) :
    CondLE P E.H (fun ω => meanC E ((D ω)ᵀ * K ω) ω ^ 2)
      (fun ω => max (C ω) 0 * frob (D ω) ^ 2 * frob (K ω) ^ 2) := by
  have hCm : Measurable C := h.C_meas.mono h.H_le le_rfl
  have hDm := hD.mono h.H_le
  have hKm := hK.mono h.H_le
  have hsig : ∀ s : Fin E.T, Measurable (E.sig2 ((s : ℕ) + 1)) :=
    fun s => (h.sig2_meas _).mono (innov_G_le h _) le_rfl
  set a2 : Fin E.T → Ω → ℝ := fun s ω => ∑ t, D ω t s ^ 2 with ha2
  have ha2m : ∀ s, Measurable[E.H] (a2 s) := fun s => by
    exact Finset.measurable_sum _ fun t _ => (hD t s).pow_const 2
  have hs4 : ∀ s : Fin E.T, CondLE P E.H (fun ω => a2 s ω * E.sig2 ((s : ℕ) + 1) ω ^ 2)
      (fun ω => a2 s ω * max (C ω) 0) := fun s =>
    CondLE.mul_left h.H_le ((innov_sig4 h s).mono (fun _ => le_rfl) (fun ω => le_max_left _ _))
      ((hsig s).pow_const 2) (hCm.max measurable_const) (ha2m s)
      (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum := CondLE.finset_sum Finset.univ (fun s _ => hs4 s)
    (fun s _ => ((ha2m s).mono h.H_le le_rfl).mul ((hsig s).pow_const 2))
    (fun s _ => ((ha2m s).mono h.H_le le_rfl).mul (hCm.max measurable_const))
    (fun s _ ω => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    (fun s _ ω => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_max_right _ _))
  have hfin := CondLE.mul_left h.H_le hsum
    (Finset.measurable_sum _ fun s _ => ((ha2m s).mono h.H_le le_rfl).mul ((hsig s).pow_const 2))
    (Finset.measurable_sum _ fun s _ => ((ha2m s).mono h.H_le le_rfl).mul
      (hCm.max measurable_const))
    (measurable_frob_sq hK) (fun ω => sq_nonneg _)
  refine hfin.mono (fun ω => ?_) (fun ω => le_of_eq ?_)
  · -- Cauchy–Schwarz over the pairs `(s, t)`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
      (fun p : Fin E.T × Fin q => E.sig2 ((p.1 : ℕ) + 1) ω * D ω p.2 p.1)
      (fun p : Fin E.T × Fin q => K ω p.2 p.1)
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
    have e1 : meanC E ((D ω)ᵀ * K ω) ω = ∑ s : Fin E.T, ∑ t, E.sig2 ((s : ℕ) + 1) ω * D ω t s * K ω t s := by
      simp only [meanC, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have e2 : ∑ s : Fin E.T, ∑ t, (E.sig2 ((s : ℕ) + 1) ω * D ω t s) ^ 2
        = ∑ s : Fin E.T, a2 s ω * E.sig2 ((s : ℕ) + 1) ω ^ 2 := by
      simp only [ha2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have e3 : ∑ s, ∑ t, K ω t s ^ 2 = frob (K ω) ^ 2 := by
      rw [frob_sq, Finset.sum_comm]
    rw [e1]
    calc (∑ s : Fin E.T, ∑ t, E.sig2 ((s : ℕ) + 1) ω * D ω t s * K ω t s) ^ 2
        ≤ (∑ s : Fin E.T, ∑ t, (E.sig2 ((s : ℕ) + 1) ω * D ω t s) ^ 2) * ∑ s, ∑ t, K ω t s ^ 2 := hcs
      _ = _ := by rw [e2, e3]; ring
  · have e4 : ∑ s, a2 s ω * max (C ω) 0 = max (C ω) 0 * frob (D ω) ^ 2 := by
      simp only [ha2, frob_sq, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      ring
    rw [e4]
    ring

/-- The evaluation martingale (Step 4 of the proof of Theorem G.2, `η'𝚯_OO'K_⊥ε/m`): for
`𝓗`-measurable `W` (`m × T`), `E[(∑_u η_u (Wε)_u)² | 𝓗] ≤ 4 max(C,0) ‖W‖_F²` (`garch_cs`
at `a = T`, the coefficients `(Wε)_u` are `𝒢_{T+u}`-measurable, and Burkholder). -/
private lemma condLE_evalTerm [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (W : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (hW : MeasM E.H W) :
    CondLE P E.H (fun ω => (etaV E ω ⬝ᵥ (W ω *ᵥ E.epsV ω)) ^ 2)
      (fun ω => 4 * max (C ω) 0 * frob (W ω) ^ 2) := by
  have hYG : ∀ u : Fin E.m, Measurable[E.G (E.T + u)] (fun ω => (W ω *ᵥ E.epsV ω) u) := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Experiment.epsV]
    exact Finset.measurable_sum _ fun s _ => ((hW u s).mono (E.H_le_G _) le_rfl).mul
      (E.measurable_eps_G (by omega) (by have := s.isLt; omega))
  have hb : ∀ u : Fin E.m, Measurable[E.H] (fun ω => 16 * C ω * (∑ s, W ω u s ^ 2) ^ 2) :=
    fun u => (h.C_meas.const_mul 16).mul ((Finset.measurable_sum _ fun s _ =>
      (hW u s).pow_const 2).pow_const 2)
  have hY4 : ∀ u : Fin E.m, CondLE P E.H (fun ω => (W ω *ᵥ E.epsV ω) u ^ 4)
      (fun ω => 16 * C ω * (∑ s, W ω u s ^ 2) ^ 2) := fun u =>
    (innov_burkholder_fin h Finset.univ (fun s ω => W ω u s) (fun s _ => hW u s)).mono
      (fun ω => le_of_eq (by simp only [Matrix.mulVec, dotProduct, Experiment.epsV]))
      (fun ω => le_rfl)
  have hcs := innov_cs_fin h E.T Finset.univ (fun u ω => (W ω *ᵥ E.epsV ω) u) _
    (fun u _ => hYG u) (fun u _ => hb u) (fun u _ => hY4 u)
  refine CondLE.of_max_zero (hcs.mono (fun ω => le_of_eq ?_) (fun ω => ?_))
  · simp only [dotProduct, etaV]
  · have hsq : ∀ u : Fin E.m, √(16 * C ω * (∑ s, W ω u s ^ 2) ^ 2)
        ≤ 4 * √(C ω) * ∑ s, W ω u s ^ 2 := by
      intro u
      have hx : 0 ≤ ∑ s, W ω u s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc √(16 * C ω * (∑ s, W ω u s ^ 2) ^ 2)
          ≤ √(16 * max (C ω) 0 * (∑ s, W ω u s ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_max_left _ _) (by norm_num)) (sq_nonneg _))
        _ = 4 * √(C ω) * ∑ s, W ω u s ^ 2 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq hx, sqrt_max_zero, show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    refine le_trans ?_ (le_max_left _ _)
    calc √(C ω) * ∑ u, √(16 * C ω * (∑ s, W ω u s ^ 2) ^ 2)
        ≤ √(C ω) * ∑ u, 4 * √(C ω) * ∑ s, W ω u s ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hsq u) (Real.sqrt_nonneg _)
      _ = 4 * (√(C ω) * √(C ω)) * ∑ u, ∑ s, W ω u s ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
      _ = 4 * max (C ω) 0 * frob (W ω) ^ 2 := by rw [sqrt_mul_sqrt_max, frob_sq]

/-- `‖∑_{k≤6} v_k‖² ≤ 6 ∑_k ‖v_k‖²`. -/
private lemma vnorm_add6_sq_le {a : ℕ} (v1 v2 v3 v4 v5 v6 : Fin a → ℝ) :
    vnorm (v1 + v2 + v3 + v4 + v5 + v6) ^ 2 ≤ 6 * (vnorm v1 ^ 2 + vnorm v2 ^ 2 + vnorm v3 ^ 2
      + vnorm v4 ^ 2 + vnorm v5 ^ 2 + vnorm v6 ^ 2) := by
  have t1 := vnorm_add_le (v1 + v2 + v3 + v4 + v5) v6
  have t2 := vnorm_add_le (v1 + v2 + v3 + v4) v5
  have t3 := vnorm_add_le (v1 + v2 + v3) v4
  have t4 := vnorm_add_le (v1 + v2) v3
  have t5 := vnorm_add_le v1 v2
  have t : vnorm (v1 + v2 + v3 + v4 + v5 + v6) ≤ vnorm v1 + vnorm v2 + vnorm v3 + vnorm v4
      + vnorm v5 + vnorm v6 := by linarith
  have h0 := vnorm_nonneg (v1 + v2 + v3 + v4 + v5 + v6)
  have hp := pow_le_pow_left₀ h0 t 2
  have n1 := vnorm_nonneg v1; have n2 := vnorm_nonneg v2; have n3 := vnorm_nonneg v3
  have n4 := vnorm_nonneg v4; have n5 := vnorm_nonneg v5; have n6 := vnorm_nonneg v6
  nlinarith [sq_nonneg (vnorm v1 - vnorm v2), sq_nonneg (vnorm v1 - vnorm v3),
    sq_nonneg (vnorm v1 - vnorm v4), sq_nonneg (vnorm v1 - vnorm v5),
    sq_nonneg (vnorm v1 - vnorm v6), sq_nonneg (vnorm v2 - vnorm v3),
    sq_nonneg (vnorm v2 - vnorm v4), sq_nonneg (vnorm v2 - vnorm v5),
    sq_nonneg (vnorm v2 - vnorm v6), sq_nonneg (vnorm v3 - vnorm v4),
    sq_nonneg (vnorm v3 - vnorm v5), sq_nonneg (vnorm v3 - vnorm v6),
    sq_nonneg (vnorm v4 - vnorm v5), sq_nonneg (vnorm v4 - vnorm v6),
    sq_nonneg (vnorm v5 - vnorm v6)]

end RhoPieces


/-! ### Helpers for the sequence-level outputs -/

section SeqHelpers

variable {P : Measure Ω}

/-- Conditional Chebyshev for `O_p(1)`: if `0 ≤ X_n`, `E[X_n | m_n] ≤ U_n` and `U_n = O_p(1)`,
then `X_n = O_p(1)`. Same statement as `BigOP.of_condLE` (GarchInference.lean). -/
private lemma bigOP_of_condLE {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ n, m n ≤ mΩ) {X U : ℕ → Ω → ℝ} (hXm : ∀ n, Measurable (X n))
    (hX0 : ∀ n ω, 0 ≤ X n ω) (hUm : ∀ n, Measurable[m n] (U n))
    (hcond : ∀ n, CondLE P (m n) (X n) (U n)) (hU : BigOP P U) : BigOP P X := by
  intro ε hε
  obtain ⟨K, hK⟩ := hU (ε / 2) (half_pos hε)
  set K' : ℝ := max K 0 + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  have hM0 : 0 < 2 * K' / ε := by positivity
  refine ⟨2 * K' / ε, ?_⟩
  filter_upwards [hK] with n hn
  set A := {ω | U n ω ≤ K'} with hA
  have hAm : MeasurableSet[m n] A := hUm n measurableSet_Iic
  have hAm' : MeasurableSet A := hm n _ hAm
  have h1 : P ({ω | 2 * K' / ε < |X n ω|} ∩ A) ≤ ENNReal.ofReal (ε / 2) := by
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P.restrict A)
      ((hXm n).ennreal_ofReal.aemeasurable) (ENNReal.ofReal (2 * K' / ε))
    have hsub : {ω | 2 * K' / ε < |X n ω|} ∩ A
        ⊆ {ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} ∩ A := by
      intro ω hω
      refine ⟨?_, hω.2⟩
      have : 2 * K' / ε < |X n ω| := hω.1
      rw [abs_of_nonneg (hX0 n ω)] at this
      exact ENNReal.ofReal_le_ofReal this.le
    have hmeasS : MeasurableSet {ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} :=
      measurableSet_le measurable_const (hXm n).ennreal_ofReal
    rw [Measure.restrict_apply hmeasS] at hmk
    have hint : ∫⁻ ω in A, ENNReal.ofReal (X n ω) ∂P ≤ ENNReal.ofReal K' := by
      calc ∫⁻ ω in A, ENNReal.ofReal (X n ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (U n ω) ∂P :=
            hcond n A hAm
        _ ≤ ∫⁻ _ in A, ENNReal.ofReal K' ∂P :=
            setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal hω
        _ = ENNReal.ofReal K' * P A := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal K' * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal K' := mul_one _
    have key : ENNReal.ofReal (2 * K' / ε) *
        P ({ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} ∩ A)
        ≤ ENNReal.ofReal K' := hmk.trans hint
    have hpos : ENNReal.ofReal (2 * K' / ε) ≠ 0 := (ENNReal.ofReal_pos.2 hM0).ne'
    calc P ({ω | 2 * K' / ε < |X n ω|} ∩ A)
        ≤ P ({ω | ENNReal.ofReal (2 * K' / ε) ≤ ENNReal.ofReal (X n ω)} ∩ A) :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal K' / ENNReal.ofReal (2 * K' / ε) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact key
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_div_of_pos hM0]
          congr 1
          field_simp
  calc P {ω | 2 * K' / ε < |X n ω|}
      ≤ P ({ω | 2 * K' / ε < |X n ω|} ∩ A) + P {ω | K < |U n ω|} := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hωA : ω ∈ A
        · exact Or.inl ⟨hω, hωA⟩
        · right
          simp only [hA, Set.mem_ofPred_eq, not_le] at hωA
          show K < |U n ω|
          have : K < K' := by rw [hK']; linarith [le_max_left K 0]
          linarith [le_abs_self (U n ω)]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 hn
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

/-- Columnwise decomposition: `L_ri = L0_ri + (v_i)_r` gives
`‖L‖_F² ≤ 2‖L0‖_F² + 2∑_i‖v_i‖²`. -/
private lemma frob_sq_add_cols_le {a J : ℕ} (L L0 : Matrix (Fin a) (Fin J) ℝ)
    (v : Fin J → Fin a → ℝ) (hL : ∀ r i, L r i = L0 r i + v i r) :
    frob L ^ 2 ≤ 2 * frob L0 ^ 2 + 2 * ∑ i, vnorm (v i) ^ 2 := by
  rw [frob_sq, frob_sq]
  simp only [vnorm_sq_eq_sum, hL]
  rw [Finset.sum_comm (f := fun (i : Fin J) (r : Fin a) => v i r ^ 2), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (L0 r i - v i r)]

private lemma frob_sq_add_cols3_le {a J : ℕ} (L L0 : Matrix (Fin a) (Fin J) ℝ)
    (v w : Fin J → Fin a → ℝ) (hL : ∀ r i, L r i = L0 r i + v i r + w i r) :
    frob L ^ 2 ≤ 3 * frob L0 ^ 2 + 3 * ∑ i, vnorm (v i) ^ 2 + 3 * ∑ i, vnorm (w i) ^ 2 := by
  rw [frob_sq, frob_sq]
  simp only [vnorm_sq_eq_sum, hL]
  rw [Finset.sum_comm (f := fun (i : Fin J) (r : Fin a) => v i r ^ 2),
    Finset.sum_comm (f := fun (i : Fin J) (r : Fin a) => w i r ^ 2), Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (L0 r i - v i r), sq_nonneg (L0 r i - w i r), sq_nonneg (v i r - w i r)]

private lemma frob_sq_sub_le {a J : ℕ} (L M : Matrix (Fin a) (Fin J) ℝ) :
    frob (L - M) ^ 2 ≤ 2 * frob L ^ 2 + 2 * frob M ^ 2 := by
  rw [frob_sq, frob_sq, frob_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Matrix.sub_apply]; nlinarith [sq_nonneg (L r i + M r i)]

end SeqHelpers

/-- `K_⊥` is `𝓗_Z`-measurable under `LowRankFrameHyp`. -/
theorem LowRankFrameHyp.Kperp_meas {P : Measure Ω} {E : Experiment Ω} {Pd J : ℕ}
    {F : FeedbackFrame Ω Pd J} {z C : Ω → ℝ} {sigLow : ℝ} (h : LowRankFrameHyp P E F z C sigLow)
    (t : Fin E.m) (s : Fin E.T) : Measurable[E.H] (fun ω => F.Kperp E (z ω) ω t s) :=
  meas_Kperp h t s

/-! ## Conditional second moments (single experiment) -/

/-- Linear forms (Steps 2 and 4 of the proof of Theorem G.2: "a linear form `v'ε` with
`𝓗_Z`-measurable `v` has conditional mean zero and conditional second moment at most
`C_Z^{1/2}‖v‖²`"), for a matrix `B` with `𝓗_Z`-measurable entries and the innovations
`ε_{a+1}, …, ε_{a+r}`:
`E[‖Bε‖² | 𝓗_Z] ≤ C_Z^{1/2} ‖B‖_F²`. Generic in `a`: `a = 0` for the training and `a = T` for
the evaluation innovations. It bounds `‖𝚯ε‖`, `‖K_⊥𝚯ε‖` and the `Λ^𝓗` parts here, and
`E[‖F‖_F² | 𝓗_Z]` in Step 1 of the proof of Theorem G.3. -/
theorem condLE_mulVec_eps_sq [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (a : ℕ) {q r : ℕ} (B : Ω → Matrix (Fin q) (Fin r) ℝ)
    (hB : ∀ i s, Measurable[E.H] (fun ω => B ω i s)) :
    CondLE P E.H (fun ω => vnorm (B ω *ᵥ fun s : Fin r => E.eps (a + (s : ℕ) + 1) ω) ^ 2)
      (fun ω => Real.sqrt (C ω) * frob (B ω) ^ 2) := by
  have hBm : ∀ i s, Measurable (fun ω => B ω i s) := fun i s => (hB i s).mono h.H_le le_rfl
  have hCm : Measurable C := h.C_meas.mono h.H_le le_rfl
  have hrow : ∀ i : Fin q, CondLE P E.H
      (fun ω => (∑ s ∈ (Finset.univ : Finset (Fin r)), E.eps (a + s + 1) ω * B ω i s) ^ 2)
      (fun ω => √(C ω) * ∑ s ∈ (Finset.univ : Finset (Fin r)), √(B ω i s ^ 4)) := fun i =>
    innov_cs_fin h a Finset.univ (fun s ω => B ω i s) (fun s ω => B ω i s ^ 4)
      (fun s _ => (hB i s).mono (E.H_le_G _) le_rfl) (fun s _ => (hB i s).pow_const 4)
      (fun s _ => fun A _ => le_rfl)
  have hsum := CondLE.finset_sum Finset.univ (fun i _ => hrow i)
    (fun i _ => (Finset.measurable_sum _ fun s _ => (h.eps_meas _).mul (hBm i s)).pow_const 2)
    (fun i _ => hCm.sqrt.mul (Finset.measurable_sum _ fun s _ => ((hBm i s).pow_const 4).sqrt))
    (fun i _ ω => sq_nonneg _)
    (fun i _ ω => mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  refine hsum.mono (fun ω => le_of_eq ?_) (fun ω => le_of_eq ?_)
  · rw [vnorm_sq]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    congr 1 <;> exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  · rw [frob_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show B ω i s ^ 4 = (B ω i s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

section Wrappers

variable {P : Measure Ω}

/-- `condLE_mulVec_eps_sq` for the training innovations, in the `epsV` form. -/
theorem condLE_mulVec_epsV [IsFiniteMeasure P] {E : Experiment Ω} {C : Ω → ℝ}
    {sigLow : ℝ} (h : AssHetInnov P E C sigLow) {q : ℕ} (B : Ω → Matrix (Fin q) (Fin E.T) ℝ)
    (hB : ∀ i s, Measurable[E.H] (fun ω => B ω i s)) :
    CondLE P E.H (fun ω => vnorm (B ω *ᵥ E.epsV ω) ^ 2)
      (fun ω => Real.sqrt (C ω) * frob (B ω) ^ 2) :=
  (condLE_mulVec_eps_sq h 0 B hB).mono (fun ω => le_of_eq (by
    rw [show (fun s : Fin E.T => E.eps (0 + (s : ℕ) + 1) ω) = E.epsV ω from
      funext fun s => by rw [zero_add]; rfl])) (fun _ => le_rfl)

private lemma measurable_evalTerm {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) (W : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (hW : MeasM mΩ W) :
    Measurable (fun ω => etaV E ω ⬝ᵥ (W ω *ᵥ E.epsV ω)) := by
  have he : ∀ s : Fin E.T, Measurable (fun ω => E.epsV ω s) := fun s => h.eps_meas _
  simp only [dotProduct, etaV]
  exact Finset.measurable_sum _ fun u _ => (h.eps_meas _).mul (MeasM.mulVec_apply hW he u)

private lemma measurable_vnorm_mulVec_epsV {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) {q : ℕ} (B : Ω → Matrix (Fin q) (Fin E.T) ℝ)
    (hB : MeasM mΩ B) : Measurable (fun ω => vnorm (B ω *ᵥ E.epsV ω) ^ 2) :=
  measurable_vnorm_sq fun j => MeasM.mulVec_apply hB (fun _ => h.eps_meas _) j

end Wrappers

/-- **`χ = −γ_H + O_p(·)`, quantitative** (Step 4 of the proof of Theorem G.2, first part;
Step 1 of the proof of Proposition G.2; Step 2 of the proof of Proposition G.3):
`χ + γ_H = Λ^𝓗'(I − H_⊥)ε/T + (ε'Cε − tr(CD_σ))` with `C = 𝚯'(I − H_⊥)/T` coordinatewise, and
`E[‖χ + γ_H‖² | 𝓗_Z] ≤ 2(C_Z^{1/2}‖(I − H_⊥)'Λ^𝓗‖_F² + 16 C_Z ∑_i ‖𝚯^{(i)'}(I − H_⊥)‖_F²)/T²`.
(The quadratic part splits into its diagonal part, with conditional second moment at most
`C_Z∑C_ss²`, and its off-diagonal part, at most `8C_Z∑_{s≠r}C_sr²` by `garch_cs` and Burkholder
with `C_B = 16`; with the factor 2 of the split the coefficients are `2` and `16`, and since the
two sums partition `‖C‖_F²`, `16` bounds the total.) No constant depends on `J`; with
`‖(I − H_⊥)'Λ^𝓗‖_F ≤ ‖Λ^𝓗‖_F` and `∑_i‖𝚯^{(i)'}(I − H_⊥)‖_F² ≤ ‖𝚯‖_F² ≤ Tθ²` the bound is
`2(C_Z^{1/2}‖Λ^𝓗‖_F²/T + 16C_Zθ²)/T`. -/
theorem condLE_chi_add_gammaH [IsFiniteMeasure P] {E : Experiment Ω} {Pd J : ℕ}
    {F : FeedbackFrame Ω Pd J} {z C : Ω → ℝ} {sigLow : ℝ}
    (h : LowRankFrameHyp P E F z C sigLow) :
    CondLE P E.H (fun ω => vnorm (F.chi E (z ω) ω + F.gammaH E (z ω) ω) ^ 2)
      (fun ω => 2 * (Real.sqrt (C ω) * frob ((1 - F.Hperp E (z ω) ω)ᵀ * F.LamH E ω) ^ 2
        + 16 * C ω * ∑ i, frob ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) ^ 2) / (E.T : ℝ) ^ 2) := by
  have hi := h.innov
  have hCm : Measurable C := hi.C_meas.mono hi.H_le le_rfl
  have hHm : MeasM E.H (fun ω => 1 - F.Hperp E (z ω) ω) := (MeasM.const 1).sub (meas_Hperp h)
  have hB : MeasM E.H (fun ω => (F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) :=
    (meas_LamH h).transpose.mul hHm
  have hCi : ∀ i, MeasM E.H (fun ω => (F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) :=
    fun i => (MeasM.const _).mul hHm
  have he : ∀ s : Fin E.T, Measurable (fun ω => E.eps (0 + (s : ℕ) + 1) ω) :=
    fun s => hi.eps_meas _
  have hlin := condLE_mulVec_eps_sq hi 0 _ hB
  have hlinX : Measurable (fun ω => vnorm (((F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω))
      *ᵥ fun s : Fin E.T => E.eps (0 + (s : ℕ) + 1) ω) ^ 2) :=
    measurable_vnorm_sq fun j => MeasM.mulVec_apply (hB.mono hi.H_le) he j
  have hlinY : Measurable (fun ω => √(C ω)
      * frob ((F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) ^ 2) :=
    hCm.sqrt.mul (measurable_frob_sq (hB.mono hi.H_le))
  have hquad := CondLE.finset_sum (Finset.univ : Finset (Fin J))
    (fun i _ => condLE_quad hi _ (hCi i))
    (fun i _ => (measurable_quad hi _ ((hCi i).mono hi.H_le)).pow_const 2)
    (fun i _ => ((hCm.max measurable_const).const_mul 16).mul
      (measurable_frob_sq ((hCi i).mono hi.H_le)))
    (fun i _ ω => sq_nonneg _)
    (fun i _ ω => mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _))
  have hc2 : (0 : ℝ) ≤ 2 / (E.T : ℝ) ^ 2 := by positivity
  have hlin2 := CondLE.mul_left (w := fun _ => 2 / (E.T : ℝ) ^ 2) hi.H_le hlin hlinX hlinY
    measurable_const (fun _ => hc2)
  have hquad2 := CondLE.mul_left (w := fun _ => 2 / (E.T : ℝ) ^ 2) hi.H_le hquad
    (Finset.measurable_sum _ fun i _ =>
      (measurable_quad hi _ ((hCi i).mono hi.H_le)).pow_const 2)
    (Finset.measurable_sum _ fun i _ => ((hCm.max measurable_const).const_mul 16).mul
      (measurable_frob_sq ((hCi i).mono hi.H_le)))
    measurable_const (fun _ => hc2)
  have hadd := CondLE.add hlin2 hquad2 (measurable_const.mul hlinX)
    (measurable_const.mul hlinY) (fun ω => mul_nonneg hc2 (sq_nonneg _))
    (fun ω => mul_nonneg hc2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω => mul_nonneg hc2 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
    (fun ω => mul_nonneg hc2 (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _)))
  refine CondLE.of_max_zero (hadd.mono (fun ω => ?_) (fun ω => ?_))
  · have he0 : (fun s : Fin E.T => E.eps (0 + (s : ℕ) + 1) ω) = E.epsV ω := by
      funext s; rw [zero_add]; rfl
    have hev : (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω) = E.epsV ω := rfl
    have hchi : ∀ i, F.chi E (z ω) ω i = 1 / (E.T : ℝ)
        * ((((F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω) i
          + E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)) := by
      intro i
      simp only [FeedbackFrame.chi, Pi.smul_apply, smul_eq_mul]
      rw [hev]
      congr 1
      rw [← Matrix.mulVec_mulVec _ (F.Lam E ω)ᵀ, transpose_mulVec_split _ (F.LamH E ω)
        (F.thTr E i *ᵥ E.epsV ω) _ i (fun r => Lam_apply E F ω r i), mulVec_dot_eq]
      simp only [Matrix.mulVec_mulVec]
    have hgam : ∀ i, F.gammaH E (z ω) ω i = 1 / (E.T : ℝ) * (-∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω
        * ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) s s) := by
      intro i
      simp only [FeedbackFrame.gammaH, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        thTr_diag_one_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
    have hid : F.chi E (z ω) ω + F.gammaH E (z ω) ω = (1 / (E.T : ℝ)) •
        ((((F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)
          + fun i => E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)
            - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) s s) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hchi i, hgam i]
      ring
    have h2 := vnorm_add_sq_le (((F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)
      (fun i => E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)
            - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) s s)
    have hQ : vnorm (fun i => E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)
          - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) s s) ^ 2
        = ∑ i, (E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω)
          - ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω * ((F.thTr E i)ᵀ * (1 - F.Hperp E (z ω) ω)) s s) ^ 2 := by
      rw [vnorm_sq]; simp only [dotProduct, sq]
    rw [he0, hid, vnorm_smul, mul_pow, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [hQ]
    ring
  · have hfB : frob ((F.LamH E ω)ᵀ * (1 - F.Hperp E (z ω) ω))
        = frob ((1 - F.Hperp E (z ω) ω)ᵀ * F.LamH E ω) := by
      rw [← frob_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rcases le_total 0 (C ω) with hC | hC
    · rw [max_eq_left hC]
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [hfB, ← Finset.mul_sum]
      ring
    · have hs : √(C ω) = 0 := Real.sqrt_eq_zero'.2 hC
      rw [max_eq_right hC, hs]
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      simp

/-- **`ϱ = −γ_A + O_p(·)`, quantitative** (Step 4 of the proof of Theorem G.2, second part;
Step 1 of the proof of Proposition G.2; Step 2 of the proof of Proposition G.3). `ϱ + γ_A` is
the sum of six pieces: the linear parts `Λ_O^{𝓗'}K_⊥ε/m` and `−Λ^{𝓗'}A_⊥ε`; the centred
quadratic part `−(ε'𝚯'A_⊥ε − γ_A)`; the centred part of `ε'𝚯_O'K_⊥ε/m` and its predictable
diagonal term `tr(𝚯_O'K_⊥D_σ)/m` (`D_σ = diag(σ_s²)`; in
general the conditional mean of `ε'𝚯_O'K_⊥ε/m` given `𝓗_Z` is the conditional expectation of
this term given `𝓗_Z`, which equals the term in particular when the `σ_s²` are
`𝓗_Z`-measurable); and the evaluation martingale
`η'𝚯_OO'K_⊥ε/m`. Hence
`E[‖ϱ + γ_A‖² | 𝓗_Z] ≤ 6(C_Z^{1/2}‖K_⊥'Λ_O^𝓗‖_F²/m² + C_Z^{1/2}‖A_⊥Λ^𝓗‖_F²
  + 16C_Z∑_i‖𝚯^{(i)'}A_⊥‖_F² + 16C_Z∑_i‖𝚯_O^{(i)'}K_⊥‖_F²/m²
  + C_Z∑_i‖𝚯_O^{(i)}‖_F² L̂_⊥/m + 4C_Z∑_i‖𝚯_OO^{(i)'}K_⊥‖_F²/m²)`,
with `L̂_⊥ = tr A_⊥` (the predictable term uses `E[σ⁴_s | 𝓗_Z] ≤ C_Z`). No constant depends on `J`.
The paper's bounds follow with `‖A_⊥Λ^𝓗‖_F² ≤ ‖A_⊥‖‖K_⊥Λ^𝓗‖_F²/m`,
`‖K_⊥'Λ_O^𝓗‖_F² ≤ m‖A_⊥‖‖Λ_O^𝓗‖_F²`, `∑_i‖𝚯^{(i)'}A_⊥‖_F² ≤ θ̄²‖A_⊥‖L̂_⊥` (lowrank) or
`≤ Tθ₂²‖A_⊥‖²` (general), `∑_i‖𝚯_OO^{(i)'}K_⊥‖_F² ≤ mθ_OO²·mL̂_⊥`. -/
theorem condLE_rho_add_gammaA [IsFiniteMeasure P] {E : Experiment Ω} {Pd J : ℕ}
    {F : FeedbackFrame Ω Pd J} {z C : Ω → ℝ} {sigLow : ℝ}
    (h : LowRankFrameHyp P E F z C sigLow) :
    CondLE P E.H (fun ω => vnorm (F.rho E (z ω) ω + F.gammaA E (z ω) ω) ^ 2)
      (fun ω => 6 * (Real.sqrt (C ω) * frob ((F.Kperp E (z ω) ω)ᵀ * F.LamHO E ω) ^ 2 / (E.m : ℝ) ^ 2
        + Real.sqrt (C ω) * frob (F.Aperp E (z ω) ω * F.LamH E ω) ^ 2
        + 16 * C ω * ∑ i, frob ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ^ 2
        + 16 * C ω * ∑ i, frob ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2 / (E.m : ℝ) ^ 2
        + C ω * (∑ i, frob (F.thO E i) ^ 2) * (F.Aperp E (z ω) ω).trace / E.m
        + 4 * C ω * ∑ i, frob ((F.thOO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2 / (E.m : ℝ) ^ 2)) := by
  have hi := h.innov
  have hCm : Measurable C := hi.C_meas.mono hi.H_le le_rfl
  have hCp : Measurable (fun ω => max (C ω) 0) := hCm.max measurable_const
  have hK := meas_Kperp h
  have hA := meas_Aperp h
  have hm2 : (0 : ℝ) ≤ (1 / (E.m : ℝ)) ^ 2 := by positivity
  have hB1 : MeasM E.H (fun ω => (F.LamHO E ω)ᵀ * F.Kperp E (z ω) ω) :=
    (meas_LamHO h).transpose.mul hK
  have hB2 : MeasM E.H (fun ω => (F.LamH E ω)ᵀ * F.Aperp E (z ω) ω) :=
    (meas_LamH h).transpose.mul hA
  have hB3 : ∀ i, MeasM E.H (fun ω => (F.thTr E i)ᵀ * F.Aperp E (z ω) ω) :=
    fun i => (MeasM.const _).mul hA
  have hB4 : ∀ i, MeasM E.H (fun ω => (F.thO E i)ᵀ * F.Kperp E (z ω) ω) :=
    fun i => (MeasM.const _).mul hK
  have hB6 : ∀ i, MeasM E.H (fun ω => (F.thOO E i)ᵀ * F.Kperp E (z ω) ω) :=
    fun i => (MeasM.const _).mul hK
  -- the six conditional bounds
  have c1 := condLE_mulVec_epsV hi _ hB1
  have c2 := condLE_mulVec_epsV hi _ hB2
  have c3 : CondLE P E.H (fun ω => ∑ i, (E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * F.Aperp E (z ω) ω)
        *ᵥ E.epsV ω) - meanC E ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ω) ^ 2)
      (fun ω => ∑ i, 16 * max (C ω) 0 * frob ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ^ 2) :=
    CondLE.finset_sum _ (fun i _ => condLE_quad hi _ (hB3 i))
      (fun i _ => (measurable_quad hi _ ((hB3 i).mono hi.H_le)).pow_const 2)
      (fun i _ => (hCp.const_mul 16).mul (measurable_frob_sq ((hB3 i).mono hi.H_le)))
      (fun i _ ω => sq_nonneg _)
      (fun i _ ω => mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _))
  have c4 : CondLE P E.H (fun ω => ∑ i, (E.epsV ω ⬝ᵥ (((F.thO E i)ᵀ * F.Kperp E (z ω) ω)
        *ᵥ E.epsV ω) - meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω) ^ 2)
      (fun ω => ∑ i, 16 * max (C ω) 0 * frob ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2) :=
    CondLE.finset_sum _ (fun i _ => condLE_quad hi _ (hB4 i))
      (fun i _ => (measurable_quad hi _ ((hB4 i).mono hi.H_le)).pow_const 2)
      (fun i _ => (hCp.const_mul 16).mul (measurable_frob_sq ((hB4 i).mono hi.H_le)))
      (fun i _ ω => sq_nonneg _)
      (fun i _ ω => mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _))
  have c5 : CondLE P E.H (fun ω => ∑ i, meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω ^ 2)
      (fun ω => ∑ i, max (C ω) 0 * frob (F.thO E i) ^ 2 * frob (F.Kperp E (z ω) ω) ^ 2) :=
    CondLE.finset_sum _ (fun i _ => condLE_meanC hi (fun _ => F.thO E i)
        (fun ω => F.Kperp E (z ω) ω) (MeasM.const _) hK)
      (fun i _ => (measurable_meanC hi _ ((MeasM.const _).mul (hK.mono hi.H_le))).pow_const 2)
      (fun i _ => (hCp.mul measurable_const).mul (measurable_frob_sq (hK.mono hi.H_le)))
      (fun i _ ω => sq_nonneg _)
      (fun i _ ω => mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _))
  have c6 : CondLE P E.H (fun ω => ∑ i, (etaV E ω ⬝ᵥ (((F.thOO E i)ᵀ * F.Kperp E (z ω) ω)
        *ᵥ E.epsV ω)) ^ 2)
      (fun ω => ∑ i, 4 * max (C ω) 0 * frob ((F.thOO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2) :=
    CondLE.finset_sum _ (fun i _ => condLE_evalTerm hi _ (hB6 i))
      (fun i _ => (measurable_evalTerm hi _ ((hB6 i).mono hi.H_le)).pow_const 2)
      (fun i _ => (hCp.const_mul 4).mul (measurable_frob_sq ((hB6 i).mono hi.H_le)))
      (fun i _ ω => sq_nonneg _)
      (fun i _ ω => mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _))
  -- measurability and nonnegativity of the pieces
  have mX1 := measurable_vnorm_mulVec_epsV hi _ (hB1.mono hi.H_le)
  have mX2 := measurable_vnorm_mulVec_epsV hi _ (hB2.mono hi.H_le)
  have mX3 : Measurable (fun ω => ∑ i, (E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * F.Aperp E (z ω) ω)
        *ᵥ E.epsV ω) - meanC E ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ => (measurable_quad hi _ ((hB3 i).mono hi.H_le)).pow_const 2
  have mX4 : Measurable (fun ω => ∑ i, (E.epsV ω ⬝ᵥ (((F.thO E i)ᵀ * F.Kperp E (z ω) ω)
        *ᵥ E.epsV ω) - meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ => (measurable_quad hi _ ((hB4 i).mono hi.H_le)).pow_const 2
  have mX5 : Measurable (fun ω => ∑ i, meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_meanC hi _ ((MeasM.const _).mul (hK.mono hi.H_le))).pow_const 2
  have mY1 : Measurable (fun ω => Real.sqrt (C ω)
      * frob ((F.LamHO E ω)ᵀ * F.Kperp E (z ω) ω) ^ 2) :=
    hCm.sqrt.mul (measurable_frob_sq (hB1.mono hi.H_le))
  have mY2 : Measurable (fun ω => Real.sqrt (C ω)
      * frob ((F.LamH E ω)ᵀ * F.Aperp E (z ω) ω) ^ 2) :=
    hCm.sqrt.mul (measurable_frob_sq (hB2.mono hi.H_le))
  have mY3 : Measurable (fun ω => ∑ i, 16 * max (C ω) 0
      * frob ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (hCp.const_mul 16).mul (measurable_frob_sq ((hB3 i).mono hi.H_le))
  have mY4 : Measurable (fun ω => ∑ i, 16 * max (C ω) 0
      * frob ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (hCp.const_mul 16).mul (measurable_frob_sq ((hB4 i).mono hi.H_le))
  have mY5 : Measurable (fun ω => ∑ i, max (C ω) 0 * frob (F.thO E i) ^ 2
      * frob (F.Kperp E (z ω) ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (hCp.mul measurable_const).mul (measurable_frob_sq (hK.mono hi.H_le))
  have mX6 : Measurable (fun ω => ∑ i, (etaV E ω ⬝ᵥ (((F.thOO E i)ᵀ * F.Kperp E (z ω) ω)
        *ᵥ E.epsV ω)) ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_evalTerm hi _ ((hB6 i).mono hi.H_le)).pow_const 2
  have mY6 : Measurable (fun ω => ∑ i, 4 * max (C ω) 0
      * frob ((F.thOO E i)ᵀ * F.Kperp E (z ω) ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (hCp.const_mul 4).mul (measurable_frob_sq ((hB6 i).mono hi.H_le))
  have hw : Measurable[E.H] (fun _ : Ω => (1 / (E.m : ℝ)) ^ 2) := measurable_const
  have c1' := CondLE.mul_left hi.H_le c1 mX1 mY1 hw (fun _ => hm2)
  have c4' := CondLE.mul_left hi.H_le c4 mX4 mY4 hw (fun _ => hm2)
  have c5' := CondLE.mul_left hi.H_le c5 mX5 mY5 hw (fun _ => hm2)
  have c6' := CondLE.mul_left hi.H_le c6 mX6 mY6 hw (fun _ => hm2)
  have n0 : ∀ ω, 0 ≤ max (C ω) 0 := fun ω => le_max_right _ _
  have s2 := CondLE.add c1' c2 (measurable_const.mul mX1) (measurable_const.mul mY1)
    (fun ω => mul_nonneg hm2 (sq_nonneg _)) (fun ω => sq_nonneg _)
    (fun ω => mul_nonneg hm2 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
    (fun ω => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have s3 := CondLE.add s2 c3 ((measurable_const.mul mX1).add mX2)
    ((measurable_const.mul mY1).add mY2)
    (fun ω => add_nonneg (mul_nonneg hm2 (sq_nonneg _)) (sq_nonneg _))
    (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun ω => add_nonneg (mul_nonneg hm2 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
    (fun ω => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _))
  have s4 := CondLE.add s3 c4' (((measurable_const.mul mX1).add mX2).add mX3)
    (((measurable_const.mul mY1).add mY2).add mY3)
    (fun ω => add_nonneg (add_nonneg (mul_nonneg hm2 (sq_nonneg _)) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω => mul_nonneg hm2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω => add_nonneg (add_nonneg
      (mul_nonneg hm2 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _)))
    (fun ω => mul_nonneg hm2 (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _)))
  have s5 := CondLE.add s4 c5' ((((measurable_const.mul mX1).add mX2).add mX3).add
      (measurable_const.mul mX4))
    ((((measurable_const.mul mY1).add mY2).add mY3).add (measurable_const.mul mY4))
    (fun ω => add_nonneg (add_nonneg (add_nonneg (mul_nonneg hm2 (sq_nonneg _)) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg hm2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (fun ω => mul_nonneg hm2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω => add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hm2 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _)))
      (mul_nonneg hm2 (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _))))
    (fun ω => mul_nonneg hm2 (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (n0 ω) (sq_nonneg _)) (sq_nonneg _)))
  have s6 := CondLE.add s5 c6' (((((measurable_const.mul mX1).add mX2).add mX3).add
      (measurable_const.mul mX4)).add (measurable_const.mul mX5))
    (((((measurable_const.mul mY1).add mY2).add mY3).add (measurable_const.mul mY4)).add
      (measurable_const.mul mY5))
    (fun ω => add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hm2 (sq_nonneg _))
      (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg hm2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      (mul_nonneg hm2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (fun ω => mul_nonneg hm2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω => add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hm2 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _)))
      (mul_nonneg hm2 (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _))))
      (mul_nonneg hm2 (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (n0 ω) (sq_nonneg _)) (sq_nonneg _))))
    (fun ω => mul_nonneg hm2 (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (n0 ω)) (sq_nonneg _)))
  have s6m : Measurable (fun ω => (1 / (E.m : ℝ)) ^ 2 * vnorm (((F.LamHO E ω)ᵀ
      * F.Kperp E (z ω) ω) *ᵥ E.epsV ω) ^ 2 + vnorm (((F.LamH E ω)ᵀ * F.Aperp E (z ω) ω)
      *ᵥ E.epsV ω) ^ 2 + (∑ i, (E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * F.Aperp E (z ω) ω)
        *ᵥ E.epsV ω) - meanC E ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ω) ^ 2)
      + (1 / (E.m : ℝ)) ^ 2 * (∑ i, (E.epsV ω ⬝ᵥ (((F.thO E i)ᵀ * F.Kperp E (z ω) ω)
        *ᵥ E.epsV ω) - meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω) ^ 2)
      + (1 / (E.m : ℝ)) ^ 2 * (∑ i, meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω ^ 2)
      + (1 / (E.m : ℝ)) ^ 2 * (∑ i, (etaV E ω ⬝ᵥ (((F.thOO E i)ᵀ * F.Kperp E (z ω) ω)
        *ᵥ E.epsV ω)) ^ 2)) :=
    (((((measurable_const.mul mX1).add mX2).add mX3).add (measurable_const.mul mX4)).add
      (measurable_const.mul mX5)).add (measurable_const.mul mX6)
  have s7 := CondLE.mul_left (w := fun _ => (6 : ℝ)) hi.H_le s6 s6m
    ((((((measurable_const.mul mY1).add mY2).add mY3).add (measurable_const.mul mY4)).add
      (measurable_const.mul mY5)).add (measurable_const.mul mY6)) measurable_const
    (fun _ => by norm_num)
  refine CondLE.of_max_zero (s7.mono (fun ω => ?_) (fun ω => ?_))
  · -- the decomposition `ϱ + γ_A = p₁ + ⋯ + p₆` and `‖∑p_k‖² ≤ 6∑‖p_k‖²`
    have hev : (fun s : Fin E.T => E.eps ((s : ℕ) + 1) ω) = E.epsV ω := rfl
    have hAe : F.Aperp E (z ω) ω *ᵥ E.epsV ω = (1 / (E.m : ℝ)) •
        ((F.Kperp E (z ω) ω)ᵀ *ᵥ (F.Kperp E (z ω) ω *ᵥ E.epsV ω)) := by
      rw [FeedbackFrame.Aperp, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    have hcomp : ∀ i, F.rho E (z ω) ω i + F.gammaA E (z ω) ω i
        = 1 / (E.m : ℝ) * ((((F.LamHO E ω)ᵀ * F.Kperp E (z ω) ω) *ᵥ E.epsV ω) i)
          + (-1) * ((((F.LamH E ω)ᵀ * F.Aperp E (z ω) ω) *ᵥ E.epsV ω) i)
          + (-1) * (E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) *ᵥ E.epsV ω)
              - meanC E ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ω)
          + 1 / (E.m : ℝ) * (E.epsV ω ⬝ᵥ (((F.thO E i)ᵀ * F.Kperp E (z ω) ω) *ᵥ E.epsV ω)
              - meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω)
          + 1 / (E.m : ℝ) * meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω
          + 1 / (E.m : ℝ) * (etaV E ω ⬝ᵥ (((F.thOO E i)ᵀ * F.Kperp E (z ω) ω)
              *ᵥ E.epsV ω)) := by
      intro i
      have hrho : F.rho E (z ω) ω i = 1 / (E.m : ℝ)
          * ((F.LamO E ω)ᵀ *ᵥ (F.Kperp E (z ω) ω *ᵥ E.epsV ω)) i
          - ((F.Lam E ω)ᵀ *ᵥ (F.Aperp E (z ω) ω *ᵥ E.epsV ω)) i := by
        simp only [FeedbackFrame.rho, Pi.smul_apply, smul_eq_mul]
        rw [hev, ← Matrix.mulVec_mulVec, FeedbackFrame.Gmat, Matrix.transpose_sub,
          Matrix.sub_mulVec, Pi.sub_apply, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hAe,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hLO := transpose_mulVec_split (F.LamO E ω) (F.LamHO E ω)
        ((F.thO E i *ᵥ E.epsV ω) + (F.thOO E i *ᵥ etaV E ω)) (F.Kperp E (z ω) ω *ᵥ E.epsV ω) i
        (fun r => by rw [LamO_apply, Pi.add_apply, add_assoc]; rfl)
      have hL := transpose_mulVec_split (F.Lam E ω) (F.LamH E ω) (F.thTr E i *ᵥ E.epsV ω)
        (F.Aperp E (z ω) ω *ᵥ E.epsV ω) i (fun r => Lam_apply E F ω r i)
      have hgA : F.gammaA E (z ω) ω i = meanC E ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ω := by
        simp only [FeedbackFrame.gammaA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, meanC,
          thTr_diag]
      rw [hrho, hLO, hL, hgA]
      simp only [add_dotProduct, mulVec_dot_eq, Matrix.mulVec_mulVec]
      ring
    have hid : F.rho E (z ω) ω + F.gammaA E (z ω) ω
        = (1 / (E.m : ℝ)) • (((F.LamHO E ω)ᵀ * F.Kperp E (z ω) ω) *ᵥ E.epsV ω)
          + (-1 : ℝ) • (((F.LamH E ω)ᵀ * F.Aperp E (z ω) ω) *ᵥ E.epsV ω)
          + (-1 : ℝ) • (fun i => E.epsV ω ⬝ᵥ (((F.thTr E i)ᵀ * F.Aperp E (z ω) ω)
              *ᵥ E.epsV ω) - meanC E ((F.thTr E i)ᵀ * F.Aperp E (z ω) ω) ω)
          + (1 / (E.m : ℝ)) • (fun i => E.epsV ω ⬝ᵥ (((F.thO E i)ᵀ * F.Kperp E (z ω) ω)
              *ᵥ E.epsV ω) - meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω)
          + (1 / (E.m : ℝ)) • (fun i => meanC E ((F.thO E i)ᵀ * F.Kperp E (z ω) ω) ω)
          + (1 / (E.m : ℝ)) • (fun i => etaV E ω ⬝ᵥ (((F.thOO E i)ᵀ * F.Kperp E (z ω) ω)
              *ᵥ E.epsV ω)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hcomp i
    rw [hid]
    refine (vnorm_add6_sq_le _ _ _ _ _ _).trans (le_of_eq ?_)
    simp only [vnorm_smul, mul_pow, sq_abs]
    simp only [vnorm_sq_eq_sum]
    ring
  · -- the bound
    have hsym : (F.Aperp E (z ω) ω)ᵀ = F.Aperp E (z ω) ω := by
      rw [FeedbackFrame.Aperp, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have f1 : frob ((F.LamHO E ω)ᵀ * F.Kperp E (z ω) ω)
        = frob ((F.Kperp E (z ω) ω)ᵀ * F.LamHO E ω) := by
      rw [← frob_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have f2 : frob ((F.LamH E ω)ᵀ * F.Aperp E (z ω) ω)
        = frob (F.Aperp E (z ω) ω * F.LamH E ω) := by
      rw [← frob_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hsym]
    have fK : frob (F.Kperp E (z ω) ω) ^ 2 = E.m * (F.Aperp E (z ω) ω).trace := by
      rw [frob_sq, FeedbackFrame.Aperp, Matrix.trace_smul, smul_eq_mul]
      rcases Nat.eq_zero_or_pos E.m with hm | hm
      · have : IsEmpty (Fin E.m) := by rw [hm]; infer_instance
        simp [hm]
      · have hm' : (E.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        rw [← mul_assoc, mul_one_div_cancel hm', one_mul, Matrix.trace, Finset.sum_comm]
        simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    have hmT : ∀ x : ℝ, (1 / (E.m : ℝ)) ^ 2 * (E.m * x) = x / E.m := by
      intro x
      rcases Nat.eq_zero_or_pos E.m with hm | hm
      · simp [hm]
      · have hm' : (E.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        have : (1 / (E.m : ℝ)) ^ 2 * (E.m * x) = x * ((E.m : ℝ) * (1 / (E.m : ℝ))) * (1 / E.m) := by
          ring
        rw [this, mul_one_div_cancel hm', mul_one, ← div_eq_mul_one_div]
    have hY5 : (1 / (E.m : ℝ)) ^ 2 * ∑ i, max (C ω) 0 * frob (F.thO E i) ^ 2
          * frob (F.Kperp E (z ω) ω) ^ 2
        = max (C ω) 0 * (∑ i, frob (F.thO E i) ^ 2) * (F.Aperp E (z ω) ω).trace / E.m := by
      rw [fK, ← Finset.sum_mul, ← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos E.m with hm | hm
      · simp [hm]
      · have hm' : (E.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
    rcases le_total 0 (C ω) with hC | hC
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [hY5, f1, f2, max_eq_left hC, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, ← Finset.sum_div]
      ring
    · have hs : √(C ω) = 0 := Real.sqrt_eq_zero'.2 hC
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [hY5, hs, max_eq_right hC]
      simp

/-! ## Sequence-level outputs -/

/-- **Norms of the feedback coordinates** (Step 2 of the proof of Theorem G.2): `‖Λ‖_F²/T`,
`‖Λ_O‖_F²/m` and `‖G‖_F²/m` are `O_p(1)`. Inputs: the abstract response bounds
`∑_i‖𝚯^{(i)}‖_F² ≤ TB`, `∑_i‖𝚯_O^{(i)}‖_F² ≤ mB`, `∑_i‖𝚯_OO^{(i)}‖_F² ≤ mB` with `B` free of `n`
(lowrank: `B = ∑_k(1+k)‖Θ_k‖²`; general: `B = sup_T tr Ω`), and `O_p(1)` bounds on the
`𝓗_Z`-measurable parts `‖Λ^𝓗‖_F²/T`, `‖Λ_O^𝓗‖_F²/m`, `‖K_⊥Λ^𝓗‖_F²/m` and
`∑_i‖K_⊥𝚯^{(i)}‖_F²/m` (lowrank: `≤ θ̄²L̂_⊥`). -/
theorem lowrank_lam_bigOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ} {E : ℕ → Experiment Ω}
    {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow) (hC : BigOP P C)
    (hθ : ∃ B : ℝ, ∀ n, ∑ i, frob ((F n).thTr (E n) i) ^ 2 ≤ (E n).T * B
      ∧ ∑ i, frob ((F n).thO (E n) i) ^ 2 ≤ (E n).m * B
      ∧ ∑ i, frob ((F n).thOO (E n) i) ^ 2 ≤ (E n).m * B)
    (hLH : BigOP P (fun n ω => frob ((F n).LamH (E n) ω) ^ 2 / (E n).T))
    (hLHO : BigOP P (fun n ω => frob ((F n).LamHO (E n) ω) ^ 2 / (E n).m))
    (hKLH : BigOP P (fun n ω =>
      frob ((F n).Kperp (E n) (z n ω) ω * (F n).LamH (E n) ω) ^ 2 / (E n).m))
    (hKθ : BigOP P (fun n ω =>
      (∑ i, frob ((F n).Kperp (E n) (z n ω) ω * (F n).thTr (E n) i) ^ 2) / (E n).m)) :
    BigOP P (fun n ω => frob ((F n).Lam (E n) ω) ^ 2 / (E n).T)
      ∧ BigOP P (fun n ω => frob ((F n).LamO (E n) ω) ^ 2 / (E n).m)
      ∧ BigOP P (fun n ω => frob ((F n).Gmat (E n) (z n ω) ω) ^ 2 / (E n).m) := by
  obtain ⟨B, hB⟩ := hθ
  set Bp := max B 0 with hBp
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  have hi := fun n => (hF n).innov
  have hCm : ∀ n, Measurable (C n) := fun n => (hi n).C_meas.mono (hi n).H_le le_rfl
  have hU : BigOP P (fun n ω => Real.sqrt (C n ω) * Bp) :=
    (hC.sqrt).mul (BigOP.of_bigO1 (a := fun _ => Bp)
      ⟨|Bp|, Filter.Eventually.of_forall fun _ => le_rfl⟩)
  have hUm : ∀ n, Measurable[(E n).H] (fun ω => Real.sqrt (C n ω) * Bp) :=
    fun n => (hi n).C_meas.sqrt.mul measurable_const
  -- the innovation parts
  set W1 : ℕ → Ω → ℝ := fun n ω => ∑ i, vnorm ((F n).thTr (E n) i *ᵥ (E n).epsV ω) ^ 2
    with hW1
  set W2 : ℕ → Ω → ℝ := fun n ω => ∑ i, vnorm ((F n).thO (E n) i *ᵥ (E n).epsV ω) ^ 2
    with hW2
  set W3 : ℕ → Ω → ℝ := fun n ω => ∑ i, vnorm ((F n).thOO (E n) i
    *ᵥ fun s : Fin (E n).m => (E n).eps ((E n).T + (s : ℕ) + 1) ω) ^ 2 with hW3
  set W4 : ℕ → Ω → ℝ := fun n ω => ∑ i, vnorm (((F n).Kperp (E n) (z n ω) ω
    * (F n).thTr (E n) i) *ᵥ (E n).epsV ω) ^ 2 with hW4
  have mW1 : ∀ n, Measurable (W1 n) := fun n => Finset.measurable_sum _ fun i _ =>
    measurable_vnorm_mulVec_epsV (hi n) _ (MeasM.const _)
  have mW2 : ∀ n, Measurable (W2 n) := fun n => Finset.measurable_sum _ fun i _ =>
    measurable_vnorm_mulVec_epsV (hi n) _ (MeasM.const _)
  have mW3 : ∀ n, Measurable (W3 n) := fun n => Finset.measurable_sum _ fun i _ =>
    measurable_vnorm_sq fun j => MeasM.mulVec_apply (MeasM.const _) (fun s => (hi n).eps_meas _) j
  have mW4 : ∀ n, Measurable (W4 n) := fun n => Finset.measurable_sum _ fun i _ =>
    measurable_vnorm_mulVec_epsV (hi n) _ (((meas_Kperp (hF n)).mul (MeasM.const _)).mono
      (hi n).H_le)
  have cW : ∀ n (D : ℕ) (r : ℝ) (Mt : Fin (Jd n) → Matrix (Fin D) (Fin (E n).T) ℝ),
      (∑ i, frob (Mt i) ^ 2 ≤ r * B) → 0 ≤ r →
      CondLE P (E n).H (fun ω => 1 / r * ∑ i, vnorm (Mt i *ᵥ (E n).epsV ω) ^ 2)
        (fun ω => Real.sqrt (C n ω) * Bp) := by
    intro n D r Mt hMt hr
    have c := CondLE.finset_sum Finset.univ
      (fun i _ => condLE_mulVec_epsV (hi n) (fun _ => Mt i) (fun _ _ => measurable_const))
      (fun i _ => measurable_vnorm_mulVec_epsV (hi n) _ (MeasM.const _))
      (fun i _ => (hCm n).sqrt.mul measurable_const)
      (fun i _ ω => sq_nonneg _) (fun i _ ω => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    have c' := CondLE.mul_left (w := fun _ => 1 / r) (hi n).H_le c
      (Finset.measurable_sum _ fun i _ => measurable_vnorm_mulVec_epsV (hi n) _ (MeasM.const _))
      (Finset.measurable_sum _ fun i _ => (hCm n).sqrt.mul measurable_const) measurable_const
      (fun _ => by positivity)
    refine c'.mono (fun ω => le_rfl) (fun ω => ?_)
    rw [← Finset.mul_sum]
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, zero_mul]; exact mul_nonneg (Real.sqrt_nonneg _) hBp0
    · have : ∑ i, frob (Mt i) ^ 2 ≤ r * Bp := hMt.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
      calc 1 / r * (Real.sqrt (C n ω) * ∑ i, frob (Mt i) ^ 2)
          ≤ 1 / r * (Real.sqrt (C n ω) * (r * Bp)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _))
              (by positivity)
        _ = Real.sqrt (C n ω) * Bp := by have hr0 : r ≠ 0 := h0.ne'; field_simp
  have hW1O : BigOP P (fun n ω => W1 n ω / (E n).T) := by
    refine bigOP_of_condLE (fun n => (hi n).H_le) (fun n => (mW1 n).div_const _)
      (fun n ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      hUm (fun n => ?_) hU
    exact (cW n (E n).T (E n).T _ (hB n).1 (Nat.cast_nonneg _)).mono
      (fun ω => le_of_eq (by simp only [hW1]; ring)) (fun _ => le_rfl)
  have hW2O : BigOP P (fun n ω => W2 n ω / (E n).m) := by
    refine bigOP_of_condLE (fun n => (hi n).H_le) (fun n => (mW2 n).div_const _)
      (fun n ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      hUm (fun n => ?_) hU
    exact (cW n (E n).m (E n).m _ (hB n).2.1 (Nat.cast_nonneg _)).mono
      (fun ω => le_of_eq (by simp only [hW2]; ring)) (fun _ => le_rfl)
  have hW3O : BigOP P (fun n ω => W3 n ω / (E n).m) := by
    refine bigOP_of_condLE (fun n => (hi n).H_le) (fun n => (mW3 n).div_const _)
      (fun n ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      hUm (fun n => ?_) hU
    have c := CondLE.finset_sum Finset.univ
      (fun i _ => condLE_mulVec_eps_sq (hi n) (E n).T (fun _ => (F n).thOO (E n) i)
        (fun _ _ => measurable_const))
      (fun i _ => measurable_vnorm_sq fun j => MeasM.mulVec_apply (MeasM.const _)
        (fun s => (hi n).eps_meas _) j)
      (fun i _ => (hCm n).sqrt.mul measurable_const)
      (fun i _ ω => sq_nonneg _) (fun i _ ω => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).m : ℝ)) (hi n).H_le c (mW3 n)
      (Finset.measurable_sum _ fun i _ => (hCm n).sqrt.mul measurable_const) measurable_const
      (fun _ => by positivity)
    refine c'.mono (fun ω => le_of_eq (by simp only [hW3]; ring)) (fun ω => ?_)
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
    · simp only [h0, Nat.cast_zero, div_zero, zero_mul]
      exact mul_nonneg (Real.sqrt_nonneg _) hBp0
    · have hm : (0 : ℝ) < (E n).m := by exact_mod_cast h0
      have : ∑ i, frob ((F n).thOO (E n) i) ^ 2 ≤ (E n).m * Bp := (hB n).2.2.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le)
      calc 1 / ((E n).m : ℝ) * (Real.sqrt (C n ω) * ∑ i, frob ((F n).thOO (E n) i) ^ 2)
          ≤ 1 / ((E n).m : ℝ) * (Real.sqrt (C n ω) * ((E n).m * Bp)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _))
              (by positivity)
        _ = Real.sqrt (C n ω) * Bp := by have hm0 : ((E n).m : ℝ) ≠ 0 := hm.ne'; field_simp
  have hW4O : BigOP P (fun n ω => W4 n ω / (E n).m) := by
    have hKm : ∀ n i, MeasM (E n).H (fun ω => (F n).Kperp (E n) (z n ω) ω * (F n).thTr (E n) i) :=
      fun n i => (meas_Kperp (hF n)).mul (MeasM.const _)
    refine bigOP_of_condLE (fun n => (hi n).H_le) (fun n => (mW4 n).div_const _)
      (fun n ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (U := fun n ω => Real.sqrt (C n ω) * ((∑ i, frob ((F n).Kperp (E n) (z n ω) ω
        * (F n).thTr (E n) i) ^ 2) / (E n).m))
      (fun n => (hi n).C_meas.sqrt.mul ((Finset.measurable_sum _ fun i _ =>
        measurable_frob_sq (hKm n i)).div_const _)) (fun n => ?_) (hC.sqrt.mul hKθ)
    have c := CondLE.finset_sum Finset.univ
      (fun i _ => condLE_mulVec_epsV (hi n) _ (hKm n i))
      (fun i _ => measurable_vnorm_mulVec_epsV (hi n) _ ((hKm n i).mono (hi n).H_le))
      (fun i _ => (hCm n).sqrt.mul (measurable_frob_sq ((hKm n i).mono (hi n).H_le)))
      (fun i _ ω => sq_nonneg _) (fun i _ ω => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).m : ℝ)) (hi n).H_le c (mW4 n)
      (Finset.measurable_sum _ fun i _ =>
        (hCm n).sqrt.mul (measurable_frob_sq ((hKm n i).mono (hi n).H_le))) measurable_const
      (fun _ => by positivity)
    refine c'.mono (fun ω => le_of_eq (by simp only [hW4]; ring)) (fun ω => le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring
  -- pointwise decompositions
  have dL : ∀ n ω, frob ((F n).Lam (E n) ω) ^ 2
      ≤ 2 * frob ((F n).LamH (E n) ω) ^ 2 + 2 * W1 n ω := fun n ω =>
    frob_sq_add_cols_le _ _ _ fun r i => Lam_apply (E n) (F n) ω r i
  have dLO : ∀ n ω, frob ((F n).LamO (E n) ω) ^ 2
      ≤ 3 * frob ((F n).LamHO (E n) ω) ^ 2 + 3 * W2 n ω + 3 * W3 n ω := fun n ω =>
    frob_sq_add_cols3_le _ _ _ _ fun r i => LamO_apply (E n) (F n) ω r i
  have dKL : ∀ n ω, frob ((F n).Kperp (E n) (z n ω) ω * (F n).Lam (E n) ω) ^ 2
      ≤ 2 * frob ((F n).Kperp (E n) (z n ω) ω * (F n).LamH (E n) ω) ^ 2 + 2 * W4 n ω := by
    intro n ω
    refine frob_sq_add_cols_le _ _ _ fun t i => ?_
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Lam_apply, mul_add,
      Finset.sum_add_distrib]
  have dG : ∀ n ω, frob ((F n).Gmat (E n) (z n ω) ω) ^ 2
      ≤ 2 * frob ((F n).LamO (E n) ω) ^ 2
        + 2 * frob ((F n).Kperp (E n) (z n ω) ω * (F n).Lam (E n) ω) ^ 2 := fun n ω =>
    frob_sq_sub_le _ _
  have pos : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (d : ℝ), 0 ≤ d → 0 ≤ frob M ^ 2 / d :=
    fun M d hd => div_nonneg (sq_nonneg _) hd
  have hLO : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) ^ 2 / (E n).T) := by
    refine BigOP.of_abs_le_ev ((BigOP.const_mul 2 hLH).add (BigOP.const_mul 2 hW1O))
      (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (pos _ _ (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    calc frob ((F n).Lam (E n) ω) ^ 2 / (E n).T
        ≤ (2 * frob ((F n).LamH (E n) ω) ^ 2 + 2 * W1 n ω) / (E n).T :=
          div_le_div_of_nonneg_right (dL n ω) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hLOO : BigOP P (fun n ω => frob ((F n).LamO (E n) ω) ^ 2 / (E n).m) := by
    refine BigOP.of_abs_le_ev (((BigOP.const_mul 3 hLHO).add (BigOP.const_mul 3 hW2O)).add
      (BigOP.const_mul 3 hW3O)) (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (pos _ _ (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    calc frob ((F n).LamO (E n) ω) ^ 2 / (E n).m
        ≤ (3 * frob ((F n).LamHO (E n) ω) ^ 2 + 3 * W2 n ω + 3 * W3 n ω) / (E n).m :=
          div_le_div_of_nonneg_right (dLO n ω) (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨hLO, hLOO, ?_⟩
  refine BigOP.of_abs_le_ev (((BigOP.const_mul 2 hLOO).add (BigOP.const_mul 4 hKLH)).add
    (BigOP.const_mul 4 hW4O)) (Eventually.of_forall fun n ω => ?_)
  rw [abs_of_nonneg (pos _ _ (Nat.cast_nonneg _))]
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply]
  calc frob ((F n).Gmat (E n) (z n ω) ω) ^ 2 / (E n).m
      ≤ (2 * frob ((F n).LamO (E n) ω) ^ 2
        + 4 * frob ((F n).Kperp (E n) (z n ω) ω * (F n).LamH (E n) ω) ^ 2 + 4 * W4 n ω)
          / (E n).m := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have := dG n ω; have := dKL n ω
        linarith
    _ = _ := by ring

/-- **`Ξ^⊥ = o_p(1)`** (last sentence of Step 3 of the proof of Theorem G.2): conditional on
`𝓗_Z` the weights `K_⊥` are fixed, and `X₁^⊥, X₂^⊥, X₃^⊥` have conditional second moments at most
`C_Z^{1/2}‖A_⊥‖q_⊥`, `2C_B^{1/2}C_Z‖A_⊥‖L̂_⊥`, `C_Z^{1/2}‖A_⊥‖B̂_⊥`. -/
theorem lowrank_xiPerp_littleOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ}
    {E : ℕ → Experiment Ω} {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow)
    (hC : BigOP P C)
    (hA : LittleOP P (fun n ω => opNorm ((F n).Aperp (E n) (z n ω) ω)))
    (hq : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).q))
    (hL : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat))
    (hB : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat)) :
    LittleOP P (fun n ω => (F n).xiPerp (E n) (z n ω) ω) := by
  have hK : ∀ n, CausalKernel (withZeroK (E n))
      (fun ω => (F n).Kperp (E n) (z n ω) ω) := fun n =>
    ⟨fun t s => meas_Kperp (hF n) t s, fun _ t s hs =>
      absurd (show (E n).T + (t : ℕ) ≤ s from hs) (by have := s.isLt; omega)⟩
  have h := feedback_strict_causal (fun n => withZeroK (E n))
    (fun n ω => (F n).Kperp (E n) (z n ω) ω) hK C sigLow (fun n => toAssHet0 (hF n).innov) hC
    hL hA hq hB
  refine (h.of_abs_le fun n ω => le_of_eq ?_)
  rw [← FeedbackFrame.feedbackXi_Kperp]
  rfl

/-- **`‖K‖_op = O_p(1)` and `‖A − A_⊥‖_op = O_p(1/m)`** (Step 1 of the proof of
Proposition G.2), from
`Kfb_opBound`, `A_sub_Aperp_opBound`, `Kperp_opBound`. Inputs: `z⁻¹ = O_p(1)`, `m/T` bounded
above (as in Proposition G.2, through the two-sided ratio condition of case (a)),
`m‖A_⊥‖_op = ‖K_⊥‖_op² = O_p(1)`, and operator-norm bounds `‖Λ‖_op ≤ lb`, `‖G‖_op ≤ gb` with
`lb/√T`, `gb/√m` `O_p(1)` (from `opBound_frob` and `lowrank_lam_bigOP` for fixed `J`, or from
`‖Λ‖_op ≤ ‖S‖_op`, `‖G‖_op ≤ ‖S_O‖_op + ‖K_⊥‖_op‖S‖_op` for growing `J`, as in Step 1 of
the proof of Proposition G.3).
Conclusion in the `∃ bound, O_p(1) ∧ pointwise` form; `A = K'K/m`. -/
theorem lowrank_K_opBound_bigOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ}
    {E : ℕ → Experiment Ω} {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow)
    (hz : BigOP P (fun n ω => 1 / z n ω))
    (hratio : ∃ c : ℝ, ∀ᶠ n in atTop, ((E n).m : ℝ) / (E n).T ≤ c)
    (hKp : BigOP P (fun n ω => (E n).m * opNorm ((F n).Aperp (E n) (z n ω) ω)))
    (lb gb : ℕ → Ω → ℝ) (hlb : ∀ n ω, OpBound ((F n).Lam (E n) ω) (lb n ω))
    (hlbO : BigOP P (fun n ω => lb n ω / Real.sqrt (E n).T))
    (hgb : ∀ n ω, OpBound ((F n).Gmat (E n) (z n ω) ω) (gb n ω))
    (hgbO : BigOP P (fun n ω => gb n ω / Real.sqrt (E n).m)) :
    (∃ kb : ℕ → Ω → ℝ, BigOP P kb ∧ ∀ n ω, OpBound ((F n).Kfb (E n) (z n ω) ω) (kb n ω))
      ∧ ∃ ab : ℕ → Ω → ℝ, BigOP P ab ∧ ∀ n ω,
        OpBound ((1 / ((E n).m : ℝ)) • (((F n).Kfb (E n) (z n ω) ω)ᵀ * (F n).Kfb (E n) (z n ω) ω)
          - (F n).Aperp (E n) (z n ω) ω) (ab n ω / (E n).m) := by
  obtain ⟨c, hc⟩ := hratio
  -- `√(m/T)` is `O(1)`
  have hsq : BigOP P (fun n (_ : Ω) => Real.sqrt (((E n).m : ℝ) / (E n).T)) := by
    refine BigOP.of_bigO1 ⟨Real.sqrt (max c 0), hc.mono fun n hn => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hn.trans (le_max_left _ _))
  set δ : ℕ → Ω → ℝ := fun n ω => gb n ω / Real.sqrt (E n).m * (lb n ω / Real.sqrt (E n).T)
    * (1 / z n ω) * Real.sqrt (((E n).m : ℝ) / (E n).T) with hδ
  have hδO : BigOP P δ := ((hgbO.mul hlbO).mul hz).mul hsq
  set kp : ℕ → Ω → ℝ := fun n ω => Real.sqrt ((E n).m * opNorm ((F n).Aperp (E n) (z n ω) ω))
    with hkp
  have hkpO : BigOP P kp := hKp.sqrt
  -- the deterministic bounds, with `δ = gb·lb/(zT)` when `m, T > 0`
  have hδeq : ∀ n ω, 0 < (E n).m → 0 < (E n).T →
      δ n ω = gb n ω * lb n ω / (z n ω * (E n).T) := by
    intro n ω hm hT
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
    simp only [hδ]
    rw [Real.sqrt_div hm'.le]
    have h1 : Real.sqrt ((E n).m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm').ne'
    have h2 : Real.sqrt ((E n).T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hT').ne'
    have h3 : Real.sqrt ((E n).T : ℝ) * Real.sqrt ((E n).T : ℝ) = (E n).T :=
      Real.mul_self_sqrt hT'.le
    have hz0 := ((hF n).z_pos ω).ne'
    conv_rhs => rw [← h3]
    field_simp
  have hδ0 : ∀ n ω, 0 ≤ δ n ω := fun n ω => by
    have := (hgb n ω).1; have := (hlb n ω).1; have := (hF n).z_pos ω
    simp only [hδ]; positivity
  have hempty : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) {c : ℝ}, 0 ≤ c → (a = 0 ∨ b = 0) →
      OpBound M c := by
    intro a b M c hc hab
    refine ⟨hc, fun v => ?_⟩
    rcases hab with ha | hb
    · subst ha
      have : vnorm (M *ᵥ v) = 0 := by simp [vnorm, dotProduct]
      rw [this]; exact mul_nonneg hc (vnorm_nonneg v)
    · subst hb
      have : M *ᵥ v = 0 := by ext i; simp [Matrix.mulVec, dotProduct]
      rw [this]
      have : vnorm (0 : Fin a → ℝ) = 0 := by simp [vnorm]
      rw [this]; exact mul_nonneg hc (vnorm_nonneg v)
  have hkp0 : ∀ n ω, 0 ≤ kp n ω := fun n ω => Real.sqrt_nonneg _
  have hab : BigOP P (fun n ω => (2 * kp n ω + δ n ω) * δ n ω) := by
    have : (fun n ω => (2 * kp n ω + δ n ω) * δ n ω) = ((kp + kp) + δ) * δ := by
      funext n ω; simp only [Pi.add_apply, Pi.mul_apply]; ring
    rw [this]; exact ((hkpO.add hkpO).add hδO).mul hδO
  refine ⟨⟨fun n ω => kp n ω + δ n ω, hkpO.add hδO, fun n ω => ?_⟩,
    ⟨fun n ω => (2 * kp n ω + δ n ω) * δ n ω, hab, fun n ω => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (E n).m with hm | hm
    · exact hempty _ (add_nonneg (hkp0 n ω) (hδ0 n ω)) (Or.inl hm)
    rcases Nat.eq_zero_or_pos (E n).T with hT | hT
    · exact hempty _ (add_nonneg (hkp0 n ω) (hδ0 n ω)) (Or.inr hT)
    have hb := (F n).Kfb_opBound (E n) (z n ω) ω (hF n).U_orth (fun t => (hF n).perp t ω)
      ((hF n).z_pos ω) (hlb n ω) (hgb n ω) ((F n).Kperp_opBound (E n) (z n ω) ω)
    show OpBound _ (kp n ω + δ n ω)
    rw [hδeq n ω hm hT]
    exact hb
  · rcases Nat.eq_zero_or_pos (E n).m with hm | hm
    · have h0 : (1 / ((E n).m : ℝ)) = 0 := by simp [hm]
      rw [FeedbackFrame.Aperp, h0, zero_smul, zero_smul, sub_zero]
      exact OpBound.zero (div_nonneg (mul_nonneg (by linarith [hkp0 n ω, hδ0 n ω]) (hδ0 n ω))
        (Nat.cast_nonneg _))
    rcases Nat.eq_zero_or_pos (E n).T with hT | hT
    · exact hempty _ (div_nonneg (mul_nonneg (by linarith [hkp0 n ω, hδ0 n ω]) (hδ0 n ω))
        (Nat.cast_nonneg _)) (Or.inl hT)
    have hb := (F n).A_sub_Aperp_opBound (E n) (z n ω) ω (hF n).U_orth (fun t => (hF n).perp t ω)
      ((hF n).z_pos ω) (hlb n ω) (hgb n ω) ((F n).Kperp_opBound (E n) (z n ω) ω)
    show OpBound _ ((2 * kp n ω + δ n ω) * δ n ω / (E n).m)
    rw [hδeq n ω hm hT]
    exact hb


/-! ## Measurability of `χ + γ_H` and `ϱ + γ_A` -/

section MeasExports

variable {P : Measure Ω} {E : Experiment Ω} {Pd J : ℕ} {F : FeedbackFrame Ω Pd J}
  {z C : Ω → ℝ} {sigLow : ℝ}

private lemma measurable_vnorm_of {a : ℕ} {v : Ω → Fin a → ℝ}
    (hv : ∀ i, Measurable (fun ω => v ω i)) : Measurable (fun ω => vnorm (v ω)) := by
  simp only [vnorm, dotProduct]
  exact (Finset.measurable_sum _ fun i _ => (hv i).mul (hv i)).sqrt

private lemma meas_Lam (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM mΩ (fun ω => F.Lam E ω) := by
  intro s i
  have e : (fun ω => F.Lam E ω s i) = fun ω => F.LamH E ω s i + (F.thTr E i *ᵥ E.epsV ω) s :=
    funext fun ω => Lam_apply E F ω s i
  rw [e]
  exact ((meas_LamH h s i).mono h.innov.H_le le_rfl).add
    (MeasM.mulVec_apply (MeasM.const _) (fun s => h.innov.eps_meas _) s)

private lemma meas_LamO (h : LowRankFrameHyp P E F z C sigLow) :
    MeasM mΩ (fun ω => F.LamO E ω) := by
  intro t i
  have e : (fun ω => F.LamO E ω t i) = fun ω => F.LamHO E ω t i
      + (F.thO E i *ᵥ E.epsV ω) t
      + (F.thOO E i *ᵥ fun u : Fin E.m => E.eps (E.T + u + 1) ω) t :=
    funext fun ω => LamO_apply E F ω t i
  rw [e]
  exact (((meas_LamHO h t i).mono h.innov.H_le le_rfl).add
    (MeasM.mulVec_apply (MeasM.const _) (fun s => h.innov.eps_meas _) t)).add
    (MeasM.mulVec_apply (MeasM.const _) (fun s => h.innov.eps_meas _) t)

/-- `ω ↦ ‖χ + γ_H‖` is measurable. -/
theorem LowRankFrameHyp.measurable_chi_add_gammaH (h : LowRankFrameHyp P E F z C sigLow) :
    Measurable (fun ω => vnorm (F.chi E (z ω) ω + F.gammaH E (z ω) ω)) := by
  have hH := (meas_Hperp h).mono h.innov.H_le
  have hM : MeasM mΩ (fun ω => (F.Lam E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) :=
    (meas_Lam h).transpose.mul ((MeasM.const 1).sub hH)
  have he : ∀ s : Fin E.T, Measurable (fun ω => E.epsV ω s) := fun s => h.innov.eps_meas _
  refine measurable_vnorm_of fun i => ?_
  have e : (fun ω => (F.chi E (z ω) ω + F.gammaH E (z ω) ω) i) = fun ω =>
      1 / (E.T : ℝ) * ((((F.Lam E ω)ᵀ * (1 - F.Hperp E (z ω) ω)) *ᵥ E.epsV ω) i)
        + 1 / (E.T : ℝ) * ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω
          * ∑ r ∈ Finset.univ.filter (s < ·), F.Hperp E (z ω) ω r s * F.Θ ((r : ℕ) - s - 1) i := by
    funext ω
    simp only [Pi.add_apply, FeedbackFrame.chi, FeedbackFrame.gammaH, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rfl
  rw [e]
  have hsum : Measurable (fun ω => ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω
      * ∑ r ∈ Finset.univ.filter (s < ·), F.Hperp E (z ω) ω r s * F.Θ ((r : ℕ) - s - 1) i) :=
    Finset.measurable_sum _ fun s _ =>
      ((h.innov.sig2_meas _).mono (innov_G_le h.innov _) le_rfl).mul
        (Finset.measurable_sum _ fun r _ => (hH r s).mul measurable_const)
  exact (measurable_const.mul (MeasM.mulVec_apply (v := fun ω => E.epsV ω) hM he i)).add
    (measurable_const.mul hsum)

/-- `ω ↦ ‖ϱ + γ_A‖` is measurable. -/
theorem LowRankFrameHyp.measurable_rho_add_gammaA (h : LowRankFrameHyp P E F z C sigLow) :
    Measurable (fun ω => vnorm (F.rho E (z ω) ω + F.gammaA E (z ω) ω)) := by
  have hK := (meas_Kperp h).mono h.innov.H_le
  have hA := (meas_Aperp h).mono h.innov.H_le
  have hG : MeasM mΩ (fun ω => F.Gmat E (z ω) ω) := (meas_LamO h).sub (hK.mul (meas_Lam h))
  have hM : MeasM mΩ (fun ω => (F.Gmat E (z ω) ω)ᵀ * F.Kperp E (z ω) ω) := hG.transpose.mul hK
  have he : ∀ s : Fin E.T, Measurable (fun ω => E.epsV ω s) := fun s => h.innov.eps_meas _
  refine measurable_vnorm_of fun i => ?_
  have e : (fun ω => (F.rho E (z ω) ω + F.gammaA E (z ω) ω) i) = fun ω =>
      1 / (E.m : ℝ) * ((((F.Gmat E (z ω) ω)ᵀ * F.Kperp E (z ω) ω) *ᵥ E.epsV ω) i)
        + ∑ s : Fin E.T, E.sig2 ((s : ℕ) + 1) ω
          * ∑ r ∈ Finset.univ.filter (s < ·), F.Aperp E (z ω) ω r s * F.Θ ((r : ℕ) - s - 1) i := by
    funext ω
    simp only [Pi.add_apply, FeedbackFrame.rho, FeedbackFrame.gammaA, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rfl
  rw [e]
  exact (measurable_const.mul (MeasM.mulVec_apply (v := fun ω => E.epsV ω) hM he i)).add
    (Finset.measurable_sum _ fun s _ =>
      ((h.innov.sig2_meas _).mono (innov_G_le h.innov _) le_rfl).mul
        (Finset.measurable_sum _ fun r _ => (hA r s).mul measurable_const))

/-- `A_⊥` is `𝓗_Z`-measurable. -/
theorem LowRankFrameHyp.Aperp_meas (h : LowRankFrameHyp P E F z C sigLow) (r s : Fin E.T) :
    Measurable[E.H] (fun ω => F.Aperp E (z ω) ω r s) := meas_Aperp h r s

end MeasExports

section MeasExports2

variable {P : Measure Ω} {E : Experiment Ω} {Pd J : ℕ} {F : FeedbackFrame Ω Pd J}
  {z C : Ω → ℝ} {sigLow : ℝ}

/-- `H_⊥` is `𝓗_Z`-measurable. -/
theorem LowRankFrameHyp.Hperp_meas (h : LowRankFrameHyp P E F z C sigLow) (r s : Fin E.T) :
    Measurable[E.H] (fun ω => F.Hperp E (z ω) ω r s) := meas_Hperp h r s

end MeasExports2

end LimitsToLearning
