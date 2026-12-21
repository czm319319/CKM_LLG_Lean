import LimitsToLearning.LowRankMoments
import LimitsToLearning.Feedback
import LimitsToLearning.GarchInference

/-!
# Theorem G.2: low-rank feedback

The forecast is ridge regression (12) on the signals of a lowrank design
(`LowRankDesign.sig`, (G.3)), with weights `K = Kfb` of the design's frame
`(D n).frame (E n)` at the penalty `z n ω`; `Ξ` is the feedback term (G.1) of these
weights (`FeedbackFrame.xiFb`, equal to `feedbackXi` of the kernel function by
`FeedbackFrame.feedbackXi_Kfb`). The hypotheses are `LowRankHyp` (FeedbackSetup.lean).

* `paper_thm_lowrank_feedback` (G.5), in the form `∃ Cb r` with `Cb = O_p(1)`,
  `r = o_p(1)` and `|Ξ − 2ψ_f'M_Λ⁻¹γ_A| ≤ Cb‖γ_H‖ + r` pointwise (no `BigOPScale` division).
* `paper_thm_lowrank_feedback_i`: `γ_H, γ_A = o_p(1)` gives `Ξ = o_p(1)` and the remaining
  hypotheses of Theorem G.1 with `𝒢^Z` in place of `𝓕^+` (`FeedbackThmHyps`), so that the
  conclusions of Theorem G.1 follow from its parts (i) and (ii).
* `paper_thm_lowrank_feedback_ii`: `f ≡ 0` gives
  `Ξ + 2γ_A'M⁻¹γ_H + γ_H'M⁻¹ΥM⁻¹γ_H = o_p(1)`.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The hypotheses of Theorem G.1, together with `q = O_p(1)`, for a sequence of experiments
`E n` with
forecast weights `K n` over the filtration `𝒢^Z` (`(E n).G`, `(E n).H = 𝓗_Z`) and `C₀ = C n`:
`m → ∞`; `AssFeedback` for every `n` (moment conditions and `f̂_t` `𝒢^Z_{T+t}`-measurable);
`C₀ = O_p(1)`; `q`, `a`, `B̂` and `ε'Aε` are `O_p(1)`. (`T → ∞` holds in every use.)
Part (i) of Theorems G.2 and G.3 concludes these, and the conclusions of Theorem G.1 then follow
"under its remaining hypotheses" from `paper_thm_feedback_identity`, `paper_thm_feedback_i` and
`paper_thm_feedback_ii`. -/
structure FeedbackThmHyps (P : Measure Ω) (E : ℕ → Experiment Ω)
    (K : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (C : ℕ → Ω → ℝ) (sigLow : ℝ) :
    Prop where
  m_tendsto : Tendsto (fun n => (E n).m) atTop atTop
  assF : ∀ n, AssFeedback P (E n) (E n).G (K n) (C n) sigLow
  C_bigOP : BigOP P C
  q : BigOP P (fun n ω => ((E n).sampleK (K n) ω).q)
  a : BigOP P (fun n ω => ((E n).sampleK (K n) ω).a)
  Bhat : BigOP P (fun n ω => ((E n).sampleK (K n) ω).Bhat)
  epsAeps : BigOP P (fun n ω =>
    quadForm ((E n).sampleK (K n) ω).A ((E n).sampleK (K n) ω).eIS)

/-! ## Private helpers: `O_p` calculus with eventual bounds -/

section FbHelpers

variable {P : Measure Ω}

private lemma littleOP_sqrt {X : ℕ → Ω → ℝ} (hX : LittleOP P X) :
    LittleOP P (fun n ω => Real.sqrt (X n ω)) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (ε ^ 2) (by positivity)) (fun _ => by simp) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, abs_of_nonneg (Real.sqrt_nonneg _)] at hω ⊢
  by_cases hx : 0 ≤ X n ω
  · have := pow_le_pow_left₀ hε.le hω 2
    rw [Real.sq_sqrt hx] at this
    exact this.trans (le_abs_self _)
  · rw [Real.sqrt_eq_zero'.2 (le_of_not_ge hx)] at hω
    exact absurd hω (not_le.2 hε)

end FbHelpers

/-! ## The frame-level core of (G.5) (Steps 3–5 of the proof of Theorem G.2) -/

section Core

variable {P : Measure Ω}

/-- `‖v‖² = ∑ v_i²` and `(∑_{s<T} f_s²)² ≤ T ∑ f_s⁴`. -/
theorem sq_sum_sq_le {T : ℕ} (f : Fin T → ℝ) :
    (∑ s, f s ^ 2) ^ 2 ≤ T * ∑ s, f s ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun s => f s ^ 2)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at h
  calc (∑ s, f s ^ 2) ^ 2 ≤ T * ∑ s, (f s ^ 2) ^ 2 := h
    _ = T * ∑ s, f s ^ 4 := by congr 1; exact Finset.sum_congr rfl fun s _ => by ring

/-- `a² ≤ √(∑ a_s⁴)` for each term. -/
private lemma sq_le_sqrt_sum_pow4 {T : ℕ} (f : Fin T → ℝ) (s : Fin T) :
    f s ^ 2 ≤ Real.sqrt (∑ r, f r ^ 4) := by
  rw [← Real.sqrt_sq (sq_nonneg (f s))]
  refine Real.sqrt_le_sqrt ?_
  rw [← pow_mul]
  exact Finset.single_le_sum (f := fun r => f r ^ (2 * 2))
    (fun r _ => by rw [pow_mul]; positivity)
    (Finset.mem_univ s)

end Core

section Core2

variable {P : Measure Ω}

theorem measurable_vnorm_epsV_sq {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHetInnov P E C sigLow) {q : ℕ} (B : Matrix (Fin q) (Fin E.T) ℝ) :
    Measurable (fun ω => vnorm (B *ᵥ E.epsV ω) ^ 2) := by
  simp only [vnorm_sq, dotProduct, Matrix.mulVec, Experiment.epsV]
  exact Finset.measurable_sum _ fun i _ =>
    (Finset.measurable_sum _ fun s _ => measurable_const.mul (h.eps_meas _)).mul
      (Finset.measurable_sum _ fun s _ => measurable_const.mul (h.eps_meas _))

theorem frob_one_sq (T : ℕ) : frob (1 : Matrix (Fin T) (Fin T) ℝ) ^ 2 = T := by
  rw [frob_sq]
  simp [Matrix.one_apply]

/-- `‖ε‖²/T = O_p(1)`. -/
theorem bigOP_eps_sq [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hi : ∀ n, AssHetInnov P (E n) (C n) sigLow) (hC : BigOP P C) :
    BigOP P (fun n ω => vnorm ((E n).epsV ω) ^ 2 / (E n).T) := by
  refine BigOP.of_condLE (fun n => (hi n).H_le) (fun n => ?_)
    (fun n ω => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (U := fun n ω => √(C n ω))
    (fun n => (hi n).C_meas.sqrt) (fun n => ?_) hC.sqrt
  · have := measurable_vnorm_epsV_sq (hi n) (1 : Matrix (Fin (E n).T) (Fin (E n).T) ℝ)
    simp only [Matrix.one_mulVec] at this
    exact this.div_const _
  · have c := condLE_mulVec_epsV (hi n) (fun _ => (1 : Matrix (Fin (E n).T) (Fin (E n).T) ℝ))
      (fun _ _ => measurable_const)
    have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).T : ℝ)) (hi n).H_le c
      (measurable_vnorm_epsV_sq (hi n) _) (((hi n).C_meas.mono (hi n).H_le le_rfl).sqrt.mul
        measurable_const) measurable_const (fun _ => by positivity)
    refine c'.mono (fun ω => le_of_eq ?_) (fun ω => ?_)
    · simp only [Matrix.one_mulVec]; ring
    · rw [frob_one_sq]
      rcases Nat.eq_zero_or_pos (E n).T with h0 | h0
      · simp [h0]
      · have : ((E n).T : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
        exact le_of_eq (by field_simp)

/-- `∑_s ε⁴_{s+1}/T = O_p(1)`. -/
private lemma bigOP_eps4 [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hi : ∀ n, AssHetInnov P (E n) (C n) sigLow) (hC : BigOP P C) :
    BigOP P (fun n ω => (∑ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω ^ 4) / (E n).T) := by
  have hCm : ∀ n, Measurable (C n) := fun n => (hi n).C_meas.mono (hi n).H_le le_rfl
  refine BigOP.of_condLE (fun n => (hi n).H_le) (fun n => ?_)
    (fun n ω => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
    (U := fun n ω => max (C n ω) 0) (fun n => (hi n).C_meas.max measurable_const) (fun n => ?_)
    (BigOP.of_abs_le_ev hC (Eventually.of_forall fun n ω => by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)))
  · exact (Finset.measurable_sum _ fun s _ => ((hi n).eps_meas _).pow_const 4).div_const _
  · have c := CondLE.finset_sum (Finset.univ : Finset (Fin (E n).T))
      (fun s _ => ((hi n).fourth s).mono (fun _ => le_rfl) (fun ω => le_max_left (C n ω) 0))
      (fun s _ => ((hi n).eps_meas _).pow_const 4) (fun s _ => (hCm n).max measurable_const)
      (fun s _ ω => by positivity) (fun s _ ω => le_max_right _ _)
    have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).T : ℝ)) (hi n).H_le c
      (Finset.measurable_sum _ fun s _ => ((hi n).eps_meas _).pow_const 4)
      (Finset.measurable_sum _ fun s _ => (hCm n).max measurable_const) measurable_const
      (fun _ => by positivity)
    refine c'.mono (fun ω => le_of_eq (by ring)) (fun ω => ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (E n).T with h0 | h0
    · simp [h0]
    · have : ((E n).T : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      exact le_of_eq (by field_simp)

end Core2

section Core3

variable {P : Measure Ω}

omit mΩ in
theorem lhat_eq (E : Experiment Ω) (Kf : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.sampleK Kf ω).Lhat = 1 / (E.m : ℝ) * frob (Kf ω) ^ 2 := by
  simp only [Sample.Lhat, Sample.A, Experiment.sampleK, Matrix.trace_smul, smul_eq_mul,
    frob_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [sq]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum]

omit mΩ in
theorem measurable_frob_sq_H {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : ∀ i j, Measurable[m] (fun ω => A ω i j)) :
    Measurable[m] (fun ω => frob (A ω) ^ 2) := by
  simp only [frob_sq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hA i j).pow_const 2

/-- `‖f‖²/T ≤ (∑f⁴/T)^{1/2}`. -/
theorem vnorm_sq_div_le {T : ℕ} (f : Fin T → ℝ) :
    vnorm f ^ 2 / T ≤ Real.sqrt ((∑ s, f s ^ 4) / T) := by
  have hv : vnorm f ^ 2 = ∑ s, f s ^ 2 := by rw [vnorm_sq]; simp only [dotProduct, sq]
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · subst h0; simp
  · have hT : (0 : ℝ) < T := by exact_mod_cast h0
    rw [hv]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hT]
    calc (∑ s, f s ^ 2) ^ 2 * T ≤ (T * ∑ s, f s ^ 4) * T :=
          mul_le_mul_of_nonneg_right (sq_sum_sq_le f) hT.le
      _ = (∑ s, f s ^ 4) * T ^ 2 := by ring

end Core3

section Core3b

private lemma frob_smul_sq {a b : ℕ} (c : ℝ) (M : Matrix (Fin a) (Fin b) ℝ) :
    frob (c • M) ^ 2 = c ^ 2 * frob M ^ 2 := by
  simp only [frob_sq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem frob_mul_sq_le {a b c : ℕ} {X : Matrix (Fin a) (Fin b) ℝ} {k : ℝ} (hX : OpBound X k)
    (Y : Matrix (Fin b) (Fin c) ℝ) : frob (X * Y) ^ 2 ≤ k ^ 2 * frob Y ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (frob_mul_le_left hX Y) 2

end Core3b

section Core4

variable {P : Measure Ω}

private lemma trace_bound_alg (J d lam gG A z T m a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (_hA : 0 ≤ A) (hT : a ^ 2 = T) (hm : b ^ 2 = m) :
    J * d * (2 * lam * gG * Real.sqrt (m * A) / (z * m * T)
        + lam ^ 2 * gG ^ 2 / (z ^ 2 * m * T ^ 2))
      = J * (d / a) * (2 * (lam / a) * (gG / b) * Real.sqrt A * (1 / z)
        + (lam / a) ^ 2 * (gG / b) ^ 2 * (1 / z) ^ 2 * (1 / a)) := by
  subst hT hm
  rw [Real.sqrt_mul (sq_nonneg b) A, Real.sqrt_sq hb.le]
  field_simp

private lemma div_sqrt_mul_div_sqrt (x y T : ℝ) (hT : 0 < T) :
    x / Real.sqrt T * (y / Real.sqrt T) = x * y / T := by
  rw [div_mul_div_comm, Real.mul_self_sqrt hT.le]

end Core4

section XiCore

variable {P : Measure Ω}

/-- Pointwise form of Steps 3 and 5 of the proof of Theorem G.2:
`|Ξ − 2ψ_f'M⁻¹γ_A| ≤ Cb‖γ_H‖ + r₀`, with `Cb` and the remainder `r₀` as displayed. -/
private lemma xi_pointwise {Pd J : ℕ} (F : FeedbackFrame Ω Pd J) (E : Experiment Ω) (z : ℝ)
    (ω : Ω) (hU : F.Uᵀ * F.U = 1)
    (hperp : ∀ t, (1 - F.U * F.Uᵀ) *ᵥ F.S t ω = (1 - F.U * F.Uᵀ) *ᵥ F.Z t ω) (hz : 0 < z) :
    |F.xiFb E z ω - 2 * (F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.gammaA E z ω))|
      ≤ 2 / z * (vnorm (F.rho E z ω) + frob (F.Gmat E z ω) ^ 2 / E.m / z
          * (vnorm (F.chi E z ω) + vnorm (F.psiF E z ω))
          + vnorm (F.gPerp E z ω) * frob (F.Gmat E z ω) / E.m) * vnorm (F.gammaH E z ω)
        + (|F.xiPerp E z ω|
          + 2 * (vnorm (F.psiF E z ω) * (1 / z * vnorm (F.rho E z ω + F.gammaA E z ω)))
          + 2 / z * (vnorm (F.rho E z ω) + frob (F.Gmat E z ω) ^ 2 / E.m / z
              * (vnorm (F.chi E z ω) + vnorm (F.psiF E z ω))
              + vnorm (F.gPerp E z ω) * frob (F.Gmat E z ω) / E.m)
            * vnorm (F.chi E z ω + F.gammaH E z ω)
          + 2 * |F.trDiff E z ω (fun s => E.f s ω * E.eps ((s : ℕ) + 1) ω)|
          + |F.trDiff E z ω (fun s => E.eps ((s : ℕ) + 1) ω ^ 2)|) := by
  have hG := opBound_frob (F.Gmat E z ω)
  have hΥ : OpBound (F.Ups E z ω) (frob (F.Gmat E z ω) ^ 2 / E.m) := by
    refine ((hG.transpose.mul hG).smul (1 / (E.m : ℝ))).mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity)]; ring
  have hx := F.xiFb_eq E z ω hU hperp hz
  have hR := F.abs_xiRem_le E z ω hz hΥ hG
  have hMi := F.Mlam_inv_opBound E z ω hz
  have hψ : |F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ (F.rho E z ω + F.gammaA E z ω))|
      ≤ vnorm (F.psiF E z ω) * (1 / z * vnorm (F.rho E z ω + F.gammaA E z ω)) :=
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hMi.2 _) (vnorm_nonneg _))
  have hχ : vnorm (F.chi E z ω) ≤ vnorm (F.chi E z ω + F.gammaH E z ω)
      + vnorm (F.gammaH E z ω) := by
    have h := vnorm_add_le (F.chi E z ω + F.gammaH E z ω) ((-1 : ℝ) • F.gammaH E z ω)
    rw [vnorm_smul, show (F.chi E z ω + F.gammaH E z ω) + (-1 : ℝ) • F.gammaH E z ω
      = F.chi E z ω by rw [neg_one_smul]; abel] at h
    simpa using h
  set Cb := 2 / z * (vnorm (F.rho E z ω) + frob (F.Gmat E z ω) ^ 2 / E.m / z
      * (vnorm (F.chi E z ω) + vnorm (F.psiF E z ω))
      + vnorm (F.gPerp E z ω) * frob (F.Gmat E z ω) / E.m) with hCbdef
  have hCb0 : 0 ≤ Cb := by
    have := vnorm_nonneg (F.rho E z ω); have := vnorm_nonneg (F.chi E z ω)
    have := vnorm_nonneg (F.psiF E z ω); have := vnorm_nonneg (F.gPerp E z ω)
    have := hG.1
    rw [hCbdef]; positivity
  have hRχ : Cb * vnorm (F.chi E z ω) ≤ Cb * vnorm (F.chi E z ω + F.gammaH E z ω)
      + Cb * vnorm (F.gammaH E z ω) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hχ hCb0
  have e : F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ (F.rho E z ω + F.gammaA E z ω))
      = F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.rho E z ω)
        + F.psiF E z ω ⬝ᵥ ((F.Mlam E z ω)⁻¹ *ᵥ F.gammaA E z ω) := by
    rw [Matrix.mulVec_add, dotProduct_add]
  rw [hx, abs_le]
  have a1 := abs_le.mp hR
  have a2 := abs_le.mp hψ
  constructor <;>
  linarith [le_abs_self (F.xiPerp E z ω), neg_abs_le (F.xiPerp E z ω),
    le_abs_self (F.trDiff E z ω (fun s => E.f s ω * E.eps ((s : ℕ) + 1) ω)),
    neg_abs_le (F.trDiff E z ω (fun s => E.f s ω * E.eps ((s : ℕ) + 1) ω)),
    le_abs_self (F.trDiff E z ω (fun s => E.eps ((s : ℕ) + 1) ω ^ 2)),
    neg_abs_le (F.trDiff E z ω (fun s => E.eps ((s : ℕ) + 1) ω ^ 2))]

end XiCore

section XiCore2

variable {P : Measure Ω}

/-- `B̂ = ‖g‖²/m`. -/
private lemma bhat_eq (E : Experiment Ω) {Pd J : ℕ} (F : FeedbackFrame Ω Pd J) (z : Ω → ℝ)
    (ω : Ω) : ((E.sampleK (fun ω' => F.Kperp E (z ω') ω') ω).Bhat)
      = vnorm (F.gPerp E (z ω) ω) ^ 2 / E.m := by
  rw [vnorm_sq]
  simp only [Sample.Bhat, avgO, Experiment.sampleK, Sample.fs, FeedbackFrame.gPerp, dotProduct,
    Pi.sub_apply, sq]

/-- The trace terms are `o_p(1)` (Step 3 of the proof of Theorem G.2). -/
private lemma trDiff_littleOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ} {E : ℕ → Experiment Ω}
    {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow)
    (hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m)
    (hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0))
    (Jb : ℝ) (hJ : ∀ n, ((Jd n : ℕ) : ℝ) ≤ Jb)
    (hz : BigOP P (fun n ω => 1 / z n ω))
    (hLs : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) / √((E n).T : ℝ)))
    (hGs : BigOP P (fun n ω => frob ((F n).Gmat (E n) (z n ω) ω) / √((E n).m : ℝ)))
    (hA : LittleOP P (fun n ω => opNorm ((F n).Aperp (E n) (z n ω) ω)))
    (d : (n : ℕ) → Ω → Fin (E n).T → ℝ) (dmax : ℕ → Ω → ℝ)
    (hd : ∀ n ω s, |d n ω s| ≤ dmax n ω)
    (hdO : BigOP P (fun n ω => dmax n ω / √((E n).T : ℝ))) :
    LittleOP P (fun n ω => |(F n).trDiff (E n) (z n ω) ω (d n ω)|) := by
  set Jp := max Jb 0
  have t1 := (littleOP_sqrt hA).mul_bigOP ((hLs.mul hGs).mul hz)
  have t2 := (LittleOP.of_tendsto_const (P := P) hTi).mul_bigOP
    (((hLs.mul hLs).mul (hGs.mul hGs)).mul (hz.mul hz))
  have hY := LittleOP.const_mul Jp (((t1.const_mul 2).add t2).mul_bigOP hdO)
  refine LittleOP.of_abs_le_ev hY ?_
  filter_upwards [hpos] with n hn ω
  obtain ⟨hT, hm⟩ := hn
  have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hm
  have hzp := (hF n).z_pos ω
  have hb := (F n).abs_trDiff_le (E n) (z n ω) ω (hF n).U_orth (fun t => (hF n).perp t ω) hzp
    (opBound_frob _) (opBound_frob _) ((F n).Kperp_opBound (E n) (z n ω) ω) (d n ω) (hd n ω)
  have hA0 := opNorm_nonneg ((F n).Aperp (E n) (z n ω) ω)
  rw [trace_bound_alg _ _ _ _ _ _ _ _ _ _ (Real.sqrt_pos.2 hT') (Real.sqrt_pos.2 hm') hzp hA0
    (Real.sq_sqrt hT'.le) (Real.sq_sqrt hm'.le)] at hb
  have hd0 : 0 ≤ dmax n ω := (abs_nonneg _).trans (hd n ω ⟨0, hT⟩)
  have hZ : 0 ≤ 2 * (frob ((F n).Lam (E n) ω) / √((E n).T : ℝ)
        * (frob ((F n).Gmat (E n) (z n ω) ω) / √((E n).m : ℝ))
        * Real.sqrt (opNorm ((F n).Aperp (E n) (z n ω) ω)) * (1 / z n ω))
      + (frob ((F n).Lam (E n) ω) / √((E n).T : ℝ)) ^ 2
        * (frob ((F n).Gmat (E n) (z n ω) ω) / √((E n).m : ℝ)) ^ 2 * (1 / z n ω) ^ 2
        * (1 / √((E n).T : ℝ)) := by
    have := Real.sqrt_nonneg ((E n).T : ℝ); have := Real.sqrt_nonneg ((E n).m : ℝ)
    have := Real.sqrt_nonneg (opNorm ((F n).Aperp (E n) (z n ω) ω))
    have := (opBound_frob ((F n).Lam (E n) ω)).1
    have := (opBound_frob ((F n).Gmat (E n) (z n ω) ω)).1
    positivity
  have hdT : 0 ≤ dmax n ω / √((E n).T : ℝ) := div_nonneg hd0 (Real.sqrt_nonneg _)
  have hJp : ((Jd n : ℕ) : ℝ) ≤ Jp := (hJ n).trans (le_max_left _ _)
  rw [abs_abs]
  refine hb.trans (le_trans ?_ (le_abs_self _))
  simp only [Pi.add_apply, Pi.mul_apply]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJp hdT) hZ).trans (le_of_eq ?_))
  · ring
  · ring

end XiCore2

section XiCore3

variable {P : Measure Ω}

/-- The frame-level core of (G.5) (Steps 3–5 of the proof of Theorem G.2). -/
private lemma xi_core [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ} {E : ℕ → Experiment Ω}
    {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow)
    (hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m)
    (hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0))
    (Jb : ℝ) (hJ : ∀ n, ((Jd n : ℕ) : ℝ) ≤ Jb)
    (hz : BigOP P (fun n ω => 1 / z n ω)) (hC : BigOP P C)
    (hLam : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) ^ 2 / (E n).T))
    (hGm : BigOP P (fun n ω => frob ((F n).Gmat (E n) (z n ω) ω) ^ 2 / (E n).m))
    (hA : LittleOP P (fun n ω => opNorm ((F n).Aperp (E n) (z n ω) ω)))
    (hq : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).q))
    (hL : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat))
    (hB : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Bhat))
    (hf4 : BigOP P (fun n ω => (∑ t : Fin (E n).T, (E n).f t ω ^ 4) / (E n).T))
    (hχ : LittleOP P (fun n ω =>
      vnorm ((F n).chi (E n) (z n ω) ω + (F n).gammaH (E n) (z n ω) ω)))
    (hρ : LittleOP P (fun n ω =>
      vnorm ((F n).rho (E n) (z n ω) ω + (F n).gammaA (E n) (z n ω) ω))) :
    ∃ Cb r : ℕ → Ω → ℝ, (∀ n ω, 0 ≤ Cb n ω) ∧ BigOP P Cb ∧ LittleOP P r ∧ ∀ n ω,
      |(F n).xiFb (E n) (z n ω) ω - 2 * ((F n).psiF (E n) (z n ω) ω
          ⬝ᵥ (((F n).Mlam (E n) (z n ω) ω)⁻¹ *ᵥ (F n).gammaA (E n) (z n ω) ω))|
        ≤ Cb n ω * vnorm ((F n).gammaH (E n) (z n ω) ω) + r n ω := by
  have hi := fun n => (hF n).innov
  -- square-root forms of the basic averages
  have hLs : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) / √((E n).T : ℝ)) :=
    BigOP.congr' hLam.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
  have hGs : BigOP P (fun n ω => frob ((F n).Gmat (E n) (z n ω) ω) / √((E n).m : ℝ)) :=
    BigOP.congr' hGm.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
  have hes : BigOP P (fun n ω => vnorm ((E n).epsV ω) / √((E n).T : ℝ)) :=
    BigOP.congr' (bigOP_eps_sq hi hC).sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (vnorm_nonneg _)]
  have hfs : BigOP P (fun n ω => vnorm ((E n).fV ω) / √((E n).T : ℝ)) := by
    refine BigOP.of_abs_le_ev hf4.sqrt.sqrt (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (vnorm_nonneg ((E n).fV ω)),
      ← Real.sqrt_div' _ (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (vnorm_sq_div_le _)
  have hke : BigOP P (fun n ω =>
      vnorm ((F n).Kperp (E n) (z n ω) ω *ᵥ (E n).epsV ω) / √((E n).m : ℝ)) := by
    have h2 : BigOP P (fun n ω =>
        vnorm ((F n).Kperp (E n) (z n ω) ω *ᵥ (E n).epsV ω) ^ 2 / (E n).m) := by
      refine BigOP.of_condLE (fun n => (hi n).H_le) (fun n => ?_)
        (fun n ω => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (U := fun n ω => √(C n ω) * (1 / ((E n).m : ℝ)
          * frob ((F n).Kperp (E n) (z n ω) ω) ^ 2))
        (fun n => (hi n).C_meas.sqrt.mul (measurable_const.mul
          (measurable_frob_sq_H (hF n).Kperp_meas))) (fun n => ?_)
        (BigOP.congr' (hC.sqrt.mul hL) fun n ω => by
          simp only [Pi.mul_apply]; rw [lhat_eq])
      · simp only [vnorm_sq, dotProduct, Matrix.mulVec, Experiment.epsV]
        exact Measurable.div_const (Finset.measurable_sum _ fun i _ =>
          (Finset.measurable_sum _ fun s _ =>
            (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _)).mul
          (Finset.measurable_sum _ fun s _ =>
            (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _))) _
      · have c := condLE_mulVec_epsV (hi n) (fun ω => (F n).Kperp (E n) (z n ω) ω)
          (hF n).Kperp_meas
        have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).m : ℝ)) (hi n).H_le c
          (by
            simp only [vnorm_sq, dotProduct, Matrix.mulVec, Experiment.epsV]
            exact Finset.measurable_sum _ fun i _ =>
              (Finset.measurable_sum _ fun s _ =>
                (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _)).mul
              (Finset.measurable_sum _ fun s _ =>
                (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _)))
          (((hi n).C_meas.mono (hi n).H_le le_rfl).sqrt.mul
            ((measurable_frob_sq_H (hF n).Kperp_meas).mono (hi n).H_le le_rfl))
          measurable_const (fun _ => by positivity)
        exact c'.mono (fun ω => le_of_eq (by ring)) (fun ω => le_of_eq (by ring))
    exact BigOP.congr' h2.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (vnorm_nonneg _)]
  have hgp : BigOP P (fun n ω => vnorm ((F n).gPerp (E n) (z n ω) ω) / √((E n).m : ℝ)) :=
    BigOP.congr' hB.sqrt fun n ω => by
      rw [bhat_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (vnorm_nonneg _)]
  -- the norms `‖ψ_f‖`, `‖χ‖`, `‖ϱ‖`
  have hψ : BigOP P (fun n ω => vnorm ((F n).psiF (E n) (z n ω) ω)) := by
    refine BigOP.of_abs_le_ev (hLs.mul hfs) ?_
    filter_upwards [hpos] with n hn ω
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
    have h := (F n).psiF_vnorm_le (E n) (z n ω) ω ((hF n).z_pos ω) (opBound_frob _)
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (vnorm_nonneg _), div_sqrt_mul_div_sqrt _ _ _ hT']
    exact h.trans (le_abs_self _)
  have hχn : BigOP P (fun n ω => vnorm ((F n).chi (E n) (z n ω) ω)) := by
    refine BigOP.of_abs_le_ev (hLs.mul hes) ?_
    filter_upwards [hpos] with n hn ω
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
    have h := (F n).chi_vnorm_le (E n) (z n ω) ω ((hF n).z_pos ω) (opBound_frob _)
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (vnorm_nonneg _), div_sqrt_mul_div_sqrt _ _ _ hT']
    exact h.trans (le_abs_self _)
  have hρn : BigOP P (fun n ω => vnorm ((F n).rho (E n) (z n ω) ω)) := by
    refine BigOP.of_abs_le_ev (hGs.mul hke) ?_
    filter_upwards [hpos] with n hn ω
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hn.2
    have h := (F n).rho_vnorm_le (E n) (z n ω) ω (opBound_frob _)
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (vnorm_nonneg _), div_sqrt_mul_div_sqrt _ _ _ hm']
    exact h.trans (le_abs_self _)
  -- the constant `Cb` of `|R| ≤ Cb‖χ‖`
  have hCbO : BigOP P (fun n ω => 2 / z n ω * (vnorm ((F n).rho (E n) (z n ω) ω)
      + frob ((F n).Gmat (E n) (z n ω) ω) ^ 2 / (E n).m / z n ω
        * (vnorm ((F n).chi (E n) (z n ω) ω) + vnorm ((F n).psiF (E n) (z n ω) ω))
      + vnorm ((F n).gPerp (E n) (z n ω) ω) * frob ((F n).Gmat (E n) (z n ω) ω) / (E n).m)) := by
    have hY := (BigOP.const_mul 2 hz).mul ((hρn.add (((hGs.mul hGs).mul hz).mul
      (hχn.add hψ))).add (hgp.mul hGs))
    refine BigOP.of_abs_le_ev hY ?_
    filter_upwards [hpos] with n hn ω
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hn.2
    refine le_of_eq (congrArg _ ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [div_sqrt_mul_div_sqrt _ _ _ hm', div_sqrt_mul_div_sqrt _ _ _ hm']
    ring
  -- the trace terms
  have hT1 := trDiff_littleOP hF hpos hTi Jb hJ hz hLs hGs hA
    (fun n ω s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω)
    (fun n ω => Real.sqrt (∑ t : Fin (E n).T, (E n).f t ω ^ 4)
      + Real.sqrt (∑ t : Fin (E n).T, (E n).eps ((t : ℕ) + 1) ω ^ 4))
    (fun n ω s => by
      have h1 := sq_le_sqrt_sum_pow4 (fun t : Fin (E n).T => (E n).f t ω) s
      have h2 := sq_le_sqrt_sum_pow4 (fun t : Fin (E n).T => (E n).eps ((t : ℕ) + 1) ω) s
      rw [abs_mul]
      nlinarith [abs_nonneg ((E n).f s ω), abs_nonneg ((E n).eps ((s : ℕ) + 1) ω),
        sq_abs ((E n).f s ω), sq_abs ((E n).eps ((s : ℕ) + 1) ω),
        sq_nonneg (|(E n).f s ω| - |(E n).eps ((s : ℕ) + 1) ω|)])
    (BigOP.of_abs_le_ev (hf4.sqrt.add (bigOP_eps4 hi hC).sqrt) (by
      filter_upwards [hpos] with n hn ω
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
      refine le_of_eq (congrArg _ ?_)
      simp only [Pi.add_apply]
      rw [Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_div' _ (Nat.cast_nonneg _), add_div]))
  have hT2 := trDiff_littleOP hF hpos hTi Jb hJ hz hLs hGs hA
    (fun n ω s => (E n).eps ((s : ℕ) + 1) ω ^ 2)
    (fun n ω => Real.sqrt (∑ t : Fin (E n).T, (E n).eps ((t : ℕ) + 1) ω ^ 4))
    (fun n ω s => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sqrt_sum_pow4 (fun t : Fin (E n).T => (E n).eps ((t : ℕ) + 1) ω) s)
    (BigOP.congr' (bigOP_eps4 hi hC).sqrt fun n ω => by
      rw [Real.sqrt_div' _ (Nat.cast_nonneg _)])
  have hXp := (lowrank_xiPerp_littleOP hF hC hA hq hL hB).of_abs_le
    (Y := fun n ω => (F n).xiPerp (E n) (z n ω) ω)
    (X := fun n ω => |(F n).xiPerp (E n) (z n ω) ω|) fun n ω => le_of_eq (abs_abs _)
  have hr := ((((hXp.add ((hρ.mul_bigOP (hψ.mul hz)).const_mul 2)).add
    (hχ.mul_bigOP hCbO)).add (hT1.const_mul 2)).add hT2)
  have hpt := fun n ω => xi_pointwise (F n) (E n) (z n ω) ω (hF n).U_orth
    (fun t => (hF n).perp t ω) ((hF n).z_pos ω)
  refine ⟨_, _, ?_, hCbO, ?_, hpt⟩
  · intro n ω
    have := (hF n).z_pos ω
    have := vnorm_nonneg ((F n).rho (E n) (z n ω) ω)
    have := vnorm_nonneg ((F n).chi (E n) (z n ω) ω)
    have := vnorm_nonneg ((F n).psiF (E n) (z n ω) ω)
    have := vnorm_nonneg ((F n).gPerp (E n) (z n ω) ω)
    have := (opBound_frob ((F n).Gmat (E n) (z n ω) ω)).1
    positivity
  · refine LittleOP.of_abs_le_ev hr (Eventually.of_forall fun n ω => le_of_eq (congrArg _ ?_))
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

end XiCore3

/-! ## Private helpers: the frame of a lowrank design -/

namespace LowRankDesign

variable {Pd J : ℕ} (D : LowRankDesign Ω Pd J) (E : Experiment Ω)

omit mΩ in
theorem frame_perp (hU : D.Uᵀ * D.U = 1) (t : ℕ) (ω : Ω) :
    (1 - (D.frame E).U * (D.frame E).Uᵀ) *ᵥ (D.frame E).S t ω
      = (1 - (D.frame E).U * (D.frame E).Uᵀ) *ᵥ (D.frame E).Z t ω := by
  show (1 - D.U * D.Uᵀ) *ᵥ D.sig E t ω = (1 - D.U * D.Uᵀ) *ᵥ D.Z t ω
  rw [sig, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, hU, Matrix.mul_one, sub_self, Matrix.zero_mulVec, add_zero]

omit mΩ in
theorem frame_coordH (hU : D.Uᵀ * D.U = 1) (t : ℕ) (ω : Ω) :
    (D.frame E).coordH E t ω = D.Uᵀ *ᵥ D.Z t ω + D.c t ω
      + ∑ j ∈ Finset.range t, E.f (t - j - 1) ω • D.Θ j := by
  show D.Uᵀ *ᵥ D.sig E t ω - ∑ j ∈ Finset.range t, E.eps (t - j) ω • D.Θ j = _
  rw [sig, Matrix.mulVec_add, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  simp only [add_smul, Finset.sum_add_distrib]
  abel

end LowRankDesign

section Lowrank1

variable {P : Measure Ω}

/-- The frame of a lowrank design satisfies `LowRankFrameHyp`. -/
theorem frameHyp {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ} {J : ℕ}
    {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hL : LowRankHyp P E D z C sigLow) (n : ℕ) :
    LowRankFrameHyp P (E n) ((D n).frame (E n)) (z n) (C n) sigLow where
  innov := hL.innov n
  Z_meas := hL.Z_meas n
  coordH_meas := fun t i => by
    have e : (fun ω => ((D n).frame (E n)).coordH (E n) t ω i) = fun ω =>
        (∑ k, (D n).U k i * (D n).Z t ω k) + (D n).c t ω i
          + ∑ j ∈ Finset.range t, (E n).f (t - j - 1) ω * (D n).Θ j i := by
      funext ω
      rw [LowRankDesign.frame_coordH _ _ (hL.U_orth n)]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply]
    rw [e]
    exact ((Finset.measurable_sum _ fun k _ => measurable_const.mul (hL.Z_meas n t k)).add
      (hL.c_meas n t i)).add (Finset.measurable_sum _ fun j _ =>
        ((hL.innov n).f_meas _).mul measurable_const)
  z_meas := hL.z_meas n
  z_pos := hL.z_pos n
  U_orth := hL.U_orth n
  perp := fun t ω => LowRankDesign.frame_perp _ _ (hL.U_orth n) t ω

/-- Bounds from `∑_j (1 + j)‖Θ_j‖ < ∞` (lowrank design): with `θ̄ = ∑_j ‖Θ_j‖` and
`θ̄₁ = ∑_j (1 + j)‖Θ_j‖`. -/
theorem theta_facts {J : ℕ} (Θ : ℕ → Fin J → ℝ)
    (hs : Summable (fun j : ℕ => (1 + (j : ℝ)) * vnorm (Θ j))) :
    ∃ θb θb1 : ℝ, 0 ≤ θb ∧ 0 ≤ θb1 ∧ (∀ N i, ∑ k ∈ Finset.range N, |Θ k i| ≤ θb)
      ∧ (∀ N, ∑ k ∈ Finset.range N, vnorm (Θ k) ^ 2 ≤ θb ^ 2)
      ∧ (∀ N, ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * vnorm (Θ k) ^ 2 ≤ θb1 * θb)
      ∧ (∀ N, ∑ k ∈ Finset.range N, vnorm (Θ k) ≤ θb) := by
  have hs1 : Summable (fun j : ℕ => vnorm (Θ j)) :=
    Summable.of_nonneg_of_le (fun j => vnorm_nonneg _)
      (fun j => le_mul_of_one_le_left (vnorm_nonneg _) (by linarith [(j : ℕ).cast_nonneg (α := ℝ)]))
      hs
  have hfin : ∀ N, ∑ k ∈ Finset.range N, vnorm (Θ k) ≤ ∑' j, vnorm (Θ j) := fun N =>
    hs1.sum_le_tsum _ (fun j _ => vnorm_nonneg _)
  have hfin1 : ∀ N, ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * vnorm (Θ k)
      ≤ ∑' j : ℕ, (1 + (j : ℝ)) * vnorm (Θ j) := fun N =>
    hs.sum_le_tsum _ (fun j _ => mul_nonneg (by positivity) (vnorm_nonneg _))
  have hone : ∀ k, vnorm (Θ k) ≤ ∑' j, vnorm (Θ j) := fun k =>
    (Finset.single_le_sum (f := fun j => vnorm (Θ j)) (fun j _ => vnorm_nonneg _)
      (Finset.self_mem_range_succ k)).trans (hfin (k + 1))
  set θb := ∑' j, vnorm (Θ j)
  have hθb : 0 ≤ θb := tsum_nonneg fun j => vnorm_nonneg _
  refine ⟨θb, ∑' j : ℕ, (1 + (j : ℝ)) * vnorm (Θ j), hθb,
    tsum_nonneg fun j => mul_nonneg (by positivity) (vnorm_nonneg _), fun N i => ?_,
    fun N => ?_, fun N => ?_, hfin⟩
  · exact (Finset.sum_le_sum fun k _ => abs_apply_le_vnorm (Θ k) i).trans (hfin N)
  · calc ∑ k ∈ Finset.range N, vnorm (Θ k) ^ 2
        ≤ ∑ k ∈ Finset.range N, θb * vnorm (Θ k) := Finset.sum_le_sum fun k _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hone k) (vnorm_nonneg _)
      _ = θb * ∑ k ∈ Finset.range N, vnorm (Θ k) := by rw [Finset.mul_sum]
      _ ≤ θb * θb := mul_le_mul_of_nonneg_left (hfin N) hθb
      _ = θb ^ 2 := by ring
  · calc ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * vnorm (Θ k) ^ 2
        ≤ ∑ k ∈ Finset.range N, (1 + (k : ℝ)) * vnorm (Θ k) * θb :=
          Finset.sum_le_sum fun k _ => by
            rw [sq, ← mul_assoc, add_comm ((k : ℝ)) 1]
            exact mul_le_mul_of_nonneg_left (hone k)
              (mul_nonneg (by positivity) (vnorm_nonneg _))
      _ = (∑ k ∈ Finset.range N, (1 + (k : ℝ)) * vnorm (Θ k)) * θb := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfin1 N) hθb

end Lowrank1

section Lowrank2

variable {P : Measure Ω}

omit mΩ in
theorem conv_f_apply (E : Experiment Ω) {J : ℕ} (Θ : ℕ → Fin J → ℝ) (t : ℕ)
    (i : Fin J) (ω : Ω) : (∑ j ∈ Finset.range t, E.f (t - j - 1) ω • Θ j) i
      = ∑ u ∈ Finset.range t, Θ (t - 1 - u) i * E.f u ω := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.1 hu
  rw [show t - (t - 1 - u) - 1 = u by omega]
  ring

omit mΩ in
/-- `Λ^𝓗_s = U'Z_s + c_s + (𝚯f)_s` (lowrank design, training rows). -/
theorem LamH_design {Pd J : ℕ} (D : LowRankDesign Ω Pd J) (E : Experiment Ω)
    (hU : D.Uᵀ * D.U = 1) (ω : Ω) (s : Fin E.T) (i : Fin J) :
    (D.frame E).LamH E ω s i
      = (D.Uᵀ *ᵥ D.Z s ω) i + D.c s ω i + ((D.frame E).thTr E i *ᵥ E.fV ω) s := by
  show (D.frame E).coordH E s ω i = _
  rw [LowRankDesign.frame_coordH _ _ hU, Pi.add_apply, Pi.add_apply, conv_f_apply]
  have h := causalConv_mulVec_nat (fun k => D.Θ k i) 0 E.T E.T (fun n => E.f n ω) s
  rw [zero_add, min_eq_right s.isLt.le] at h
  rw [show ((D.frame E).thTr E i *ᵥ E.fV ω) s
    = ∑ u ∈ Finset.range s, D.Θ (s - 1 - u) i * E.f u ω from h]

omit mΩ in
/-- `Λ^𝓗_O` rows: `U'Z_{T+t} + c_{T+t} + (𝚯_O f)_t + (𝚯_OO f_O)_t`. -/
theorem LamHO_design {Pd J : ℕ} (D : LowRankDesign Ω Pd J) (E : Experiment Ω)
    (hU : D.Uᵀ * D.U = 1) (ω : Ω) (t : Fin E.m) (i : Fin J) :
    (D.frame E).LamHO E ω t i
      = (D.Uᵀ *ᵥ D.Z (E.T + t) ω) i + D.c (E.T + t) ω i + ((D.frame E).thO E i *ᵥ E.fV ω) t
        + ((D.frame E).thOO E i *ᵥ E.fOV ω) t := by
  show (D.frame E).coordH E (E.T + t) ω i = _
  rw [LowRankDesign.frame_coordH _ _ hU, Pi.add_apply, Pi.add_apply, conv_f_apply,
    Finset.sum_range_add]
  have h1 := causalConv_mulVec_nat (fun k => D.Θ k i) E.T E.m E.T (fun n => E.f n ω) t
  have h2 := causalConv_mulVec_nat (fun k => D.Θ k i) 0 E.m E.m (fun n => E.f (E.T + n) ω) t
  rw [min_eq_left (Nat.le_add_right _ _)] at h1
  rw [zero_add, min_eq_right t.isLt.le] at h2
  rw [show ((D.frame E).thO E i *ᵥ E.fV ω) t = _ from h1,
    show ((D.frame E).thOO E i *ᵥ E.fOV ω) t = _ from h2, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_range.1 hx
  rw [show E.T + (t : ℕ) - 1 - (E.T + x) = t - 1 - x by omega]

/-- `‖L‖_F² ≤ 3(∑‖a_s‖² + ∑‖b_s‖² + ∑_i‖v_i‖²)` for `L_si = a_s i + b_s i + v_i s`. -/
theorem frob_sq_le3 {a J : ℕ} (L : Matrix (Fin a) (Fin J) ℝ) (u w : Fin a → Fin J → ℝ)
    (v : Fin J → Fin a → ℝ) (hL : ∀ s i, L s i = u s i + w s i + v i s) :
    frob L ^ 2 ≤ 3 * ∑ s, vnorm (u s) ^ 2 + 3 * ∑ s, vnorm (w s) ^ 2
      + 3 * ∑ i, vnorm (v i) ^ 2 := by
  simp only [frob_sq, vnorm_sq_eq_sum, hL]
  rw [Finset.sum_comm (f := fun (i : Fin J) (s : Fin a) => v i s ^ 2), Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (u s i - w s i), sq_nonneg (u s i - v i s), sq_nonneg (w s i - v i s)]

theorem frob_sq_le4 {a J : ℕ} (L : Matrix (Fin a) (Fin J) ℝ) (u w : Fin a → Fin J → ℝ)
    (v x : Fin J → Fin a → ℝ) (hL : ∀ s i, L s i = u s i + w s i + v i s + x i s) :
    frob L ^ 2 ≤ 4 * ∑ s, vnorm (u s) ^ 2 + 4 * ∑ s, vnorm (w s) ^ 2
      + 4 * ∑ i, vnorm (v i) ^ 2 + 4 * ∑ i, vnorm (x i) ^ 2 := by
  simp only [frob_sq, vnorm_sq_eq_sum, hL]
  rw [Finset.sum_comm (f := fun (i : Fin J) (s : Fin a) => v i s ^ 2),
    Finset.sum_comm (f := fun (i : Fin J) (s : Fin a) => x i s ^ 2), Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (u s i - w s i), sq_nonneg (u s i - v i s), sq_nonneg (w s i - v i s),
      sq_nonneg (u s i - x i s), sq_nonneg (w s i - x i s), sq_nonneg (v i s - x i s)]

end Lowrank2

section LowrankInputs

variable {P : Measure Ω}

set_option maxHeartbeats 1000000 in
/-- The inputs of `xi_core` for the lowrank design (Steps 2 and 4 of the proof of
Theorem G.2). -/
private lemma lowrank_inputs [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {J : ℕ} {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hL : LowRankHyp P E D z C sigLow) :
    BigOP P (fun n ω => frob (((D n).frame (E n)).Lam (E n) ω) ^ 2 / (E n).T)
      ∧ BigOP P (fun n ω => frob (((D n).frame (E n)).Gmat (E n) (z n ω) ω) ^ 2 / (E n).m)
      ∧ LittleOP P (fun n ω => vnorm (((D n).frame (E n)).chi (E n) (z n ω) ω
          + ((D n).frame (E n)).gammaH (E n) (z n ω) ω))
      ∧ LittleOP P (fun n ω => vnorm (((D n).frame (E n)).rho (E n) (z n ω) ω
          + ((D n).frame (E n)).gammaA (E n) (z n ω) ω)) := by
  have hF := frameHyp hL
  have hi := hL.innov
  obtain ⟨c, hc0, hc⟩ := hL.ratio
  have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hc, hL.T_tendsto.eventually_gt_atTop 0] with n hn hT
    refine ⟨hT, ?_⟩
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
    exact_mod_cast (div_pos_iff_of_pos_right hT').1 (lt_of_lt_of_le hc0 hn)
  have hTr : Tendsto (fun n => ((E n).T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL.T_tendsto
  have hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hTr)
  have hTi' : Tendsto (fun n => 1 / ((E n).T : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hTr
  have hmi : Tendsto (fun n => 1 / ((E n).m : ℝ)) atTop (𝓝 0) := by
    have hmr : Tendsto (fun n => ((E n).m : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hTr.const_mul_atTop hc0)
      filter_upwards [hc, hpos] with n hn hp
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hp.1
      rw [le_div_iff₀ hT'] at hn
      linarith
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hmr
  -- the responses
  obtain ⟨θb, θb1, hθb0, hθb10, hcoord, hsq, hlag, -⟩ := theta_facts ((D 0).Θ) hL.Θ_summable
  have hΘ : ∀ n k, (D n).Θ k = (D 0).Θ k := hL.Θ_fixed
  have hopTr : ∀ n i, OpBound (((D n).frame (E n)).thTr (E n) i) θb := fun n i =>
    (causalConv_opBound _ 0 (E n).T (E n).T).mono (by
      simp only [LowRankDesign.frame, hΘ n]; exact hcoord _ i)
  have hopO : ∀ n i, OpBound (((D n).frame (E n)).thO (E n) i) θb := fun n i =>
    (causalConv_opBound _ (E n).T (E n).m (E n).T).mono (by
      simp only [LowRankDesign.frame, hΘ n]; exact hcoord _ i)
  have hopOO : ∀ n i, OpBound (((D n).frame (E n)).thOO (E n) i) θb := fun n i =>
    (causalConv_opBound _ 0 (E n).m (E n).m).mono (by
      simp only [LowRankDesign.frame, hΘ n]; exact hcoord _ i)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  -- `∑ᵢ‖𝚯^{(i)}‖_F² ≤ Tθ̄²` etc.
  have hcol : ∀ n N, ∑ i : Fin J, ∑ k ∈ Finset.range N, ((D n).Θ k i) ^ 2 ≤ θb ^ 2 := by
    intro n N
    rw [Finset.sum_comm]
    simp only [hΘ n, ← vnorm_sq_eq_sum]
    exact hsq N
  have hcolLag : ∀ n N, ∑ i : Fin J, ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((D n).Θ k i) ^ 2
      ≤ θb1 * θb := by
    intro n N
    rw [Finset.sum_comm]
    simp only [hΘ n, ← Finset.mul_sum, ← vnorm_sq_eq_sum]
    exact hlag N
  set B := θb ^ 2 + θb1 * θb with hBdef
  have hθ : ∃ B' : ℝ, ∀ n, ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2 ≤ (E n).T * B'
      ∧ ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2 ≤ (E n).m * B'
      ∧ ∑ i, frob (((D n).frame (E n)).thOO (E n) i) ^ 2 ≤ (E n).m * B' := by
    refine ⟨B, fun n => ⟨?_, ?_, ?_⟩⟩
    · calc ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2
          ≤ ∑ i : Fin J, ((E n).T : ℝ) * ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 :=
            Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ 0 _ _
        _ = (E n).T * ∑ i : Fin J, ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (E n).T * B := mul_le_mul_of_nonneg_left ((hcol n _).trans (by
            rw [hBdef]; nlinarith [mul_nonneg hθb10 hθb0])) (Nat.cast_nonneg _)
    · rcases Nat.eq_zero_or_pos (E n).m with h0 | h0
      · have : IsEmpty (Fin (E n).m) := by rw [h0]; infer_instance
        simp [frob, h0]
      · have hm1 : (1 : ℝ) ≤ (E n).m := by exact_mod_cast h0
        calc ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2
            ≤ ∑ i : Fin J, ∑ k ∈ Finset.range ((E n).T + (E n).m),
                ((k : ℝ) + 1) * ((D n).Θ k i) ^ 2 :=
              Finset.sum_le_sum fun i _ => causalConv_frob_sq_le_lag _ _ _
          _ ≤ θb1 * θb := hcolLag n _
          _ ≤ 1 * B := by rw [hBdef]; nlinarith [sq_nonneg θb]
          _ ≤ (E n).m * B := mul_le_mul_of_nonneg_right hm1 (by positivity)
    · calc ∑ i, frob (((D n).frame (E n)).thOO (E n) i) ^ 2
          ≤ ∑ i : Fin J, ((E n).m : ℝ) * ∑ k ∈ Finset.range (0 + (E n).m), ((D n).Θ k i) ^ 2 :=
            Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ 0 _ _
        _ = (E n).m * ∑ i : Fin J, ∑ k ∈ Finset.range (0 + (E n).m), ((D n).Θ k i) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (E n).m * B := mul_le_mul_of_nonneg_left ((hcol n _).trans (by
            rw [hBdef]; nlinarith [mul_nonneg hθb10 hθb0])) (Nat.cast_nonneg _)
  -- `‖𝚯^{(i)} v‖ ≤ θ̄‖v‖` summed over `i`
  have hsumop : ∀ {a b : ℕ} (M : Fin J → Matrix (Fin a) (Fin b) ℝ), (∀ i, OpBound (M i) θb) →
      ∀ v, ∑ i, vnorm (M i *ᵥ v) ^ 2 ≤ J * θb ^ 2 * vnorm v ^ 2 := by
    intro a b M hM v
    calc ∑ i, vnorm (M i *ᵥ v) ^ 2 ≤ ∑ _i : Fin J, θb ^ 2 * vnorm v ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nonneg _) ((hM i).2 v) 2
      _ = J * θb ^ 2 * vnorm v ^ 2 := by simp [Finset.sum_const]; ring
  have hfT : BigOP P (fun n ω => vnorm ((E n).fV ω) ^ 2 / (E n).T) :=
    BigOP.of_abs_le_ev hL.f4.sqrt (Eventually.of_forall fun n ω => by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
      exact (vnorm_sq_div_le _).trans (le_abs_self _))
  have hLH : BigOP P (fun n ω => frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 / (E n).T) := by
    have hY := ((BigOP.const_mul 3 hL.UZ).add (BigOP.const_mul 3 hL.c2)).add
      (BigOP.const_mul (3 * J * θb ^ 2) hfT)
    refine BigOP.of_abs_le_ev hY (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    have h3 := frob_sq_le3 (((D n).frame (E n)).LamH (E n) ω)
      (fun s => (D n).Uᵀ *ᵥ (D n).Z s ω) (fun s => (D n).c s ω)
      (fun i => ((D n).frame (E n)).thTr (E n) i *ᵥ (E n).fV ω)
      (fun s i => LamH_design (D n) (E n) (hL.U_orth n) ω s i)
    have h4 := hsumop _ (hopTr n) ((E n).fV ω)
    calc frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 / (E n).T
        ≤ (3 * ∑ s : Fin (E n).T, vnorm ((D n).Uᵀ *ᵥ (D n).Z s ω) ^ 2
          + 3 * ∑ s : Fin (E n).T, vnorm ((D n).c s ω) ^ 2
          + 3 * (J * θb ^ 2 * vnorm ((E n).fV ω) ^ 2)) / (E n).T :=
          div_le_div_of_nonneg_right (h3.trans (by linarith)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hLHO : BigOP P (fun n ω => frob (((D n).frame (E n)).LamHO (E n) ω) ^ 2 / (E n).m) := by
    have hY := (((BigOP.const_mul 4 hL.UZO).add (BigOP.const_mul 4 hL.cO)).add
      (BigOP.const_mul (4 * J * θb ^ 2 / c) hfT)).add (BigOP.const_mul (4 * J * θb ^ 2) hL.a)
    refine BigOP.of_abs_le_ev hY ?_
    filter_upwards [hc, hpos] with n hn hp ω
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hp.1
    have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hp.2
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    have h4 := frob_sq_le4 (((D n).frame (E n)).LamHO (E n) ω)
      (fun t => (D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) (fun t => (D n).c ((E n).T + t) ω)
      (fun i => ((D n).frame (E n)).thO (E n) i *ᵥ (E n).fV ω)
      (fun i => ((D n).frame (E n)).thOO (E n) i *ᵥ (E n).fOV ω)
      (fun t i => LamHO_design (D n) (E n) (hL.U_orth n) ω t i)
    have h5 := hsumop _ (hopO n) ((E n).fV ω)
    have h6 := hsumop _ (hopOO n) ((E n).fOV ω)
    have ha : ((E n).sample ω).a = vnorm ((E n).fOV ω) ^ 2 / (E n).m := by
      rw [vnorm_sq]; simp only [Sample.a, avgO, Experiment.sample, Experiment.fOV, dotProduct, sq]
    have hTm : vnorm ((E n).fV ω) ^ 2 / (E n).m ≤ vnorm ((E n).fV ω) ^ 2 / (E n).T / c := by
      rw [div_div, div_le_div_iff₀ hm' (mul_pos hT' hc0)]
      rw [le_div_iff₀ hT'] at hn
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    rw [ha]
    calc frob (((D n).frame (E n)).LamHO (E n) ω) ^ 2 / (E n).m
        ≤ (4 * ∑ t : Fin (E n).m, vnorm ((D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) ^ 2
          + 4 * ∑ t : Fin (E n).m, vnorm ((D n).c ((E n).T + t) ω) ^ 2
          + 4 * (J * θb ^ 2 * vnorm ((E n).fV ω) ^ 2)
          + 4 * (J * θb ^ 2 * vnorm ((E n).fOV ω) ^ 2)) / (E n).m :=
          div_le_div_of_nonneg_right (h4.trans (by linarith)) (Nat.cast_nonneg _)
      _ = 4 * ((∑ t : Fin (E n).m, vnorm ((D n).Uᵀ *ᵥ (D n).Z ((E n).T + t) ω) ^ 2) / (E n).m)
          + 4 * ((∑ t : Fin (E n).m, vnorm ((D n).c ((E n).T + t) ω) ^ 2) / (E n).m)
          + 4 * J * θb ^ 2 * (vnorm ((E n).fV ω) ^ 2 / (E n).m)
          + 4 * J * θb ^ 2 * (vnorm ((E n).fOV ω) ^ 2 / (E n).m) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hTm (by positivity : (0 : ℝ) ≤ 4 * J * θb ^ 2)
          have e : 4 * J * θb ^ 2 / c * (vnorm ((E n).fV ω) ^ 2 / (E n).T)
              = 4 * J * θb ^ 2 * (vnorm ((E n).fV ω) ^ 2 / (E n).T / c) := by ring
          linarith
  have hKθ : BigOP P (fun n ω => (∑ i, frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω
      * ((D n).frame (E n)).thTr (E n) i) ^ 2) / (E n).m) := by
    refine BigOP.of_abs_le_ev (BigOP.const_mul (J * θb ^ 2) hL.Lperp)
      (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    rw [lhat_eq]
    calc (∑ i, frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω
          * ((D n).frame (E n)).thTr (E n) i) ^ 2) / (E n).m
        ≤ (∑ _i : Fin J, θb ^ 2 * frob (((D n).frame (E n)).Kperp (E n) (z n ω) ω) ^ 2)
          / (E n).m := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          rw [mul_comm (θb ^ 2), ← mul_pow]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (frob_mul_le_right _ (hopTr n i)) 2
      _ = _ := by simp [Finset.sum_const]; ring
  obtain ⟨hLam, hLamO, hGm⟩ := lowrank_lam_bigOP (P := P) hF hL.C_bigOP hθ hLH hLHO hL.KLamH hKθ
  -- `χ + γ_H = o_p(1)` (Step 4)
  have hHop : ∀ n ω, OpBound (1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)ᵀ 1 := fun n ω =>
    (((D n).frame (E n)).one_sub_Hperp_opBound (E n) (z n ω) ω (hL.z_pos n ω)).transpose
  have hχ : LittleOP P (fun n ω => vnorm (((D n).frame (E n)).chi (E n) (z n ω) ω
      + ((D n).frame (E n)).gammaH (E n) (z n ω) ω)) := by
    refine LittleOP.of_condLE_sq (m := fun n => (E n).H) (fun n => (hi n).H_le)
      (fun n => (hF n).measurable_chi_add_gammaH) (fun n => ?_)
      (fun n => condLE_chi_add_gammaH (hF n)) ?_
    · refine Measurable.div_const (measurable_const.mul (((hi n).C_meas.sqrt.mul
        (measurable_frob_sq_H fun a b => ?_)).add (((hi n).C_meas.const_mul 16).mul
        (Finset.measurable_sum _ fun i _ => measurable_frob_sq_H fun a b => ?_)))) _
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
        exact Finset.measurable_sum _ fun k _ =>
          (measurable_const.sub ((hF n).Hperp_meas k a)).mul ((hF n).coordH_meas k b)
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
        exact Finset.measurable_sum _ fun k _ =>
          measurable_const.mul (measurable_const.sub ((hF n).Hperp_meas k b))
    · have hY := (LittleOP.of_tendsto_const (P := P) hTi').mul_bigOP
        ((BigOP.const_mul 2 (hL.C_bigOP.sqrt.mul hLH)).add
          (BigOP.const_mul (32 * θb ^ 2) hL.C_bigOP.abs))
      refine LittleOP.of_abs_le_ev hY ?_
      filter_upwards [hpos] with n hp ω
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hp.1
      have ha : frob ((1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)ᵀ
          * ((D n).frame (E n)).LamH (E n) ω) ^ 2 ≤ frob (((D n).frame (E n)).LamH (E n) ω) ^ 2 := by
        have := frob_mul_le_left (hHop n ω) (((D n).frame (E n)).LamH (E n) ω)
        rw [one_mul] at this
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
      have hb : ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ
          * (1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)) ^ 2 ≤ (E n).T * θb ^ 2 := by
        calc ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ
              * (1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)) ^ 2
            ≤ ∑ i, frob (((D n).frame (E n)).thTr (E n) i) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [← frob_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
              have := frob_mul_le_left (hHop n ω) (((D n).frame (E n)).thTr (E n) i)
              rw [one_mul] at this
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
          _ ≤ ∑ i : Fin J, ((E n).T : ℝ) * ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 :=
              Finset.sum_le_sum fun i _ => causalConv_frob_sq_le _ 0 _ _
          _ = (E n).T * ∑ i : Fin J, ∑ k ∈ Finset.range (0 + (E n).T), ((D n).Θ k i) ^ 2 := by
              rw [Finset.mul_sum]
          _ ≤ (E n).T * θb ^ 2 := mul_le_mul_of_nonneg_left (hcol n _) (Nat.cast_nonneg _)
      have hb0 : 0 ≤ ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ
          * (1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs0 := Real.sqrt_nonneg (C n ω)
      have hCa := abs_nonneg (C n ω)
      have hCC : |C n ω * ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ
          * (1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)) ^ 2| ≤ |C n ω| * ((E n).T * θb ^ 2) := by
        rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left hb hCa
      simp only [Pi.add_apply, Pi.mul_apply]
      refine le_trans ?_ (le_abs_self _)
      have hT2 : (0 : ℝ) < (E n).T ^ 2 := by positivity
      have hT0 : ((E n).T : ℝ) ≠ 0 := hT'.ne'
      have key : |2 * (√(C n ω) * frob ((1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)ᵀ
            * ((D n).frame (E n)).LamH (E n) ω) ^ 2 + 16 * C n ω * ∑ i, frob ((((D n).frame
            (E n)).thTr (E n) i)ᵀ * (1 - ((D n).frame (E n)).Hperp (E n) (z n ω) ω)) ^ 2)|
          ≤ 2 * (√(C n ω) * frob (((D n).frame (E n)).LamH (E n) ω) ^ 2)
            + 32 * θb ^ 2 * |C n ω| * (E n).T := by
        rw [abs_le]
        have h1 := mul_le_mul_of_nonneg_left ha hs0
        have h2 := abs_le.mp hCC
        constructor <;> nlinarith [mul_nonneg hs0 (sq_nonneg (frob ((1 - ((D n).frame (E n)).Hperp
          (E n) (z n ω) ω)ᵀ * ((D n).frame (E n)).LamH (E n) ω)))]
      have e : 1 / ((E n).T : ℝ) * (2 * (√(C n ω) * (frob (((D n).frame (E n)).LamH (E n) ω) ^ 2
          / (E n).T)) + 32 * θb ^ 2 * |C n ω|)
          = (2 * (√(C n ω) * frob (((D n).frame (E n)).LamH (E n) ω) ^ 2)
            + 32 * θb ^ 2 * |C n ω| * (E n).T) / (E n).T ^ 2 := by
        field_simp
      rw [abs_div, abs_of_pos hT2, e]
      exact div_le_div_of_nonneg_right key hT2.le
  -- `ϱ + γ_A = o_p(1)` (Step 4)
  have hρ : LittleOP P (fun n ω => vnorm (((D n).frame (E n)).rho (E n) (z n ω) ω
      + ((D n).frame (E n)).gammaA (E n) (z n ω) ω)) := by
    refine LittleOP.of_condLE_sq (m := fun n => (E n).H) (fun n => (hi n).H_le)
      (fun n => (hF n).measurable_rho_add_gammaA) (fun n => ?_)
      (fun n => condLE_rho_add_gammaA (hF n)) ?_
    · have hK := (hF n).Kperp_meas
      have hA := (hF n).Aperp_meas
      have hCm := (hi n).C_meas
      have mm : ∀ {a b c : ℕ} {X : Ω → Matrix (Fin a) (Fin b) ℝ}
          {Y : Ω → Matrix (Fin b) (Fin c) ℝ}, (∀ i j, Measurable[(E n).H] fun ω => X ω i j) →
          (∀ i j, Measurable[(E n).H] fun ω => Y ω i j) →
          ∀ i j, Measurable[(E n).H] fun ω => (X ω * Y ω) i j := by
        intro a b c X Y hX hY i j
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ => (hX i k).mul (hY k j)
      have hLH' : ∀ i j, Measurable[(E n).H] fun ω => ((D n).frame (E n)).LamH (E n) ω i j :=
        fun i j => (hF n).coordH_meas i j
      have hLHO' : ∀ i j, Measurable[(E n).H] fun ω => ((D n).frame (E n)).LamHO (E n) ω i j :=
        fun i j => (hF n).coordH_meas _ j
      have hc : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) i j,
          Measurable[(E n).H] fun _ : Ω => M i j := fun _ _ _ => measurable_const
      have hsq : ∀ {a b : ℕ} {X : Ω → Matrix (Fin a) (Fin b) ℝ},
          (∀ i j, Measurable[(E n).H] fun ω => X ω i j) →
          Measurable[(E n).H] fun ω => frob (X ω) ^ 2 := fun h => measurable_frob_sq_H h
      have hKt : ∀ i j, Measurable[(E n).H]
          fun ω => ((((D n).frame (E n)).Kperp (E n) (z n ω) ω)ᵀ) i j := fun i j => hK j i
      have htr : Measurable[(E n).H]
          fun ω => (((D n).frame (E n)).Aperp (E n) (z n ω) ω).trace :=
        Finset.measurable_sum _ fun i _ => hA i i
      refine Measurable.fun_mul measurable_const ?_
      refine Measurable.fun_add (Measurable.fun_add (Measurable.fun_add (Measurable.fun_add
        (Measurable.fun_add ?_ ?_) ?_) ?_) ?_) ?_
      · exact (hCm.sqrt.fun_mul (hsq (mm hKt hLHO'))).div_const _
      · exact hCm.sqrt.fun_mul (hsq (mm hA hLH'))
      · exact (hCm.const_mul 16).fun_mul (Finset.measurable_sum _ fun i _ => hsq (mm (hc _) hA))
      · exact (hCm.const_mul 16).fun_mul
          (Finset.measurable_sum _ fun i _ => (hsq (mm (hc _) hK)).div_const _)
      · exact ((hCm.fun_mul measurable_const).fun_mul htr).div_const _
      · exact (hCm.const_mul 4).fun_mul
          (Finset.measurable_sum _ fun i _ => (hsq (mm (hc _) hK)).div_const _)
    · have hY := ((hL.opAperp.mul_bigOP (((hL.C_bigOP.sqrt.mul hLHO).add
          (hL.C_bigOP.sqrt.mul hL.KLamH)).add (BigOP.const_mul (16 * J * θb ^ 2)
            (hL.C_bigOP.abs.mul hL.Lperp)))).add ((LittleOP.of_tendsto_const (P := P) hmi).mul_bigOP
          (BigOP.const_mul (20 * J * θb ^ 2 + θb1 * θb) (hL.C_bigOP.abs.mul hL.Lperp)))).const_mul 6
      refine LittleOP.of_abs_le_ev hY ?_
      filter_upwards [hpos] with n hp ω
      have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hp.2
      set K := ((D n).frame (E n)).Kperp (E n) (z n ω) ω with hKd
      set A := ((D n).frame (E n)).Aperp (E n) (z n ω) ω with hAd
      set LH := ((D n).frame (E n)).LamH (E n) ω with hLHd
      set LHO := ((D n).frame (E n)).LamHO (E n) ω with hLHOd
      set aN := opNorm A with haN
      set Lh := ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).Lhat
        with hLhd
      have haN0 : 0 ≤ aN := opNorm_nonneg _
      have hm0 : ((E n).m : ℝ) ≠ 0 := hm'.ne'
      have hLh : Lh = 1 / ((E n).m : ℝ) * frob K ^ 2 := lhat_eq _ _ _
      have hLh0 : 0 ≤ Lh := by rw [hLh]; positivity
      have fK : frob K ^ 2 = (E n).m * Lh := by rw [hLh]; field_simp
      have hKop : OpBound Kᵀ (Real.sqrt ((E n).m * aN)) :=
        (((D n).frame (E n)).Kperp_opBound (E n) (z n ω) ω).transpose
      have hmaN : Real.sqrt ((E n).m * aN) ^ 2 = (E n).m * aN :=
        Real.sq_sqrt (mul_nonneg hm'.le haN0)
      have f1 : Real.sqrt (C n ω) * frob (Kᵀ * LHO) ^ 2 / ((E n).m : ℝ) ^ 2
          ≤ aN * (Real.sqrt (C n ω) * (frob LHO ^ 2 / (E n).m)) := by
        have := frob_mul_sq_le hKop LHO
        rw [hmaN] at this
        rw [div_le_iff₀ (by positivity)]
        calc Real.sqrt (C n ω) * frob (Kᵀ * LHO) ^ 2
            ≤ Real.sqrt (C n ω) * ((E n).m * aN * frob LHO ^ 2) :=
              mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
          _ = _ := by field_simp
      have f2 : Real.sqrt (C n ω) * frob (A * LH) ^ 2
          ≤ aN * (Real.sqrt (C n ω) * (frob (K * LH) ^ 2 / (E n).m)) := by
        have e : A * LH = (1 / ((E n).m : ℝ)) • (Kᵀ * (K * LH)) := by
          rw [hAd, FeedbackFrame.Aperp, Matrix.smul_mul, Matrix.mul_assoc]
        have := frob_mul_sq_le hKop (K * LH)
        rw [hmaN] at this
        rw [e, frob_smul_sq]
        calc Real.sqrt (C n ω) * ((1 / ((E n).m : ℝ)) ^ 2 * frob (Kᵀ * (K * LH)) ^ 2)
            ≤ Real.sqrt (C n ω) * ((1 / ((E n).m : ℝ)) ^ 2 * ((E n).m * aN * frob (K * LH) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity))
                (Real.sqrt_nonneg _)
          _ = _ := by field_simp
      have fA : frob A ^ 2 ≤ aN * Lh := by
        have hx := Sample.frob_le
          ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω)
        have hxA : ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω')
            ω).A = A := rfl
        rw [hxA] at hx
        rw [frob_sq]
        exact hx
      have f3 : ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ * A) ^ 2 ≤ J * θb ^ 2 * (aN * Lh) :=
        calc ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ * A) ^ 2
            ≤ ∑ _i : Fin J, θb ^ 2 * frob A ^ 2 :=
              Finset.sum_le_sum fun i _ => frob_mul_sq_le (hopTr n i).transpose A
          _ = J * θb ^ 2 * frob A ^ 2 := by simp [Finset.sum_const]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left fA (by positivity)
      have f4 : ∑ i, frob ((((D n).frame (E n)).thO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
          ≤ J * θb ^ 2 * Lh / (E n).m := by
        calc ∑ i, frob ((((D n).frame (E n)).thO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
            ≤ ∑ _i : Fin J, θb ^ 2 * frob K ^ 2 / ((E n).m : ℝ) ^ 2 :=
              Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
                (frob_mul_sq_le (hopO n i).transpose K) (by positivity)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; rw [fK]; field_simp
      have f6 : ∑ i, frob ((((D n).frame (E n)).thOO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
          ≤ J * θb ^ 2 * Lh / (E n).m := by
        calc ∑ i, frob ((((D n).frame (E n)).thOO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2
            ≤ ∑ _i : Fin J, θb ^ 2 * frob K ^ 2 / ((E n).m : ℝ) ^ 2 :=
              Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
                (frob_mul_sq_le (hopOO n i).transpose K) (by positivity)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; rw [fK]; field_simp
      have f5 : ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2 ≤ θb1 * θb :=
        (Finset.sum_le_sum fun i _ => causalConv_frob_sq_le_lag _ _ _).trans (hcolLag n _)
      have hT5 : A.trace = Lh := rfl
      have hCa := abs_nonneg (C n ω)
      have b1 : |Real.sqrt (C n ω) * frob (Kᵀ * LHO) ^ 2 / ((E n).m : ℝ) ^ 2|
          ≤ aN * (Real.sqrt (C n ω) * (frob LHO ^ 2 / (E n).m)) := by
        rw [abs_of_nonneg (by positivity)]; exact f1
      have b2 : |Real.sqrt (C n ω) * frob (A * LH) ^ 2|
          ≤ aN * (Real.sqrt (C n ω) * (frob (K * LH) ^ 2 / (E n).m)) := by
        rw [abs_of_nonneg (by positivity)]; exact f2
      have S3 : 0 ≤ ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ * A) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have S4 : 0 ≤ ∑ i, frob ((((D n).frame (E n)).thO (E n) i)ᵀ * K) ^ 2 / ((E n).m : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have S5 : 0 ≤ ∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have S6 : 0 ≤ ∑ i, frob ((((D n).frame (E n)).thOO (E n) i)ᵀ * K) ^ 2
          / ((E n).m : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      have h16 : |(16 : ℝ)| = 16 := abs_of_pos (by norm_num)
      have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
      have b3 : |16 * C n ω * ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ * A) ^ 2|
          ≤ 16 * J * θb ^ 2 * aN * (|C n ω| * Lh) :=
        calc _ = 16 * (|C n ω| * ∑ i, frob ((((D n).frame (E n)).thTr (E n) i)ᵀ * A) ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg S3, h16]; ring
          _ ≤ 16 * (|C n ω| * (J * θb ^ 2 * (aN * Lh))) := by gcongr
          _ = _ := by ring
      have b4 : |16 * C n ω * ∑ i, frob ((((D n).frame (E n)).thO (E n) i)ᵀ * K) ^ 2
          / ((E n).m : ℝ) ^ 2| ≤ 1 / (E n).m * (16 * J * θb ^ 2 * (|C n ω| * Lh)) :=
        calc _ = 16 * (|C n ω| * ∑ i, frob ((((D n).frame (E n)).thO (E n) i)ᵀ * K) ^ 2
              / ((E n).m : ℝ) ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg S4, h16]; ring
          _ ≤ 16 * (|C n ω| * (J * θb ^ 2 * Lh / (E n).m)) := by gcongr
          _ = _ := by ring
      have b5 : |C n ω * (∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2) * A.trace / (E n).m|
          ≤ 1 / (E n).m * (θb1 * θb * (|C n ω| * Lh)) :=
        calc _ = |C n ω| * (∑ i, frob (((D n).frame (E n)).thO (E n) i) ^ 2) * Lh / (E n).m := by
              rw [hT5, abs_div, abs_mul, abs_mul, abs_of_nonneg S5, abs_of_nonneg hLh0,
                abs_of_pos hm']
          _ ≤ |C n ω| * (θb1 * θb) * Lh / (E n).m := by gcongr
          _ = _ := by ring
      have b6 : |4 * C n ω * ∑ i, frob ((((D n).frame (E n)).thOO (E n) i)ᵀ * K) ^ 2
          / ((E n).m : ℝ) ^ 2| ≤ 1 / (E n).m * (4 * J * θb ^ 2 * (|C n ω| * Lh)) :=
        calc _ = 4 * (|C n ω| * ∑ i, frob ((((D n).frame (E n)).thOO (E n) i)ᵀ * K) ^ 2
              / ((E n).m : ℝ) ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg S6, h4]; ring
          _ ≤ 4 * (|C n ω| * (J * θb ^ 2 * Lh / (E n).m)) := by gcongr
          _ = _ := by ring
      refine le_trans ?_ (le_abs_self _)
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (abs_add_le _ _).trans ?_
      refine le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add b1 b2)) le_rfl)) le_rfl)) le_rfl)) le_rfl) ?_
      linarith [b3, b4, b5, b6]
  exact ⟨hLam, hGm, hχ, hρ⟩

end LowrankInputs

section PsiBig

variable {P : Measure Ω}

private lemma psi_bigOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ} {E : ℕ → Experiment Ω}
    {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow)
    (hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m)
    (hf4 : BigOP P (fun n ω => (∑ t : Fin (E n).T, (E n).f t ω ^ 4) / (E n).T))
    (hLam : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) ^ 2 / (E n).T)) :
    BigOP P (fun n ω => vnorm ((F n).psiF (E n) (z n ω) ω)) := by
  have hLs : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) / √((E n).T : ℝ)) :=
    BigOP.congr' hLam.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
  have hfs : BigOP P (fun n ω => vnorm ((E n).fV ω) / √((E n).T : ℝ)) := by
    refine BigOP.of_abs_le_ev hf4.sqrt.sqrt (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (vnorm_nonneg ((E n).fV ω)),
      ← Real.sqrt_div' _ (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (vnorm_sq_div_le _)
  refine BigOP.of_abs_le_ev (hLs.mul hfs) ?_
  filter_upwards [hpos] with n hn ω
  have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
  have h := (F n).psiF_vnorm_le (E n) (z n ω) ω ((hF n).z_pos ω) (opBound_frob _)
  simp only [Pi.mul_apply]
  rw [abs_of_nonneg (vnorm_nonneg _), div_sqrt_mul_div_sqrt _ _ _ hT']
  exact h.trans (le_abs_self _)

end PsiBig

section ChiKe

variable {P : Measure Ω}

private lemma keps_bigOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ} {E : ℕ → Experiment Ω}
    {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow) (hC : BigOP P C)
    (hL : BigOP P (fun n ω =>
      ((E n).sampleK (fun ω' => (F n).Kperp (E n) (z n ω') ω') ω).Lhat)) :
    BigOP P (fun n ω =>
      vnorm ((F n).Kperp (E n) (z n ω) ω *ᵥ (E n).epsV ω) / √((E n).m : ℝ)) := by
  have hi := fun n => (hF n).innov
  have h2 : BigOP P (fun n ω =>
      vnorm ((F n).Kperp (E n) (z n ω) ω *ᵥ (E n).epsV ω) ^ 2 / (E n).m) := by
    refine BigOP.of_condLE (fun n => (hi n).H_le) (fun n => ?_)
      (fun n ω => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (U := fun n ω => √(C n ω) * (1 / ((E n).m : ℝ)
        * frob ((F n).Kperp (E n) (z n ω) ω) ^ 2))
      (fun n => (hi n).C_meas.sqrt.mul (measurable_const.mul
        (measurable_frob_sq_H (hF n).Kperp_meas))) (fun n => ?_)
      (BigOP.congr' (hC.sqrt.mul hL) fun n ω => by
        simp only [Pi.mul_apply]; rw [lhat_eq])
    · simp only [vnorm_sq, dotProduct, Matrix.mulVec, Experiment.epsV]
      exact Measurable.div_const (Finset.measurable_sum _ fun i _ =>
        (Finset.measurable_sum _ fun s _ =>
          (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _)).mul
        (Finset.measurable_sum _ fun s _ =>
          (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _))) _
    · have c := condLE_mulVec_epsV (hi n) (fun ω => (F n).Kperp (E n) (z n ω) ω)
        (hF n).Kperp_meas
      have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).m : ℝ)) (hi n).H_le c
        (by
          simp only [vnorm_sq, dotProduct, Matrix.mulVec, Experiment.epsV]
          exact Finset.measurable_sum _ fun i _ =>
            (Finset.measurable_sum _ fun s _ =>
              (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _)).mul
            (Finset.measurable_sum _ fun s _ =>
              (((hF n).Kperp_meas i s).mono (hi n).H_le le_rfl).mul ((hi n).eps_meas _)))
        (((hi n).C_meas.mono (hi n).H_le le_rfl).sqrt.mul
          ((measurable_frob_sq_H (hF n).Kperp_meas).mono (hi n).H_le le_rfl))
        measurable_const (fun _ => by positivity)
      exact c'.mono (fun ω => le_of_eq (by ring)) (fun ω => le_of_eq (by ring))
  exact BigOP.congr' h2.sqrt fun n ω => by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (vnorm_nonneg _)]

private lemma chi_bigOP [IsProbabilityMeasure P] {Pd Jd : ℕ → ℕ} {E : ℕ → Experiment Ω}
    {F : (n : ℕ) → FeedbackFrame Ω (Pd n) (Jd n)} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hF : ∀ n, LowRankFrameHyp P (E n) (F n) (z n) (C n) sigLow)
    (hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m) (hC : BigOP P C)
    (hLam : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) ^ 2 / (E n).T)) :
    BigOP P (fun n ω => vnorm ((F n).chi (E n) (z n ω) ω)) := by
  have hi := fun n => (hF n).innov
  have hLs : BigOP P (fun n ω => frob ((F n).Lam (E n) ω) / √((E n).T : ℝ)) :=
    BigOP.congr' hLam.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
  have hes : BigOP P (fun n ω => vnorm ((E n).epsV ω) / √((E n).T : ℝ)) :=
    BigOP.congr' (bigOP_eps_sq hi hC).sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (vnorm_nonneg _)]
  refine BigOP.of_abs_le_ev (hLs.mul hes) ?_
  filter_upwards [hpos] with n hn ω
  have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hn.1
  have h := (F n).chi_vnorm_le (E n) (z n ω) ω ((hF n).z_pos ω) (opBound_frob _)
  simp only [Pi.mul_apply]
  rw [abs_of_nonneg (vnorm_nonneg _), div_sqrt_mul_div_sqrt _ _ _ hT']
  exact h.trans (le_abs_self _)

end ChiKe

section AssF

variable {P : Measure Ω}

private lemma measurable_inv_entries {m : MeasurableSpace Ω} {a : ℕ}
    {A : Ω → Matrix (Fin a) (Fin a) ℝ} (hA : ∀ i j, Measurable[m] (fun ω => A ω i j)) :
    ∀ i j, Measurable[m] (fun ω => (A ω)⁻¹ i j) := by
  letI := m
  have hinv : Measurable (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹) := by
    have : (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹) = fun B => (B.det)⁻¹ • B.adjugate := by
      funext B; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have h : Measurable fun ω => (A ω)⁻¹ := hinv.comp (Measurable.of_eval_matrix _ hA)
  exact fun i j => h.eval_matrix

/-- The lowrank signals are adapted: `S_t` is `𝒢^Z_t`-measurable. -/
private lemma sig_meas_G {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ} {J : ℕ}
    {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hL : LowRankHyp P E D z C sigLow) (n t : ℕ) (k : Fin (Pd n)) :
    Measurable[(E n).G t] (fun ω => (D n).sig (E n) t ω k) := by
  have hH : ∀ {f : Ω → ℝ}, Measurable[(E n).H] f → Measurable[(E n).G t] f :=
    fun hf => hf.mono ((E n).H_le_G t) le_rfl
  simp only [LowRankDesign.sig, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Measurable.fun_add (hH (hL.Z_meas n t k)) (Finset.measurable_sum _ fun l _ =>
    Measurable.fun_mul measurable_const
      (Measurable.fun_add (hH (hL.c_meas n t l)) (Finset.measurable_sum _ fun j hj => ?_)))
  have hj' := Finset.mem_range.1 hj
  exact Measurable.fun_mul (Measurable.fun_add (hH ((hL.innov n).f_meas _))
    ((E n).measurable_eps_G (by omega) (by omega))) measurable_const

/-- The hypotheses of Theorem G.1 on the filtration for the ridge weights (first paragraph of
the proof of Theorem G.2). -/
private lemma assF_lowrank {E : ℕ → Experiment Ω} {Pd : ℕ → ℕ} {J : ℕ}
    {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ} {sigLow : ℝ}
    (hL : LowRankHyp P E D z C sigLow) (n : ℕ) :
    AssFeedback P (E n) (E n).G (fun ω => ((D n).frame (E n)).Kfb (E n) (z n ω) ω) (C n)
      sigLow := by
  have h := hL.innov n
  have hG0 : (E n).G 0 ≤ (E n).H :=
    sup_le le_rfl (iSup₂_le fun i hi => absurd (hi.1.trans hi.2) (by omega))
  have hGle : ∀ t, (E n).G t ≤ mΩ := fun t =>
    sup_le h.H_le (iSup₂_le fun i _ => (h.eps_meas i).comap_le)
  refine
    { F_le := hGle
      F_mono := fun t => (E n).G_mono (Nat.le_succ t)
      f_meas := fun t => (h.f_meas t).mono ((E n).H_le_G t) le_rfl
      eps_meas := fun t => (E n).measurable_eps_G (by omega) le_rfl
      sig2_meas := h.sig2_meas
      sig2_nonneg := h.sig2_nonneg
      mds := h.mds
      sig2_def := h.sig2_def
      sigLow_pos := h.sigLow_pos
      sig2_low := h.sig2_low
      C0_meas := h.C_meas.mono ((E n).H_le_G 0) le_rfl
      fourth := fun t => (h.fourth t).of_le hG0
      fhat_meas := fun t => ?_ }
  have hS : ∀ r, r ≤ (E n).T + t → ∀ k, Measurable[(E n).G ((E n).T + t)] (fun ω => (D n).sig (E n) r ω k) :=
    fun r hr k => (sig_meas_G hL n r k).mono ((E n).G_mono hr) le_rfl
  have hz : Measurable[(E n).G ((E n).T + t)] (z n) := (hL.z_meas n).mono ((E n).H_le_G _) le_rfl
  have hQ : ∀ i j, Measurable[(E n).G ((E n).T + t)] (fun ω => (ridgeResolvent (z n ω) (psiHat (sigTrain
      (fun r => (D n).sig (E n) r ω) (E n).T))) i j) := by
    refine measurable_inv_entries fun i j => ?_
    simp only [psiHat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, sigTrain, Matrix.of_apply]
    exact Measurable.fun_add (Measurable.fun_mul hz measurable_const)
      (Measurable.fun_mul measurable_const (Finset.measurable_sum _ fun (r : Fin (E n).T) _ =>
        Measurable.fun_mul (hS (r : ℕ) (by have := r.isLt; omega) i)
          (hS (r : ℕ) (by have := r.isLt; omega) j)))
  have hK : ∀ s : Fin (E n).T, Measurable[(E n).G ((E n).T + t)]
      (fun ω => ((D n).frame (E n)).Kfb (E n) (z n ω) ω t s) := by
    intro s
    show Measurable[(E n).G ((E n).T + t)] fun ω => ((1 / ((E n).T : ℝ)) • (sigEval (fun r => (D n).sig (E n) r ω)
      (E n).T (E n).m * ridgeResolvent (z n ω) (psiHat (sigTrain (fun r => (D n).sig (E n) r ω)
        (E n).T)) * (sigTrain (fun r => (D n).sig (E n) r ω) (E n).T)ᵀ)) t s
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      sigEval, sigTrain, Matrix.of_apply]
    exact Measurable.fun_mul measurable_const (Finset.measurable_sum _ fun k _ =>
      Measurable.fun_mul (Finset.measurable_sum _ fun l _ => Measurable.fun_mul
        (hS _ le_rfl l) (hQ l k)) (hS (s : ℕ) (by have := s.isLt; omega) k))
  simp only [Experiment.sampleK, Sample.fhat, Sample.yIS, Matrix.mulVec, dotProduct, Pi.add_apply]
  refine Finset.measurable_sum _ fun s _ => ?_
  exact Measurable.fun_mul (hK s) (Measurable.fun_add ((h.f_meas s).mono ((E n).H_le_G _) le_rfl)
    ((E n).measurable_eps_G (by omega) (by have := s.isLt; omega)))

end AssF

section IIHelpers

variable {P : Measure Ω}

private lemma sum_lag_le {T : ℕ} (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (s : Fin T) :
    ∑ r ∈ Finset.univ.filter (s < ·), g ((r : ℕ) - (s : ℕ) - 1)
      ≤ ∑ k ∈ Finset.range T, g k := by
  rw [← Finset.sum_image (f := g) (g := fun r : Fin T => (r : ℕ) - (s : ℕ) - 1)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨r, _, rfl⟩ := hk
    have := r.isLt
    simp only [Finset.mem_range]
    omega
  · intro r1 h1 r2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    simp only at heq
    ext
    omega

private lemma sum_lag_le' {T : ℕ} (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (r : Fin T) :
    ∑ s ∈ Finset.univ.filter (· < r), g ((r : ℕ) - (s : ℕ) - 1)
      ≤ ∑ k ∈ Finset.range T, g k := by
  rw [← Finset.sum_image (f := g) (g := fun s : Fin T => (r : ℕ) - (s : ℕ) - 1)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨s, _, rfl⟩ := hk
    have := r.isLt
    simp only [Finset.mem_range]
    omega
  · intro s1 h1 s2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    simp only at heq
    ext
    omega

/-- `‖∑_s a_s ∑_{r>s} B_rs Θ_{r−s−1}‖ ≤ ∑_s a_s ∑_{r>s} |B_rs| ‖Θ_{r−s−1}‖` for `a ≥ 0`. -/
private lemma vnorm_cross_le1 {T J : ℕ} (B : Matrix (Fin T) (Fin T) ℝ) (a : Fin T → ℝ)
    (ha : ∀ s, 0 ≤ a s) (Θ : ℕ → Fin J → ℝ) :
    vnorm (∑ s : Fin T, a s • ∑ r ∈ Finset.univ.filter (s < ·), B r s • Θ ((r : ℕ) - (s : ℕ) - 1))
      ≤ ∑ s, a s * ∑ r ∈ Finset.univ.filter (s < ·), |B r s| * vnorm (Θ ((r : ℕ) - (s : ℕ) - 1)) := by
  refine (vnorm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [vnorm_smul, abs_of_nonneg (ha s)]
  refine mul_le_mul_of_nonneg_left ((vnorm_sum_le _ _).trans (le_of_eq ?_)) (ha s)
  simp only [vnorm_smul]

end IIHelpers

/-- **Theorem G.2, (G.5)**:
`Ξ = 2ψ_f'M_Λ⁻¹γ_A + O_p(‖γ_H‖) + o_p(1)`, as: there are `Cb ≥ 0` with `Cb = O_p(1)` and
`r = o_p(1)` such that `|Ξ − 2ψ_f'M_Λ⁻¹γ_A| ≤ Cb‖γ_H‖ + r` for every `n`, `ω`. -/
theorem paper_thm_lowrank_feedback [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {J : ℕ} {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hL : LowRankHyp P E D z C sigLow) :
    ∃ Cb r : ℕ → Ω → ℝ, (∀ n ω, 0 ≤ Cb n ω) ∧ BigOP P Cb ∧ LittleOP P r ∧ ∀ n ω,
      |((D n).frame (E n)).xiFb (E n) (z n ω) ω
          - 2 * (((D n).frame (E n)).psiF (E n) (z n ω) ω
            ⬝ᵥ ((((D n).frame (E n)).Mlam (E n) (z n ω) ω)⁻¹
              *ᵥ ((D n).frame (E n)).gammaA (E n) (z n ω) ω))|
        ≤ Cb n ω * vnorm (((D n).frame (E n)).gammaH (E n) (z n ω) ω) + r n ω := by
  have hF := frameHyp hL
  obtain ⟨c, hc0, hc⟩ := hL.ratio
  have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hc, hL.T_tendsto.eventually_gt_atTop 0] with n hn hT
    refine ⟨hT, ?_⟩
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
    exact_mod_cast (div_pos_iff_of_pos_right hT').1 (lt_of_lt_of_le hc0 hn)
  have hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hL.T_tendsto))
  obtain ⟨hLam, hGm, hχ, hρ⟩ := lowrank_inputs hL
  exact xi_core (F := fun n => (D n).frame (E n)) hF hpos hTi J (fun n => le_rfl) hL.z_inv
    hL.C_bigOP hLam hGm hL.opAperp hL.qperp hL.Lperp hL.Bperp hL.f4 hχ hρ

/-- **Theorem G.2(i)**: if `γ_H` and `γ_A` are `o_p(1)`, then `Ξ = o_p(1)`, and the hypotheses
of Theorem G.1 hold with `𝒢^Z` in place of `𝓕^+` and `C₀ = C_Z` for the ridge weights (first
paragraph and Step 3 of the proof), so that its conclusions hold under its remaining
hypotheses. The conclusions of Theorem G.1 are delivered through its hypotheses
(`FeedbackThmHyps`). -/
theorem paper_thm_lowrank_feedback_i [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {J : ℕ} {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hL : LowRankHyp P E D z C sigLow)
    (hγH : LittleOP P (fun n ω => vnorm (((D n).frame (E n)).gammaH (E n) (z n ω) ω)))
    (hγA : LittleOP P (fun n ω => vnorm (((D n).frame (E n)).gammaA (E n) (z n ω) ω))) :
    LittleOP P (fun n ω => ((D n).frame (E n)).xiFb (E n) (z n ω) ω)
      ∧ FeedbackThmHyps P E (fun n ω => ((D n).frame (E n)).Kfb (E n) (z n ω) ω) C sigLow := by
  constructor
  · obtain ⟨Cb, r, hCb0, hCb, hr, hb⟩ := paper_thm_lowrank_feedback hL
    have hF := frameHyp hL
    obtain ⟨c, hc0, hc⟩ := hL.ratio
    have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
      filter_upwards [hc, hL.T_tendsto.eventually_gt_atTop 0] with n hn hT
      refine ⟨hT, ?_⟩
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
      exact_mod_cast (div_pos_iff_of_pos_right hT').1 (lt_of_lt_of_le hc0 hn)
    have hψ := psi_bigOP hF hpos hL.f4 (lowrank_inputs hL).1
    have hY := ((hγH.mul_bigOP hCb).add hr).add
      (LittleOP.const_mul 2 (hγA.mul_bigOP (hψ.mul hL.z_inv)))
    refine LittleOP.of_abs_le_ev hY (Eventually.of_forall fun n ω => ?_)
    have h1 := hb n ω
    have hMi := ((D n).frame (E n)).Mlam_inv_opBound (E n) (z n ω) ω (hL.z_pos n ω)
    have h2 : |((D n).frame (E n)).psiF (E n) (z n ω) ω ⬝ᵥ ((((D n).frame (E n)).Mlam (E n)
        (z n ω) ω)⁻¹ *ᵥ ((D n).frame (E n)).gammaA (E n) (z n ω) ω)|
        ≤ vnorm (((D n).frame (E n)).psiF (E n) (z n ω) ω)
          * (1 / z n ω * vnorm (((D n).frame (E n)).gammaA (E n) (z n ω) ω)) :=
      (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hMi.2 _) (vnorm_nonneg _))
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply, Pi.mul_apply]
    have := abs_le.mp h1
    have := abs_le.mp h2
    rw [abs_le]
    constructor <;> nlinarith [hCb0 n ω, vnorm_nonneg (((D n).frame (E n)).gammaH (E n) (z n ω) ω)]
  · obtain ⟨hLam, hGm, -, -⟩ := lowrank_inputs hL
    have hF := frameHyp hL
    have hi := hL.innov
    obtain ⟨c, hc0, hc⟩ := hL.ratio
    have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
      filter_upwards [hc, hL.T_tendsto.eventually_gt_atTop 0] with n hn hT
      refine ⟨hT, ?_⟩
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
      exact_mod_cast (div_pos_iff_of_pos_right hT').1 (lt_of_lt_of_le hc0 hn)
    have hTr : Tendsto (fun n => ((E n).T : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL.T_tendsto
    have hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hTr)
    have hmr : Tendsto (fun n => ((E n).m : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hTr.const_mul_atTop hc0)
      filter_upwards [hc, hpos] with n hn hp
      have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hp.1
      rw [le_div_iff₀ hT'] at hn
      linarith
    have hLs : BigOP P (fun n ω => frob (((D n).frame (E n)).Lam (E n) ω) / √((E n).T : ℝ)) :=
      BigOP.congr' hLam.sqrt fun n ω => by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
    have hGs : BigOP P (fun n ω =>
        frob (((D n).frame (E n)).Gmat (E n) (z n ω) ω) / √((E n).m : ℝ)) :=
      BigOP.congr' hGm.sqrt fun n ω => by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
    have hψ := psi_bigOP hF hpos hL.f4 hLam
    have hχn := chi_bigOP hF hpos hL.C_bigOP hLam
    have hke := keps_bigOP hF hL.C_bigOP hL.Lperp
    refine ⟨tendsto_natCast_atTop_iff.1 hmr, fun n => assF_lowrank hL n, hL.C_bigOP, ?_, hL.a, ?_, ?_⟩
    · -- `q = q_⊥ + o_p(1)`
      have hT := trDiff_littleOP hF hpos hTi J (fun n => le_rfl) hL.z_inv hLs hGs hL.opAperp
        (fun n ω s => (E n).f s ω ^ 2) (fun n ω => Real.sqrt (∑ t : Fin (E n).T, (E n).f t ω ^ 4))
        (fun n ω s => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sqrt_sum_pow4 (fun t : Fin (E n).T => (E n).f t ω) s)
        (BigOP.congr' hL.f4.sqrt fun n ω => by rw [Real.sqrt_div' _ (Nat.cast_nonneg _)])
      refine BigOP.of_abs_le_ev (hL.qperp.abs.add hT.bigOP) (Eventually.of_forall fun n ω => ?_)
      have e := ((D n).frame (E n)).sum_mul_w_sub (E n) (z n ω) ω (fun s => (E n).f s ω ^ 2)
      have hq : ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kfb (E n) (z n ω') ω') ω).q
          = ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).q
            + ((D n).frame (E n)).trDiff (E n) (z n ω) ω (fun s => (E n).f s ω ^ 2) := by
        rw [← e]
        simp only [Sample.q, Experiment.sampleK, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hq]
      refine (abs_add_le _ _).trans (le_trans ?_ (le_abs_self _))
      simp only [Pi.add_apply]
      rfl
    · -- `B̂ ≤ 2B̂_⊥ + 2z⁻²‖Υ‖‖ψ_f‖²`
      have hY := (BigOP.const_mul 2 hL.Bperp).add (BigOP.const_mul 2
        (((hGs.mul hGs).mul (hψ.mul hψ)).mul (hL.z_inv.mul hL.z_inv)))
      refine BigOP.of_abs_le_ev hY ?_
      filter_upwards [hpos] with n hp ω
      have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hp.2
      have hb := ((D n).frame (E n)).Bhat_le (E n) (z n ω) ω (hL.U_orth n)
        (fun t => (hF n).perp t ω) (hL.z_pos n ω) (opBound_frob _)
      have e1 : ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kfb (E n) (z n ω') ω') ω).Bhat
          = vnorm ((E n).fOV ω - ((D n).frame (E n)).Kfb (E n) (z n ω) ω *ᵥ (E n).fV ω) ^ 2
            / (E n).m := by
        rw [vnorm_sq]
        simp only [Sample.Bhat, avgO, Experiment.sampleK, Sample.fs, Experiment.fOV,
          Experiment.fV, dotProduct, Pi.sub_apply, sq]
        rfl
      rw [e1, abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
      refine hb.trans (le_trans (le_of_eq ?_) (le_abs_self _))
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [bhat_eq, div_sqrt_mul_div_sqrt _ _ _ hm']
      field_simp
    · -- `ε'Aε ≤ 2ε'A_⊥ε + 2z⁻²‖Υ‖‖χ‖²`
      have hY := (BigOP.const_mul 2 (hke.mul hke)).add (BigOP.const_mul 2
        (((hGs.mul hGs).mul (hχn.mul hχn)).mul (hL.z_inv.mul hL.z_inv)))
      refine BigOP.of_abs_le_ev hY ?_
      filter_upwards [hpos] with n hp ω
      have hm' : (0 : ℝ) < (E n).m := by exact_mod_cast hp.2
      have hb := ((D n).frame (E n)).epsAeps_le (E n) (z n ω) ω (hL.U_orth n)
        (fun t => (hF n).perp t ω) (hL.z_pos n ω) (opBound_frob _)
      have e1 : quadForm ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kfb (E n) (z n ω') ω') ω).A
          ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kfb (E n) (z n ω') ω') ω).eIS
          = vnorm (((D n).frame (E n)).Kfb (E n) (z n ω) ω *ᵥ (E n).epsV ω) ^ 2 / (E n).m := by
        rw [vnorm_sq, quadForm]
        simp only [Sample.A, Experiment.sampleK, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [one_div, div_eq_inv_mul]
        rfl
      rw [e1, abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
      refine hb.trans (le_trans (le_of_eq ?_) (le_abs_self _))
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [div_sqrt_mul_div_sqrt _ _ _ hm', div_sqrt_mul_div_sqrt _ _ _ hm']
      field_simp

/-- **Theorem G.2(ii)**: if `f_t = 0` for all `t`, then
`Ξ = −2γ_A'M_Λ⁻¹γ_H − γ_H'M_Λ⁻¹ΥM_Λ⁻¹γ_H + o_p(1)`. -/
theorem paper_thm_lowrank_feedback_ii [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Pd : ℕ → ℕ} {J : ℕ} {D : (n : ℕ) → LowRankDesign Ω (Pd n) J} {z C : ℕ → Ω → ℝ}
    {sigLow : ℝ} (hL : LowRankHyp P E D z C sigLow) (hf : ∀ n t ω, (E n).f t ω = 0) :
    LittleOP P (fun n ω => ((D n).frame (E n)).xiFb (E n) (z n ω) ω
      + 2 * (((D n).frame (E n)).gammaA (E n) (z n ω) ω
        ⬝ᵥ ((((D n).frame (E n)).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ ((D n).frame (E n)).gammaH (E n) (z n ω) ω))
      + ((D n).frame (E n)).gammaH (E n) (z n ω) ω
        ⬝ᵥ ((((D n).frame (E n)).Mlam (E n) (z n ω) ω)⁻¹
          *ᵥ (((D n).frame (E n)).Ups (E n) (z n ω) ω
            *ᵥ ((((D n).frame (E n)).Mlam (E n) (z n ω) ω)⁻¹
              *ᵥ ((D n).frame (E n)).gammaH (E n) (z n ω) ω)))) := by
  obtain ⟨hLam, hGm, hχ, hρ⟩ := lowrank_inputs hL
  have hF := frameHyp hL
  have hi := hL.innov
  obtain ⟨c, hc0, hc⟩ := hL.ratio
  have hpos : ∀ᶠ n in atTop, 0 < (E n).T ∧ 0 < (E n).m := by
    filter_upwards [hc, hL.T_tendsto.eventually_gt_atTop 0] with n hn hT
    refine ⟨hT, ?_⟩
    have hT' : (0 : ℝ) < (E n).T := by exact_mod_cast hT
    exact_mod_cast (div_pos_iff_of_pos_right hT').1 (lt_of_lt_of_le hc0 hn)
  have hTi : Tendsto (fun n => 1 / Real.sqrt ((E n).T : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hL.T_tendsto))
  obtain ⟨θb, θb1, hθb0, hθb10, -, -, -, hfin⟩ := theta_facts ((D 0).Θ) hL.Θ_summable
  have hΘ : ∀ n k, (D n).Θ k = (D 0).Θ k := hL.Θ_fixed
  have hlagT : ∀ n, ∑ k ∈ Finset.range (E n).T, vnorm (((D n).frame (E n)).Θ k) ≤ θb := by
    intro n
    simp only [LowRankDesign.frame, hΘ n]
    exact hfin _
  have hCm : ∀ n, Measurable (C n) := fun n => (hi n).C_meas.mono (hi n).H_le le_rfl
  have hsig : ∀ n (s : Fin (E n).T), Measurable ((E n).sig2 ((s : ℕ) + 1)) := fun n s =>
    ((hi n).sig2_meas _).mono (sup_le (hi n).H_le (iSup₂_le fun i _ =>
      ((hi n).eps_meas i).comap_le)) le_rfl
  -- `E[σ²_{s+1} | 𝓗_Z] ≤ C_Z^{1/2}`
  have hs2 : ∀ n (s : Fin (E n).T), CondLE P (E n).H ((E n).sig2 ((s : ℕ) + 1))
      (fun ω => √(C n ω)) := fun n s =>
    AssHet.garch_moment_sig2 (E := { (E n) with K := fun _ => 0 })
      { H_le := (hi n).H_le, f_meas := (hi n).f_meas, K_meas := fun _ _ => measurable_const,
        C_meas := (hi n).C_meas, eps_meas := (hi n).eps_meas, sig2_meas := (hi n).sig2_meas,
        sig2_nonneg := (hi n).sig2_nonneg, mds := (hi n).mds, sig2_def := (hi n).sig2_def,
        sigLow_pos := (hi n).sigLow_pos, sig2_low := (hi n).sig2_low,
        fourth := (hi n).fourth } s
  -- `‖γ_H‖ = O_p(1)` via `|(H_⊥)_rs| ≤ 1`
  have hγH : BigOP P (fun n ω => vnorm (((D n).frame (E n)).gammaH (E n) (z n ω) ω)) := by
    have hX : BigOP P (fun n ω => θb * (1 / ((E n).T : ℝ) * ∑ s : Fin (E n).T,
        (E n).sig2 ((s : ℕ) + 1) ω)) := by
      refine BigOP.const_mul θb (BigOP.of_condLE (fun n => (hi n).H_le) (fun n =>
        Measurable.fun_mul measurable_const (Finset.measurable_sum _ fun s _ => hsig n s))
        (fun n ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
          (hi n).sig2_nonneg _ ω))
        (U := fun n ω => √(C n ω)) (fun n => (hi n).C_meas.sqrt) (fun n => ?_) hL.C_bigOP.sqrt)
      have c := CondLE.finset_sum (Finset.univ : Finset (Fin (E n).T)) (fun s _ => hs2 n s)
        (fun s _ => hsig n s) (fun s _ => (hCm n).sqrt)
        (fun s _ ω => (hi n).sig2_nonneg _ ω) (fun s _ ω => Real.sqrt_nonneg _)
      have c' := CondLE.mul_left (w := fun _ => 1 / ((E n).T : ℝ)) (hi n).H_le c
        (Finset.measurable_sum _ fun s _ => hsig n s)
        (Finset.measurable_sum _ fun s _ => (hCm n).sqrt) measurable_const
        (fun _ => by positivity)
      refine c'.mono (fun ω => le_rfl) (fun ω => ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (E n).T with h0 | h0
      · simp [h0]
      · have : ((E n).T : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
        exact le_of_eq (by field_simp)
    refine BigOP.of_abs_le_ev hX (Eventually.of_forall fun n ω => ?_)
    have hsn : ∀ s : Fin (E n).T, 0 ≤ (E n).sig2 ((s : ℕ) + 1) ω := fun s =>
      (hi n).sig2_nonneg _ ω
    have h1 := vnorm_cross_le1 (((D n).frame (E n)).Hperp (E n) (z n ω) ω)
      (fun s => (E n).sig2 ((s : ℕ) + 1) ω) hsn ((D n).frame (E n)).Θ
    have h2 : ∀ s : Fin (E n).T, ∑ r ∈ Finset.univ.filter (s < ·),
        |((D n).frame (E n)).Hperp (E n) (z n ω) ω r s|
          * vnorm (((D n).frame (E n)).Θ ((r : ℕ) - (s : ℕ) - 1)) ≤ θb := fun s =>
      (Finset.sum_le_sum fun r _ => mul_le_of_le_one_left (vnorm_nonneg _)
        (((D n).frame (E n)).Hperp_entry_le (E n) (z n ω) ω (hL.z_pos n ω) r s)).trans
        ((sum_lag_le (fun k => vnorm (((D n).frame (E n)).Θ k)) (fun k => vnorm_nonneg _) s).trans
          (hlagT n))
    rw [abs_of_nonneg (vnorm_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    rw [FeedbackFrame.gammaH, vnorm_smul, abs_of_nonneg (by positivity)]
    calc 1 / ((E n).T : ℝ) * vnorm _ ≤ 1 / ((E n).T : ℝ) * ∑ s : Fin (E n).T,
          (E n).sig2 ((s : ℕ) + 1) ω * θb :=
        mul_le_mul_of_nonneg_left (h1.trans (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (h2 s) (hsn s))) (by positivity)
      _ = _ := by rw [← Finset.sum_mul]; ring
  -- `‖γ_A‖ = O_p(1)` via `|(A_⊥)_rs| ≤ (w_r + w_s)/2`
  have hγA : BigOP P (fun n ω => vnorm (((D n).frame (E n)).gammaA (E n) (z n ω) ω)) := by
    -- the weights `c_s = ∑_{r>s} (A_rr + A_ss)/2 ‖Θ_{r−s−1}‖`
    set cw : (n : ℕ) → Fin (E n).T → Ω → ℝ := fun n s ω =>
      ∑ r ∈ Finset.univ.filter (s < ·), (((D n).frame (E n)).Aperp (E n) (z n ω) ω r r
        + ((D n).frame (E n)).Aperp (E n) (z n ω) ω s s) / 2
          * vnorm (((D n).frame (E n)).Θ ((r : ℕ) - (s : ℕ) - 1)) with hcw
    have hcw0 : ∀ n s ω, 0 ≤ cw n s ω := fun n s ω => Finset.sum_nonneg fun r _ =>
      mul_nonneg (by
        have := ((D n).frame (E n)).Aperp_entry_le (E n) (z n ω) ω r s
        linarith [abs_nonneg (((D n).frame (E n)).Aperp (E n) (z n ω) ω r s)]) (vnorm_nonneg _)
    have hcwm : ∀ n s, Measurable[(E n).H] (cw n s) := fun n s =>
      Finset.measurable_sum _ fun r _ => ((((hF n).Aperp_meas r r).add ((hF n).Aperp_meas s s)).div_const
        2).mul measurable_const
    have hLsum : ∀ n ω, ∑ s, cw n s ω ≤ θb
        * ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).Lhat := by
      intro n ω
      set A := ((D n).frame (E n)).Aperp (E n) (z n ω) ω with hA
      set v : ℕ → ℝ := fun k => vnorm (((D n).frame (E n)).Θ k) with hv
      have hv0 : ∀ k, 0 ≤ v k := fun k => vnorm_nonneg _
      have hL' : ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).Lhat
          = ∑ s, A s s := rfl
      have e1 : ∑ s, cw n s ω = (1 / 2) * ∑ s, A s s * ∑ r ∈ Finset.univ.filter (s < ·),
            v ((r : ℕ) - (s : ℕ) - 1)
          + (1 / 2) * ∑ r, A r r * ∑ s ∈ Finset.univ.filter (· < r), v ((r : ℕ) - (s : ℕ) - 1) := by
        have h1 : ∀ s : Fin (E n).T, cw n s ω = 1 / 2 * (A s s * ∑ r ∈ Finset.univ.filter (s < ·),
            v ((r : ℕ) - (s : ℕ) - 1)) + 1 / 2 * ∑ r ∈ Finset.univ.filter (s < ·),
              A r r * v ((r : ℕ) - (s : ℕ) - 1) := by
          intro s
          simp only [hcw, hv, hA, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
        have h2 : ∑ s : Fin (E n).T, ∑ r ∈ Finset.univ.filter (s < ·),
              A r r * v ((r : ℕ) - (s : ℕ) - 1)
            = ∑ r : Fin (E n).T, A r r * ∑ s ∈ Finset.univ.filter (· < r),
              v ((r : ℕ) - (s : ℕ) - 1) := by
          simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, h2]
      rw [e1, hL']
      have b1 : ∑ s, A s s * ∑ r ∈ Finset.univ.filter (s < ·), v ((r : ℕ) - (s : ℕ) - 1)
          ≤ ∑ s, A s s * θb := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left ((sum_lag_le v hv0 s).trans (hlagT n))
          (((D n).frame (E n)).Aperp_entry_le (E n) (z n ω) ω s s |> fun h => by
            have := abs_nonneg (A s s); linarith)
      have b2 : ∑ r, A r r * ∑ s ∈ Finset.univ.filter (· < r), v ((r : ℕ) - (s : ℕ) - 1)
          ≤ ∑ r, A r r * θb := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left ((sum_lag_le' v hv0 r).trans (hlagT n))
          (((D n).frame (E n)).Aperp_entry_le (E n) (z n ω) ω r r |> fun h => by
            have := abs_nonneg (A r r); linarith)
      rw [← Finset.sum_mul] at b1 b2
      linarith
    have hX : BigOP P (fun n ω => ∑ s : Fin (E n).T, (E n).sig2 ((s : ℕ) + 1) ω * cw n s ω) := by
      refine BigOP.of_condLE (fun n => (hi n).H_le) (fun n =>
        Finset.measurable_sum _ fun s _ => (hsig n s).mul ((hcwm n s).mono (hi n).H_le le_rfl))
        (fun n ω => Finset.sum_nonneg fun s _ => mul_nonneg ((hi n).sig2_nonneg _ ω) (hcw0 n s ω))
        (U := fun n ω => √(C n ω) * ∑ s, cw n s ω)
        (fun n => (hi n).C_meas.sqrt.mul (Finset.measurable_sum _ fun s _ => hcwm n s))
        (fun n => ?_) (BigOP.of_abs_le_ev (BigOP.const_mul θb (hL.C_bigOP.sqrt.mul hL.Lperp))
          (Eventually.of_forall fun n ω => ?_))
      · have c := CondLE.finset_sum (Finset.univ : Finset (Fin (E n).T))
          (fun s _ => (CondLE.mul_left (w := cw n s) (hi n).H_le (hs2 n s) (hsig n s)
            (hCm n).sqrt (hcwm n s) (hcw0 n s)))
          (fun s _ => ((hcwm n s).mono (hi n).H_le le_rfl).mul (hsig n s))
          (fun s _ => ((hcwm n s).mono (hi n).H_le le_rfl).mul (hCm n).sqrt)
          (fun s _ ω => mul_nonneg (hcw0 n s ω) ((hi n).sig2_nonneg _ ω))
          (fun s _ ω => mul_nonneg (hcw0 n s ω) (Real.sqrt_nonneg _))
        refine c.mono (fun ω => le_of_eq (Finset.sum_congr rfl fun s _ => mul_comm _ _))
          (fun ω => le_of_eq ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      · rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun s _ => hcw0 n s ω))]
        refine le_trans ?_ (le_abs_self _)
        simp only [Pi.mul_apply]
        calc √(C n ω) * ∑ s, cw n s ω ≤ √(C n ω) * (θb *
            ((E n).sampleK (fun ω' => ((D n).frame (E n)).Kperp (E n) (z n ω') ω') ω).Lhat) :=
              mul_le_mul_of_nonneg_left (hLsum n ω) (Real.sqrt_nonneg _)
          _ = _ := by ring
    refine BigOP.of_abs_le_ev hX (Eventually.of_forall fun n ω => ?_)
    have hsn : ∀ s : Fin (E n).T, 0 ≤ (E n).sig2 ((s : ℕ) + 1) ω := fun s =>
      (hi n).sig2_nonneg _ ω
    have h1 := vnorm_cross_le1 (((D n).frame (E n)).Aperp (E n) (z n ω) ω)
      (fun s => (E n).sig2 ((s : ℕ) + 1) ω) hsn ((D n).frame (E n)).Θ
    rw [abs_of_nonneg (vnorm_nonneg _), abs_of_nonneg (Finset.sum_nonneg fun s _ =>
      mul_nonneg (hsn s) (hcw0 n s ω))]
    rw [FeedbackFrame.gammaA]
    refine h1.trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
        (((D n).frame (E n)).Aperp_entry_le (E n) (z n ω) ω r s) (vnorm_nonneg _)) (hsn s))
  -- the remaining `O_p(1)` factors
  have hGO : BigOP P (fun n ω => frob (((D n).frame (E n)).Gmat (E n) (z n ω) ω) ^ 2
      / (E n).m) := hGm
  have hXp := (lowrank_xiPerp_littleOP hF hL.C_bigOP hL.opAperp hL.qperp hL.Lperp hL.Bperp)
  have hLs : BigOP P (fun n ω => frob (((D n).frame (E n)).Lam (E n) ω) / √((E n).T : ℝ)) :=
    BigOP.congr' hLam.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
  have hGs : BigOP P (fun n ω =>
      frob (((D n).frame (E n)).Gmat (E n) (z n ω) ω) / √((E n).m : ℝ)) :=
    BigOP.congr' hGm.sqrt fun n ω => by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opBound_frob _).1]
  have hT2 := trDiff_littleOP hF hpos hTi J (fun n => le_rfl) hL.z_inv hLs hGs hL.opAperp
    (fun n ω s => (E n).eps ((s : ℕ) + 1) ω ^ 2)
    (fun n ω => Real.sqrt (∑ t : Fin (E n).T, (E n).eps ((t : ℕ) + 1) ω ^ 4))
    (fun n ω s => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sqrt_sum_pow4 (fun t : Fin (E n).T => (E n).eps ((t : ℕ) + 1) ω) s)
    (BigOP.congr' (bigOP_eps4 hi hL.C_bigOP).sqrt fun n ω => by
      rw [Real.sqrt_div' _ (Nat.cast_nonneg _)])
  have hz := hL.z_inv
  have ha := hχ
  have hb := hρ
  -- the bound `|target| ≤ r`, with `a = χ + γ_H`, `b = ϱ + γ_A`
  have hr := ((((((((hXp.of_abs_le (X := fun n ω => |((D n).frame (E n)).xiPerp (E n) (z n ω) ω|)
      fun n ω => le_of_eq (abs_abs _)).add hT2).add
    ((hb.mul_bigOP (hz.mul ha.bigOP)).const_mul 2)).add
    ((hb.mul_bigOP (hz.mul hγH)).const_mul 2)).add
    ((ha.mul_bigOP (hz.mul hγA)).const_mul 2)).add
    (ha.mul_bigOP (((hz.mul hGO).mul hz).mul ha.bigOP))).add
    (ha.mul_bigOP (((hz.mul hGO).mul hz).mul hγH))).add
    (ha.mul_bigOP (((hz.mul hGO).mul hz).mul hγH)))
  refine LittleOP.of_abs_le_ev hr (Eventually.of_forall fun n ω => ?_)
  set Fr := (D n).frame (E n) with hFr
  have hzp := hL.z_pos n ω
  have hU := hL.U_orth n
  have hperp := fun t => (hF n).perp t ω
  have hψ0 : Fr.psiF (E n) (z n ω) ω = 0 := by
    ext i; simp [hFr, FeedbackFrame.psiF, hf n, Matrix.mulVec, dotProduct]
  have hg0 : Fr.gPerp (E n) (z n ω) ω = 0 := by
    ext t
    simp [hFr, FeedbackFrame.gPerp, hf n, Matrix.mulVec, dotProduct]
  have hT10 : Fr.trDiff (E n) (z n ω) ω (fun s => (E n).f s ω * (E n).eps ((s : ℕ) + 1) ω) = 0 := by
    simp [FeedbackFrame.trDiff, hf n, Matrix.trace]
  have hx := Fr.xiFb_eq (E n) (z n ω) ω hU hperp hzp
  rw [hT10, hψ0] at hx
  simp only [FeedbackFrame.xiRem, hψ0, hg0, zero_dotProduct, mul_zero, sub_zero, add_zero,
    zero_mul] at hx
  set γH := Fr.gammaH (E n) (z n ω) ω
  set γA := Fr.gammaA (E n) (z n ω) ω
  set χ := Fr.chi (E n) (z n ω) ω
  set ϱ := Fr.rho (E n) (z n ω) ω
  set Mi := (Fr.Mlam (E n) (z n ω) ω)⁻¹
  set Υ := Fr.Ups (E n) (z n ω) ω
  have hχe : χ = (χ + γH) - γH := by abel
  have hϱe : ϱ = (ϱ + γA) - γA := by abel
  set a := χ + γH with hadef
  set b := ϱ + γA with hbdef
  have hMi : OpBound Mi (1 / z n ω) := Fr.Mlam_inv_opBound (E n) (z n ω) ω hzp
  have hG := opBound_frob (Fr.Gmat (E n) (z n ω) ω)
  have hΥ : OpBound Υ (frob (Fr.Gmat (E n) (z n ω) ω) ^ 2 / (E n).m) := by
    refine ((hG.transpose.mul hG).smul (1 / ((E n).m : ℝ))).mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity)]; ring
  have dM : ∀ x y : Fin J → ℝ, |x ⬝ᵥ (Mi *ᵥ y)| ≤ vnorm x * (1 / z n ω * vnorm y) :=
    fun x y => (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hMi.2 _) (vnorm_nonneg _))
  have dN : ∀ x y : Fin J → ℝ, |x ⬝ᵥ (Mi *ᵥ (Υ *ᵥ (Mi *ᵥ y)))| ≤ vnorm x * (1 / z n ω
      * (frob (Fr.Gmat (E n) (z n ω) ω) ^ 2 / (E n).m * (1 / z n ω * vnorm y))) := fun x y =>
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left ((hMi.2 _).trans
      (mul_le_mul_of_nonneg_left ((hΥ.2 _).trans (mul_le_mul_of_nonneg_left (hMi.2 _) hΥ.1))
        (by positivity))) (vnorm_nonneg _))
  rw [hx, hχe, hϱe]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  have e1 := dM b a; have e2 := dM b γH; have e3 := dM γA a; have e4 := dM γA γH
  have e5 := dN a a; have e6 := dN a γH; have e7 := dN γH a; have e8 := dN γH γH
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp e1, abs_le.mp e2, abs_le.mp e3, abs_le.mp e5,
    abs_le.mp e6, abs_le.mp e7, le_abs_self (Fr.xiPerp (E n) (z n ω) ω),
    neg_abs_le (Fr.xiPerp (E n) (z n ω) ω),
    le_abs_self (Fr.trDiff (E n) (z n ω) ω (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2)),
    neg_abs_le (Fr.trDiff (E n) (z n ω) ω (fun s => (E n).eps ((s : ℕ) + 1) ω ^ 2))]

end LimitsToLearning
