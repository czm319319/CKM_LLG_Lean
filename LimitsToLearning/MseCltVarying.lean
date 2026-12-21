import LimitsToLearning.Pivotal

/-!
# Lemma I.1 and Theorem I.2

This file proves Theorem I.2 (`paper_main_th_r`) and Lemma I.1 (`paper_lem_MSE_CLT`).

* `paper_main_th_r` assumes the moment conditions of Lemma E.2, Assumption 11 and the martingale
  conditions (E.10) with limit `1` for the array summing to `Λ_T`. It does not assume the
  conditions of Lemma I.1 (`MseCltConditions`) or `[StandardBorelSpace Ω]`.
* `paper_lem_MSE_CLT` lets each of `a₁, a₂, A₁, A₂, A₃` be, for every `T`, identically zero or
  nonzero a.s. As in the proof of Lemma I.1, the sequence splits into the at most `2⁵`
  subsequences on which the set of retained arrays is fixed, and `lem_MSE_CLT_fixed_pattern`
  (CLT.lean) applies along each of them.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

namespace MseCltVarying

/-! ## Hypotheses of Lemma I.1 with a pattern of retained arrays that varies with `n` -/

/-- The martingale conditions (E.10) of `MartCond`, with a limit `v n` that may depend
on the sample size (needed when the set of retained forms, hence `|q|²` restricted to it, varies
with `n`). Same fields as `MartCond`, with `v` replaced by `v n`. -/
structure MartCondV (P : Measure Ω) (T : ℕ → ℕ) (H : ℕ → MeasurableSpace Ω)
    (e : (n : ℕ) → Fin (T n) → Ω → ℝ) (σ2 : ℝ)
    (ℓ : (n : ℕ) → Ω → Fin (T n) → ℝ) (M : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (T n)) ℝ)
    (v : ℕ → ℝ) : Prop where
  pqv : LittleOP P (fun n ω =>
    ∑ t, (lqB (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t ^ 2 + 2 * M n ω t t ^ 2) - v n)
  lindeberg : ∀ η : ℝ, 0 < η → ∃ L : (n : ℕ) → Fin (T n) → Ω → ℝ,
    (∀ n t ω, 0 ≤ L n t ω) ∧
    (∀ n t, Measurable[arrayFiltration (H n) (e n) t] (L n t)) ∧
    (∀ n t, CondEq (mΩ := mΩ) P (arrayFiltration (H n) (e n) t)
      (fun ω => Set.indicator {x : ℝ | η < |x|} (fun x => x ^ 2)
        (lqDelta (ℓ n ω) (M n ω) (normU σ2 (e n) ω) t))
      (L n t)) ∧
    LittleOP P (fun n ω => ∑ t, L n t ω)

/-- Hypotheses of Lemma I.1, for a sequence of experiments, with retained linear arrays
`SL n ⊆ {a₁, a₂}` and retained quadratic arrays `SQ n ⊆ {A₁, A₂, A₃}` that may depend on the
sample size `n`:
* Assumption 4 for every `n` and the third/fourth conditional moments of Lemma E.2 (the moment
  conditions of Lemma E.2);
* at every `n`, each array is either nonzero a.s. (retained, `k ∈ SL n` / `k ∈ SQ n`) or zero
  a.s. ("identically zero", omitted);
* negligibility (E.8) of the retained arrays (the ratio is set to `0` at the sample sizes where
  the array is omitted);
* the martingale conditions of Lemma E.3 for every Cramér–Wold projection of the forms retained
  at `n`, with `Γ = I`, so the limit is `|q|²` over the retained forms;
* `σ_MSE` bounded away from zero in probability.
With `SL`, `SQ` constant this is `MseCltConditions`. -/
structure MseCltConditionsVar (P : Measure Ω) (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (SL : ℕ → Finset (Fin 2)) (SQ : ℕ → Finset (Fin 3)) : Prop where
  homosk : ∀ n, AssHomosk P (E n) sigEps δ Cmom
  third : ∀ n t, CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0)
  fourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
    (fun _ => 3 * sigEps ^ 2)
  lin_ret : ∀ n, ∀ k ∈ SL n, ∀ᵐ ω ∂P, (E n).mseLin ω k ≠ 0
  lin_omit : ∀ n, ∀ k ∉ SL n, ∀ᵐ ω ∂P, (E n).mseLin ω k = 0
  quad_ret : ∀ n, ∀ k ∈ SQ n, ∀ᵐ ω ∂P, (E n).mseQuad ω k ≠ 0
  quad_omit : ∀ n, ∀ k ∉ SQ n, ∀ᵐ ω ∂P, (E n).mseQuad ω k = 0
  neg_lin : ∀ k : Fin 2, LittleOP P (fun n ω =>
    if k ∈ SL n then maxSq ((E n).mseLin ω k) / eucSq ((E n).mseLin ω k) else 0)
  neg_quad : ∀ k : Fin 3, LittleOP P (fun n ω => if k ∈ SQ n then
    opNorm ((E n).mseQuad ω k) ^ 2 / ((E n).mseQuad ω k * (E n).mseQuad ω k).trace else 0)
  mart : ∀ (qL : Fin 2 → ℝ) (qQ : Fin 3 → ℝ),
    MartCondV P (fun n => (E n).T + (E n).m) (fun n => (E n).H) (fun n => (E n).evec) sigEps
      (fun n ω => cwLin (SL n) ((E n).mseLin ω) qL)
      (fun n ω => cwQuad (SQ n) ((E n).mseQuad ω) qQ)
      (fun n => ∑ k ∈ SL n, qL k ^ 2 + ∑ k ∈ SQ n, qQ k ^ 2)
  nondeg : AwayFromZeroInProb P (fun n ω => (E n).sigMSE sigEps ω)

/-! ## Passing to a subsequence -/

omit mΩ in
/-- A sequence converges if it converges along the increasing enumeration of every infinite
fibre of a map `c : ℕ → ι` into a finite type (finite fibres are eventually left). -/
lemma tendsto_of_fibres {α ι : Type*} [TopologicalSpace α] [Finite ι] (u : ℕ → α) (x : α)
    (c : ℕ → ι)
    (h : ∀ i, {n | c n = i}.Infinite →
      Tendsto (fun k => u (Nat.nth (fun n => c n = i) k)) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  classical
  rw [tendsto_def]
  intro U hU
  have hfib : ∀ i, ∀ᶠ n in atTop, c n = i → u n ∈ U := by
    intro i
    by_cases hinf : {n | c n = i}.Infinite
    · obtain ⟨N, hN⟩ := eventually_atTop.1 ((h i hinf).eventually hU)
      filter_upwards [eventually_ge_atTop (Nat.nth (fun n => c n = i) N)] with n hn hcn
      have hn' : Nat.nth (fun n => c n = i) (Nat.count (fun n => c n = i) n) = n :=
        Nat.nth_count hcn
      rw [← hn']
      refine hN _ ?_
      by_contra hlt
      have := Nat.nth_strictMono hinf (not_le.1 hlt)
      rw [hn'] at this
      omega
    · obtain ⟨B, hB⟩ := (Set.not_infinite.1 hinf).bddAbove
      filter_upwards [eventually_gt_atTop B] with n hn hcn
      exact absurd (hB hcn) (not_le.2 hn)
  filter_upwards [Filter.eventually_all.2 hfib] with n hn
  exact hn (c n) rfl

lemma littleOP_comp {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : LittleOP P X)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : LittleOP P (fun k => X (φ k)) :=
  fun ε hε => (hX ε hε).comp hφ.tendsto_atTop

lemma awayFromZero_comp {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : AwayFromZeroInProb P X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    AwayFromZeroInProb P (fun k => X (φ k)) := by
  obtain ⟨c, hc, h⟩ := hX
  exact ⟨c, hc, h.comp hφ.tendsto_atTop⟩

/-- Along a subsequence on which the limit is constant, `MartCondV` is `MartCond`. -/
lemma MartCondV.subseq {P : Measure Ω} {T : ℕ → ℕ} {H : ℕ → MeasurableSpace Ω}
    {e : (n : ℕ) → Fin (T n) → Ω → ℝ} {σ2 : ℝ}
    {ℓ : (n : ℕ) → Ω → Fin (T n) → ℝ} {M : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (T n)) ℝ}
    {v : ℕ → ℝ} (h : MartCondV P T H e σ2 ℓ M v) {φ : ℕ → ℕ} (hφ : StrictMono φ) {c : ℝ}
    (hv : ∀ k, v (φ k) = c) :
    MartCond P (fun k => T (φ k)) (fun k => H (φ k)) (fun k => e (φ k)) σ2
      (fun k => ℓ (φ k)) (fun k => M (φ k)) c where
  pqv := by
    have := littleOP_comp h.pqv hφ
    simp only [hv] at this
    exact this
  lindeberg η hη := by
    obtain ⟨L, hL0, hLm, hLc, hLs⟩ := h.lindeberg η hη
    exact ⟨fun k => L (φ k), fun k => hL0 (φ k), fun k => hLm (φ k), fun k => hLc (φ k),
      littleOP_comp hLs hφ⟩

/-- Along a subsequence on which the pattern is `(L, Q)`, the varying-pattern conditions are
`MseCltConditions` with `SL = L`, `SQ = Q`. -/
lemma MseCltConditionsVar.subseq {P : Measure Ω} {E : ℕ → Experiment Ω} {sigEps δ Cmom : ℝ}
    {SL : ℕ → Finset (Fin 2)} {SQ : ℕ → Finset (Fin 3)}
    (h : MseCltConditionsVar P E sigEps δ Cmom SL SQ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : Finset (Fin 2)} {Q : Finset (Fin 3)} (hL : ∀ k, SL (φ k) = L) (hQ : ∀ k, SQ (φ k) = Q) :
    MseCltConditions P (fun k => E (φ k)) sigEps δ Cmom L Q where
  homosk k := h.homosk (φ k)
  third k := h.third (φ k)
  fourth k := h.fourth (φ k)
  lin_ret k j hj := h.lin_ret (φ k) j (by rw [hL k]; exact hj)
  lin_omit k j hj := h.lin_omit (φ k) j (by rw [hL k]; exact hj)
  quad_ret k j hj := h.quad_ret (φ k) j (by rw [hQ k]; exact hj)
  quad_omit k j hj := h.quad_omit (φ k) j (by rw [hQ k]; exact hj)
  neg_lin j hj := by
    have := littleOP_comp (h.neg_lin j) hφ
    simp only [hL, hj, ite_true] at this
    exact this
  neg_quad j hj := by
    have := littleOP_comp (h.neg_quad j) hφ
    simp only [hQ, hj, ite_true] at this
    exact this
  mart qL qQ := by
    have := (h.mart qL qQ).subseq hφ (c := ∑ k ∈ L, qL k ^ 2 + ∑ k ∈ Q, qQ k ^ 2)
      (fun k => by simp only [hL, hQ])
    simp only [hL, hQ] at this
    exact this
  nondeg := awayFromZero_comp h.nondeg hφ

/-- The statistic of Lemma I.1 is measurable under Assumption 4. -/
lemma measurable_mseStat {P : Measure Ω} {F : Experiment Ω} {sigEps δ Cmom : ℝ}
    (hA : AssHomosk P F sigEps δ Cmom) (s : ℝ) :
    Measurable (fun ω => Real.sqrt (F.T : ℝ) / F.sigMSE s ω
      * (((F.sample ω).mse - (F.sample ω).Bhat) / (1 + (F.sample ω).Lhat) - s)) := by
  have hle := hA.H_le
  have hK : ∀ i j, Measurable (fun ω => F.K ω i j) := fun i j => (hA.K_meas i j).mono hle le_rfl
  have hf : ∀ t, Measurable (F.f t) := fun t => (hA.f_meas t).mono hle le_rfl
  have he := hA.eps_meas
  have hmse : Measurable fun ω => (F.sample ω).mse := by
    simp only [Sample.mse, avgO, Sample.yO, Sample.fhat, Sample.yIS, Experiment.sample,
      Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (Finset.measurable_sum _ fun t _ => (((hf _).add (he _)).sub
      (Finset.measurable_sum _ fun s _ => (hK t s).mul ((hf _).add (he _)))).pow_const 2).div_const _
  have hB : Measurable[F.H] fun ω => (F.sample ω).Bhat := F.measurable_Bhat hA.K_meas hA.f_meas
  have hL : Measurable[F.H] fun ω => (F.sample ω).Lhat := F.measurable_Lhat hA.K_meas
  have hKg : ∀ t, Measurable[F.H] (fun ω => ((F.K ω)ᵀ *ᵥ F.gvec ω) t) := fun t => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun i _ =>
      (hA.K_meas i t).mul (F.measurable_gvec hA.K_meas hA.f_meas i)
  have hV : Measurable[F.H] (fun ω => F.sigV2 ω) := by
    unfold Experiment.sigV2
    exact measurable_const.mul
      (measurable_trace_mul_self (Experiment.measurable_KtK hA.K_meas))
  have hI : Measurable[F.H] (fun ω => F.sigI2 ω) := by
    unfold Experiment.sigI2; exact measurable_const.mul (measurable_eucSq hKg)
  have hIO : Measurable[F.H] (fun ω => F.sigIO2 s ω) := by
    unfold Experiment.sigIO2; exact measurable_const.mul (hB.add (measurable_const.mul hL))
  have hσ : Measurable[F.H] (fun ω => F.sigMSE s ω) := by
    unfold Experiment.sigMSE Experiment.sigMSE2
    exact ((((measurable_const.add (measurable_const.mul hV)).add (measurable_const.mul hI)).add
      (measurable_const.mul hIO)).div ((measurable_const.add hL).pow_const 2)).sqrt
  exact (measurable_const.div (hσ.mono hle le_rfl)).mul
    (((hmse.sub (hB.mono hle le_rfl)).div (measurable_const.add (hL.mono hle le_rfl))).sub
      measurable_const)

end MseCltVarying

open MseCltVarying

/-! ## Theorem I.2 -/

/-- Theorem I.2: under the moment conditions of Lemma E.2 (Assumption 4,
`E[ε_t³ | 𝒢_{t−1}] = 0`, `E[ε_t⁴ | 𝒢_{t−1}] = 3σ_ε⁴`), Assumption 11 (`σ_{R²}` bounded away from
zero in probability) and the predictable-quadratic-variation and conditional Lindeberg
conditions (E.10) with limit `1` for the array summing to `Λ_T` (I.14), as `T, T_OOS → ∞`: for
every `α ≤ 0`, `limsup P(√T_OOS (R̃²_* − R̂²_LB)/σ_{R²} < α) ≤ Φ(α)`.

The conditions of Lemma I.1 (`MseCltConditions`: retained arrays, negligibility, Cramér–Wold
martingale conditions, nondegeneracy of `σ_MSE`) and `[StandardBorelSpace Ω]` are not assumed.
Assumption 11 is a hypothesis of the theorem, but the proof does not use it (`_hnondeg`).
Proof: `lambdaT_tendsto_of_caseA` (the unconditional CLT for `Λ_T`, from
`Assumed.HallHeydeCor31`) composed with `limsup_stat_le_of_lambdaT` (the step from the CLT for
`Λ_T` to the one-sided bound). -/
theorem paper_main_th_r (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (hT : Tendsto (fun n => (E n).T) atTop atTop) (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom)
    (hthird : ∀ n t,
      CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0))
    (hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
      (fun _ => 3 * sigEps ^ 2))
    (_hnondeg : AwayFromZeroInProb P (fun n ω => (E n).sigR2 sigEps ω))
    (hLam : MartCond P (fun n => (E n).T + (E n).m) (fun n => (E n).H) (fun n => (E n).evec)
      sigEps (fun n ω => (E n).lamLin sigEps ω) (fun n ω => (E n).lamMat sigEps ω) 1) :
    ∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | Real.sqrt ((E n).m : ℝ)
          * ((E n).Rtilde2 sigEps ω - ((E n).sample ω).RLB) / (E n).sigR2 sigEps ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) :=
  limsup_stat_le_of_lambdaT E sigEps δ Cmom hm hA hfourth _ (Eventually.of_forall fun _ _ => rfl)
    (lambdaT_tendsto_of_caseA hHH E sigEps δ Cmom
      ((hT.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)) hA hthird hfourth hLam)

/-! ## Lemma I.1 -/

/-- Lemma I.1: suppose the moment conditions of Lemma E.2 hold; the coefficient arrays
`a₁, a₂, A₁, A₂, A₃` of (I.9) are each, for every sample size, either identically zero (a.s.) or
nonzero a.s. (the retained ones at `n` are `SL n`, `SQ n`, which may vary with `n`), and the
retained ones satisfy the negligibility condition (E.8) and the martingale conditions of
Lemma E.3; `σ_MSE` is bounded away from zero in probability. Then
`(√T/σ_MSE){(MSE_OOS(f̂) − 𝓑̂)/(1 + 𝓛̂) − σ_ε²} ⇒ N(0, 1)`.

The hypotheses are `MseCltConditionsVar`. Proof, as in the paper: along each of the at most `2⁵`
subsequences on which `(SL n, SQ n)` is fixed and which is infinite, `lem_MSE_CLT_fixed_pattern`
applies; a sequence of laws converges if it does along each set of a finite cover of `ℕ`
(`tendsto_of_fibres`). The named input `Assumed.HallHeydeCor31` and the standing assumption
`[StandardBorelSpace Ω]` (which provides the regular conditional probability `condExpKernel`)
are those of `lem_MSE_CLT_fixed_pattern`. -/
theorem paper_lem_MSE_CLT [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    (SL : ℕ → Finset (Fin 2)) (SQ : ℕ → Finset (Fin 3))
    (h : MseCltConditionsVar P E sigEps δ Cmom SL SQ) :
    TendstoInDistribution
      (fun n ω => Real.sqrt ((E n).T : ℝ) / (E n).sigMSE sigEps ω
        * ((((E n).sample ω).mse - ((E n).sample ω).Bhat) / (1 + ((E n).sample ω).Lhat)
          - sigEps))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  classical
  refine ⟨fun n => (measurable_mseStat (h.homosk n) sigEps).aemeasurable, aemeasurable_id, ?_⟩
  refine tendsto_of_fibres _ _ (fun n => (SL n, SQ n)) fun i hinf => ?_
  set p : ℕ → Prop := fun n => (SL n, SQ n) = i with hp
  have hφ : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hpat : ∀ k, (SL (Nat.nth p k), SQ (Nat.nth p k)) = i := Nat.nth_mem_of_infinite hinf
  have hsub := lem_MSE_CLT_fixed_pattern hHH (fun k => E (Nat.nth p k)) sigEps δ Cmom i.1 i.2
    (h.subseq hφ (fun k => by rw [← hpat k]) (fun k => by rw [← hpat k]))
  exact hsub.tendsto

end LimitsToLearning
