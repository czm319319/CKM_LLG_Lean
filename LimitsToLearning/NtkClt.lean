import LimitsToLearning.Ntk
import LimitsToLearning.Pivotal
import LimitsToLearning.Merged

/-!
# Theorems I.3 and M.2: the NTK confidence bound

Proves Theorem I.3 (`paper_thm_ntk_clt_app`) and Theorem M.2 (`paper_thm_ntk_clt_main`).

## Encoding

* The penalty grid `𝒵` is `grid : ι → ℝ` with `ι` a fixed finite type. The paper's condition
  `𝒵 ⊂ [z₀, ∞)`, `z₀ > 0`, is not assumed: the proof does not use it (Lean's matrix inverse is
  total).
* The reporting penalty is `grid (zhat n ω)`: `zhat n` is `𝓗_ℰ`-measurable (it is selected
  without the training and evaluation outcomes, and by Assumption 13 it is a function of `θ₀`,
  the signals and the feature-learning sample).
* `ntkGridSeq E₀ Θ F grid zhat n` is the NTK experiment at the reporting penalty (weights
  `𝒦̂_ℰ = 𝒦̂_ℰ(z)`, field `𝓗_ℰ`); `ntkGridK F grid n u = 𝒦̂_ℰ(u)` are the grid weights, so the
  forecast at grid point `u` is `ntkSeq E₀ Θ F (fun _ _ => grid u)` (same samples, `𝓗_ℰ`).
* The observables of Appendix I.5 are those of `ConfidenceBound.lean` for this experiment:
  `M = mse`, `D = Sample.D`, `C = pivC`, `x̄ = xbar (ntkGridK F grid n)`, `σ_V² = sigV2`,
  `A₂ = pivA2`, `A₁ = pivA1` (`‖q̂_OOS‖²/T = T T_OOS⁻²‖𝒦̂_ℰ'(f̂ − y_OOS)‖² = Qhat`: the NTK
  `q̂_OOS` carries the factor `T/T_OOS`, so this is the convention stated after (I.36)),
  `σ̂²_{R²,ℰ} = sigHat2 (ntkGridK F grid n)` (I.43), and
  `R̂²_{LB,ℰ} = 1 − M/{D(1 + 𝓛̂_ℰ)} = Sample.RLB` (M.7).
* Case (a) of Theorem I.1 fixes the reporting penalty as an index `z : ι` with
  `Kg n z = (E n).K`; here it is random. `ntkGridOpt` re-indexes the grid over `Option ι`
  (`none` ↦ the reporting weights `𝒦̂_ℰ(ẑ)`, `some u` ↦ `𝒦̂_ℰ(u)`), and
  `Experiment.sigHat_option_eq` shows that `σ̂` does not change (`ẑ(ω) ∈ 𝒵`).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Matrix

section Defs

variable {Ω : Type}

/-- The grid weights `𝒦̂_ℰ(u)`, `u ∈ 𝒵`, of experiment `n`. -/
noncomputable def ntkGridK {E₀ : ℕ → Experiment Ω} (F : (n : ℕ) → NtkFeatures (E₀ n))
    {ι : Type} (grid : ι → ℝ) (n : ℕ) (u : ι) : Ω → Matrix (Fin (E₀ n).m) (Fin (E₀ n).T) ℝ :=
  (F n).K (fun _ => grid u)

/-- The NTK experiments at the reporting penalty `grid (zhat n ω)` (`𝒦̂_ℰ = 𝒦̂_ℰ(z)`). -/
noncomputable def ntkGridSeq (E₀ : ℕ → Experiment Ω) (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) {ι : Type} (grid : ι → ℝ) (zhat : ℕ → Ω → ι) :
    ℕ → Experiment Ω :=
  ntkSeq E₀ Θ F (fun n ω => grid (zhat n ω))

/-- The grid re-indexed over `Option ι`: `none` is the reporting penalty (the
weights of `ntkGridSeq`), `some u` the grid point `u`. In this form the grid contains the
reporting weights at a fixed index, as `paper_main_th_main_text_case_a` requires. -/
noncomputable def ntkGridOpt (E₀ : ℕ → Experiment Ω) (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) {ι : Type} (grid : ι → ℝ) (zhat : ℕ → Ω → ι) (n : ℕ) :
    Option ι → Ω → Matrix (Fin (ntkGridSeq E₀ Θ F grid zhat n).m)
      (Fin (ntkGridSeq E₀ Θ F grid zhat n).T) ℝ :=
  fun o => o.elim (ntkGridSeq E₀ Θ F grid zhat n).K (ntkGridK F grid n)

end Defs

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Re-indexing the penalty grid over `Option ι`: if the reporting weights are
the grid weights at a (random) grid point, `E.K ω = Kg (zh ω) ω`, then adding them to the grid
as the index `none` does not change `x̄`, hence not `σ̂_{R²}` (the minimum over `𝒵` already
contains the value at `zh ω`). Used by `paper_thm_ntk_clt_app`. -/
theorem Experiment.sigHat_option_eq (E : Experiment Ω) {ι : Type} [Fintype ι]
    (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (zh : Ω → ι)
    (hK : ∀ ω, E.K ω = Kg (zh ω) ω) (ω : Ω) :
    E.sigHat (fun o : Option ι => o.elim E.K Kg) ω = E.sigHat Kg ω := by
  have : Nonempty ι := ⟨zh ω⟩
  set g : Option ι → ℝ := fun o => ((E.withK (o.elim E.K Kg)).sample ω).mse
    / (1 + ((E.withK (o.elim E.K Kg)).sample ω).Lhat) with hg
  have hnone : g none = g (some (zh ω)) := by
    simp only [hg, Option.elim, Experiment.withK, Experiment.sample, hK ω]
  have hx : E.xbar (fun o : Option ι => o.elim E.K Kg) ω = E.xbar Kg ω := by
    change (⨅ o, g o) = ⨅ u, g (some u)
    refine le_antisymm (le_ciInf fun u => ciInf_le (Set.finite_range g).bddBelow (some u))
      (le_ciInf fun o => ?_)
    rcases o with _ | u
    · rw [hnone]; exact ciInf_le (Set.finite_range _).bddBelow (zh ω)
    · exact ciInf_le (Set.finite_range _).bddBelow u
  simp only [Experiment.sigHat, Experiment.sigHat2]
  rw [hx]

/-- Theorem I.3 (the full statement of Theorem M.2). Hypotheses, for the NTK experiments
`E n = ntkGridSeq E₀ Θ F grid zhat n` (field `𝓗_ℰ`, weights `𝒦̂_ℰ` at the reporting penalty):
* from Assumption 13, the measurability of the features (`hF`) and of the reporting penalty
  (`hzhat`). The independence clause of Assumption 13 and the grid condition
  `𝒵 ⊂ [z₀, ∞)`, `z₀ > 0`, are not assumed: the proof does not use them (the moment
  conditions are assumed directly given `𝓗_ℰ ∨ 𝒢_{t−1}`, and Lean's matrix inverse is total);
* the moment conditions for `t ≥ 1`, given `𝓗_ℰ ∨ 𝒢_{t−1}` (Lean `(E n).G (t−1)`):
  `E ε_t = 0`, `E ε_t² = σ_ε² > 0`, `E|ε_t|^{4+δ} ≤ C₀` (`hA`, the innovation part of
  Assumption 4 for `E n`; with `f_t` `𝓗_ℰ`-measurable), `E ε_t³ = 0` (`hthird`),
  `E ε_t⁴ = 3σ_ε⁴` (`hfourth`);
* the remaining conditions of case (a) of Theorem I.1 (`paper_main_th_main_text_case_a`) for
  `𝒦̂_ℰ` under `𝓗_ℰ`: (A.4) for `𝒦̂_ℰ` (`hllg`); the martingale conditions of Theorem I.2
  (PQV and conditional Lindeberg with limit `1` for the array summing to `Λ_T`, `hLam`);
  Assumption 11 (`hnondeg`); `D` bounded away from zero in probability (`hD`);
  `A₁, A₂ = O_p(1)` (`hA1`, `hA2`); (I.16)–(I.17) of Proposition I.1 at the reporting penalty
  (`hv`); `T/T_OOS` bounded away from `0` (`hratio`, lower bound);
  `T_OOS⁻² E[‖𝒦̂_ℰ'f_OOS‖² + ‖𝒦̂_ℰ f_IS‖²] → 0` (`hfK`);
* the approximations of Appendix I.4 uniformly on `𝒵`: at every grid point `u`,
  `σ_ε² ≤ MSE_OOS(f̂^NTK(u))/(1 + 𝓛̂_ℰ(u)) + o_p(1)` (`hgrid`; the only approximation of
  Appendix I.4 involving a grid point other than the reporting one; with a fixed finite grid,
  uniform and pointwise `o_p(1)` coincide);
* `T_OOS → ∞` (`hm`) and `T/T_OOS = O(1)` (`hratio`, upper bound); `T → ∞` follows.
Conclusions, with `σ̂_{R²,ℰ}` = `sigHat (ntkGridK F grid n)` ((I.43), `x̄` the minimum over
`𝒵`):
* for every `α ≤ 0`, `limsup P(σ̂_{R²,ℰ} = 0 or √T_OOS (R̃²_* − R̂²_{LB,ℰ})/σ̂_{R²,ℰ} < α)
  ≤ Φ(α)` (the event `σ̂ = 0` counted as a failure, as in `paper_main_th_main_text_case_a`);
* for `0 < γ ≤ 1/2` and `Φ(z_{1−γ}) = 1 − γ`,
  `liminf P(R̃²_* ≥ R̂²_{LB,ℰ} − z_{1−γ} σ̂_{R²,ℰ}/√T_OOS) ≥ 1 − γ`.
Uses the named input `Assumed.HallHeydeCor31` (through `paper_main_th_main_text_case_a`). -/
theorem paper_thm_ntk_clt_app (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E₀ : ℕ → Experiment Ω)
    (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) (hF : ∀ n, (F n).Meas ((E₀ n).H ⊔ Θ n))
    {ι : Type} [Fintype ι] (grid : ι → ℝ)
    (zhat : ℕ → Ω → ι) (hzhat : ∀ n u, MeasurableSet[(E₀ n).H ⊔ Θ n] {ω | zhat n ω = u})
    (sigEps δ C₀ : ℝ)
    (hA : ∀ n, AssHomoskInnov P (ntkGridSeq E₀ Θ F grid zhat n) sigEps δ C₀)
    (hthird : ∀ n t, CondMeanZeroLoc P ((ntkGridSeq E₀ Θ F grid zhat n).G t)
      (fun ω => (ntkGridSeq E₀ Θ F grid zhat n).eps (t + 1) ω ^ 3) (fun _ => 0))
    (hfourth : ∀ n t, CondEq P ((ntkGridSeq E₀ Θ F grid zhat n).G t)
      (fun ω => (ntkGridSeq E₀ Θ F grid zhat n).eps (t + 1) ω ^ 4) (fun _ => 3 * sigEps ^ 2))
    (hllg : LlgConditions P (ntkGridSeq E₀ Θ F grid zhat) sigEps)
    (hLam : MartCond P
      (fun n => (ntkGridSeq E₀ Θ F grid zhat n).T + (ntkGridSeq E₀ Θ F grid zhat n).m)
      (fun n => (ntkGridSeq E₀ Θ F grid zhat n).H)
      (fun n => (ntkGridSeq E₀ Θ F grid zhat n).evec) sigEps
      (fun n ω => (ntkGridSeq E₀ Θ F grid zhat n).lamLin sigEps ω)
      (fun n ω => (ntkGridSeq E₀ Θ F grid zhat n).lamMat sigEps ω) 1)
    (hnondeg : AwayFromZeroInProb P
      (fun n ω => (ntkGridSeq E₀ Θ F grid zhat n).sigR2 sigEps ω))
    (hv : SuperShortConditions P (ntkGridSeq E₀ Θ F grid zhat))
    (hm : Tendsto (fun n => (ntkGridSeq E₀ Θ F grid zhat n).m) atTop atTop)
    (hratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ ((ntkGridSeq E₀ Θ F grid zhat n).T : ℝ) / (ntkGridSeq E₀ Θ F grid zhat n).m ∧
      ((ntkGridSeq E₀ Θ F grid zhat n).T : ℝ) / (ntkGridSeq E₀ Θ F grid zhat n).m ≤ C)
    (hD : AwayFromZeroInProb P (fun n ω => ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).D))
    (hA1 : BigOP P (fun n ω => (ntkGridSeq E₀ Θ F grid zhat n).pivA1 ω))
    (hA2 : BigOP P (fun n ω => (ntkGridSeq E₀ Θ F grid zhat n).pivA2 ω))
    (hfK : Tendsto (fun n => ENNReal.ofReal (1 / ((ntkGridSeq E₀ Θ F grid zhat n).m : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal
        (eucSq (((ntkGridSeq E₀ Θ F grid zhat n).K ω)ᵀ
            *ᵥ ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).fO)
          + eucSq ((ntkGridSeq E₀ Θ F grid zhat n).K ω
            *ᵥ ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).fIS)) ∂P) atTop (𝓝 0))
    (hgrid : ∀ u, LiminfGeInProb P
      (fun n ω => ((ntkSeq E₀ Θ F (fun _ _ => grid u) n).sample ω).mse
        / (1 + ((ntkSeq E₀ Θ F (fun _ _ => grid u) n).sample ω).Lhat))
      (fun _ _ => sigEps)) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω = 0 ∨
          Real.sqrt ((ntkGridSeq E₀ Θ F grid zhat n).m : ℝ)
            * ((ntkGridSeq E₀ Θ F grid zhat n).Rtilde2 sigEps ω
              - ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).RLB)
            / (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).RLB
            - zq * (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω
              / Real.sqrt ((ntkGridSeq E₀ Θ F grid zhat n).m : ℝ)
            ≤ (ntkGridSeq E₀ Θ F grid zhat n).Rtilde2 sigEps ω}) atTop) := by
  -- the reporting penalty `grid (zhat n)` is `𝓗_ℰ`-measurable
  have hzm : ∀ n, Measurable[(E₀ n).H ⊔ Θ n] (fun ω => grid (zhat n ω)) := fun n => by
    let _ : MeasurableSpace ι := ⊤
    have h1 : Measurable[(E₀ n).H ⊔ Θ n] (zhat n) :=
      @measurable_to_countable' ι Ω ⊤ _ ((E₀ n).H ⊔ Θ n) (zhat n) (hzhat n)
    exact (measurable_from_top (f := grid)).comp h1
  -- Assumption 4 for the NTK experiment (`K_meas` from `hF` and `hzm`)
  have hAK : ∀ n, AssHomosk P (ntkGridSeq E₀ Θ F grid zhat n) sigEps δ C₀ := fun n =>
    { hA n with K_meas := (F n).measurable_K (hF n) (hzm n) }
  have hgrid' : ∀ o, o ≠ none → LiminfGeInProb P
      (fun n ω => (((ntkGridSeq E₀ Θ F grid zhat n).withK (ntkGridOpt E₀ Θ F grid zhat n o)).sample
        ω).mse / (1 + (((ntkGridSeq E₀ Θ F grid zhat n).withK
          (ntkGridOpt E₀ Θ F grid zhat n o)).sample ω).Lhat))
      (fun _ _ => sigEps) := by
    rintro (_ | u) h
    · exact absurd rfl h
    · exact hgrid u
  obtain ⟨h1, h2⟩ := paper_main_th_main_text_case_a hHH (ntkGridSeq E₀ Θ F grid zhat) sigEps δ C₀
    (ntkGridOpt E₀ Θ F grid zhat) none (fun _ => rfl) hm hAK hllg hthird hfourth hLam hnondeg hv
    hratio hD hA1 hA2 hfK hgrid'
  -- `σ̂` over the `Option ι` grid is `σ̂` over `𝒵`
  have hσ : ∀ n ω, (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridOpt E₀ Θ F grid zhat n) ω
      = (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω := fun n ω =>
    Experiment.sigHat_option_eq (ntkGridSeq E₀ Θ F grid zhat n) (ntkGridK F grid n) (zhat n)
      (fun _ => rfl) ω
  simp only [hσ] at h1 h2
  exact ⟨h1, h2⟩

/-- Theorem M.2. Under the measurability clause of Assumption 13 (`hF`, `hzhat`; the
independence clause and `𝒵 ⊂ (0, ∞)` are not needed) and the conditions of case (a) of
Theorem I.1 for the kernel `𝒦̂_ℰ` under the field `𝓗_ℰ` (`hcaseA`: the hypothesis bundle
`MainCaseAConditions` of `paper_main_th_main_text_case_a` for the NTK experiments, with the
penalty grid of Appendix I.5 re-indexed over `Option ι`, `none` the reporting penalty), the
conclusions of Theorem I.1 hold with `R̂²_{LB,ℰ}` ((M.7), `Sample.RLB`) and `σ̂_{R²,ℰ}`
((I.43), over the grid `𝒵`); in particular (M.8) is an asymptotic one-sided `(1 − γ)` lower
confidence bound for `R̃²_*`, `0 < γ ≤ 1/2`. A corollary of `paper_thm_ntk_clt_app`. Uses the
named input `Assumed.HallHeydeCor31`. -/
theorem paper_thm_ntk_clt_main (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E₀ : ℕ → Experiment Ω)
    (Θ : ℕ → MeasurableSpace Ω)
    (F : (n : ℕ) → NtkFeatures (E₀ n)) (hF : ∀ n, (F n).Meas ((E₀ n).H ⊔ Θ n))
    {ι : Type} [Fintype ι] (grid : ι → ℝ)
    (zhat : ℕ → Ω → ι) (hzhat : ∀ n u, MeasurableSet[(E₀ n).H ⊔ Θ n] {ω | zhat n ω = u})
    (sigEps δ C₀ : ℝ)
    (hcaseA : MainCaseAConditions P (ntkGridSeq E₀ Θ F grid zhat) sigEps δ C₀
      (ntkGridOpt E₀ Θ F grid zhat) none) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω = 0 ∨
          Real.sqrt ((ntkGridSeq E₀ Θ F grid zhat n).m : ℝ)
            * ((ntkGridSeq E₀ Θ F grid zhat n).Rtilde2 sigEps ω
              - ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).RLB)
            / (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
      ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
          ((ntkGridSeq E₀ Θ F grid zhat n).sample ω).RLB
            - zq * (ntkGridSeq E₀ Θ F grid zhat n).sigHat (ntkGridK F grid n) ω
              / Real.sqrt ((ntkGridSeq E₀ Θ F grid zhat n).m : ℝ)
            ≤ (ntkGridSeq E₀ Θ F grid zhat n).Rtilde2 sigEps ω}) atTop) :=
  paper_thm_ntk_clt_app hHH E₀ Θ F hF grid zhat hzhat sigEps δ C₀
    (fun n => (hcaseA.hA n).toInnov) hcaseA.hthird hcaseA.hfourth hcaseA.hllg hcaseA.hLam
    hcaseA.hnondeg hcaseA.hv hcaseA.hm hcaseA.hratio hcaseA.hD hcaseA.hA1 hcaseA.hA2
    hcaseA.hfK (fun u => hcaseA.hgrid (some u) (Option.some_ne_none u))

end LimitsToLearning
