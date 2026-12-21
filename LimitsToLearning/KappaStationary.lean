import LimitsToLearning.Kappa

/-!
# Proposition F.1(iii): stationary conditional means

`paper_prop_kappa_iii` proves Proposition F.1(iii) under strict stationarity and `E[f_t⁴] < ∞`.
As in the proof of Proposition F.1(iii), the common limit of the two window averages of `f²` is
the random, shift-invariant conditional mean `ḡ = E[f_0² | 𝓘]`; ergodicity is not assumed (it
gives the special case of a constant `ḡ`). Stationarity enters only as
`MeasurePreserving pathShift μ μ` for the path law `μ`.

`E_TR[f⁴] = O_p(1)` follows from Markov's inequality and the stationarity of `E[f_t⁴]`. The two
window averages of `f²` converge in probability to the invariant limit of the von Neumann mean
ergodic theorem (`meanErgodic_sq_inv` below), and part (ii) with `κ = 1` gives condition (35).
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- If `θ` preserves `μ` and `z ∘ θ = z` a.e., then `z ∘ θ^k = z` a.e. for every `k`. -/
private lemma comp_iterate_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {θ : α → α}
    (hmp : MeasurePreserving θ μ μ) {z : α → ℝ} (hz : z ∘ θ =ᵐ[μ] z) :
    ∀ k, z ∘ θ^[k] =ᵐ[μ] z
  | 0 => by simp
  | k + 1 => by
    have h := (hmp.iterate k).quasiMeasurePreserving.ae_eq_comp hz
    rw [Function.iterate_succ']
    exact h.trans (comp_iterate_ae_eq hmp hz k)

/-- Von Neumann mean ergodic theorem for `x ↦ x₀²` on the path space, without ergodicity: if
the shift preserves `μ` and `x₀² ∈ L²(μ)`, then `N⁻¹ ∑_{k<N} x_k²` converges in `μ`-measure to
a measurable shift-invariant limit `z` (the orthogonal projection of `x₀²` onto the
shift-invariant vectors of `L²(μ)`, i.e. the `ḡ = E[f_0² | 𝓘]` of the proof of
Proposition F.1(iii)). Same argument as `meanErgodic_sq` (`Kappa.lean`) without its last step,
which uses ergodicity to make the invariant limit a.e. constant. -/
private lemma meanErgodic_sq_inv {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving pathShift μ μ) (hg : MemLp (fun x : ℕ → ℝ => x 0 ^ 2) 2 μ) :
    ∃ z : (ℕ → ℝ) → ℝ, Measurable z ∧ z ∘ pathShift =ᵐ[μ] z ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
        μ {x | ε ≤ |(∑ k ∈ Finset.range N, x k ^ 2) / N - z x|}) atTop (𝓝 0) := by
  set U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ pathShift hmp).toContinuousLinearMap with hU
  have hUapp : ∀ h, U h = Lp.compMeasurePreserving pathShift hmp h := fun h => rfl
  have hUit : ∀ k h, (⇑U)^[k] h = Lp.compMeasurePreserving (pathShift^[k]) (hmp.iterate k) h := by
    intro k h
    have hUfun : (⇑U) = ⇑(Lp.compMeasurePreserving (E := ℝ) (p := 2) pathShift hmp) :=
      funext hUapp
    rw [hUfun, Lp.compMeasurePreserving_iterate hmp k]
  set G : Lp ℝ 2 μ := hg.toLp _ with hG
  have hlim := U.tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) G
  obtain ⟨w, hwmem, hlim⟩ : ∃ w ∈ U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      Tendsto (fun N => birkhoffAverage ℝ (⇑U) _root_.id N G) atTop (𝓝 w) :=
    ⟨_, Subtype.prop _, hlim⟩
  have hwfix : U w = w := by simpa using LinearMap.mem_eqLocus.1 hwmem
  have hwcomp : (⇑w) ∘ pathShift =ᵐ[μ] ⇑w := by
    have h := Lp.coeFn_compMeasurePreserving w hmp
    rw [← hUapp, hwfix] at h
    exact h.symm
  refine ⟨⇑w, (Lp.stronglyMeasurable w).measurable, hwcomp, ?_⟩
  have hsum : ∀ N, ⇑(birkhoffSum (⇑U) _root_.id N G)
      =ᵐ[μ] fun x => ∑ k ∈ Finset.range N, x k ^ 2 := by
    intro N
    induction N with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simp [birkhoffSum_zero_apply]
    | succ N ih =>
      have h1 := Lp.coeFn_compMeasurePreserving G (hmp.iterate N)
      have h2 := (hmp.iterate N).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
      filter_upwards [Lp.coeFn_add (birkhoffSum (⇑U) _root_.id N G) ((⇑U)^[N] G), ih, h1, h2]
        with x hx1 hx2 hx3 hx4
      have hx4' : G (pathShift^[N] x) = x N ^ 2 := by simpa [hG, pathShift_iterate] using hx4
      rw [birkhoffSum_succ_apply, id_eq, hx1, Pi.add_apply, hx2, hUit, hx3, Function.comp_apply,
        hx4', Finset.sum_range_succ]
  have havg : ∀ N, ⇑(birkhoffAverage ℝ (⇑U) _root_.id N G)
      =ᵐ[μ] fun x => (∑ k ∈ Finset.range N, x k ^ 2) / N := by
    intro N
    filter_upwards [Lp.coeFn_smul ((N : ℝ)⁻¹) (birkhoffSum (⇑U) _root_.id N G), hsum N]
      with x hx1 hx2
    rw [birkhoffAverage, hx1, Pi.smul_apply, hx2, smul_eq_mul, inv_mul_eq_div]
  have hTM := (tendstoInMeasure_of_tendsto_Lp hlim).congr' (Eventually.of_forall havg)
    EventuallyEq.rfl
  intro ε hε
  simpa [Real.dist_eq] using tendstoInMeasure_iff_dist.1 hTM ε hε

/-- Proposition F.1(iii): let `T, T_OOS → ∞`, `𝓛̂ = O_p(1)` and `δ_T = o_p(1)`, and let `(f_t)`
be one process shared by all experiments (`(E n).f = f`), with each `f_t` measurable, that is
strictly stationary with `E[f_t⁴] < ∞`. Then `E_TR[f⁴] = O_p(1)`, `E_TR[f²] − E_OOS[f²] = o_p(1)`,
and condition (35) holds with `κ = 1`.

Strict stationarity is stated on the path law `μ = P ∘ (f_t)_t⁻¹` on `ℕ → ℝ`: the shift `θ`
preserves `μ` (`MeasurePreserving pathShift μ μ`). Ergodicity is not assumed; e.g. `f_t = Z` for
all `t` is covered. The standing hypothesis `E_TR[f⁴] = O_p(1)` of Proposition F.1 is concluded
rather than assumed, and `E[f_t⁴] < ∞` is stated at `t = 0` as a `lintegral` (by stationarity it
holds for every `t`). -/
theorem paper_prop_kappa_iii [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    (f : ℕ → Ω → ℝ)
    (hT : Tendsto (fun n => (E n).T) atTop atTop)
    (hm : Tendsto (fun n => (E n).m) atTop atTop)
    (hEf : ∀ n, (E n).f = f)
    (hf_meas : ∀ t, Measurable (f t))
    (hstat : MeasurePreserving pathShift (P.map (fun ω t => f t ω)) (P.map (fun ω t => f t ω)))
    (hf4 : ∫⁻ ω, ENNReal.ofReal (f 0 ω ^ 4) ∂P < ⊤)
    (hL : BigOP P (fun n ω => ((E n).sample ω).Lhat))
    (hδ : LittleOP P (fun n ω => ((E n).sample ω).delta)) :
    BigOP P (fun n ω => ((E n).sample ω).trMoment 4) ∧
    LittleOP P (fun n ω => ((E n).sample ω).trMoment 2 - ((E n).sample ω).a) ∧
    LiminfGeInProb P (fun n ω => 1 * ((E n).sample ω).Lhat * ((E n).sample ω).a)
      (fun n ω => ((E n).sample ω).q) := by
  set Φ : Ω → ℕ → ℝ := fun ω t => f t ω with hΦdef
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hf_meas
  set μ := P.map Φ with hμ
  have : IsProbabilityMeasure μ := inferInstance
  have hmp : MeasurePreserving pathShift μ μ := hstat
  have hfIS : ∀ n ω (s : Fin (E n).T), ((E n).sample ω).fIS s = f s ω := fun n ω s => by
    rw [← hEf n]; rfl
  have hfO : ∀ n ω (t : Fin (E n).m), ((E n).sample ω).fO t = f ((E n).T + t) ω :=
    fun n ω t => by rw [← hEf n]; rfl
  -- Stationarity: `E f_s⁴ = E f_0⁴`.
  have hm4 : ∀ t, Measurable fun x : ℕ → ℝ => ENNReal.ofReal (x t ^ 4) := fun t =>
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply t).pow_const 4)
  have hmom : ∀ s, ∫⁻ ω, ENNReal.ofReal (f s ω ^ 4) ∂P
      = ∫⁻ ω, ENNReal.ofReal (f 0 ω ^ 4) ∂P := by
    intro s
    have e1 : ∀ t, ∫⁻ ω, ENNReal.ofReal (f t ω ^ 4) ∂P = ∫⁻ x, ENNReal.ofReal (x t ^ 4) ∂μ :=
      fun t => (lintegral_map (hm4 t) hΦ).symm
    rw [e1, e1, ← (hmp.iterate s).lintegral_comp (hm4 0)]
    simp [pathShift_iterate]
  set C := ∫⁻ ω, ENNReal.ofReal (f 0 ω ^ 4) ∂P with hC
  -- `E[E_TR f⁴] ≤ E f_0⁴`
  have hmeas4 : ∀ n, Measurable fun ω => ((E n).sample ω).trMoment 4 := by
    intro n
    simp only [Sample.trMoment, hfIS]
    exact (Finset.measurable_sum Finset.univ fun (s : Fin (E n).T) _ =>
      (hf_meas s).pow_const 4).div_const _
  have hEX : ∀ n, ∫⁻ ω, ENNReal.ofReal (((E n).sample ω).trMoment 4) ∂P ≤ C := by
    intro n
    rcases Nat.eq_zero_or_pos (E n).T with h0 | hpos
    · have h0' : ((E n).T : ℝ) = 0 := by simp [h0]
      simp only [Sample.trMoment, h0', div_zero, ENNReal.ofReal_zero, lintegral_zero]
      exact zero_le
    · have hTpos : (0 : ℝ) < (E n).T := Nat.cast_pos.2 hpos
      have e : ∀ ω, ENNReal.ofReal (((E n).sample ω).trMoment 4)
          = ENNReal.ofReal (((E n).T : ℝ)⁻¹) * ∑ s : Fin (E n).T, ENNReal.ofReal (f s ω ^ 4) := by
        intro ω
        rw [Sample.trMoment, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hTpos.le),
          ENNReal.ofReal_sum_of_nonneg (fun s _ => by positivity)]
        simp only [hfIS]
      refine le_of_eq ?_
      calc ∫⁻ ω, ENNReal.ofReal (((E n).sample ω).trMoment 4) ∂P
          = ENNReal.ofReal (((E n).T : ℝ)⁻¹)
              * ∑ s : Fin (E n).T, ∫⁻ ω, ENNReal.ofReal (f s ω ^ 4) ∂P := by
            simp_rw [e]
            rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun (s : Fin (E n).T) _ =>
              ((hf_meas s).pow_const 4).ennreal_ofReal),
              lintegral_finsetSum _ fun (s : Fin (E n).T) _ =>
                ((hf_meas s).pow_const 4).ennreal_ofReal]
        _ = ENNReal.ofReal (((E n).T : ℝ)⁻¹) * ((E n).T * C) := by
            simp [hmom]
        _ = C := by
            rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hTpos, ENNReal.ofReal_natCast,
              ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _),
              one_mul]
  -- `E_TR f⁴ = O_p(1)` by Markov
  have hCfin : C ≠ ⊤ := hf4.ne
  have h1 : BigOP P (fun n ω => ((E n).sample ω).trMoment 4) := by
    intro ε hε
    refine ⟨C.toReal / ε + 1, Eventually.of_forall fun n => ?_⟩
    have hM : 0 < C.toReal / ε + 1 := by positivity
    have hCeq : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hCfin
    calc P {ω | C.toReal / ε + 1 < |((E n).sample ω).trMoment 4|}
        ≤ P {ω | ENNReal.ofReal (C.toReal / ε + 1)
            ≤ ENNReal.ofReal (((E n).sample ω).trMoment 4)} := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [abs_of_nonneg (Sample.trMoment4_nonneg _)] at hω
          exact ENNReal.ofReal_le_ofReal hω.le
      _ ≤ (∫⁻ ω, ENNReal.ofReal (((E n).sample ω).trMoment 4) ∂P)
            / ENNReal.ofReal (C.toReal / ε + 1) :=
          meas_ge_le_lintegral_div (hmeas4 n).ennreal_ofReal.aemeasurable
            (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top
      _ ≤ C / ENNReal.ofReal (C.toReal / ε + 1) := by gcongr; exact hEX n
      _ = ENNReal.ofReal C.toReal / ENNReal.ofReal (C.toReal / ε + 1) := by rw [hCeq]
      _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_div_of_pos hM]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hM]
          have he : ε * (C.toReal / ε + 1) = C.toReal + ε := by field_simp
          linarith
  -- `E_TR f² − E_OOS f² = o_p(1)`: both windows converge in probability to the invariant limit
  -- `z ∘ Φ` of the mean ergodic theorem
  have hg : MemLp (fun x : ℕ → ℝ => x 0 ^ 2) 2 μ := by
    have hgm : Measurable fun x : ℕ → ℝ => x 0 ^ 2 := (measurable_pi_apply 0).pow_const 2
    rw [memLp_two_iff_integrable_sq hgm.aestronglyMeasurable]
    refine ⟨(hgm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; positivity)]
    rw [hμ, lintegral_map (hgm.pow_const 2).ennreal_ofReal hΦ]
    simpa [hΦdef, ← pow_mul] using hf4
  obtain ⟨z, hzm, hzinv, hc⟩ := meanErgodic_sq_inv hmp hg
  have hzk : ∀ k, z ∘ pathShift^[k] =ᵐ[μ] z := comp_iterate_ae_eq hmp hzinv
  have hAvg : ∀ N : ℕ, Measurable fun x : ℕ → ℝ => (∑ k ∈ Finset.range N, x k ^ 2) / N :=
    fun N => (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2).div_const _
  have hS : ∀ ε : ℝ, ∀ N : ℕ,
      MeasurableSet {x : ℕ → ℝ | ε ≤ |(∑ k ∈ Finset.range N, x k ^ 2) / N - z x|} :=
    fun ε N => measurableSet_le measurable_const ((hAvg N).sub hzm).abs
  have htr : LittleOP P (fun n ω => ((E n).sample ω).trMoment 2 - z (Φ ω)) := by
    intro ε hε
    refine ((hc ε hε).comp hT).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hμ, Measure.map_apply hΦ (hS ε _)]
    congr 1
    ext ω
    simp [Sample.trMoment, hfIS, hΦdef, Fin.sum_univ_eq_sum_range (fun s => f s ω ^ 2)]
  have ha : LittleOP P (fun n ω => ((E n).sample ω).a - z (Φ ω)) := by
    intro ε hε
    refine ((hc ε hε).comp hm).congr fun n => ?_
    simp only [Function.comp_apply]
    have hS' : MeasurableSet {x : ℕ → ℝ | ε ≤ |(∑ k ∈ Finset.range (E n).m,
        (pathShift^[(E n).T] x) k ^ 2) / ((E n).m : ℕ) - z x|} :=
      measurableSet_le measurable_const
        (((hAvg _).comp (hmp.measurable.iterate _)).sub hzm).abs
    have hset : pathShift^[(E n).T] ⁻¹' {x : ℕ → ℝ | ε ≤ |(∑ k ∈ Finset.range (E n).m,
        x k ^ 2) / ((E n).m : ℕ) - z x|} =ᵐ[μ] {x : ℕ → ℝ | ε ≤ |(∑ k ∈ Finset.range (E n).m,
        (pathShift^[(E n).T] x) k ^ 2) / ((E n).m : ℕ) - z x|} := by
      filter_upwards [hzk (E n).T] with x hx
      simp only [Function.comp_apply] at hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hx]
    rw [← (hmp.iterate (E n).T).measure_preimage (hS ε _).nullMeasurableSet, measure_congr hset,
      hμ, Measure.map_apply hΦ hS']
    congr 1
    ext ω
    simp [Sample.a, avgO, hfO, hΦdef, pathShift_iterate,
      Fin.sum_univ_eq_sum_range (fun t => f ((E n).T + t) ω ^ 2)]
  have hdiff : LittleOP P (fun n ω => ((E n).sample ω).trMoment 2 - ((E n).sample ω).a) :=
    (htr.sub ha).of_abs_le fun n ω => le_of_eq (congrArg abs (by simp only [Pi.sub_apply]; ring))
  -- condition (35) with `κ = 1` from part (ii)
  refine ⟨h1, hdiff, (paper_prop_kappa_ii E hL h1 hδ).2.1 1 zero_le_one ?_⟩
  refine LiminfGeInProb.of_littleOP_sub (hdiff.of_abs_le fun n ω => ?_)
  simp only [Pi.sub_apply, one_mul]
  rw [abs_sub_comm]

end LimitsToLearning
