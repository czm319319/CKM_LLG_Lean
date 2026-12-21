import LimitsToLearning.Pivotal
import LimitsToLearning.CondLawTransport

/-!
# Appendix K: the merged bound on a common training block

Proposition K.1 (`paper_prop_merged`), case (i) of Proposition K.2
(`paper_prop_merged_app_case_i`), Corollary K.1 (`paper_cor_merged_feasible`), Lemma K.1
(`paper_lem_merged_pivotal_a`, `paper_lem_merged_pivotal_b`) and case (i) of Corollary K.2
(`paper_cor_merged_ensemble`). Case (ii) of Proposition K.2, Lemma K.1 and Corollary K.2
(`J = 2`, `q̂ = q_γ(ρ̂)`) is in `KappaExampleMerged.lean` (`paper_prop_merged_app_case_ii`,
`paper_lem_merged_pivotal_case_ii`, `paper_cor_merged_ensemble_case_ii`), without Slepian's
inequality.

Setup of Appendix K. One sequence of experiments `E n` carries the training block `B` (size
`T`), the evaluation block `𝒪` (size `m = T_OOS`), `𝓗`, `f` and `ε`. The `J` kernels are
`K n j`, and kernel `j` is the experiment `(E n).withK (K n j)` (same `T, m, 𝓗, f, ε, σ²`).
The merged objects do not use the field `(E n).K`; it enters only through the measurability
field of `AssHomosk`, which any `𝓗`-measurable choice (for instance `0`) satisfies. `sigEps` is
`σ_ε²`, so `σ_ε⁴ = sigEps²`. The stacked innovation vector `ξ = (ε_B', ε_𝒪')'` is `Experiment.evec`,
and the block layout `(B, 𝒪)` is `catV`/`catM`.

Formulation choices:
* **`‖K̂‖`** is the spectral norm, written `‖K̂'K̂‖^{1/2}` (`kNorm`), because `opNorm` is defined
  for square matrices; `‖K̂‖_F²/m` is `Sample.Lhat` of kernel `j`.
* **Zero denominators** (Lean `x/0 = 0`). `c_j = 1/(1 + 𝓛̂_j)` and `ϑ_j` (denominator
  `D_0 = F + σ_ε² > 0`) never divide by zero. As in the paper, `R̂²_j = 1 − c_jM_j/D` equals
  `1` on `{D = 0}` (where it agrees with `Sample.RLB` of kernel `j`) and the feasible pieces
  `Σ̂±` equal `0` there; `{D = 0}` has vanishing probability (`D →_p D_0 ≥ σ_ε²`). `Σ_jl`
  divides by `m`, so it is `0` if `m = 0`.
* **Retained forms.** The hypothesis "the pairs `(v_j, 𝖠_j)` satisfy the conditions of
  Lemma E.3" includes that lemma's omission rule: each array is, for every `n`, either zero or
  nonzero a.s., the set of zero arrays is the same for all `n`, and zero arrays are omitted from
  the hypotheses, correlations and conclusion. For example, under `f ≡ 0` every `v_j ≡ 0` and the
  linear components are omitted. (At the null boundary `R̃²_* = 0` only `f_𝒪 = 0` is forced;
  `f_B` may be nonzero, and then `v_j ≠ 0` is possible.) As in `MseCltConditions`, only retained
  forms are passed to the CLT: finite sets `SL` (linear `v_j`) and `SQ` (quadratic `𝖠_j`) of
  indices; a retained array is nonzero a.s. and an omitted one is zero a.s., for every `n`;
  correlation limits and the martingale conditions concern the retained forms only.
  The negligibility condition (E.8) is not assumed; as in `paper_ext_sriniv_multivar`, the
  proof does not use it.
* **Random target.** `N(0, Σ + o_p(1))` has an `𝓗`-measurable covariance `Σ_n` that may have
  no limit. As in the proof of Proposition K.2, it is read as: there is `E_n →_p 0`
  (entrywise) with `Σ_n + E_n` positive semidefinite and
  `d_LP(condLaw(stat_n | 𝓗), N(0, Σ_n + E_n)) →_p 0` (`CondLawTendstoRandom`, with
  `multivariateGaussian`). This avoids continuity of `N(0, ·)` in the covariance.
* **Lower confidence bound.** "Asymptotic one-sided `(1 − γ)` lower confidence bound for
  `R̃²_*`" is `limsup P(R̃²_* < LB) ≤ γ`. `P` of a possibly non-measurable event is the outer
  measure, and `P(A) + P(Aᶜ) ≥ 1`, so this also gives `liminf P(LB ≤ R̃²_*) ≥ 1 − γ` (the form
  of `paper_main_th_main_text_case_a`). The critical value `z_{1−γ/J}` is any `zq` with
  `Φ(zq) = 1 − γ/J`.
* **`J`.** Case (i) is stated for every `J`, not only `J ≥ 2` (the union bound needs no lower
  bound; for `J = 0` the critical-value equation has no solution).
* **Asymptotics.** `m → ∞` is assumed (implicit in the paper's asymptotic statements); `T → ∞`
  is not assumed.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `‖K̂‖`: the spectral (ℓ²-operator) norm of a non-square kernel, `‖K̂'K̂‖^{1/2}`. -/
noncomputable def kNorm {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  Real.sqrt (opNorm (Kᵀ * K))

/-- The lag-ensemble average `K̄ = (1/6) ∑_{ℓ=1}^6 K̂_ℓ` (57). -/
noncomputable def lagAvg {T m : ℕ} (Ks : Fin 6 → Matrix (Fin m) (Fin T) ℝ) :
    Matrix (Fin m) (Fin T) ℝ :=
  (1 / 6 : ℝ) • ∑ ℓ, Ks ℓ

namespace Experiment
variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)

/-! ## Merged objects ((K.2)–(K.4), (K.8)) -/

/-- `M_j = ‖y_𝒪 − K̂_j y_B‖²/m` (K.2): the OOS MSE of kernel `j`. -/
noncomputable def mgM (j : Fin J) (ω : Ω) : ℝ := ((E.withK (K j)).sample ω).mse

/-- `𝓛̂_j = ‖K̂_j‖_F²/m` (K.2). -/
noncomputable def mgL (j : Fin J) (ω : Ω) : ℝ := ((E.withK (K j)).sample ω).Lhat

/-- `c_j = 1/(1 + 𝓛̂_j)` (K.2); `𝓛̂_j ≥ 0`, so no division by zero. -/
noncomputable def mgc (j : Fin J) (ω : Ω) : ℝ := 1 / (1 + E.mgL K j ω)

/-- `D = ‖y_𝒪‖²/m` (K.2); it does not depend on the kernel. -/
noncomputable def mgD (ω : Ω) : ℝ := (E.sample ω).D

/-- `R̂²_j = 1 − c_j M_j / D` (K.2), the statistic (I.1) of kernel `j`. Equals
`1` on `{D = 0}` (Lean `x/0 = 0`), as does `Sample.RLB` of kernel `j`. -/
noncomputable def mgR2 (j : Fin J) (ω : Ω) : ℝ := 1 - E.mgc K j ω * E.mgM K j ω / E.mgD ω

/-- `r_j = f_𝒪 − K̂_j f_B` (K.3). -/
noncomputable def mgr (j : Fin J) (ω : Ω) : Fin E.m → ℝ :=
  (E.sample ω).fO - K j ω *ᵥ (E.sample ω).fIS

/-- `𝓑̂_j = ‖r_j‖²/m` (K.3). -/
noncomputable def mgB (j : Fin J) (ω : Ω) : ℝ := eucSq (E.mgr K j ω) / E.m

/-- `F = ‖f_𝒪‖²/m = E_OOS[f²]` (K.3). -/
noncomputable def mgF (ω : Ω) : ℝ := (E.sample ω).a

/-- `D_0 = F + σ_ε²` (K.3); `sigEps = σ_ε²`. -/
noncomputable def mgD0 (sigEps : ℝ) (ω : Ω) : ℝ := E.mgF ω + sigEps

/-- `ϑ_j = 1 − (σ_ε² + c_j 𝓑̂_j)/D_0` (K.3). -/
noncomputable def mgTheta (sigEps : ℝ) (j : Fin J) (ω : Ω) : ℝ :=
  1 - (sigEps + E.mgc K j ω * E.mgB K j ω) / E.mgD0 sigEps ω

/-- `α_j = 1 − ϑ_j − c_j` (K.3). -/
noncomputable def mgAlpha (sigEps : ℝ) (j : Fin J) (ω : Ω) : ℝ :=
  1 - E.mgTheta K sigEps j ω - E.mgc K j ω

/-- `𝖠_j = [[−c_j K̂_j'K̂_j, c_j K̂_j'], [c_j K̂_j, α_j I_m]]` in `(B, 𝒪)` block form
(K.4). -/
noncomputable def mgA (sigEps : ℝ) (j : Fin J) (ω : Ω) :
    Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ :=
  catM (-(E.mgc K j ω) • ((K j ω)ᵀ * K j ω)) (E.mgc K j ω • (K j ω)ᵀ) (E.mgc K j ω • K j ω)
    (E.mgAlpha K sigEps j ω • (1 : Matrix (Fin E.m) (Fin E.m) ℝ))

/-- `v_j = (c_j K̂_j'r_j ; α_j f_𝒪 + c_j K̂_j f_B)` in `(B, 𝒪)` block form (K.4). -/
noncomputable def mgv (sigEps : ℝ) (j : Fin J) (ω : Ω) : Fin (E.T + E.m) → ℝ :=
  catV (E.mgc K j ω • ((K j ω)ᵀ *ᵥ E.mgr K j ω))
    (E.mgAlpha K sigEps j ω • (E.sample ω).fO + E.mgc K j ω • (K j ω *ᵥ (E.sample ω).fIS))

/-- `Σ_jl = (2σ_ε⁴ tr(𝖠_j𝖠_l) + 4σ_ε² v_j'v_l)/(m D_0²)` (K.8); `0` if `m = 0`. -/
noncomputable def mgSigma (sigEps : ℝ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ := fun j l =>
  (2 * sigEps ^ 2 * (E.mgA K sigEps j ω * E.mgA K sigEps l ω).trace
      + 4 * sigEps * (E.mgv K sigEps j ω ⬝ᵥ E.mgv K sigEps l ω))
    / ((E.m : ℝ) * E.mgD0 sigEps ω ^ 2)

/-- `s_j = Σ_jj^{1/2}` (K.8). -/
noncomputable def mgs (sigEps : ℝ) (j : Fin J) (ω : Ω) : ℝ := Real.sqrt (E.mgSigma K sigEps ω j j)

/-- The merged statistics `(√m (R̂²_j − ϑ_j))_{j=1}^J` (K.9). -/
noncomputable def mgStat (sigEps : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 (fun j => Real.sqrt (E.m : ℝ) * (E.mgR2 K j ω - E.mgTheta K sigEps j ω))

/-- The merged bound `max{0, max_j (R̂²_j − q̂ σ̂_j/√m)}` (K.10) for a critical
value `q` and standard errors `σh j`. For `J = 0` the inner maximum is `0` (Lean's `⨆ ∅`). -/
noncomputable def mgLB (q : ℝ) (σh : Fin J → Ω → ℝ) (ω : Ω) : ℝ :=
  max 0 (⨆ j, E.mgR2 K j ω - q * σh j ω / Real.sqrt (E.m : ℝ))

/-! ## Observables and feasible variances ((K.11)–(K.13)) -/

/-- `ŷ_j = K̂_j y_B` (K.11). -/
noncomputable def mgYhat (j : Fin J) (ω : Ω) : Fin E.m → ℝ := ((E.withK (K j)).sample ω).fhat

/-- `C_j = y_𝒪'ŷ_j/m` (K.11). -/
noncomputable def mgC (j : Fin J) (ω : Ω) : ℝ := ((E.sample ω).yO ⬝ᵥ E.mgYhat K j ω) / E.m

/-- `P_jl = ŷ_j'ŷ_l/m` (K.11). -/
noncomputable def mgP (j l : Fin J) (ω : Ω) : ℝ := (E.mgYhat K j ω ⬝ᵥ E.mgYhat K l ω) / E.m

/-- `α̂_j = 1 − R̂²_j − c_j` (K.11). -/
noncomputable def mgAlphaHat (j : Fin J) (ω : Ω) : ℝ := 1 - E.mgR2 K j ω - E.mgc K j ω

/-- `t_jl = tr(K̂_j'K̂_l)/m` (K.11). -/
noncomputable def mgt (j l : Fin J) (ω : Ω) : ℝ := ((K j ω)ᵀ * K l ω).trace / E.m

/-- `u_jl = tr(K̂_j'K̂_j K̂_l'K̂_l)/m` (K.11). -/
noncomputable def mgu (j l : Fin J) (ω : Ω) : ℝ :=
  ((K j ω)ᵀ * K j ω * ((K l ω)ᵀ * K l ω)).trace / E.m

/-- `x̄ = min{D, min_j c_j M_j}`. `x̄ ≥ 0`. For `J = 0` the inner minimum is `0`
(Lean's `⨅ ∅`). -/
noncomputable def mgXbar (ω : Ω) : ℝ := min (E.mgD ω) (⨅ j, E.mgc K j ω * E.mgM K j ω)

/-- `F_x = (D − x)_+`. -/
noncomputable def mgFx (x : ℝ) (ω : Ω) : ℝ := max (E.mgD ω - x) 0

/-- `B_{j,x} = (M_j − x/c_j)_+`; `c_j > 0`. -/
noncomputable def mgBx (j : Fin J) (x : ℝ) (ω : Ω) : ℝ := max (E.mgM K j ω - x / E.mgc K j ω) 0

/-- `H_{jl,x} = P_jl − x t_jl`. -/
noncomputable def mgHx (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ := E.mgP K j l ω - x * E.mgt K j l ω

/-- `τ̂_jl = α̂_jα̂_l + 2c_jc_l t_jl + c_jc_l u_jl` (K.12). -/
noncomputable def mgTau (j l : Fin J) (ω : Ω) : ℝ :=
  E.mgAlphaHat K j ω * E.mgAlphaHat K l ω + 2 * E.mgc K j ω * E.mgc K l ω * E.mgt K j l ω
    + E.mgc K j ω * E.mgc K l ω * E.mgu K j l ω

/-- The common part of `ν̂±_jl(x)`:
`α̂_jα̂_l F_x + α̂_j c_l C_l + α̂_l c_j C_j + c_jc_l H_{jl,x}` (K.12). -/
noncomputable def mgNu0 (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ :=
  E.mgAlphaHat K j ω * E.mgAlphaHat K l ω * E.mgFx x ω
    + E.mgAlphaHat K j ω * E.mgc K l ω * E.mgC K l ω
    + E.mgAlphaHat K l ω * E.mgc K j ω * E.mgC K j ω
    + E.mgc K j ω * E.mgc K l ω * E.mgHx K j l x ω

/-- The Cauchy–Schwarz term `c_jc_l ‖K̂_j‖‖K̂_l‖ √(B_{j,x}B_{l,x})` of `ν̂±_jl(x)`. -/
noncomputable def mgNuCS (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ :=
  E.mgc K j ω * E.mgc K l ω * kNorm (K j ω) * kNorm (K l ω)
    * Real.sqrt (E.mgBx K j x ω * E.mgBx K l x ω)

/-- `ν̂⁺_jl(x)` (K.12). -/
noncomputable def mgNuPlus (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ :=
  E.mgNu0 K j l x ω + E.mgNuCS K j l x ω

/-- `ν̂⁻_jl(x)` (K.12). -/
noncomputable def mgNuMinus (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ :=
  E.mgNu0 K j l x ω - E.mgNuCS K j l x ω

/-- `Σ̂⁺_jl(x) = (2x²τ̂_jl + 4x ν̂⁺_jl(x))/D²` (K.12); `0` on `{D = 0}`. -/
noncomputable def mgSigHatPlus (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ :=
  (2 * x ^ 2 * E.mgTau K j l ω + 4 * x * E.mgNuPlus K j l x ω) / E.mgD ω ^ 2

/-- `Σ̂⁻_jl(x) = (2x²τ̂_jl + 4x ν̂⁻_jl(x))/D²` (K.12); `0` on `{D = 0}`. -/
noncomputable def mgSigHatMinus (j l : Fin J) (x : ℝ) (ω : Ω) : ℝ :=
  (2 * x ^ 2 * E.mgTau K j l ω + 4 * x * E.mgNuMinus K j l x ω) / E.mgD ω ^ 2

/-- The feasible variance `σ̂_j² = sup_{0 ≤ x ≤ x̄} Σ̂⁺_jj(x)` (K.13), as `sSup`
of the image of `[0, x̄]`. `x ↦ Σ̂⁺_jj(x)` is continuous and `[0, x̄]` is compact and nonempty
(`x̄ ≥ 0`), so the supremum is a maximum, and `σ̂_j² ≥ Σ̂⁺_jj(0) = 0`. -/
noncomputable def mgSig2Hat (j : Fin J) (ω : Ω) : ℝ :=
  sSup ((fun x => E.mgSigHatPlus K j j x ω) '' Set.Icc 0 (E.mgXbar K ω))

/-- `σ̂_j = (σ̂_j²)^{1/2}`. -/
noncomputable def mgSigHat (j : Fin J) (ω : Ω) : ℝ := Real.sqrt (E.mgSig2Hat K j ω)

end Experiment

/-! ## Hypotheses and conclusion forms -/

/-- The conditions of Proposition K.2 for kernels `K n j`:
* innovations: Assumption 4 ((A.2), (A.3)), zero conditional third and Gaussian conditional
  fourth moments, as in Theorem I.1;
* every kernel is `𝓗`-measurable (`K_meas`); `T_OOS = m → ∞` (`m_tendsto`, implicit in the
  paper); `T/m = O(1)` (`ratio`);
* the conditions of Lemma E.3 with `𝓗` for the retained pairs (see the module docstring):
  retained linear arrays `v_j` (`j ∈ SL`) and quadratic arrays `𝖠_j` (`j ∈ SQ`) are nonzero
  a.s., omitted ones are zero a.s.; the correlations of the retained forms converge in
  probability to `ρL`, `ρQ` (E.12); and the martingale conditions (E.10) hold for every
  Cramér–Wold projection of the retained standardized forms, with limit
  `qᴸ'ρL qᴸ + qᴽ'ρQ qᴽ` over the retained indices (as in `paper_ext_sriniv_multivar`).
  Moments, measurability and symmetry of `(v_j, 𝖠_j)` follow from the other fields;
* `‖K̂_j‖ = O_p(1)`, `F = O_p(1)`, `𝓑̂_j = O_p(1)`, and each `s_j` bounded away from zero in
  probability. -/
structure MergedConditions (P : Measure Ω) (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ) : Prop where
  homosk : ∀ n, AssHomosk P (E n) sigEps δ Cmom
  third : ∀ n t, CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0)
  fourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
    (fun _ => 3 * sigEps ^ 2)
  K_meas : ∀ n j i t, Measurable[(E n).H] (fun ω => K n j ω i t)
  m_tendsto : Tendsto (fun n => (E n).m) atTop atTop
  ratio : BigO1 (fun n => ((E n).T : ℝ) / (E n).m)
  lin_ret : ∀ n, ∀ j ∈ SL, ∀ᵐ ω ∂P, (E n).mgv (K n) sigEps j ω ≠ 0
  lin_omit : ∀ n, ∀ j ∉ SL, ∀ᵐ ω ∂P, (E n).mgv (K n) sigEps j ω = 0
  quad_ret : ∀ n, ∀ j ∈ SQ, ∀ᵐ ω ∂P, (E n).mgA (K n) sigEps j ω ≠ 0
  quad_omit : ∀ n, ∀ j ∉ SQ, ∀ᵐ ω ∂P, (E n).mgA (K n) sigEps j ω = 0
  corrL : ∀ j ∈ SL, ∀ l ∈ SL, LittleOP P (fun n ω =>
    ((E n).mgv (K n) sigEps j ω ⬝ᵥ (E n).mgv (K n) sigEps l ω)
      / (Real.sqrt (eucSq ((E n).mgv (K n) sigEps j ω))
        * Real.sqrt (eucSq ((E n).mgv (K n) sigEps l ω))) - ρL j l)
  corrQ : ∀ j ∈ SQ, ∀ l ∈ SQ, LittleOP P (fun n ω =>
    ((E n).mgA (K n) sigEps j ω * (E n).mgA (K n) sigEps l ω).trace
      / Real.sqrt (((E n).mgA (K n) sigEps j ω * (E n).mgA (K n) sigEps j ω).trace
        * ((E n).mgA (K n) sigEps l ω * (E n).mgA (K n) sigEps l ω).trace) - ρQ j l)
  mart : ∀ (qL qQ : Fin J → ℝ),
    MartCond P (fun n => (E n).T + (E n).m) (fun n => (E n).H) (fun n => (E n).evec) sigEps
      (fun n ω => cwLin SL (fun j => (E n).mgv (K n) sigEps j ω) qL)
      (fun n ω => cwQuad SQ (fun j => (E n).mgA (K n) sigEps j ω) qQ)
      (∑ j ∈ SL, ∑ l ∈ SL, qL j * ρL j l * qL l + ∑ j ∈ SQ, ∑ l ∈ SQ, qQ j * ρQ j l * qQ l)
  K_bdd : ∀ j, BigOP P (fun n ω => kNorm (K n j ω))
  F_bdd : BigOP P (fun n ω => (E n).mgF ω)
  B_bdd : ∀ j, BigOP P (fun n ω => (E n).mgB (K n) j ω)
  s_nondeg : ∀ j, AwayFromZeroInProb P (fun n ω => (E n).mgs (K n) sigEps j ω)

/-- (K.9), first part: conditionally on `𝓗`, `(√m(R̂²_j − ϑ_j))_j ⇒ N(0, Σ + o_p(1))`, read as
in the proof of Proposition K.2 (see the module docstring): there are `E_n →_p 0`
(entrywise) with `Σ_n + E_n` positive semidefinite and
`d_LP(condLaw(stat_n | 𝓗_n), N(0, Σ_n + E_n)) →_p 0`, the target being `𝓗_n`-measurable. -/
def MergedJointCLT [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps : ℝ) : Prop :=
  ∃ Err : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ,
    (∀ j l, LittleOP P (fun n ω => Err n ω j l)) ∧
    (∀ n ω, ((E n).mgSigma (K n) sigEps ω + Err n ω).PosSemidef) ∧
    CondLawTendstoRandom P (fun n => (E n).H) (fun n ω => (E n).mgStat (K n) sigEps ω)
      (fun n ω => multivariateGaussian 0 ((E n).mgSigma (K n) sigEps ω + Err n ω))

/-- (K.10) with `q̂ = z_{1−γ/J}` (case (i)) is an asymptotic one-sided `(1 − γ)` lower
confidence bound for `R̃²_*`: for `0 < γ < 1/2` and any `zq` with `Φ(zq) = 1 − γ/J`,
`limsup P(R̃²_* < max{0, max_j(R̂²_j − zq σ̂_j/√m)}) ≤ γ`. -/
def MergedLowerBound (P : Measure Ω) (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps : ℝ)
    (σh : (n : ℕ) → Fin J → Ω → ℝ) : Prop :=
  ∀ γ zq : ℝ, 0 < γ → γ < 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ / J →
    limsup (fun n => P {ω | (E n).Rtilde2 sigEps ω < (E n).mgLB (K n) zq (σh n) ω}) atTop
      ≤ ENNReal.ofReal γ

/-- The hypotheses of `paper_main_th_main_text_case_a` other than `hHH` (case (a) of Theorem I.1,
with the pivotal variance of Appendix I.4), for a sequence `E`
with reporting weights `(E n).K` and a finite penalty grid `Kg n u` (`u : ι`) containing the
reporting penalty `z`. Field names are the binder names of that theorem; see its docstring. -/
structure MainCaseAConditions (P : Measure Ω) (E : ℕ → Experiment Ω) (sigEps δ Cmom : ℝ)
    {ι : Type} (Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (z : ι) :
    Prop where
  hKz : ∀ n, Kg n z = (E n).K
  hm : Tendsto (fun n => (E n).m) atTop atTop
  hA : ∀ n, AssHomosk P (E n) sigEps δ Cmom
  hllg : LlgConditions P E sigEps
  hthird : ∀ n t,
    CondMeanZeroLoc P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 3) (fun _ => 0)
  hfourth : ∀ n t, CondEq P ((E n).G t) (fun ω => (E n).eps (t + 1) ω ^ 4)
    (fun _ => 3 * sigEps ^ 2)
  hLam : MartCond P (fun n => (E n).T + (E n).m) (fun n => (E n).H) (fun n => (E n).evec)
    sigEps (fun n ω => (E n).lamLin sigEps ω) (fun n ω => (E n).lamMat sigEps ω) 1
  hnondeg : AwayFromZeroInProb P (fun n ω => (E n).sigR2 sigEps ω)
  hv : SuperShortConditions P E
  hratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c ≤ ((E n).T : ℝ) / (E n).m ∧ ((E n).T : ℝ) / (E n).m ≤ C
  hD : AwayFromZeroInProb P (fun n ω => ((E n).sample ω).D)
  hA1 : BigOP P (fun n ω => (E n).pivA1 ω)
  hA2 : BigOP P (fun n ω => (E n).pivA2 ω)
  hfK : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ) ^ 2) *
    ∫⁻ ω, ENNReal.ofReal (eucSq (((E n).K ω)ᵀ *ᵥ ((E n).sample ω).fO)
      + eucSq ((E n).K ω *ᵥ ((E n).sample ω).fIS)) ∂P) atTop (𝓝 0)
  hgrid : ∀ u, u ≠ z → LiminfGeInProb P
    (fun n ω => (((E n).withK (Kg n u)).sample ω).mse
      / (1 + (((E n).withK (Kg n u)).sample ω).Lhat))
    (fun _ _ => sigEps)

/-! ## The results of Appendix K -/

/-! ### Helpers for case (i) of Proposition K.2

Namespace `MergedAppI`. Exact algebra ((K.5) in multiplied form, (K.6) for `j = l`), the
bounds `‖v_j‖²/m ≤ m⁻¹·…` and `tr(𝖠_j²)/m ≤ ‖K̂_j‖² + 2 + α_j²` (through `c_j²𝓛̂_j ≤ 1` and
`tr((K̂'K̂)²) ≤ ‖K̂‖² tr(K̂'K̂)`; `T/m = O(1)` is not used), measurability, the retained
standardized forms `zstd`, the `𝓗`-measurable matrix `cmat` with `(C Z)_j = X_j/D_0`, the
joint CLT with target `N(0, CΓC')` (`joint_clt`: the random-target reading of (K.9), by
transport, `CΓC' − Σ = o_p(1)`, tightness and conditional Slutsky with `D/D_0 → 1`), and the
marginal coverage bound (`limsup_marginal`) for the union bound. -/

namespace MergedAppI


section OPHelpers
variable {P : Measure Ω}

lemma littleOP_congr_ae {X Y : ℕ → Ω → ℝ} (hY : LittleOP P Y)
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, X n ω = Y n ω) : LittleOP P X := by
  intro ε hε
  refine (hY ε hε).congr' ?_
  filter_upwards [h] with n hn
  refine measure_congr ?_
  filter_upwards [hn] with ω hω
  rw [hω]

lemma littleOP_zero : LittleOP P (fun _ _ => (0 : ℝ)) := by
  intro ε hε
  simp [not_le.2 hε]

lemma littleOP_of_ae_zero {X : ℕ → Ω → ℝ} (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, X n ω = 0) :
    LittleOP P X :=
  littleOP_congr_ae littleOP_zero h

lemma bigOP_of_le_eventually {X Y : ℕ → Ω → ℝ} (hY : BigOP P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ Y n ω) : BigOP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, h] with n hn hn'
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_le hω ((hn' ω).trans (le_abs_self _))

/-- Convergence in distribution makes the norm `O_p(1)` (tightness, by the portmanteau theorem
for the closed sets `{‖x‖ ≥ M}`). -/
lemma bigOP_norm_of_tendstoInDistribution {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    {μ : Measure E} [IsProbabilityMeasure μ]
    (h : TendstoInDistribution X atTop id (fun _ => P) μ) : BigOP P (fun n ω => ‖X n ω‖) := by
  intro ε hε
  set S : ℕ → Set E := fun M => {x | (M : ℝ) ≤ ‖x‖} with hS
  have hSm : ∀ M, MeasurableSet (S M) := fun M =>
    measurableSet_le measurable_const measurable_norm
  have hanti : Antitone S := fun a b hab x (hx : (b : ℝ) ≤ ‖x‖) =>
    show (a : ℝ) ≤ ‖x‖ from le_trans (by exact_mod_cast hab) hx
  have hInter : ⋂ M, S M = ∅ := by
    ext x
    simp only [hS, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]
    exact exists_nat_gt ‖x‖
  have hlim : Tendsto (fun M => μ (S M)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun M => (hSm M).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
    rwa [hInter, measure_empty] at this
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨(M : ℝ), ?_⟩
  have key := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_le continuous_const continuous_norm : IsClosed (S M))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at key
  have hlt := lt_of_le_of_lt key hM
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  rw [Measure.map_apply₀ (h.forall_aemeasurable n) (hSm M).nullMeasurableSet] at hn
  refine (measure_mono fun ω hω => ?_).trans hn.le
  simp only [Set.mem_ofPred_eq, abs_norm] at hω
  show (M : ℝ) ≤ ‖X n ω‖
  exact hω.le

lemma limsup_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ENNReal) :
    limsup (fun n => ∑ i ∈ s, f i n) atTop ≤ ∑ i ∈ s, limsup (f i) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (ENNReal.limsup_add_le _ _).trans (add_le_add le_rfl ih)

omit mΩ in
lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |√a - √b| ≤ √|a - b| := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x → √x - √y ≤ √(x - y) := by
    intro x y hx hy hyx
    have h1 : √y ≤ √x := Real.sqrt_le_sqrt hyx
    have hx2 := Real.sq_sqrt hx
    have hy2 := Real.sq_sqrt hy
    calc √x - √y = √((√x - √y) ^ 2) := (Real.sqrt_sq (sub_nonneg.2 h1)).symm
      _ ≤ √(x - y) := Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg y])
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    exact key a b ha hb hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hab)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact key b a hb ha hab

lemma bigOP_one_div_of_away {τ : ℕ → Ω → ℝ} (hτ0 : ∀ n ω, 0 ≤ τ n ω) {c : ℝ} (hc : 0 < c)
    (hτ : Tendsto (fun n => P {ω | τ n ω < c}) atTop (𝓝 0)) :
    BigOP P (fun n ω => 1 / τ n ω) := by
  intro ε hε
  refine ⟨1 / c, ?_⟩
  filter_upwards [eventually_le_ofReal_of_tendsto_zero hτ hε] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rcases (hτ0 n ω).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hc
  · rw [abs_of_pos (by positivity)] at hω
    exact (one_div_lt_one_div hc hpos).1 hω

end OPHelpers

section Meas
omit mΩ
variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
  (hK : ∀ j i t, Measurable[E.H] (fun ω => K j ω i t)) (hf : ∀ t, Measurable[E.H] (E.f t))

include hK in
lemma meas_mgL (j : Fin J) : Measurable[E.H] (fun ω => E.mgL K j ω) :=
  (E.withK (K j)).measurable_Lhat (hK j)

include hK in
lemma meas_mgc (j : Fin J) : Measurable[E.H] (fun ω => E.mgc K j ω) :=
  measurable_const.div (measurable_const.add (meas_mgL E K hK j))

include hK hf in
lemma meas_mgr (j : Fin J) (t : Fin E.m) : Measurable[E.H] (fun ω => E.mgr K j ω t) := by
  simp only [Experiment.mgr, Pi.sub_apply, Matrix.mulVec, dotProduct, Experiment.sample]
  exact (hf _).sub (Finset.measurable_sum _ fun s _ => (hK j t s).mul (hf _))

include hK hf in
lemma meas_mgB (j : Fin J) : Measurable[E.H] (fun ω => E.mgB K j ω) :=
  (measurable_eucSq (meas_mgr E K hK hf j)).div_const _

include hf in
lemma meas_mgF : Measurable[E.H] (fun ω => E.mgF ω) := E.measurable_a hf

include hf in
lemma meas_mgD0 (σ : ℝ) : Measurable[E.H] (fun ω => E.mgD0 σ ω) := (meas_mgF E hf).add_const _

include hK hf in
lemma meas_mgTheta (σ : ℝ) (j : Fin J) : Measurable[E.H] (fun ω => E.mgTheta K σ j ω) :=
  measurable_const.sub ((measurable_const.add ((meas_mgc E K hK j).mul (meas_mgB E K hK hf j))).div
    (meas_mgD0 E hf σ))

include hK hf in
lemma meas_mgAlpha (σ : ℝ) (j : Fin J) : Measurable[E.H] (fun ω => E.mgAlpha K σ j ω) :=
  (measurable_const.sub (meas_mgTheta E K hK hf σ j)).sub (meas_mgc E K hK j)

include hK hf in
lemma meas_mgv (σ : ℝ) (j : Fin J) (i : Fin (E.T + E.m)) :
    Measurable[E.H] (fun ω => E.mgv K σ j ω i) := by
  unfold Experiment.mgv
  refine measurable_catV_apply (fun s => ?_) (fun t => ?_) i
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (meas_mgc E K hK j).mul (Finset.measurable_sum _ fun t _ =>
      (hK j t s).mul (meas_mgr E K hK hf j t))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Experiment.sample]
    exact ((meas_mgAlpha E K hK hf σ j).mul (hf _)).add ((meas_mgc E K hK j).mul
      (Finset.measurable_sum _ fun s _ => (hK j t s).mul (hf _)))

include hK hf in
lemma meas_mgA (σ : ℝ) (j : Fin J) (a b : Fin (E.T + E.m)) :
    Measurable[E.H] (fun ω => E.mgA K σ j ω a b) := by
  unfold Experiment.mgA
  refine measurable_catM_apply (fun s s' => ?_) (fun s t => ?_) (fun t s => ?_)
    (fun t t' => ?_) a b
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    exact (meas_mgc E K hK j).neg.mul (Finset.measurable_sum _ fun t _ =>
      (hK j t s).mul (hK j t s'))
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    exact (meas_mgc E K hK j).mul (hK j t s)
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact (meas_mgc E K hK j).mul (hK j t s)
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact (meas_mgAlpha E K hK hf σ j).mul measurable_const

include hK hf in
lemma meas_mgSigma (σ : ℝ) (j l : Fin J) :
    Measurable[E.H] (fun ω => E.mgSigma K σ ω j l) := by
  unfold Experiment.mgSigma
  have htr : Measurable[E.H] (fun ω => (E.mgA K σ j ω * E.mgA K σ l ω).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (meas_mgA E K hK hf σ j a b).mul (meas_mgA E K hK hf σ l b a)
  exact ((measurable_const.mul htr).add (measurable_const.mul
    (measurable_dotProduct' (meas_mgv E K hK hf σ j) (meas_mgv E K hK hf σ l)))).div
    (measurable_const.mul ((meas_mgD0 E hf σ).pow_const 2))

end Meas




section Norms

lemma eucSq_eq_dot' {n : ℕ} (v : Fin n → ℝ) : eucSq v = v ⬝ᵥ v := by
  simp [eucSq, dotProduct, sq]

lemma kNorm_sq {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) : kNorm K ^ 2 = opNorm (Kᵀ * K) :=
  Real.sq_sqrt (opNorm_nonneg _)

/-- `‖K'y‖² ≤ ‖K̂‖² ‖y‖²` with `‖K̂‖ = ‖K'K‖^{1/2}`. -/
lemma eucSq_transpose_mulVec_le {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) (y : Fin m → ℝ) :
    eucSq (Kᵀ *ᵥ y) ≤ kNorm K ^ 2 * eucSq y := by
  set z := Kᵀ *ᵥ y with hz
  have h1 : eucSq z = y ⬝ᵥ (K *ᵥ z) := by
    rw [eucSq_eq_dot', hz, transpose_mulVec_dotProduct]
  have h2 : (K *ᵥ z) ⬝ᵥ (K *ᵥ z) ≤ opNorm (Kᵀ * K) * eucSq z := by
    have := dotProduct_mulVec_le_opNorm (Kᵀ * K) z
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec] at this
    rwa [eucSq_eq_dot']
  have hCS : (y ⬝ᵥ (K *ᵥ z)) ^ 2 ≤ eucSq y * ((K *ᵥ z) ⬝ᵥ (K *ᵥ z)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (K *ᵥ z)
    simpa [dotProduct, eucSq, sq] using this
  rw [kNorm_sq]
  have hz0 := eucSq_nonneg z
  have hy0 := eucSq_nonneg y
  have hop := opNorm_nonneg (Kᵀ * K)
  rcases hz0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : eucSq z ^ 2 ≤ eucSq z * (opNorm (Kᵀ * K) * eucSq y) := by
      calc eucSq z ^ 2 = (y ⬝ᵥ (K *ᵥ z)) ^ 2 := by rw [h1]
        _ ≤ eucSq y * ((K *ᵥ z) ⬝ᵥ (K *ᵥ z)) := hCS
        _ ≤ eucSq y * (opNorm (Kᵀ * K) * eucSq z) := mul_le_mul_of_nonneg_left h2 hy0
        _ = eucSq z * (opNorm (Kᵀ * K) * eucSq y) := by ring
    nlinarith

/-- `tr((K'K)²) ≤ ‖K̂‖² tr(K'K)`. -/
lemma trace_KtK_sq_le {T m : ℕ} (K : Matrix (Fin m) (Fin T) ℝ) :
    ((Kᵀ * K) * (Kᵀ * K)).trace ≤ kNorm K ^ 2 * (Kᵀ * K).trace := by
  have hcol : ∀ i : Fin T, (fun j => (Kᵀ * K) j i) = Kᵀ *ᵥ (fun t => K t i) := fun i => by
    funext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsymm : (Kᵀ * K).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul]
  have e1 : ((Kᵀ * K) * (Kᵀ * K)).trace = ∑ i, eucSq (Kᵀ *ᵥ (fun t => K t i)) := by
    rw [trace_mul_self_eq_sum_sq _ hsymm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hcol i]; rfl
  have e2 : (Kᵀ * K).trace = ∑ i, eucSq (fun t => K t i) := by
    simp [Matrix.trace, Matrix.mul_apply, eucSq, sq]
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => eucSq_transpose_mulVec_le K _

lemma eucSq_add_le {n : ℕ} (a b : Fin n → ℝ) : eucSq (a + b) ≤ 2 * eucSq a + 2 * eucSq b := by
  simp only [eucSq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (a t - b t)]

lemma eucSq_sub_le {n : ℕ} (a b : Fin n → ℝ) : eucSq (a - b) ≤ 2 * eucSq a + 2 * eucSq b := by
  simp only [eucSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (a t + b t)]

end Norms

section Algebra
omit mΩ
variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)

lemma mgL_nonneg (j : Fin J) (ω : Ω) : 0 ≤ E.mgL K j ω := Sample.Lhat_nonneg _

lemma mgL_eq (j : Fin J) (ω : Ω) :
    E.mgL K j ω = 1 / (E.m : ℝ) * ((K j ω)ᵀ * K j ω).trace :=
  Experiment.Lhat_eq' (E.withK (K j)) ω

lemma mgc_pos (j : Fin J) (ω : Ω) : 0 < E.mgc K j ω := by
  have := mgL_nonneg E K j ω
  unfold Experiment.mgc; positivity

lemma mgc_le_one (j : Fin J) (ω : Ω) : E.mgc K j ω ≤ 1 := by
  have := mgL_nonneg E K j ω
  unfold Experiment.mgc
  rw [div_le_one (by positivity)]; linarith

lemma mgc_mul (j : Fin J) (ω : Ω) : E.mgc K j ω * (1 + E.mgL K j ω) = 1 := by
  have := mgL_nonneg E K j ω
  unfold Experiment.mgc
  field_simp

lemma mgc_sq_mul_le (j : Fin J) (ω : Ω) : E.mgc K j ω ^ 2 * E.mgL K j ω ≤ 1 := by
  have h0 := mgL_nonneg E K j ω
  have h1 := mgc_mul E K j ω
  have h2 := mgc_pos E K j ω
  have h3 := mgc_le_one E K j ω
  nlinarith

lemma mgB_nonneg (j : Fin J) (ω : Ω) : 0 ≤ E.mgB K j ω := by
  unfold Experiment.mgB; exact div_nonneg (eucSq_nonneg _) (Nat.cast_nonneg _)

lemma mgF_nonneg (ω : Ω) : 0 ≤ E.mgF ω := E.a_nonneg ω

lemma mgD0_pos {σ : ℝ} (hσ : 0 < σ) (ω : Ω) : 0 < E.mgD0 σ ω := by
  have := mgF_nonneg E ω; unfold Experiment.mgD0; linarith

lemma mgD0_ge (σ : ℝ) (ω : Ω) : σ ≤ E.mgD0 σ ω := by
  have := mgF_nonneg E ω; unfold Experiment.mgD0; linarith

lemma eucSq_fO (hm : 0 < E.m) (ω : Ω) : eucSq (E.sample ω).fO = E.m * E.mgF ω := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [Experiment.mgF, Sample.a, avgO, eucSq]
  field_simp

lemma eucSq_mgr (hm : 0 < E.m) (j : Fin J) (ω : Ω) : eucSq (E.mgr K j ω) = E.m * E.mgB K j ω := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [Experiment.mgB]
  field_simp

/-- `|α_j| ≤ 2 + 𝓑̂_j/σ_ε²`. -/
lemma abs_mgAlpha_le {σ : ℝ} (hσ : 0 < σ) (j : Fin J) (ω : Ω) :
    |E.mgAlpha K σ j ω| ≤ 2 + E.mgB K j ω / σ := by
  have hc0 := mgc_pos E K j ω
  have hc1 := mgc_le_one E K j ω
  have hB := mgB_nonneg E K j ω
  have hD0 := mgD0_pos E hσ ω
  have hD0σ := mgD0_ge E σ ω
  have hα : E.mgAlpha K σ j ω = (σ + E.mgc K j ω * E.mgB K j ω) / E.mgD0 σ ω - E.mgc K j ω := by
    simp only [Experiment.mgAlpha, Experiment.mgTheta]; ring
  have h1 : (σ + E.mgc K j ω * E.mgB K j ω) / E.mgD0 σ ω ≤ 1 + E.mgB K j ω / σ := by
    rw [div_le_iff₀ hD0]
    have : E.mgc K j ω * E.mgB K j ω ≤ E.mgB K j ω := by nlinarith
    have h2 : (1 + E.mgB K j ω / σ) * E.mgD0 σ ω ≥ (1 + E.mgB K j ω / σ) * σ :=
      mul_le_mul_of_nonneg_left hD0σ (by positivity)
    have h3 : (1 + E.mgB K j ω / σ) * σ = σ + E.mgB K j ω := by field_simp
    linarith
  have h0 : 0 ≤ (σ + E.mgc K j ω * E.mgB K j ω) / E.mgD0 σ ω := by positivity
  rw [hα, abs_le]
  constructor <;> nlinarith [div_nonneg hB hσ.le]

/-- `tr(𝖠_j²) = c_j² tr((K'K)²) + 2c_j² tr(K'K) + α_j² m` ((K.6), `j = l`). -/
lemma trace_mgA_sq (σ : ℝ) (j : Fin J) (ω : Ω) :
    (E.mgA K σ j ω * E.mgA K σ j ω).trace
      = E.mgc K j ω ^ 2 * (((K j ω)ᵀ * K j ω) * ((K j ω)ᵀ * K j ω)).trace
        + 2 * E.mgc K j ω ^ 2 * ((K j ω)ᵀ * K j ω).trace + E.mgAlpha K σ j ω ^ 2 * E.m := by
  simp only [Experiment.mgA, catM_mul, trace_catM, Matrix.trace_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.one_mul, Matrix.trace_one,
    Fintype.card_fin, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  rw [Matrix.trace_mul_comm (K j ω) (K j ω)ᵀ]
  ring

/-- `tr(𝖠_j²)/m ≤ ‖K̂_j‖² + 2 + α_j²`. -/
lemma trace_mgA_sq_div_le (hm : 0 < E.m) (σ : ℝ) (j : Fin J) (ω : Ω) :
    (E.mgA K σ j ω * E.mgA K σ j ω).trace / E.m
      ≤ kNorm (K j ω) ^ 2 + 2 + E.mgAlpha K σ j ω ^ 2 := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hL := mgL_eq E K j ω
  have hcL := mgc_sq_mul_le E K j ω
  have hG := trace_KtK_sq_le (K j ω)
  have hk := sq_nonneg (kNorm (K j ω))
  have hc2 := sq_nonneg (E.mgc K j ω)
  rw [trace_mgA_sq, div_le_iff₀ hm']
  set G := ((K j ω)ᵀ * K j ω).trace
  have hLG : E.mgL K j ω * E.m = G := by rw [hL]; field_simp
  have h1 : E.mgc K j ω ^ 2 * (((K j ω)ᵀ * K j ω) * ((K j ω)ᵀ * K j ω)).trace
      ≤ kNorm (K j ω) ^ 2 * E.m := by
    calc _ ≤ E.mgc K j ω ^ 2 * (kNorm (K j ω) ^ 2 * G) := mul_le_mul_of_nonneg_left hG hc2
      _ = kNorm (K j ω) ^ 2 * (E.mgc K j ω ^ 2 * E.mgL K j ω) * E.m := by rw [← hLG]; ring
      _ ≤ kNorm (K j ω) ^ 2 * 1 * E.m := by gcongr
      _ = _ := by ring
  have h2 : 2 * E.mgc K j ω ^ 2 * G ≤ 2 * E.m := by
    rw [← hLG]; nlinarith
  nlinarith

/-- `‖v_j‖² ≤ m(‖K̂_j‖² 𝓑̂_j + 2α_j² F + 4F + 4𝓑̂_j)` (from (K.7)). -/
lemma eucSq_mgv_le (hm : 0 < E.m) (σ : ℝ) (j : Fin J) (ω : Ω) :
    eucSq (E.mgv K σ j ω) ≤ E.m * (kNorm (K j ω) ^ 2 * E.mgB K j ω
      + 2 * E.mgAlpha K σ j ω ^ 2 * E.mgF ω + 4 * E.mgF ω + 4 * E.mgB K j ω) := by
  have hc0 := mgc_pos E K j ω
  have hc1 := mgc_le_one E K j ω
  have hB := mgB_nonneg E K j ω
  have hF := mgF_nonneg E ω
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hfO := eucSq_fO E hm ω
  have hr := eucSq_mgr E K hm j ω
  have hu : K j ω *ᵥ (E.sample ω).fIS = (E.sample ω).fO - E.mgr K j ω := by
    simp [Experiment.mgr]
  have h1 := eucSq_transpose_mulVec_le (K j ω) (E.mgr K j ω)
  have h2 := eucSq_add_le (E.mgAlpha K σ j ω • (E.sample ω).fO)
    (E.mgc K j ω • (K j ω *ᵥ (E.sample ω).fIS))
  have h3 := eucSq_sub_le (E.sample ω).fO (E.mgr K j ω)
  simp only [Experiment.mgv, eucSq_catV, eucSq_smul]
  simp only [eucSq_smul] at h2
  rw [hu] at h2 ⊢
  have hc2 : E.mgc K j ω ^ 2 ≤ 1 := by nlinarith
  have hk := sq_nonneg (kNorm (K j ω))
  have e1 : E.mgc K j ω ^ 2 * eucSq ((K j ω)ᵀ *ᵥ E.mgr K j ω) ≤ kNorm (K j ω) ^ 2 * (E.m * E.mgB K j ω) := by
    calc _ ≤ 1 * eucSq ((K j ω)ᵀ *ᵥ E.mgr K j ω) :=
          mul_le_mul_of_nonneg_right hc2 (eucSq_nonneg _)
      _ ≤ _ := by rw [one_mul, ← hr]; exact h1
  have e2 : E.mgc K j ω ^ 2 * eucSq ((E.sample ω).fO - E.mgr K j ω)
      ≤ 2 * (E.m * E.mgF ω) + 2 * (E.m * E.mgB K j ω) := by
    calc _ ≤ 1 * eucSq ((E.sample ω).fO - E.mgr K j ω) :=
          mul_le_mul_of_nonneg_right hc2 (eucSq_nonneg _)
      _ ≤ _ := by rw [one_mul, ← hfO, ← hr]; exact h3
  rw [hfO] at h2
  linarith [e1, h2, e2]

/-- (K.5) in multiplied form: `m{(1 − ϑ_j)D − c_jM_j} = ξ'𝖠_jξ − σ_ε² tr 𝖠_j + 2v_j'ξ`. -/
lemma identity {σ : ℝ} (hσ : 0 < σ) (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    (E.m : ℝ) * ((1 - E.mgTheta K σ j ω) * E.mgD ω - E.mgc K j ω * E.mgM K j ω)
      = quadForm (E.mgA K σ j ω) (fun i => E.evec i ω) - σ * (E.mgA K σ j ω).trace
        + 2 * (E.mgv K σ j ω ⬝ᵥ fun i => E.evec i ω) := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hD0 := (mgD0_pos E hσ ω).ne'
  have hc := mgc_mul E K j ω
  have hL := mgL_eq E K j ω
  have hth' : (1 - E.mgTheta K σ j ω) * E.mgD0 σ ω = σ + E.mgc K j ω * E.mgB K j ω := by
    rw [Experiment.mgTheta]; field_simp; ring
  have hD : E.mgD ω = ((E.sample ω).yO ⬝ᵥ (E.sample ω).yO) / E.m := by
    simp [Experiment.mgD, Sample.D, avgO, dotProduct, sq]
  have hM : E.mgM K j ω = (((E.sample ω).yO - K j ω *ᵥ (E.sample ω).yIS) ⬝ᵥ
      ((E.sample ω).yO - K j ω *ᵥ (E.sample ω).yIS)) / E.m := by
    show avgO (fun t => ((E.sample ω).yO t - (K j ω *ᵥ (E.sample ω).yIS) t) ^ 2) = _
    simp only [avgO, dotProduct, Pi.sub_apply, sq]
  have hB : E.mgB K j ω = (((E.sample ω).fO - K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ
      ((E.sample ω).fO - K j ω *ᵥ (E.sample ω).fIS)) / E.m := by
    simp [Experiment.mgB, Experiment.mgr, eucSq, dotProduct, sq]
  have hF : E.mgD0 σ ω = ((E.sample ω).fO ⬝ᵥ (E.sample ω).fO) / E.m + σ := by
    simp [Experiment.mgD0, Experiment.mgF, Sample.a, avgO, dotProduct, sq]
  have hyO : (E.sample ω).yO = (E.sample ω).fO + (E.sample ω).eO := rfl
  have hyIS : K j ω *ᵥ (E.sample ω).yIS
      = K j ω *ᵥ (E.sample ω).fIS + K j ω *ᵥ (E.sample ω).eIS := by
    simp [Sample.yIS, Matrix.mulVec_add]
  rw [E.evec_eq]
  simp only [Experiment.mgA, Experiment.mgv, Experiment.mgAlpha, Experiment.mgr, quadForm_catM,
    trace_catM, dotProduct_catV, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    neg_smul, Matrix.neg_mulVec, Matrix.trace_neg]
  simp only [← Matrix.mulVec_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mulVec, transpose_mulVec_dotProduct]
  rw [hD, hM, hyO, hyIS]
  rw [hF, hB] at hth'
  rw [hL] at hc
  set th := E.mgTheta K σ j ω
  set c := E.mgc K j ω
  set fO := (E.sample ω).fO
  set eO := (E.sample ω).eO
  set u := K j ω *ᵥ (E.sample ω).fIS
  set w := K j ω *ᵥ (E.sample ω).eIS
  set G := ((K j ω)ᵀ * K j ω).trace
  have hth2 : (1 - th) * (fO ⬝ᵥ fO) - c * ((fO - u) ⬝ᵥ (fO - u)) = σ * E.m * th := by
    linear_combination (norm := (field_simp; ring)) (E.m : ℝ) * hth'
  have hc2 : c * E.m + c * G = E.m := by
    linear_combination (norm := (field_simp; ring)) (E.m : ℝ) * hc
  have e1 : (E.m : ℝ) * ((1 - th) * ((fO + eO) ⬝ᵥ (fO + eO) / E.m)
      - c * ((fO + eO - (u + w)) ⬝ᵥ (fO + eO - (u + w)) / E.m))
      = (1 - th) * ((fO + eO) ⬝ᵥ (fO + eO)) - c * ((fO + eO - (u + w)) ⬝ᵥ (fO + eO - (u + w))) := by
    field_simp
  rw [e1]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    smul_eq_mul] at hth2 ⊢
  simp only [dotProduct_comm eO fO, dotProduct_comm u fO, dotProduct_comm w fO,
    dotProduct_comm u eO, dotProduct_comm w eO, dotProduct_comm w u] at hth2 ⊢
  linear_combination hth2 - σ * hc2

end Algebra






section Forms
omit mΩ

lemma sum_subtype_ite {J : ℕ} (S : Finset (Fin J)) (j : Fin J) (G : S → ℝ) :
    ∑ a : S, (if (a : Fin J) = j then G a else 0) = if h : j ∈ S then G ⟨j, h⟩ else 0 := by
  by_cases hj : j ∈ S
  · rw [dite_cond_eq_true (eq_true hj), Fintype.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b hb
      exact ite_cond_eq_false _ _ (eq_false fun h => hb (Subtype.ext h))
  · rw [dite_cond_eq_false (eq_false hj)]
    exact Finset.sum_eq_zero fun a _ =>
      ite_cond_eq_false _ _ (eq_false fun h => hj (by rw [← h]; exact a.2))

/-- `Γ = diag(ρᴸ, ρᴽ)` restricted to the retained forms. -/
def gam {J : ℕ} (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (SL ⊕ SQ) (SL ⊕ SQ) ℝ := fun a b =>
  match a, b with
  | Sum.inl x, Sum.inl y => ρL x y
  | Sum.inr x, Sum.inr y => ρQ x y
  | _, _ => 0

section GamSimp
variable {J : ℕ} {SL SQ : Finset (Fin J)} {ρL ρQ : Matrix (Fin J) (Fin J) ℝ}
@[simp] lemma gam_ll (x y : SL) : gam SL SQ ρL ρQ (Sum.inl x) (Sum.inl y) = ρL x y := rfl
@[simp] lemma gam_lr (x : SL) (y : SQ) : gam SL SQ ρL ρQ (Sum.inl x) (Sum.inr y) = 0 := rfl
@[simp] lemma gam_rl (x : SQ) (y : SL) : gam SL SQ ρL ρQ (Sum.inr x) (Sum.inl y) = 0 := rfl
@[simp] lemma gam_rr (x y : SQ) : gam SL SQ ρL ρQ (Sum.inr x) (Sum.inr y) = ρQ x y := rfl
end GamSimp

lemma sum_ite_mul_left {J : ℕ} (S : Finset (Fin J)) (j : Fin J) (G H : S → ℝ) :
    ∑ a : S, (if (a : Fin J) = j then G a else 0) * H a
      = if h : j ∈ S then G ⟨j, h⟩ * H ⟨j, h⟩ else 0 := by
  simp only [ite_mul, zero_mul]
  exact sum_subtype_ite S j (fun a => G a * H a)

lemma sum_mul_ite_right {J : ℕ} (S : Finset (Fin J)) (l : Fin J) (G H : S → ℝ) :
    ∑ a : S, G a * (if (a : Fin J) = l then H a else 0)
      = if h : l ∈ S then G ⟨l, h⟩ * H ⟨l, h⟩ else 0 := by
  simp only [mul_ite, mul_zero]
  exact sum_subtype_ite S l (fun a => G a * H a)

variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)

lemma mgA_isSymm (σ : ℝ) (j : Fin J) (ω : Ω) : (E.mgA K σ j ω).IsSymm := by
  unfold Matrix.IsSymm Experiment.mgA
  rw [catM_transpose]
  simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one]

/-- `σ_ε ‖v_j‖`. -/
noncomputable def sdl (σ : ℝ) (j : Fin J) (ω : Ω) : ℝ :=
  Real.sqrt σ * Real.sqrt (eucSq (E.mgv K σ j ω))

/-- `√2 σ_ε² tr(𝖠_j²)^{1/2}`. -/
noncomputable def sdq (σ : ℝ) (j : Fin J) (ω : Ω) : ℝ :=
  Real.sqrt 2 * σ * Real.sqrt ((E.mgA K σ j ω * E.mgA K σ j ω).trace)

/-- The retained standardized forms. -/
noncomputable def zstd (σ : ℝ) (SL SQ : Finset (Fin J)) (ω : Ω) :
    EuclideanSpace ℝ (SL ⊕ SQ) :=
  WithLp.toLp 2 (Sum.elim (fun k : SL => linStd σ (E.mgv K σ k ω) (fun i => E.evec i ω))
    (fun k : SQ => quadStd σ (E.mgA K σ k ω) (fun i => E.evec i ω)))

/-- The `𝓗`-measurable matrix with `(C Z)_j = X_j/D_0`. -/
noncomputable def cmat (σ : ℝ) (SL SQ : Finset (Fin J)) (ω : Ω) :
    Matrix (Fin J) (SL ⊕ SQ) ℝ := fun j => Sum.elim
  (fun k : SL => if (k : Fin J) = j then
    2 * sdl E K σ k ω / (Real.sqrt E.m * E.mgD0 σ ω) else 0)
  (fun k : SQ => if (k : Fin J) = j then
    sdq E K σ k ω / (Real.sqrt E.m * E.mgD0 σ ω) else 0)

lemma cmat_mulVec_zstd {σ : ℝ} (hσ : 0 < σ) (SL SQ : Finset (Fin J)) (ω : Ω)
    (hL : ∀ j ∉ SL, E.mgv K σ j ω = 0) (hQ : ∀ j ∉ SQ, E.mgA K σ j ω = 0) (j : Fin J) :
    (cmat E K σ SL SQ ω *ᵥ WithLp.ofLp (zstd E K σ SL SQ ω)) j
      = (quadForm (E.mgA K σ j ω) (fun i => E.evec i ω) - σ * (E.mgA K σ j ω).trace
        + 2 * (E.mgv K σ j ω ⬝ᵥ fun i => E.evec i ω)) / (Real.sqrt E.m * E.mgD0 σ ω) := by
  set d := Real.sqrt E.m * E.mgD0 σ ω with hd
  set ξ : Fin (E.T + E.m) → ℝ := fun i => E.evec i ω with hξ
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cmat, zstd, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_subtype_ite, dite_eq_ite]
  have hlin : (if j ∈ SL then 2 * sdl E K σ j ω / d * linStd σ (E.mgv K σ j ω) ξ else 0)
      = 2 * (E.mgv K σ j ω ⬝ᵥ ξ) / d := by
    split_ifs with hj
    · rw [dotProduct_eq_sd_mul_linStd hσ _ ξ]; unfold sdl; ring
    · rw [hL j hj, zero_dotProduct]; ring
  have hquad : (if j ∈ SQ then sdq E K σ j ω / d * quadStd σ (E.mgA K σ j ω) ξ else 0)
      = (quadForm (E.mgA K σ j ω) ξ - σ * (E.mgA K σ j ω).trace) / d := by
    split_ifs with hj
    · rw [quadForm_sub_eq_sd_mul_quadStd hσ (mgA_isSymm E K σ j ω) ξ]; unfold sdq; ring
    · rw [hQ j hj]; simp [quadForm]
  rw [hlin, hquad]
  simp only [dotProduct]
  ring

lemma cgc_apply (σ : ℝ) (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ) (ω : Ω)
    (j l : Fin J) :
    (cmat E K σ SL SQ ω * gam SL SQ ρL ρQ * (cmat E K σ SL SQ ω)ᵀ) j l
      = (if j ∈ SL ∧ l ∈ SL then 2 * sdl E K σ j ω / (Real.sqrt E.m * E.mgD0 σ ω) * ρL j l
          * (2 * sdl E K σ l ω / (Real.sqrt E.m * E.mgD0 σ ω)) else 0)
        + (if j ∈ SQ ∧ l ∈ SQ then sdq E K σ j ω / (Real.sqrt E.m * E.mgD0 σ ω) * ρQ j l
          * (sdq E K σ l ω / (Real.sqrt E.m * E.mgD0 σ ω)) else 0) := by
  have hr : ∀ b, (cmat E K σ SL SQ ω * gam SL SQ ρL ρQ) j b = Sum.elim
      (fun y : SL => if j ∈ SL then 2 * sdl E K σ j ω / (Real.sqrt E.m * E.mgD0 σ ω) * ρL j y
        else 0)
      (fun y : SQ => if j ∈ SQ then sdq E K σ j ω / (Real.sqrt E.m * E.mgD0 σ ω) * ρQ j y
        else 0) b := by
    rintro (y | y) <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, cmat, gam_ll, gam_lr, gam_rl, gam_rr,
        Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        sum_ite_mul_left, dite_eq_ite]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cmat,
    sum_mul_ite_right, dite_eq_ite]
  by_cases hj : j ∈ SL <;> by_cases hl : l ∈ SL <;> by_cases hjq : j ∈ SQ <;>
    by_cases hlq : l ∈ SQ <;> simp [hj, hl, hjq, hlq]

lemma mgSigma_diag_nonneg {σ : ℝ} (hσ : 0 < σ) (j : Fin J) (ω : Ω) :
    0 ≤ E.mgSigma K σ ω j j := by
  unfold Experiment.mgSigma
  have h1 := trace_mul_self_nonneg (mgA_isSymm E K σ j ω)
  have h2 : 0 ≤ E.mgv K σ j ω ⬝ᵥ E.mgv K σ j ω := by rw [← eucSq_eq_dot']; exact eucSq_nonneg _
  positivity

lemma theta_le {σ : ℝ} (hσ : 0 < σ) (j : Fin J) (ω : Ω) :
    E.mgTheta K σ j ω ≤ E.Rtilde2 σ ω := by
  have hD0 := mgD0_pos E hσ ω
  have e : E.Rtilde2 σ ω = 1 - σ / E.mgD0 σ ω := rfl
  have hcB : 0 ≤ E.mgc K j ω * E.mgB K j ω :=
    mul_nonneg (mgc_pos E K j ω).le (mgB_nonneg E K j ω)
  rw [e, Experiment.mgTheta]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hD0.le) 1

lemma Rtilde2_nonneg {σ : ℝ} (hσ : 0 < σ) (ω : Ω) : 0 ≤ E.Rtilde2 σ ω := by
  have ha := E.a_nonneg ω
  unfold Experiment.Rtilde2
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

/-- Off `{D = 0}`: `√m(R̂²_j − ϑ_j) − X_j/D_0 = (X_j/D_0)(D_0/D − 1)`. -/
lemma stat_sub_eq {σ : ℝ} (hσ : 0 < σ) (hm : 0 < E.m) (SL SQ : Finset (Fin J)) (ω : Ω)
    (hL : ∀ j ∉ SL, E.mgv K σ j ω = 0) (hQ : ∀ j ∉ SQ, E.mgA K σ j ω = 0)
    (hD : E.mgD ω ≠ 0) (j : Fin J) :
    E.mgStat K σ ω j - (cmat E K σ SL SQ ω *ᵥ WithLp.ofLp (zstd E K σ SL SQ ω)) j
      = (cmat E K σ SL SQ ω *ᵥ WithLp.ofLp (zstd E K σ SL SQ ω)) j
        * (E.mgD0 σ ω / E.mgD ω - 1) := by
  rw [cmat_mulVec_zstd E K hσ SL SQ ω hL hQ j, ← identity E K hσ hm j ω]
  have hD0 := (mgD0_pos E hσ ω).ne'
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hs : Real.sqrt E.m * Real.sqrt E.m = E.m := Real.mul_self_sqrt hm'.le
  have hs0 : Real.sqrt (E.m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm').ne'
  simp only [Experiment.mgStat, Experiment.mgR2, PiLp.toLp_apply]
  set s := Real.sqrt (E.m : ℝ)
  rw [← hs]
  field_simp
  ring

end Forms


/-- **Marginal coverage** (union-bound step of case (i)). Let the conditional law of `X n`
given `H n` be close in probability to `N(0, S n ω)` with `S` positive semidefinite and
`H n`-measurable, let `S_jj − Σ_jj = o_p(1)` with `Σ_jj ≥ 0` and `s_j = Σ_jj^{1/2}` bounded away
from zero in probability, and let `σ̂ ≥ s_j − o_p(1)`. Then for `z ≥ 0`,
`limsup P(z σ̂ < X_j) ≤ Φ(−z)`. -/
theorem limsup_marginal [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : ℕ} {H : ℕ → MeasurableSpace Ω} (hH : ∀ n, H n ≤ mΩ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin J)} (hX : ∀ n, Measurable (X n))
    {S Sg : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ} (hS : ∀ n ω, (S n ω).PosSemidef)
    (hSm : ∀ n i k, Measurable[H n] (fun ω => S n ω i k))
    (h : CondLawTendstoRandom P H X (fun n ω => multivariateGaussian 0 (S n ω))) (j : Fin J)
    (hSg0 : ∀ n ω, 0 ≤ Sg n ω j j)
    (hErr : LittleOP P (fun n ω => S n ω j j - Sg n ω j j))
    (hs : AwayFromZeroInProb P (fun n ω => Real.sqrt (Sg n ω j j)))
    {σh : ℕ → Ω → ℝ} (hσh : LiminfGeInProb P σh (fun n ω => Real.sqrt (Sg n ω j j)))
    {zq : ℝ} (hzq : 0 ≤ zq) :
    limsup (fun n => P {ω | zq * σh n ω < X n ω j}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (-zq)) := by
  classical
  obtain ⟨c, hc, hsc⟩ := hs
  have hτs : ∀ n ω, |Real.sqrt (S n ω j j) - Real.sqrt (Sg n ω j j)|
      ≤ Real.sqrt |S n ω j j - Sg n ω j j| := fun n ω =>
    abs_sqrt_sub_sqrt_le (hS n ω).diag_nonneg (hSg0 n ω)
  have her : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => P {ω | η ≤ Real.sqrt |S n ω j j - Sg n ω j j|}) atTop (𝓝 0) := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hErr (η ^ 2) (by positivity)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc η ^ 2 ≤ (Real.sqrt |S n ω j j - Sg n ω j j|) ^ 2 := pow_le_pow_left₀ hη.le hω 2
      _ = |S n ω j j - Sg n ω j j| := Real.sq_sqrt (abs_nonneg _)
  have hτc : Tendsto (fun n => P {ω | Real.sqrt (S n ω j j) < c / 2}) atTop (𝓝 0) := by
    have hsum := hsc.add (her (c / 2) (half_pos hc))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    have := hτs n ω
    rw [abs_le] at this
    linarith [hcon.1, hcon.2]
  have hτ0 : ∀ n ω, 0 ≤ Real.sqrt (S n ω j j) := fun n ω => Real.sqrt_nonneg _
  have hclose : ∀ η : ℝ, 0 < η → Tendsto (fun n => P {ω | max (σh n ω) 0
      < Real.sqrt (S n ω j j) - η}) atTop (𝓝 0) := by
    intro η hη
    have hsum := (hσh (η / 2) (half_pos hη)).add (her (η / 2) (half_pos hη))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    have := hτs n ω
    rw [abs_le] at this
    have hm := le_max_left (σh n ω) 0
    linarith [hcon.1, hcon.2]
  have hneg : Tendsto (fun n => P {ω | σh n ω < 0}) atTop (𝓝 0) := by
    have hsum := (hσh (c / 2) (half_pos hc)).add hsc
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    linarith [hcon.1, hcon.2]
  -- the random unit projection `w = −e_j/τ_j`
  have hτm : ∀ n, Measurable[H n] (fun ω => Real.sqrt (S n ω j j)) := fun n => (hSm n j j).sqrt
  have hwm : ∀ n i, Measurable[H n]
      (fun ω => (EuclideanSpace.single j (-1 / Real.sqrt (S n ω j j)) :
        EuclideanSpace ℝ (Fin J)) i) := by
    intro n i
    simp only [EuclideanSpace.single, PiLp.single_apply]
    split_ifs
    · exact measurable_const.div (hτm n)
    · exact measurable_const
  have hwM : ∀ n, Measurable (fun ω => (EuclideanSpace.single j (-1 / Real.sqrt (S n ω j j)) :
      EuclideanSpace ℝ (Fin J))) := by
    intro n
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin J => ℝ)).measurable.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    simp only [Pi.single_apply]
    split_ifs
    · exact measurable_const.div ((hτm n).mono (hH n) le_rfl)
    · exact measurable_const
  have hwb : BigOP P (fun n ω => ‖(EuclideanSpace.single j (-1 / Real.sqrt (S n ω j j)) :
      EuclideanSpace ℝ (Fin J))‖) := by
    refine BigOP.of_abs_le' (bigOP_one_div_of_away hτ0 (half_pos hc) hτc) fun n ω => ?_
    rw [EuclideanSpace.single, PiLp.norm_single, abs_norm, Real.norm_eq_abs, abs_div, abs_neg,
      abs_one, abs_of_nonneg (hτ0 n ω)]
    exact le_abs_self _
  have hZm : ∀ n, Measurable (fun ω => inner ℝ (EuclideanSpace.single j
      (-1 / Real.sqrt (S n ω j j)) : EuclideanSpace ℝ (Fin J)) (X n ω)) :=
    fun n => (hwM n).inner (hX n)
  have hmap := h.map_inner_gaussian hH hX hS hwm hwb
  have hval : ∀ (M : Matrix (Fin J) (Fin J) ℝ) (a : ℝ),
      Pi.single j a ⬝ᵥ M *ᵥ Pi.single j a = a * a * M j j := by
    intro M a
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    ring
  have hdist : TendstoInDistribution (fun n ω => inner ℝ (EuclideanSpace.single j
      (-1 / Real.sqrt (S n ω j j)) : EuclideanSpace ℝ (Fin J)) (X n ω)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
    refine hmap.tendstoInDistribution_of_eq hH hZm (fun _ _ => inferInstance) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτc (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    apply hω
    have hτp : 0 < Real.sqrt (S n ω j j) := lt_of_lt_of_le (half_pos hc) hlt
    have h1 : WithLp.ofLp (EuclideanSpace.single j (-1 / Real.sqrt (S n ω j j)) :
        EuclideanSpace ℝ (Fin J)) = Pi.single j (-1 / Real.sqrt (S n ω j j)) := rfl
    rw [h1, hval]
    have hsq : Real.sqrt (S n ω j j) * Real.sqrt (S n ω j j) = S n ω j j :=
      Real.mul_self_sqrt (hS n ω).diag_nonneg
    have hS0 : S n ω j j ≠ 0 := by rw [← hsq]; positivity
    have h2 : -1 / Real.sqrt (S n ω j j) * (-1 / Real.sqrt (S n ω j j)) * S n ω j j = 1 := by
      calc -1 / Real.sqrt (S n ω j j) * (-1 / Real.sqrt (S n ω j j)) * S n ω j j
          = S n ω j j / (Real.sqrt (S n ω j j) * Real.sqrt (S n ω j j)) := by ring
        _ = 1 := by rw [hsq]; exact div_self hS0
    rw [h2, Real.toNNReal_one]
  have hlim : ∀ α : ℝ, α ≤ 0 → limsup (fun n => P {ω | (fun n ω => -(X n ω j)) n ω
      / Real.sqrt (S n ω j j) < α}) atTop ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
    intro α hα
    have key := TendstoInDistribution.limsup_measure_le_Iic hdist α
    rw [← ofReal_cdf] at key
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun n =>
      measure_mono fun ω hω => ?_)) key
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [EuclideanSpace.inner_single_left, conj_trivial]
    have : -1 / Real.sqrt (S n ω j j) * X n ω j = -(X n ω j) / Real.sqrt (S n ω j j) := by ring
    rw [this]
    exact hω.le
  have key := limsup_hat_le (fun n ω => -(X n ω j)) (fun n ω => Real.sqrt (S n ω j j))
    (fun n ω => max (σh n ω) 0) (fun n ω => le_max_right _ _) (half_pos hc) hτc hclose hlim
    (-zq) (neg_nonpos.2 hzq)
  calc limsup (fun n => P {ω | zq * σh n ω < X n ω j}) atTop
      ≤ limsup (fun n => P {ω | max (σh n ω) 0 = 0 ∨
          -(X n ω j) / max (σh n ω) 0 < -zq} + P {ω | σh n ω < 0}) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n =>
          (measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        rcases lt_or_ge (σh n ω) 0 with hneg' | hnn
        · exact Or.inr hneg'
        · left
          rw [max_eq_left hnn]
          rcases hnn.eq_or_lt with h0 | hpos
          · exact Or.inl h0.symm
          · right
            rw [div_lt_iff₀ hpos]
            linarith
    _ ≤ limsup (fun n => P {ω | max (σh n ω) 0 = 0 ∨
          -(X n ω j) / max (σh n ω) 0 < -zq}) atTop
        + limsup (fun n => P {ω | σh n ω < 0}) atTop := ENNReal.limsup_add_le _ _
    _ = limsup (fun n => P {ω | max (σh n ω) 0 = 0 ∨
          -(X n ω j) / max (σh n ω) 0 < -zq}) atTop := by rw [hneg.limsup_eq, add_zero]
    _ ≤ _ := key


section Joint

lemma gam_quad {J : ℕ} (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    (q : SL ⊕ SQ → ℝ) :
    q ⬝ᵥ gam SL SQ ρL ρQ *ᵥ q
      = ∑ j ∈ SL, ∑ l ∈ SL, extS SL (fun k => q (Sum.inl k)) j * ρL j l
          * extS SL (fun k => q (Sum.inl k)) l
        + ∑ j ∈ SQ, ∑ l ∈ SQ, extS SQ (fun k => q (Sum.inr k)) j * ρQ j l
          * extS SQ (fun k => q (Sum.inr k)) l := by
  have e1 : ∀ j, ∑ l ∈ SL, extS SL (fun k => q (Sum.inl k)) j * ρL j l
      * extS SL (fun k => q (Sum.inl k)) l
      = ∑ l : SL, extS SL (fun k => q (Sum.inl k)) j * ρL j l * q (Sum.inl l) := fun j =>
    sum_extS SL (fun k => q (Sum.inl k)) (fun l y => extS SL (fun k => q (Sum.inl k)) j * ρL j l * y)
  have e2 : ∑ j ∈ SL, ∑ l : SL, extS SL (fun k => q (Sum.inl k)) j * ρL j l * q (Sum.inl l)
      = ∑ j : SL, ∑ l : SL, q (Sum.inl j) * ρL j l * q (Sum.inl l) :=
    sum_extS SL (fun k => q (Sum.inl k)) (fun j y => ∑ l : SL, y * ρL j l * q (Sum.inl l))
  have e3 : ∀ j, ∑ l ∈ SQ, extS SQ (fun k => q (Sum.inr k)) j * ρQ j l
      * extS SQ (fun k => q (Sum.inr k)) l
      = ∑ l : SQ, extS SQ (fun k => q (Sum.inr k)) j * ρQ j l * q (Sum.inr l) := fun j =>
    sum_extS SQ (fun k => q (Sum.inr k)) (fun l y => extS SQ (fun k => q (Sum.inr k)) j * ρQ j l * y)
  have e4 : ∑ j ∈ SQ, ∑ l : SQ, extS SQ (fun k => q (Sum.inr k)) j * ρQ j l * q (Sum.inr l)
      = ∑ j : SQ, ∑ l : SQ, q (Sum.inr j) * ρQ j l * q (Sum.inr l) :=
    sum_extS SQ (fun k => q (Sum.inr k)) (fun j y => ∑ l : SQ, y * ρQ j l * q (Sum.inr l))
  rw [Finset.sum_congr rfl fun j _ => e1 j, e2, Finset.sum_congr rfl fun j _ => e3 j, e4]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, gam_ll, gam_lr, gam_rl, gam_rr,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma littleOP_of_eq_off_ev {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {B : ℕ → Set Ω}
    (hY : LittleOP P Y) (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∉ B n → X n ω = Y n ω) : LittleOP P X := by
  intro ε hε
  have h' := (hY ε hε).add hB
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hn] with ω hω hmem
  by_cases hb : ω ∈ B n
  · exact Or.inr hb
  · left
    simp only [Set.mem_ofPred_eq] at hmem ⊢
    rw [← hω hb]
    exact hmem

omit mΩ in
lemma dot_eq_corr {n : ℕ} (v w : Fin n → ℝ) :
    v ⬝ᵥ w = Real.sqrt (eucSq v) * Real.sqrt (eucSq w)
      * ((v ⬝ᵥ w) / (Real.sqrt (eucSq v) * Real.sqrt (eucSq w))) := by
  by_cases h0 : Real.sqrt (eucSq v) * Real.sqrt (eucSq w) = 0
  · rcases mul_eq_zero.1 h0 with h | h
    · have : v = 0 := by
        by_contra hv
        exact (Real.sqrt_pos.2 (eucSq_pos hv)).ne' h
      simp [this]
    · have : w = 0 := by
        by_contra hw
        exact (Real.sqrt_pos.2 (eucSq_pos hw)).ne' h
      simp [this]
  · exact (mul_div_cancel₀ _ h0).symm

omit mΩ in
lemma tr_eq_corr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A * B).trace = Real.sqrt ((A * A).trace) * Real.sqrt ((B * B).trace)
      * ((A * B).trace / Real.sqrt ((A * A).trace * (B * B).trace)) := by
  rw [Real.sqrt_mul (trace_mul_self_nonneg hA)]
  by_cases h0 : Real.sqrt ((A * A).trace) * Real.sqrt ((B * B).trace) = 0
  · rcases mul_eq_zero.1 h0 with h | h
    · have : A = 0 := by
        by_contra hv
        exact (Real.sqrt_pos.2 (trace_mul_self_pos hA hv)).ne' h
      simp [this]
    · have : B = 0 := by
        by_contra hw
        exact (Real.sqrt_pos.2 (trace_mul_self_pos hB hw)).ne' h
      simp [this]
  · exact (mul_div_cancel₀ _ h0).symm

omit mΩ in
lemma lin_alg {r s a b D ρ c σ m : ℝ} (hr : r * r = σ) (hs : s * s = m) (hs0 : s ≠ 0)
    (hD : D ≠ 0) :
    2 * (r * a) / (s * D) * ρ * (2 * (r * b) / (s * D)) - 4 * σ * (a * b * c) / (m * D ^ 2)
      = 4 * σ / D ^ 2 * (a / s) * (b / s) * (ρ - c) := by
  subst hr hs
  field_simp
  ring

omit mΩ in
lemma quad_alg {q s a b D ρ c σ m : ℝ} (hq : q * q = 2) (hs : s * s = m) (hs0 : s ≠ 0)
    (hD : D ≠ 0) :
    q * σ * a / (s * D) * ρ * (q * σ * b / (s * D)) - 2 * σ ^ 2 * (a * b * c) / (m * D ^ 2)
      = 2 * σ ^ 2 / D ^ 2 * (a / s) * (b / s) * (ρ - c) := by
  have e1 : q * σ * a / (s * D) * ρ * (q * σ * b / (s * D))
      = (q * q) * (σ ^ 2 * a * b * ρ / (s * s * D ^ 2)) := by ring
  rw [e1, hq]
  subst hs
  field_simp

variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)

omit mΩ in
lemma lin_err_eq {σ : ℝ} (hσ : 0 < σ) (hm : 0 < E.m) (SL : Finset (Fin J)) (ρ : ℝ) (ω : Ω)
    (hL : ∀ j ∉ SL, E.mgv K σ j ω = 0) (j l : Fin J) :
    (if j ∈ SL ∧ l ∈ SL then 2 * sdl E K σ j ω / (Real.sqrt E.m * E.mgD0 σ ω) * ρ
        * (2 * sdl E K σ l ω / (Real.sqrt E.m * E.mgD0 σ ω)) else 0)
      - 4 * σ * (E.mgv K σ j ω ⬝ᵥ E.mgv K σ l ω) / (E.m * E.mgD0 σ ω ^ 2)
      = if j ∈ SL ∧ l ∈ SL then 4 * σ / E.mgD0 σ ω ^ 2
          * Real.sqrt (eucSq (E.mgv K σ j ω) / E.m) * Real.sqrt (eucSq (E.mgv K σ l ω) / E.m)
          * (ρ - (E.mgv K σ j ω ⬝ᵥ E.mgv K σ l ω)
            / (Real.sqrt (eucSq (E.mgv K σ j ω)) * Real.sqrt (eucSq (E.mgv K σ l ω))))
        else 0 := by
  split_ifs with hjl
  · have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
    have hD0 := (mgD0_pos E hσ ω).ne'
    have hs : Real.sqrt E.m * Real.sqrt E.m = E.m := Real.mul_self_sqrt hm'.le
    have hr : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
    have hs0 : Real.sqrt (E.m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm').ne'
    rw [Real.sqrt_div (eucSq_nonneg _), Real.sqrt_div (eucSq_nonneg _)]
    generalize hc : (E.mgv K σ j ω ⬝ᵥ E.mgv K σ l ω)
      / (Real.sqrt (eucSq (E.mgv K σ j ω)) * Real.sqrt (eucSq (E.mgv K σ l ω))) = corr
    rw [dot_eq_corr (E.mgv K σ j ω) (E.mgv K σ l ω), hc]
    unfold sdl
    exact lin_alg hr hs hs0 hD0
  · rw [not_and_or] at hjl
    rcases hjl with hj | hl
    · rw [hL j hj]; simp
    · rw [hL l hl]; simp

omit mΩ in
lemma quad_err_eq {σ : ℝ} (hσ : 0 < σ) (hm : 0 < E.m) (SQ : Finset (Fin J)) (ρ : ℝ) (ω : Ω)
    (hQ : ∀ j ∉ SQ, E.mgA K σ j ω = 0) (j l : Fin J) :
    (if j ∈ SQ ∧ l ∈ SQ then sdq E K σ j ω / (Real.sqrt E.m * E.mgD0 σ ω) * ρ
        * (sdq E K σ l ω / (Real.sqrt E.m * E.mgD0 σ ω)) else 0)
      - 2 * σ ^ 2 * (E.mgA K σ j ω * E.mgA K σ l ω).trace / (E.m * E.mgD0 σ ω ^ 2)
      = if j ∈ SQ ∧ l ∈ SQ then 2 * σ ^ 2 / E.mgD0 σ ω ^ 2
          * Real.sqrt ((E.mgA K σ j ω * E.mgA K σ j ω).trace / E.m)
          * Real.sqrt ((E.mgA K σ l ω * E.mgA K σ l ω).trace / E.m)
          * (ρ - (E.mgA K σ j ω * E.mgA K σ l ω).trace
            / Real.sqrt ((E.mgA K σ j ω * E.mgA K σ j ω).trace
              * (E.mgA K σ l ω * E.mgA K σ l ω).trace))
        else 0 := by
  split_ifs with hjl
  · have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
    have hD0 := (mgD0_pos E hσ ω).ne'
    have hs : Real.sqrt E.m * Real.sqrt E.m = E.m := Real.mul_self_sqrt hm'.le
    have hq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : Real.sqrt (E.m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm').ne'
    have hAj := mgA_isSymm E K σ j ω
    have hAl := mgA_isSymm E K σ l ω
    rw [Real.sqrt_div (trace_mul_self_nonneg hAj), Real.sqrt_div (trace_mul_self_nonneg hAl)]
    generalize hc : (E.mgA K σ j ω * E.mgA K σ l ω).trace
      / Real.sqrt ((E.mgA K σ j ω * E.mgA K σ j ω).trace
        * (E.mgA K σ l ω * E.mgA K σ l ω).trace) = corr
    rw [tr_eq_corr hAj hAl, hc]
    unfold sdq
    exact quad_alg hq hs hs0 hD0
  · rw [not_and_or] at hjl
    rcases hjl with hj | hl
    · rw [hQ j hj]; simp
    · rw [hQ l hl]; simp

omit mΩ in
lemma err_split {σ : ℝ} (hσ : 0 < σ) (hm : 0 < E.m) (SL SQ : Finset (Fin J))
    (ρL ρQ : Matrix (Fin J) (Fin J) ℝ) (ω : Ω)
    (hL : ∀ j ∉ SL, E.mgv K σ j ω = 0) (hQ : ∀ j ∉ SQ, E.mgA K σ j ω = 0) (j l : Fin J) :
    (cmat E K σ SL SQ ω * gam SL SQ ρL ρQ * (cmat E K σ SL SQ ω)ᵀ) j l
        - E.mgSigma K σ ω j l
      = (if j ∈ SL ∧ l ∈ SL then 4 * σ / E.mgD0 σ ω ^ 2
          * Real.sqrt (eucSq (E.mgv K σ j ω) / E.m) * Real.sqrt (eucSq (E.mgv K σ l ω) / E.m)
          * (ρL j l - (E.mgv K σ j ω ⬝ᵥ E.mgv K σ l ω)
            / (Real.sqrt (eucSq (E.mgv K σ j ω)) * Real.sqrt (eucSq (E.mgv K σ l ω))))
        else 0)
      + (if j ∈ SQ ∧ l ∈ SQ then 2 * σ ^ 2 / E.mgD0 σ ω ^ 2
          * Real.sqrt ((E.mgA K σ j ω * E.mgA K σ j ω).trace / E.m)
          * Real.sqrt ((E.mgA K σ l ω * E.mgA K σ l ω).trace / E.m)
          * (ρQ j l - (E.mgA K σ j ω * E.mgA K σ l ω).trace
            / Real.sqrt ((E.mgA K σ j ω * E.mgA K σ j ω).trace
              * (E.mgA K σ l ω * E.mgA K σ l ω).trace))
        else 0) := by
  have h1 := lin_err_eq E K hσ hm SL (ρL j l) ω hL j l
  have h2 := quad_err_eq E K hσ hm SQ (ρQ j l) ω hQ j l
  have hsplit : E.mgSigma K σ ω j l
      = 4 * σ * (E.mgv K σ j ω ⬝ᵥ E.mgv K σ l ω) / (E.m * E.mgD0 σ ω ^ 2)
        + 2 * σ ^ 2 * (E.mgA K σ j ω * E.mgA K σ l ω).trace / (E.m * E.mgD0 σ ω ^ 2) := by
    unfold Experiment.mgSigma; ring
  rw [cgc_apply, hsplit, ← h1, ← h2]
  ring

lemma meas_mgM (hK' : ∀ j i t, Measurable (fun ω => K j ω i t))
    (hf' : ∀ t, Measurable (E.f t)) (he : ∀ t, Measurable (E.eps t)) (j : Fin J) :
    Measurable (fun ω => E.mgM K j ω) := by
  show Measurable (fun ω => avgO (fun t => ((E.sample ω).yO t
    - (K j ω *ᵥ (E.sample ω).yIS) t) ^ 2))
  simp only [avgO, Sample.yO, Sample.yIS, Pi.add_apply, Matrix.mulVec, dotProduct,
    Experiment.sample]
  exact (Finset.measurable_sum _ fun t _ => (((hf' _).add (he _)).sub
    (Finset.measurable_sum _ fun s _ => (hK' j t s).mul ((hf' _).add (he _)))).pow_const 2).div_const _

lemma meas_mgStat (hK : ∀ j i t, Measurable[E.H] (fun ω => K j ω i t))
    (hf : ∀ t, Measurable[E.H] (E.f t)) (hH : E.H ≤ mΩ) (he : ∀ t, Measurable (E.eps t))
    (σ : ℝ) : Measurable (fun ω => E.mgStat K σ ω) := by
  have hK' : ∀ j i t, Measurable (fun ω => K j ω i t) := fun j i t => (hK j i t).mono hH le_rfl
  have hf' : ∀ t, Measurable (E.f t) := fun t => (hf t).mono hH le_rfl
  show Measurable (fun ω => WithLp.toLp 2
    (fun j => Real.sqrt (E.m : ℝ) * (E.mgR2 K j ω - E.mgTheta K σ j ω)))
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin J => ℝ)).measurable.comp ?_
  refine measurable_pi_iff.2 fun j => ?_
  unfold Experiment.mgR2
  exact measurable_const.mul ((measurable_const.sub ((((meas_mgc E K hK j).mono hH le_rfl).mul
    (meas_mgM E K hK' hf' he j)).div (E.measurable_D hf' he))).sub
    ((meas_mgTheta E K hK hf σ j).mono hH le_rfl))

end Joint

/-- **Joint CLT with an explicit random target** ((K.9), random-target reading): with
`C` the `𝓗`-measurable matrix of `cmat` and `Γ = diag(ρᴸ, ρᴽ)` on the retained forms, the
conditional law of `(√m(R̂²_j − ϑ_j))_j` is close in probability to `N(0, CΓC')`, `CΓC'` is
positive semidefinite and `𝓗`-measurable, and `CΓC' − Σ = o_p(1)` entrywise. -/
theorem joint_clt [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    (∀ n ω, (cmat (E n) (K n) sigEps SL SQ ω * gam SL SQ ρL ρQ
      * (cmat (E n) (K n) sigEps SL SQ ω)ᵀ).PosSemidef) ∧
    (∀ j l, LittleOP P (fun n ω => (cmat (E n) (K n) sigEps SL SQ ω * gam SL SQ ρL ρQ
      * (cmat (E n) (K n) sigEps SL SQ ω)ᵀ) j l - (E n).mgSigma (K n) sigEps ω j l)) ∧
    (∀ n j l, Measurable[(E n).H] (fun ω => (cmat (E n) (K n) sigEps SL SQ ω
      * gam SL SQ ρL ρQ * (cmat (E n) (K n) sigEps SL SQ ω)ᵀ) j l)) ∧
    (∀ n, Measurable (fun ω => (E n).mgStat (K n) sigEps ω)) ∧
    CondLawTendstoRandom P (fun n => (E n).H) (fun n ω => (E n).mgStat (K n) sigEps ω)
      (fun n ω => multivariateGaussian 0 (cmat (E n) (K n) sigEps SL SQ ω * gam SL SQ ρL ρQ
        * (cmat (E n) (K n) sigEps SL SQ ω)ᵀ)) := by
  classical
  have hσ : 0 < sigEps := (h.homosk 0).sigEps_pos
  have hHle : ∀ n, (E n).H ≤ mΩ := fun n => (h.homosk n).H_le
  have hfm : ∀ n t, Measurable[(E n).H] ((E n).f t) := fun n => (h.homosk n).f_meas
  have hem : ∀ n t, Measurable ((E n).eps t) := fun n => (h.homosk n).eps_meas
  have hmom : ∀ n, SrinivMoments P (E n).evec (E n).H sigEps δ Cmom := fun n =>
    (E n).srinivMoments_evec (h.homosk n) (h.third n) (h.fourth n)
  have hm_ev : ∀ᶠ n in atTop, 0 < (E n).m := h.m_tendsto.eventually_gt_atTop 0
  have hvm : ∀ n j i, Measurable[(E n).H] (fun ω => (E n).mgv (K n) sigEps j ω i) :=
    fun n => meas_mgv (E n) (K n) (h.K_meas n) (hfm n) sigEps
  have hAm : ∀ n j a b, Measurable[(E n).H] (fun ω => (E n).mgA (K n) sigEps j ω a b) :=
    fun n => meas_mgA (E n) (K n) (h.K_meas n) (hfm n) sigEps
  have hD0m : ∀ n, Measurable[(E n).H] (fun ω => (E n).mgD0 sigEps ω) := fun n =>
    meas_mgD0 (E n) (hfm n) sigEps
  -- omitted forms vanish a.s.
  have homit : ∀ n, ∀ᵐ ω ∂P, (∀ j ∉ SL, (E n).mgv (K n) sigEps j ω = 0) ∧
      (∀ j ∉ SQ, (E n).mgA (K n) sigEps j ω = 0) := by
    intro n
    have h1 : ∀ᵐ ω ∂P, ∀ j : Fin J, j ∉ SL → (E n).mgv (K n) sigEps j ω = 0 :=
      ae_all_iff.2 fun j => by
        by_cases hj : j ∈ SL
        · exact ae_of_all _ fun _ h' => absurd hj h'
        · exact (h.lin_omit n j hj).mono fun _ hω _ => hω
    have h2 : ∀ᵐ ω ∂P, ∀ j : Fin J, j ∉ SQ → (E n).mgA (K n) sigEps j ω = 0 :=
      ae_all_iff.2 fun j => by
        by_cases hj : j ∈ SQ
        · exact ae_of_all _ fun _ h' => absurd hj h'
        · exact (h.quad_omit n j hj).mono fun _ hω _ => hω
    filter_upwards [h1, h2] with ω h1 h2 using ⟨h1, h2⟩
  -- the correlation limits are symmetric with unit diagonal
  have hLs : ∀ k ∈ SL, ∀ l ∈ SL, ρL l k = ρL k l := fun k hk l hl =>
    LittleOP.const_unique (h.corrL l hl k hk) (h.corrL k hk l hl) fun n =>
      ae_of_all _ fun ω => by
        simp only [dotProduct_comm ((E n).mgv (K n) sigEps l ω),
          mul_comm (Real.sqrt (eucSq ((E n).mgv (K n) sigEps l ω)))]
  have hQs : ∀ k ∈ SQ, ∀ l ∈ SQ, ρQ l k = ρQ k l := fun k hk l hl =>
    LittleOP.const_unique (h.corrQ l hl k hk) (h.corrQ k hk l hl) fun n =>
      ae_of_all _ fun ω => by
        rw [Matrix.trace_mul_comm ((E n).mgA (K n) sigEps l ω) ((E n).mgA (K n) sigEps k ω),
          mul_comm (((E n).mgA (K n) sigEps l ω * (E n).mgA (K n) sigEps l ω).trace)]
  have hLd : ∀ k ∈ SL, ρL k k = 1 := fun k hk => by
    have := (h.corrL k hk k hk).eq_zero_of_ae_eq_const (c := 1 - ρL k k) fun n =>
      (h.lin_ret n k hk).mono fun ω hω => by
        show _ - _ = _
        rw [lin_self_corr hω]
    linarith
  have hQd : ∀ k ∈ SQ, ρQ k k = 1 := fun k hk => by
    have := (h.corrQ k hk k hk).eq_zero_of_ae_eq_const (c := 1 - ρQ k k) fun n =>
      (h.quad_ret n k hk).mono fun ω hω => by
        show _ - _ = _
        rw [quad_self_corr (mgA_isSymm (E n) (K n) sigEps k ω) hω]
    linarith
  have hΓ : (gam SL SQ ρL ρQ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2
      ⟨Matrix.IsHermitian.ext fun a b => ?_, fun x => ?_⟩
    · rcases a with a | a <;> rcases b with b | b <;>
        simp only [star_trivial, gam_ll, gam_lr, gam_rl, gam_rr]
      · exact hLs a.1 a.2 b.1 b.2
      · exact hQs a.1 a.2 b.1 b.2
    · rw [star_trivial, gam_quad]
      exact LittleOP.nonneg_of_nonneg (h.mart _ _).pqv fun n ω =>
        Finset.sum_nonneg fun t _ => by positivity
  have hΓd : ∀ a, 0 < gam SL SQ ρL ρQ a a := by
    rintro (k | k)
    · rw [gam_ll, hLd k.1 k.2]; exact one_pos
    · rw [gam_rr, hQd k.1 k.2]; exact one_pos
  -- the retained standardized forms
  have hZm : ∀ n, Measurable (zstd (E n) (K n) sigEps SL SQ) := by
    intro n
    have hx : ∀ t, Measurable (fun ω => (E n).evec t ω) := fun t => hem n _
    have hvM : ∀ j t, Measurable (fun ω => (E n).mgv (K n) sigEps j ω t) := fun j t =>
      (hvm n j t).mono (hHle n) le_rfl
    have hAM : ∀ j a b, Measurable (fun ω => (E n).mgA (K n) sigEps j ω a b) := fun j a b =>
      (hAm n j a b).mono (hHle n) le_rfl
    unfold zstd
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : SL ⊕ SQ => ℝ)).measurable.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with k | k
    · simp only [Sum.elim_inl]
      unfold linStd
      exact (measurable_dotProduct' (hvM k) hx).div
        (measurable_const.mul (measurable_eucSq (hvM k)).sqrt)
    · simp only [Sum.elim_inr]
      unfold quadStd
      exact ((measurable_quadForm' (hAM k) hx).sub
        (measurable_const.mul (measurable_matrix_trace (hAM k)))).div
        (measurable_const.mul (measurable_trace_mul_self (hAM k)).sqrt)
  have hCLT : CondLawTendsto P (fun n => (E n).H) (fun n => zstd (E n) (K n) sigEps SL SQ)
      (fun _ => multivariateGaussian 0 (gam SL SQ ρL ρQ)) := by
    refine condLawTendsto_of_martCond hHH (fun n => (E n).T + (E n).m) (fun n => (E n).evec)
      (fun n => (E n).H) sigEps δ Cmom hmom _ hZm _ hΓ hΓd
      (fun q n ω => cwLin SL (fun j => (E n).mgv (K n) sigEps j ω)
        (extS SL fun k => (q : SL ⊕ SQ → ℝ) (Sum.inl k)))
      (fun q n ω => cwQuad SQ (fun j => (E n).mgA (K n) sigEps j ω)
        (extS SQ fun k => (q : SL ⊕ SQ → ℝ) (Sum.inr k)))
      (fun q n t => measurable_cwLin _ (fun k t => hvm n k t) _ t)
      (fun q n s t => measurable_cwQuad _ (fun k a b => hAm n k a b) _ s t)
      (fun q n => ⟨_, fun ω s t => ⟨(abs_cwLin_le _ _ _ t).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
        (abs_cwQuad_le _ _ (fun k => mgA_isSymm (E n) (K n) sigEps k ω) _ s t).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))⟩⟩)
      (fun q => ?_) (fun q n => ae_of_all _ fun ω => ?_)
    · rw [gam_quad]
      exact h.mart _ _
    · have hu : normU sigEps ((E n).evec) ω
          = (Real.sqrt sigEps)⁻¹ • (fun t => (E n).evec t ω) := by
        funext t; simp [normU, div_eq_inv_mul]
      rw [hu, sum_lqDelta _ _ (cwQuad_isSymm _ _
          (fun k => mgA_isSymm (E n) (K n) sigEps k ω) _), cwLin_dotProduct,
        cwQuad_quadForm_sub_trace _ _ _ hσ,
        sum_extS SL _ (fun k y => y * linStd sigEps ((E n).mgv (K n) sigEps k ω)
          (fun t => (E n).evec t ω)),
        sum_extS SQ _ (fun k y => y * quadStd sigEps ((E n).mgA (K n) sigEps k ω)
          (fun t => (E n).evec t ω))]
      simp [zstd, PiLp.inner_apply, Fintype.sum_sum_type, mul_comm]
  -- tightness of the standardized forms
  have hZb : ∀ a, BigOP P (fun n ω => (zstd (E n) (K n) sigEps SL SQ ω) a) := fun a =>
    BigOP.of_abs_le' (bigOP_norm_of_tendstoInDistribution
      (hCLT.tendstoInDistribution hHle hZm)) fun n ω => by
        rw [abs_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zstd (E n) (K n) sigEps SL SQ ω) a
  -- `O_p(1)` scales
  have hinvD : BigOP P (fun n ω => 1 / (E n).mgD0 sigEps ω) :=
    bigOP_of_le_eventually (BigOP.const' (1 / sigEps)) (Eventually.of_forall fun n ω => by
      rw [abs_of_pos (one_div_pos.2 (mgD0_pos (E n) hσ ω))]
      exact one_div_le_one_div_of_le hσ (mgD0_ge (E n) sigEps ω))
  have hα : ∀ j, BigOP P (fun n ω => 2 + (E n).mgB (K n) j ω * (1 / sigEps)) := fun j =>
    (BigOP.const' 2).add' ((h.B_bdd j).mul' (BigOP.const' (1 / sigEps)))
  have hSv : ∀ j, BigOP P (fun n ω => eucSq ((E n).mgv (K n) sigEps j ω) / (E n).m) := by
    intro j
    refine bigOP_of_le_eventually ((((((h.K_bdd j).mul' (h.K_bdd j)).mul' (h.B_bdd j)).add'
      (((BigOP.const' 2).mul' ((hα j).mul' (hα j))).mul' h.F_bdd)).add'
      ((BigOP.const' 4).mul' h.F_bdd)).add' ((BigOP.const' 4).mul' (h.B_bdd j))) ?_
    filter_upwards [hm_ev] with n hn ω
    have hm' : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hn
    have hv := eucSq_mgv_le (E n) (K n) hn sigEps j ω
    have hal := abs_mgAlpha_le (E n) (K n) hσ j ω
    have hF := mgF_nonneg (E n) ω
    have hB := mgB_nonneg (E n) (K n) j ω
    have ha2 : (E n).mgAlpha (K n) sigEps j ω ^ 2
        ≤ (2 + (E n).mgB (K n) j ω * (1 / sigEps)) * (2 + (E n).mgB (K n) j ω * (1 / sigEps)) := by
      rw [← sq, ← sq_abs, mul_one_div]
      exact pow_le_pow_left₀ (abs_nonneg _) hal 2
    rw [abs_of_nonneg (div_nonneg (eucSq_nonneg _) hm'.le), div_le_iff₀ hm']
    have := mul_le_mul_of_nonneg_right ha2 hF
    nlinarith
  have hSA : ∀ j, BigOP P (fun n ω =>
      ((E n).mgA (K n) sigEps j ω * (E n).mgA (K n) sigEps j ω).trace / (E n).m) := by
    intro j
    refine bigOP_of_le_eventually ((((h.K_bdd j).mul' (h.K_bdd j)).add' (BigOP.const' 2)).add'
      ((hα j).mul' (hα j))) ?_
    filter_upwards [hm_ev] with n hn ω
    have hm' : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hn
    have ht := trace_mgA_sq_div_le (E n) (K n) hn sigEps j ω
    have hal := abs_mgAlpha_le (E n) (K n) hσ j ω
    have ha2 : (E n).mgAlpha (K n) sigEps j ω ^ 2
        ≤ (2 + (E n).mgB (K n) j ω * (1 / sigEps)) * (2 + (E n).mgB (K n) j ω * (1 / sigEps)) := by
      rw [← sq, ← sq_abs, mul_one_div]
      exact pow_le_pow_left₀ (abs_nonneg _) hal 2
    rw [abs_of_nonneg (div_nonneg (trace_mul_self_nonneg (mgA_isSymm (E n) (K n) sigEps j ω))
      hm'.le)]
    nlinarith
  -- the matrix `C`: `𝓗`-measurable with `O_p(1)` entries
  have hCm : ∀ n j a, Measurable[(E n).H] (fun ω => cmat (E n) (K n) sigEps SL SQ ω j a) := by
    intro n j a
    rcases a with k | k
    · simp only [cmat, Sum.elim_inl, sdl]
      split_ifs
      · exact (measurable_const.mul (measurable_const.mul (measurable_eucSq (hvm n k)).sqrt)).div
          (measurable_const.mul (hD0m n))
      · exact measurable_const
    · simp only [cmat, Sum.elim_inr, sdq]
      split_ifs
      · exact (measurable_const.mul (measurable_trace_mul_self (hAm n k)).sqrt).div
          (measurable_const.mul (hD0m n))
      · exact measurable_const
  have hCb : ∀ j a, BigOP P (fun n ω => cmat (E n) (K n) sigEps SL SQ ω j a) := by
    intro j a
    rcases a with k | k
    · by_cases hk : (k : Fin J) = j
      · simp only [cmat, Sum.elim_inl, if_pos hk, sdl]
        refine bigOP_of_le_eventually ((BigOP.const' (2 * Real.sqrt sigEps / sigEps)).mul'
          (hSv k).sqrt) ?_
        filter_upwards [hm_ev] with n hn ω
        have hm' : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hn
        have hsm := Real.sqrt_pos.2 hm'
        have hD0 := mgD0_pos (E n) hσ ω
        rw [abs_of_nonneg (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hD0.le)),
          Real.sqrt_div (eucSq_nonneg _)]
        calc 2 * (Real.sqrt sigEps * Real.sqrt (eucSq ((E n).mgv (K n) sigEps (↑k) ω)))
              / (Real.sqrt ((E n).m : ℝ) * (E n).mgD0 sigEps ω)
            = 2 * Real.sqrt sigEps * Real.sqrt (eucSq ((E n).mgv (K n) sigEps (↑k) ω))
              / Real.sqrt ((E n).m : ℝ) / (E n).mgD0 sigEps ω := by ring
          _ ≤ 2 * Real.sqrt sigEps * Real.sqrt (eucSq ((E n).mgv (K n) sigEps (↑k) ω))
              / Real.sqrt ((E n).m : ℝ) / sigEps :=
            div_le_div_of_nonneg_left (by positivity) hσ (mgD0_ge (E n) sigEps ω)
          _ = _ := by ring
      · simp only [cmat, Sum.elim_inl, hk, ↓reduceIte]
        exact BigOP.const' 0
    · by_cases hk : (k : Fin J) = j
      · simp only [cmat, Sum.elim_inr, if_pos hk, sdq]
        refine bigOP_of_le_eventually ((BigOP.const' (Real.sqrt 2 * sigEps / sigEps)).mul'
          (hSA k).sqrt) ?_
        filter_upwards [hm_ev] with n hn ω
        have hm' : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hn
        have hsm := Real.sqrt_pos.2 hm'
        have hD0 := mgD0_pos (E n) hσ ω
        rw [abs_of_nonneg (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hD0.le)),
          Real.sqrt_div (trace_mul_self_nonneg
          (mgA_isSymm (E n) (K n) sigEps k ω))]
        calc Real.sqrt 2 * sigEps * Real.sqrt (((E n).mgA (K n) sigEps (↑k) ω
              * (E n).mgA (K n) sigEps (↑k) ω).trace)
              / (Real.sqrt ((E n).m : ℝ) * (E n).mgD0 sigEps ω)
            = Real.sqrt 2 * sigEps * Real.sqrt (((E n).mgA (K n) sigEps (↑k) ω
              * (E n).mgA (K n) sigEps (↑k) ω).trace)
              / Real.sqrt ((E n).m : ℝ) / (E n).mgD0 sigEps ω := by ring
          _ ≤ Real.sqrt 2 * sigEps * Real.sqrt (((E n).mgA (K n) sigEps (↑k) ω
              * (E n).mgA (K n) sigEps (↑k) ω).trace)
              / Real.sqrt ((E n).m : ℝ) / sigEps :=
            div_le_div_of_nonneg_left (by positivity) hσ (mgD0_ge (E n) sigEps ω)
          _ = _ := by ring
      · simp only [cmat, Sum.elim_inr, hk, ↓reduceIte]
        exact BigOP.const' 0
  -- transport by `C`
  have hT := (hCLT.toRandom).map_mulVec_gaussian hHle hZm (fun _ _ => hΓ) hCm hCb
  have hStatm : ∀ n, Measurable (fun ω => (E n).mgStat (K n) sigEps ω) := fun n =>
    meas_mgStat (E n) (K n) (h.K_meas n) (hfm n) (hHle n) (hem n) sigEps
  have hza : ∀ n a, Measurable (fun ω => (zstd (E n) (K n) sigEps SL SQ ω) a) := fun n a =>
    (measurable_pi_apply a).comp
      ((PiLp.continuous_ofLp (p := 2) (β := fun _ : SL ⊕ SQ => ℝ)).measurable.comp (hZm n))
  have hCZm : ∀ n, Measurable (fun ω => WithLp.toLp 2 (cmat (E n) (K n) sigEps SL SQ ω
      *ᵥ WithLp.ofLp (zstd (E n) (K n) sigEps SL SQ ω))) := by
    intro n
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin J => ℝ)).measurable.comp ?_
    refine measurable_pi_iff.2 fun j => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun a _ => ((hCm n j a).mono (hHle n) le_rfl).mul (hza n a)
  -- `D_0/D → 1` (conditional Chebyshev)
  have hRD := littleOP_D_div_mse0 E h.m_tendsto h.homosk h.fourth
  have hinvR : LittleOP P (fun n ω => (E n).mgD0 sigEps ω / (E n).mgD ω - 1) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hRD _ (lt_min one_half_pos (half_pos hε))) (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    exact absurd hω (not_le.2 (abs_div_sub_one_lt ((E n).mse0_pos hσ ω) hε (not_le.1 hlt)))
  have hbad : Tendsto (fun n => P {ω | (E n).mgD ω = 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hRD (1 / 2) one_half_pos)
      (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    show 1 / 2 ≤ |((E n).sample ω).D / (E n).mse0 sigEps ω - 1|
    rw [show ((E n).sample ω).D = 0 from hω, zero_div, zero_sub, abs_neg, abs_one]
    norm_num
  have hdiff : ∀ j, LittleOP P (fun n ω => (E n).mgStat (K n) sigEps ω j
      - (WithLp.toLp 2 (cmat (E n) (K n) sigEps SL SQ ω
        *ᵥ WithLp.ofLp (zstd (E n) (K n) sigEps SL SQ ω))) j) := by
    intro j
    have hCZb : BigOP P (fun n ω => (cmat (E n) (K n) sigEps SL SQ ω
        *ᵥ WithLp.ofLp (zstd (E n) (K n) sigEps SL SQ ω)) j) :=
      BigOP.of_abs_le' (BigOP.finset_sum Finset.univ fun a _ => (hCb j a).mul' (hZb a))
        fun n ω => le_of_eq rfl
    refine littleOP_of_eq_off_ev (LittleOP.Bmul hCZb hinvR) hbad ?_
    filter_upwards [hm_ev] with n hn
    filter_upwards [homit n] with ω hω hD
    exact stat_sub_eq (E n) (K n) hσ hn SL SQ ω hω.1 hω.2 hD j
  have hS := hT.of_dist hHle hStatm hCZm (fun _ _ => inferInstance)
    (fun ε hε => tendsto_measure_dist_of_littleOP hdiff hε)
  -- the error `CΓC' − Σ`
  have hErr : ∀ j l, LittleOP P (fun n ω => (cmat (E n) (K n) sigEps SL SQ ω * gam SL SQ ρL ρQ
      * (cmat (E n) (K n) sigEps SL SQ ω)ᵀ) j l - (E n).mgSigma (K n) sigEps ω j l) := by
    intro j l
    have hlin : LittleOP P (fun n ω => if j ∈ SL ∧ l ∈ SL then 4 * sigEps / (E n).mgD0 sigEps ω ^ 2
        * Real.sqrt (eucSq ((E n).mgv (K n) sigEps j ω) / (E n).m)
        * Real.sqrt (eucSq ((E n).mgv (K n) sigEps l ω) / (E n).m)
        * (ρL j l - ((E n).mgv (K n) sigEps j ω ⬝ᵥ (E n).mgv (K n) sigEps l ω)
          / (Real.sqrt (eucSq ((E n).mgv (K n) sigEps j ω))
            * Real.sqrt (eucSq ((E n).mgv (K n) sigEps l ω)))) else 0) := by
      by_cases hjl : j ∈ SL ∧ l ∈ SL
      · simp only [hjl, and_self, ↓reduceIte]
        refine LittleOP.Bmul ((((BigOP.const' (4 * sigEps)).mul' (hinvD.mul' hinvD)).mul'
          (hSv j).sqrt).mul' (hSv l).sqrt |>.of_abs_le' fun n ω => le_of_eq ?_)
          ((h.corrL j hjl.1 l hjl.2).of_abs_le fun n ω => le_of_eq (abs_sub_comm _ _))
        congr 1
        ring
      · simp only [hjl, ↓reduceIte]
        exact littleOP_zero
    have hquad : LittleOP P (fun n ω => if j ∈ SQ ∧ l ∈ SQ then
        2 * sigEps ^ 2 / (E n).mgD0 sigEps ω ^ 2
        * Real.sqrt (((E n).mgA (K n) sigEps j ω * (E n).mgA (K n) sigEps j ω).trace / (E n).m)
        * Real.sqrt (((E n).mgA (K n) sigEps l ω * (E n).mgA (K n) sigEps l ω).trace / (E n).m)
        * (ρQ j l - ((E n).mgA (K n) sigEps j ω * (E n).mgA (K n) sigEps l ω).trace
          / Real.sqrt (((E n).mgA (K n) sigEps j ω * (E n).mgA (K n) sigEps j ω).trace
            * ((E n).mgA (K n) sigEps l ω * (E n).mgA (K n) sigEps l ω).trace)) else 0) := by
      by_cases hjl : j ∈ SQ ∧ l ∈ SQ
      · simp only [hjl, and_self, ↓reduceIte]
        refine LittleOP.Bmul ((((BigOP.const' (2 * sigEps ^ 2)).mul' (hinvD.mul' hinvD)).mul'
          (hSA j).sqrt).mul' (hSA l).sqrt |>.of_abs_le' fun n ω => le_of_eq ?_)
          ((h.corrQ j hjl.1 l hjl.2).of_abs_le fun n ω => le_of_eq (abs_sub_comm _ _))
        congr 1
        ring
      · simp only [hjl, ↓reduceIte]
        exact littleOP_zero
    refine littleOP_congr_ae (hlin.add' hquad) ?_
    filter_upwards [hm_ev] with n hn
    filter_upwards [homit n] with ω hω
    exact err_split (E n) (K n) hσ hn SL SQ ρL ρQ ω hω.1 hω.2 j l
  have hCGm : ∀ n j l, Measurable[(E n).H] (fun ω => (cmat (E n) (K n) sigEps SL SQ ω
      * gam SL SQ ρL ρQ * (cmat (E n) (K n) sigEps SL SQ ω)ᵀ) j l) := by
    intro n j l
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun b _ => (Finset.measurable_sum _ fun a _ =>
      (hCm n j a).mul measurable_const).mul (hCm n l b)
  refine ⟨fun n ω => ?_, hErr, hCGm, hStatm, hS⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.mul_mul_conjTranspose_same (cmat (E n) (K n) sigEps SL SQ ω)

end MergedAppI

/-- Proposition K.2, **case (i)** (Bonferroni, `q̂ = z_{1−γ/J}`). Under the conditions of the
proposition (`MergedConditions`, with the retained forms of the module docstring):
* (K.9) conditionally on `𝓗`, `(√m(R̂²_j − ϑ_j))_j ⇒ N(0, Σ + o_p(1))`
  (`MergedJointCLT`, random-target reading), and `ϑ_j ≤ R̃²_*` for every `j`, `n`, `ω`;
* for any standard errors with `σ̂_j ≥ s_j − o_p(1)` for every `j`, (K.10) with
  `q̂ = z_{1−γ/J}` is an asymptotic one-sided `(1 − γ)` lower confidence bound for `R̃²_*`,
  `0 < γ < 1/2` (`MergedLowerBound`).
Case (ii) (`J = 2`, `q̂ = q_γ(ρ̂)`) is `paper_prop_merged_app_case_ii` in
`KappaExampleMerged.lean`. The paper's case (i) has `J ≥ 2`; the Lean statement holds for every
`J`. -/
theorem paper_prop_merged_app_case_i [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    MergedJointCLT P E K sigEps ∧
      (∀ n j ω, (E n).mgTheta (K n) sigEps j ω ≤ (E n).Rtilde2 sigEps ω) ∧
      ∀ σh : (n : ℕ) → Fin J → Ω → ℝ,
        (∀ j, LiminfGeInProb P (fun n ω => σh n j ω) (fun n ω => (E n).mgs (K n) sigEps j ω)) →
        MergedLowerBound P E K sigEps σh := by
  classical
  have hσ : 0 < sigEps := (h.homosk 0).sigEps_pos
  have hHle : ∀ n, (E n).H ≤ mΩ := fun n => (h.homosk n).H_le
  obtain ⟨hPSD, hErr, hCGm, hStatm, hS⟩ :=
    MergedAppI.joint_clt hHH E K sigEps δ Cmom SL SQ ρL ρQ h
  have hadd : ∀ n ω, (E n).mgSigma (K n) sigEps ω
      + (MergedAppI.cmat (E n) (K n) sigEps SL SQ ω * MergedAppI.gam SL SQ ρL ρQ
        * (MergedAppI.cmat (E n) (K n) sigEps SL SQ ω)ᵀ - (E n).mgSigma (K n) sigEps ω)
      = MergedAppI.cmat (E n) (K n) sigEps SL SQ ω * MergedAppI.gam SL SQ ρL ρQ
        * (MergedAppI.cmat (E n) (K n) sigEps SL SQ ω)ᵀ := fun n ω => add_sub_cancel _ _
  refine ⟨?_, fun n j ω => MergedAppI.theta_le (E n) (K n) hσ j ω, ?_⟩
  · unfold MergedJointCLT
    refine ⟨fun n ω => MergedAppI.cmat (E n) (K n) sigEps SL SQ ω * MergedAppI.gam SL SQ ρL ρQ
      * (MergedAppI.cmat (E n) (K n) sigEps SL SQ ω)ᵀ - (E n).mgSigma (K n) sigEps ω,
      fun j l => hErr j l, fun n ω => by rw [hadd]; exact hPSD n ω, ?_⟩
    simp only [hadd]
    exact hS
  · intro σh hσh
    unfold MergedLowerBound
    intro γ zq hγ hγ2 hzq
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ
      have hempty : ∀ n, {ω | (E n).Rtilde2 sigEps ω < (E n).mgLB (K n) zq (σh n) ω}
          = (∅ : Set Ω) := fun n => Set.eq_empty_of_forall_notMem fun ω hω => by
        simp only [Set.mem_ofPred_eq, Experiment.mgLB, Real.iSup_of_isEmpty, max_self] at hω
        linarith [MergedAppI.Rtilde2_nonneg (E n) hσ ω]
      simp only [hempty, measure_empty, limsup_const]
      exact zero_le
    · have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have hz0 : 0 ≤ zq := by
        by_contra hneg
        have h1 := gaussian_cdf_lt_half (not_le.1 hneg)
        have h2 : γ / J ≤ γ := div_le_self hγ.le hJR
        linarith
      have hcdf : cdf (gaussianReal 0 1) (-zq) = γ / J := by rw [gaussian_cdf_neg, hzq]; ring
      have hm_ev : ∀ᶠ n in atTop, 0 < (E n).m := h.m_tendsto.eventually_gt_atTop 0
      have hj : ∀ j, limsup (fun n => P {ω | zq * σh n j ω < (E n).mgStat (K n) sigEps ω j})
          atTop ≤ ENNReal.ofReal (γ / J) := by
        intro j
        rw [← hcdf]
        exact MergedAppI.limsup_marginal (Sg := fun n ω => (E n).mgSigma (K n) sigEps ω)
          hHle hStatm hPSD hCGm hS j
          (fun n ω => MergedAppI.mgSigma_diag_nonneg (E n) (K n) hσ j ω) (hErr j j)
          (h.s_nondeg j) (hσh j) hz0
      have hle : ∀ᶠ n in atTop, P {ω | (E n).Rtilde2 sigEps ω < (E n).mgLB (K n) zq (σh n) ω}
          ≤ ∑ j, P {ω | zq * σh n j ω < (E n).mgStat (K n) sigEps ω j} := by
        filter_upwards [hm_ev] with n hn
        refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
        have h0 := MergedAppI.Rtilde2_nonneg (E n) hσ ω
        have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
        have hlt : (E n).Rtilde2 sigEps ω < ⨆ j, ((E n).mgR2 (K n) j ω
            - zq * σh n j ω / Real.sqrt ((E n).m : ℝ)) := by
          unfold Experiment.mgLB at hω
          rcases le_total (⨆ j, ((E n).mgR2 (K n) j ω
              - zq * σh n j ω / Real.sqrt ((E n).m : ℝ))) 0 with hle0 | hle0
          · rw [max_eq_left hle0] at hω; linarith
          · rwa [max_eq_right hle0] at hω
        obtain ⟨j, hj'⟩ := exists_lt_of_lt_ciSup hlt
        refine ⟨j, ?_⟩
        have hth := MergedAppI.theta_le (E n) (K n) hσ j ω
        have hsm : 0 < Real.sqrt ((E n).m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
        have h3 : zq * σh n j ω / Real.sqrt ((E n).m : ℝ)
            < (E n).mgR2 (K n) j ω - (E n).mgTheta (K n) sigEps j ω := by linarith
        rw [div_lt_iff₀ hsm] at h3
        show zq * σh n j ω < Real.sqrt ((E n).m : ℝ)
          * ((E n).mgR2 (K n) j ω - (E n).mgTheta (K n) sigEps j ω)
        linarith
      calc limsup (fun n => P {ω | (E n).Rtilde2 sigEps ω < (E n).mgLB (K n) zq (σh n) ω}) atTop
          ≤ limsup (fun n => ∑ j, P {ω | zq * σh n j ω < (E n).mgStat (K n) sigEps ω j})
              atTop := limsup_le_limsup hle
        _ ≤ ∑ j, limsup (fun n => P {ω | zq * σh n j ω < (E n).mgStat (K n) sigEps ω j})
              atTop := MergedAppI.limsup_finset_sum_le Finset.univ
                (fun j n => P {ω | zq * σh n j ω < (E n).mgStat (K n) sigEps ω j})
        _ ≤ ∑ _j : Fin J, ENNReal.ofReal (γ / J) := Finset.sum_le_sum fun j _ => hj j
        _ = ENNReal.ofReal γ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1
            field_simp

/-! ## Helpers for Corollary K.1

Part (a) of the corollary is proved without the CLT (`merged_feasible_a`); part (b) applies
case (i) of Proposition K.2 with `σ̂_j = mgSigHat`, whose premise `σ̂_j ≥ s_j − o_p(1)` is
`merged_feasible_liminf`. -/

omit mΩ in
lemma opNorm_smul_mf {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    opNorm (c • A) = |c| * opNorm A := by
  simp [opNorm, map_smul, norm_smul]

namespace Experiment
variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)

omit mΩ in
lemma mf_m_opNorm (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    (E.m : ℝ) * opNorm ((E.withK (K j)).sample ω).A = kNorm (K j ω) ^ 2 := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  rw [kNorm, Real.sq_sqrt (opNorm_nonneg _)]
  show (E.m : ℝ) * opNorm ((1 / (E.m : ℝ)) • ((K j ω)ᵀ * K j ω)) = _
  rw [opNorm_smul_mf, abs_of_pos (by positivity)]
  field_simp

omit mΩ in
lemma mf_t_eq (j : Fin J) (ω : Ω) : E.mgt K j j ω = E.mgL K j ω := by
  show _ = ((1 / (E.m : ℝ)) • ((K j ω)ᵀ * K j ω)).trace
  rw [Matrix.trace_smul, smul_eq_mul, mgt]
  ring

omit mΩ in
lemma mf_L_nonneg (j : Fin J) (ω : Ω) : 0 ≤ E.mgL K j ω := Sample.Lhat_nonneg _

omit mΩ in
lemma mf_c_pos (j : Fin J) (ω : Ω) : 0 < E.mgc K j ω := by
  have := E.mf_L_nonneg K j ω
  rw [mgc]; positivity

omit mΩ in
lemma mf_c_le_one (j : Fin J) (ω : Ω) : E.mgc K j ω ≤ 1 := by
  have := E.mf_L_nonneg K j ω
  rw [mgc, div_le_one (by positivity)]; linarith

omit mΩ in
lemma mf_c_mul (j : Fin J) (ω : Ω) : E.mgc K j ω * (1 + E.mgL K j ω) = 1 := by
  have := E.mf_L_nonneg K j ω
  rw [mgc]; field_simp

omit mΩ in
lemma mf_B_eq (j : Fin J) (ω : Ω) : E.mgB K j ω = ((E.withK (K j)).sample ω).Bhat := rfl

omit mΩ in
lemma mf_B_nonneg (j : Fin J) (ω : Ω) : 0 ≤ E.mgB K j ω :=
  div_nonneg (eucSq_nonneg _) (Nat.cast_nonneg _)

omit mΩ in
lemma mf_P_eq (j : Fin J) (ω : Ω) :
    E.mgP K j j ω = E.mgM K j ω - E.mgD ω + 2 * E.mgC K j ω := by
  set a := (E.sample ω).yO
  set b := E.mgYhat K j ω
  have hM : E.mgM K j ω = (∑ t, (a t - b t) ^ 2) / E.m := rfl
  have hD : E.mgD ω = (∑ t, a t ^ 2) / E.m := rfl
  have key : ∑ t, b t * b t = ∑ t, (a t - b t) ^ 2 - ∑ t, a t ^ 2 + 2 * ∑ t, a t * b t := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hM, hD, mgP, mgC, dotProduct, dotProduct, key]
  ring

omit mΩ in
lemma mf_B_split (j : Fin J) (ω : Ω) :
    E.mgB K j ω = E.mgF ω
      - 2 * (((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m)
      + ((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m := by
  set a := (E.sample ω).fO
  set b := K j ω *ᵥ (E.sample ω).fIS
  have hB : E.mgB K j ω = (∑ t, (a t - b t) ^ 2) / E.m := rfl
  have hF : E.mgF ω = (∑ t, a t ^ 2) / E.m := rfl
  have key : ∑ t, (a t - b t) ^ 2 = ∑ t, a t ^ 2 - 2 * ∑ t, a t * b t + ∑ t, b t * b t := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hB, hF, dotProduct, dotProduct, key]
  ring

omit mΩ in
lemma mf_Hh_le (j : Fin J) (ω : Ω) :
    ((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m
      ≤ 2 * E.mgF ω + 2 * E.mgB K j ω := by
  set a := (E.sample ω).fO
  set b := K j ω *ᵥ (E.sample ω).fIS
  have hB : E.mgB K j ω = (∑ t, (a t - b t) ^ 2) / E.m := rfl
  have hF : E.mgF ω = (∑ t, a t ^ 2) / E.m := rfl
  rw [hB, hF, dotProduct, mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (a t + (a t - b t))]

omit mΩ in
lemma mf_G_abs (j : Fin J) (ω : Ω) :
    |((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m|
      ≤ E.mgF ω + ((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m := by
  set a := (E.sample ω).fO
  set b := K j ω *ᵥ (E.sample ω).fIS
  have hF : E.mgF ω = (∑ t, a t ^ 2) / E.m := rfl
  rw [hF, dotProduct, dotProduct, ← add_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a t + b t), sq_nonneg (a t - b t)]

omit mΩ in
lemma mf_vv_le (hm : 0 < E.m) (sigEps : ℝ) (j : Fin J) (ω : Ω) :
    (E.mgv K sigEps j ω ⬝ᵥ E.mgv K sigEps j ω) / E.m
      ≤ E.mgAlpha K sigEps j ω ^ 2 * E.mgF ω
        + 2 * E.mgAlpha K sigEps j ω * E.mgc K j ω
          * (((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m)
        + E.mgc K j ω ^ 2
          * (((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m)
        + E.mgc K j ω ^ 2 * kNorm (K j ω) ^ 2 * E.mgB K j ω := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hKt : ((K j ω)ᵀ *ᵥ E.mgr K j ω) ⬝ᵥ ((K j ω)ᵀ *ᵥ E.mgr K j ω)
      ≤ (E.m : ℝ) * opNorm ((E.withK (K j)).sample ω).A * (E.mgr K j ω ⬝ᵥ E.mgr K j ω) :=
    ((E.withK (K j)).sample ω).Kt_mulVec_le (E.mgr K j ω)
  rw [E.mf_m_opNorm K hm j ω] at hKt
  have hrr : E.mgr K j ω ⬝ᵥ E.mgr K j ω = E.m * E.mgB K j ω := by
    rw [mgB, ← eucSq_eq_dot]; field_simp
  have hF : (E.sample ω).fO ⬝ᵥ (E.sample ω).fO = E.m * E.mgF ω := by
    show _ = E.m * ((∑ t, (E.sample ω).fO t ^ 2) / E.m)
    rw [dotProduct]; field_simp
  have hv : E.mgv K sigEps j ω ⬝ᵥ E.mgv K sigEps j ω
      = E.mgc K j ω ^ 2 * (((K j ω)ᵀ *ᵥ E.mgr K j ω) ⬝ᵥ ((K j ω)ᵀ *ᵥ E.mgr K j ω))
        + (E.mgAlpha K sigEps j ω ^ 2 * ((E.sample ω).fO ⬝ᵥ (E.sample ω).fO)
          + 2 * E.mgAlpha K sigEps j ω * E.mgc K j ω
            * ((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS))
          + E.mgc K j ω ^ 2 * ((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS))) := by
    rw [mgv, dotProduct_catV]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (K j ω *ᵥ (E.sample ω).fIS) (E.sample ω).fO]
    ring
  rw [hv, div_le_iff₀ hm']
  have h1 := mul_le_mul_of_nonneg_left hKt (sq_nonneg (E.mgc K j ω))
  rw [hrr] at h1
  have e : (E.mgAlpha K sigEps j ω ^ 2 * E.mgF ω
        + 2 * E.mgAlpha K sigEps j ω * E.mgc K j ω
          * (((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m)
        + E.mgc K j ω ^ 2
          * (((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m)
        + E.mgc K j ω ^ 2 * kNorm (K j ω) ^ 2 * E.mgB K j ω) * E.m
      = E.mgAlpha K sigEps j ω ^ 2 * ((E.sample ω).fO ⬝ᵥ (E.sample ω).fO)
          + 2 * E.mgAlpha K sigEps j ω * E.mgc K j ω
            * ((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS))
          + E.mgc K j ω ^ 2 * ((K j ω *ᵥ (E.sample ω).fIS) ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS))
        + E.mgc K j ω ^ 2 * (kNorm (K j ω) ^ 2 * (E.m * E.mgB K j ω)) := by
    rw [hF]; field_simp
  rw [e]
  linarith

omit mΩ in
lemma mf_trace (hm : 0 < E.m) (sigEps : ℝ) (j : Fin J) (ω : Ω) :
    (E.mgA K sigEps j ω * E.mgA K sigEps j ω).trace / E.m
      = E.mgAlpha K sigEps j ω ^ 2 + 2 * E.mgc K j ω ^ 2 * E.mgL K j ω
        + E.mgc K j ω ^ 2 * E.mgu K j j ω := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hL : E.mgL K j ω = ((K j ω)ᵀ * K j ω).trace / E.m := by
    rw [← E.mf_t_eq K j ω, mgt]
  rw [hL, mgu, mgA, catM_mul, trace_catM]
  simp only [Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  rw [Matrix.trace_mul_comm (K j ω) (K j ω)ᵀ]
  field_simp
  ring

omit mΩ in
lemma mf_u_le (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    E.mgu K j j ω ≤ kNorm (K j ω) ^ 2 * E.mgL K j ω := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have h1 : ((1 / (E.m : ℝ)) • ((K j ω)ᵀ * K j ω) * ((1 / (E.m : ℝ)) • ((K j ω)ᵀ * K j ω))).trace
      ≤ opNorm ((E.withK (K j)).sample ω).A * E.mgL K j ω := by
    have := ((E.withK (K j)).sample ω).frob_le
    rw [← Sample.trace_A_sq] at this
    exact this
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul] at h1
  have h2 := E.mf_m_opNorm K hm j ω
  rw [mgu, ← h2]
  calc ((K j ω)ᵀ * K j ω * ((K j ω)ᵀ * K j ω)).trace / E.m
      = E.m * (1 / (E.m : ℝ) * (1 / (E.m : ℝ))
        * ((K j ω)ᵀ * K j ω * ((K j ω)ᵀ * K j ω)).trace) := by field_simp
    _ ≤ E.m * (opNorm ((E.withK (K j)).sample ω).A * E.mgL K j ω) :=
        mul_le_mul_of_nonneg_left h1 hm'.le
    _ = _ := by ring

omit mΩ in
lemma mf_L_le (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    E.mgL K j ω ≤ (E.T : ℝ) / E.m * kNorm (K j ω) ^ 2 := by
  have hm' : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have h2 := E.mf_m_opNorm K hm j ω
  have h1 : E.mgL K j ω ≤ (E.T : ℝ) * opNorm ((E.withK (K j)).sample ω).A := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      ((E.withK (K j)).sample ω).w_le_opNorm s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  rw [← h2]
  calc E.mgL K j ω ≤ (E.T : ℝ) * opNorm ((E.withK (K j)).sample ω).A := h1
    _ = _ := by field_simp

omit mΩ in
lemma mf_u_nonneg (hm : 0 < E.m) (j : Fin J) (ω : Ω) : 0 ≤ E.mgu K j j ω := by
  have h1 : 0 ≤ ((1 / (E.m : ℝ)) • ((K j ω)ᵀ * K j ω)
      * ((1 / (E.m : ℝ)) • ((K j ω)ᵀ * K j ω))).trace :=
    ((E.withK (K j)).sample ω).trace_A_sq_nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul] at h1
  have h2 : 0 ≤ ((K j ω)ᵀ * K j ω * ((K j ω)ᵀ * K j ω)).trace :=
    (mul_nonneg_iff_of_pos_left (by have : (0 : ℝ) < E.m := Nat.cast_pos.2 hm; positivity)).1 h1
  exact div_nonneg h2 (Nat.cast_nonneg _)
omit mΩ in
lemma mf_xbar_nonneg (j : Fin J) (ω : Ω) : 0 ≤ E.mgXbar K ω := by
  have : Nonempty (Fin J) := ⟨j⟩
  exact le_min (E.D_nonneg ω) (le_ciInf fun j' =>
    mul_nonneg (E.mf_c_pos K j' ω).le ((E.withK (K j')).mse_nonneg ω))

omit mΩ in
lemma mf_xbar_ge (sigEps : ℝ) (j : Fin J) (ω : Ω) :
    sigEps - (|E.mgD ω - E.mgD0 sigEps ω|
      + ∑ j', |E.mgM K j' ω - (E.mgB K j' ω + sigEps * (1 + E.mgL K j' ω))|)
      ≤ E.mgXbar K ω := by
  have : Nonempty (Fin J) := ⟨j⟩
  have hsum : 0 ≤ ∑ j', |E.mgM K j' ω - (E.mgB K j' ω + sigEps * (1 + E.mgL K j' ω))| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF : 0 ≤ E.mgF ω := E.a_nonneg ω
  refine le_min ?_ (le_ciInf fun j' => ?_)
  · have := neg_abs_le (E.mgD ω - E.mgD0 sigEps ω)
    rw [mgD0] at this ⊢
    linarith
  · have h1 : |E.mgM K j' ω - (E.mgB K j' ω + sigEps * (1 + E.mgL K j' ω))|
        ≤ ∑ j', |E.mgM K j' ω - (E.mgB K j' ω + sigEps * (1 + E.mgL K j' ω))| :=
      Finset.single_le_sum
        (f := fun j' => |E.mgM K j' ω - (E.mgB K j' ω + sigEps * (1 + E.mgL K j' ω))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j')
    set e := E.mgM K j' ω - (E.mgB K j' ω + sigEps * (1 + E.mgL K j' ω)) with he
    have hc := E.mf_c_pos K j' ω
    have hc1 := E.mf_c_le_one K j' ω
    have hcm := E.mf_c_mul K j' ω
    have hB := E.mf_B_nonneg K j' ω
    have hid : E.mgc K j' ω * E.mgM K j' ω - sigEps
        = E.mgc K j' ω * e + E.mgc K j' ω * E.mgB K j' ω := by
      rw [he]; linear_combination sigEps * hcm
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le e) hc.le
    have h3 : E.mgc K j' ω * |e| ≤ |e| := mul_le_of_le_one_left (abs_nonneg e) hc1
    have h4 : 0 ≤ E.mgc K j' ω * E.mgB K j' ω := mul_nonneg hc.le hB
    have h5 := abs_nonneg (E.mgD ω - E.mgD0 sigEps ω)
    linarith

omit mΩ in
lemma mf_cont (j : Fin J) (ω : Ω) : Continuous (fun x => E.mgSigHatPlus K j j x ω) := by
  simp only [mgSigHatPlus, mgNuPlus, mgNu0, mgNuCS, mgFx, mgBx, mgHx]
  fun_prop

omit mΩ in
lemma mf_Sig2Hat_ge (j : Fin J) (ω : Ω) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ E.mgXbar K ω) :
    E.mgSigHatPlus K j j x ω ≤ E.mgSig2Hat K j ω :=
  le_csSup ((isCompact_Icc.image (E.mf_cont K j ω)).bddAbove) ⟨x, ⟨hx0, hx⟩, rfl⟩

omit mΩ in
lemma mf_Sig2Hat_nonneg (j : Fin J) (ω : Ω) : 0 ≤ E.mgSig2Hat K j ω := by
  have := E.mf_Sig2Hat_ge K j ω le_rfl (E.mf_xbar_nonneg K j ω)
  simpa [mgSigHatPlus] using this

omit mΩ in
lemma mf_nuPlus_eq (j : Fin J) (x : ℝ) (ω : Ω) :
    E.mgNuPlus K j j x ω = E.mgAlphaHat K j ω ^ 2 * E.mgFx x ω
      + 2 * E.mgAlphaHat K j ω * E.mgc K j ω * E.mgC K j ω
      + E.mgc K j ω ^ 2 * E.mgHx K j j x ω
      + E.mgc K j ω ^ 2 * kNorm (K j ω) ^ 2 * E.mgBx K j x ω := by
  have hB : 0 ≤ E.mgBx K j x ω := le_max_right _ _
  rw [mgNuPlus, mgNu0, mgNuCS, Real.sqrt_mul_self hB]
  ring

omit mΩ in
lemma mf_Sigma_eq (sigEps : ℝ) (j : Fin J) (ω : Ω) :
    E.mgSigma K sigEps ω j j
      = (2 * sigEps ^ 2 * ((E.mgA K sigEps j ω * E.mgA K sigEps j ω).trace / E.m)
        + 4 * sigEps * ((E.mgv K sigEps j ω ⬝ᵥ E.mgv K sigEps j ω) / E.m))
        / E.mgD0 sigEps ω ^ 2 := by
  rw [mgSigma, mul_comm (E.m : ℝ), ← div_div, div_right_comm]
  congr 1
  ring

end Experiment

section MFCalc
variable {P : Measure Ω}

lemma BigOP.of_abs_le_ev_mf {X Y : ℕ → Ω → ℝ} (hY : BigOP P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ |Y n ω|) : BigOP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, h] with n h1 h2
  exact (measure_mono fun ω hω => lt_of_lt_of_le hω (h2 ω)).trans h1

lemma LittleOP.of_abs_le_ev_mf {X Y : ℕ → Ω → ℝ} (hY : LittleOP P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ |Y n ω|) : LittleOP P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono fun ω hω => le_trans hω (hn ω)

lemma LittleOP.congr_mf {X Y : ℕ → Ω → ℝ} (hX : LittleOP P X)
    (h : ∀ n ω, X n ω = Y n ω) : LittleOP P Y := by
  have : X = Y := funext fun n => funext fun ω => h n ω
  rwa [← this]

end MFCalc

/-- Assumption 4 for kernel `j` with `σ_t² ≡ σ_ε²`, as Assumption 2 (`AssHet`) with
`C = 3σ_ε⁴`. -/
lemma MergedConditions.assHet_mf {P : Measure Ω} {E : ℕ → Experiment Ω} {J : ℕ}
    {K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {sigEps δ Cmom : ℝ}
    {SL SQ : Finset (Fin J)} {ρL ρQ : Matrix (Fin J) (Fin J) ℝ}
    (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) (n : ℕ) (j : Fin J) :
    AssHet P (((E n).withK (K n j)).withSig sigEps) (fun _ => 3 * sigEps ^ 2) sigEps :=
  Experiment.assHet_withSig (E := (E n).withK (K n j))
    { H_le := (h.homosk n).H_le
      f_meas := (h.homosk n).f_meas
      K_meas := h.K_meas n j
      eps_meas := (h.homosk n).eps_meas
      sigEps_pos := (h.homosk n).sigEps_pos
      mds := (h.homosk n).mds
      var := (h.homosk n).var
      δ_pos := (h.homosk n).δ_pos
      moment := (h.homosk n).moment
      sig2_const := (h.homosk n).sig2_const } (h.fourth n)

section MFStoch
variable {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {J : ℕ}
    {K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {sigEps δ Cmom : ℝ}
    {SL SQ : Finset (Fin J)} {ρL ρQ : Matrix (Fin J) (Fin J) ℝ}

omit [IsProbabilityMeasure P] in
lemma MergedConditions.minv_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    LittleOP P (fun n (_ : Ω) => ((E n).m : ℝ)⁻¹) :=
  LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp h.m_tendsto))

lemma MergedConditions.k2_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : BigOP P (fun n ω => kNorm (K n j ω) ^ 2) := by
  have := (h.K_bdd j).mul' (h.K_bdd j)
  simpa only [sq] using this

lemma MergedConditions.L_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : BigOP P (fun n ω => (E n).mgL (K n) j ω) := by
  refine BigOP.of_abs_le_ev_mf ((BigOP.of_bigO1 h.ratio).mul' (h.k2_mf j)) ?_
  filter_upwards [h.m_tendsto.eventually_gt_atTop 0] with n hn ω
  rw [abs_of_nonneg ((E n).mf_L_nonneg (K n) j ω)]
  refine ((E n).mf_L_le (K n) hn j ω).trans (le_abs_self _)

lemma MergedConditions.opA_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : LittleOP P (fun n ω => opNorm (((E n).withK (K n j)).sample ω).A) := by
  refine LittleOP.of_abs_le_ev_mf (h.minv_mf.mulB (h.k2_mf j)) ?_
  filter_upwards [h.m_tendsto.eventually_gt_atTop 0] with n hn ω
  have hm' : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hn
  have := (E n).mf_m_opNorm (K n) hn j ω
  rw [← this]
  field_simp
  rfl

/-- The pieces of Lemma B.1 for a sequence with constant conditional
variance `σ_t² ≡ σ` and `C_𝓗 = O_p(1)`, under `𝓛̂ = O_p(1)`, `‖A‖_op = o_p(1)` and `𝓑̂ = O_p(1)`:
`(2/m)η'Kε = o_p(1)` and `MSE_OOS = 𝓑̂ + σ(1 + 𝓛̂) + o_p(1)` (two-sided, since `𝓑̂ = O_p(1)`). -/
lemma mse_sub_mf (E' : ℕ → Experiment Ω) (C : ℕ → Ω → ℝ) {σ : ℝ}
    (hm : Tendsto (fun n => (E' n).m) atTop atTop)
    (hA : ∀ n, AssHet P (E' n) (C n) σ) (hC : BigOP P C) (hsig : ∀ n t ω, (E' n).sig2 t ω = σ)
    (hL : BigOP P (fun n ω => ((E' n).sample ω).Lhat))
    (hopA : LittleOP P (fun n ω => opNorm ((E' n).sample ω).A))
    (hB : BigOP P (fun n ω => ((E' n).sample ω).Bhat)) :
    LittleOP P (fun n ω => RobustPieces.Rterm (E' n) (E' n).K ω) ∧
    LittleOP P (fun n ω => ((E' n).sample ω).mse
      - (((E' n).sample ω).Bhat + σ * (1 + ((E' n).sample ω).Lhat))) := by
  have hminv : LittleOP P (fun n (_ : Ω) => ((E' n).m : ℝ)⁻¹) :=
    LittleOP.of_tendsto_const (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hsqC : BigOP P (fun n ω => √(C n ω)) := hC.sqrt
  have hAC : LittleOP P (fun n ω => opNorm ((E' n).sample ω).A * |C n ω|
      * ((E' n).sample ω).Lhat) :=
    (hopA.mul_bigOP hC.abs).mul_bigOP hL
  have hmC : LittleOP P (fun n ω => ((E' n).m : ℝ)⁻¹ * |C n ω| * ((E' n).sample ω).Lhat) :=
    (hminv.mul_bigOP hC.abs).mul_bigOP hL
  have hnoise : LittleOP P (fun n ω => avgO (fun t => ((E' n).sample ω).eO t ^ 2)
      - (E' n).b ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => RobustPieces.meas_noise (hA n)) (fun n => (hA n).C_meas.mul measurable_const)
      (fun n => RobustPieces.condLE_noise (hA n))
      (LittleOP.of_abs_le (hminv.mul_bigOP hC) fun n ω => le_of_eq ?_)
    simp only [Pi.mul_apply]
    have : ∑ _t : Fin (E' n).m, (((E' n).m : ℝ)⁻¹) ^ 2 = ((E' n).m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne ((E' n).m : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this, mul_comm]
  have hD1 : LittleOP P (fun n ω => RobustPieces.D1 (E' n) (E' n).K ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_D1 (hA n) (hA n).causalKernel)
      (fun n => (hA n).C_meas.mul (Finset.measurable_sum _ fun s _ =>
        (RobustPieces.meas_w (hA n).causalKernel s).pow_const 2))
      (fun n => RobustPieces.condLE_D1 (hA n) (hA n).causalKernel) (LittleOP.of_abs_le hAC fun n ω => ?_)
    have h1 := ((E' n).sample ω).sum_w_sq_le
    have h2 : 0 ≤ ∑ s, ((E' n).sample ω).w s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    show |C n ω * ∑ s, ((E' n).sample ω).w s ^ 2|
      ≤ |opNorm ((E' n).sample ω).A * |C n ω| * ((E' n).sample ω).Lhat|
    rw [abs_mul, abs_of_nonneg h2]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [abs_nonneg (C n ω)]
  have hO : LittleOP P (fun n ω => RobustPieces.Ooff (E' n) (E' n).K ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_Ooff (hA n) (hA n).causalKernel)
      (fun n => RobustPieces.meas_UO (hA n) (hA n).causalKernel) (fun n => RobustPieces.condLE_Ooff (hA n) (hA n).causalKernel)
      (LittleOP.of_abs_le (hAC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E' n).sample ω).bound_O (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  have hR : LittleOP P (fun n ω => RobustPieces.Rterm (E' n) (E' n).K ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le) (fun n => RobustPieces.meas_Rterm (hA n) (hA n).causalKernel)
      (fun n => RobustPieces.meas_UR (hA n) (hA n).causalKernel) (fun n => RobustPieces.condLE_Rterm (hA n) (hA n).causalKernel)
      (LittleOP.of_abs_le (hmC.const_mul 16) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    refine (((E' n).sample ω).bound_R (C n ω)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  have hZ : LittleOP P (fun n ω => RobustPieces.Z1 (E' n) (E' n).K ω + RobustPieces.Z2 (E' n) (E' n).K ω) := by
    refine LittleOP.of_condLE_sq (fun n => (hA n).H_le)
      (fun n => (RobustPieces.meas_Z1 (hA n) (hA n).causalKernel).add (RobustPieces.meas_Z2 (hA n) (hA n).causalKernel))
      (fun n => RobustPieces.meas_UZ (hA n) (hA n).causalKernel) (fun n => RobustPieces.condLE_Z (hA n) (hA n).causalKernel)
      (LittleOP.of_abs_le (LittleOP.Bmul hB
        (((hminv.add hopA).mul_bigOP hsqC).const_mul 8)) fun n ω => ?_)
    rw [abs_of_nonneg (by positivity)]
    exact (((E' n).sample ω).bound_Z (RobustPieces.g (E' n) (E' n).K ω) (C n ω)).trans (le_abs_self _)
  refine ⟨hR, ((hZ.add ((hnoise.sub hR).add (hD1.add hO)))).congr_eventually ?_⟩
  filter_upwards [hm.eventually_gt_atTop 0] with n hn ω
  have hm' : ((E' n).m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 := RobustPieces.mse_sub (E' n) (E' n).K ω
  simp only [← Experiment.sample_eq_sampleK] at h1
  have hb : (E' n).b ω = σ := by
    simp only [Experiment.b, avgO, hsig, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hN : RobustPieces.Nk (E' n) (E' n).K ω = σ * ((E' n).sample ω).Lhat := by
    simp only [RobustPieces.Nk, hsig, Sample.Lhat_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hb, hN] at h1
  linarith

lemma MergedConditions.mse_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) :
    LittleOP P (fun n ω => RobustPieces.Rterm (((E n).withK (K n j)).withSig sigEps) (K n j) ω) ∧
    LittleOP P (fun n ω => (E n).mgM (K n) j ω
      - ((E n).mgB (K n) j ω + sigEps * (1 + (E n).mgL (K n) j ω))) :=
  mse_sub_mf (fun n => ((E n).withK (K n j)).withSig sigEps) (fun _ _ => 3 * sigEps ^ 2)
    h.m_tendsto (fun n => h.assHet_mf n j) (BigOP.const' _) (fun _ _ _ => rfl) (h.L_mf j)
    (h.opA_mf j) (h.B_bdd j)

lemma MergedConditions.Rterm_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) :
    LittleOP P (fun n ω => RobustPieces.Rterm (((E n).withK (K n j)).withSig sigEps) (K n j) ω) :=
  (h.mse_mf j).1

/-- `M_j − (𝓑̂_j + σ_ε²(1 + 𝓛̂_j)) = o_p(1)` (proof of Corollary K.1). -/
lemma MergedConditions.M_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : LittleOP P (fun n ω => (E n).mgM (K n) j ω
      - ((E n).mgB (K n) j ω + sigEps * (1 + (E n).mgL (K n) j ω))) :=
  (h.mse_mf j).2

end MFStoch
omit mΩ in
/-- `C_j − G_j = ε_𝒪'K̂_jf_B/m + f_𝒪'K̂_jε_B/m + ε_𝒪'K̂_jε_B/m` (proof of
Corollary K.1); the last term is half of `RobustPieces.Rterm` of kernel `j`. -/
lemma Experiment.mf_C_eq (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
    (sigEps : ℝ) (j : Fin J) (ω : Ω) :
    E.mgC K j ω - ((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m
      = ∑ t : Fin E.m, E.eps (E.T + t + 1) ω * ((K j ω *ᵥ (E.sample ω).fIS) t / E.m)
        + ∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω * (((K j ω)ᵀ *ᵥ (E.sample ω).fO) s / E.m)
        + RobustPieces.Rterm ((E.withK (K j)).withSig sigEps) (K j) ω / 2 := by
  have hC : E.mgC K j ω = (((E.sample ω).fO + (E.sample ω).eO)
      ⬝ᵥ (K j ω *ᵥ ((E.sample ω).fIS + (E.sample ω).eIS))) / E.m := rfl
  have h1 : ∑ t : Fin E.m, E.eps (E.T + t + 1) ω * ((K j ω *ᵥ (E.sample ω).fIS) t / E.m)
      = ((E.sample ω).eO ⬝ᵥ (K j ω *ᵥ (E.sample ω).fIS)) / E.m := by
    rw [dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by
      change _ = E.eps (E.T + (t : ℕ) + 1) ω * _ / _
      ring
  have h2 : ∑ s : Fin E.T, E.eps ((s : ℕ) + 1) ω * (((K j ω)ᵀ *ᵥ (E.sample ω).fO) s / E.m)
      = ((E.sample ω).fO ⬝ᵥ (K j ω *ᵥ (E.sample ω).eIS)) / E.m := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, dotProduct,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by
      change _ = E.eps ((s : ℕ) + 1) ω * _ / _
      ring
  have h3 : RobustPieces.Rterm ((E.withK (K j)).withSig sigEps) (K j) ω
      = 2 * (((E.sample ω).eO ⬝ᵥ (K j ω *ᵥ (E.sample ω).eIS)) / E.m) := by
    simp only [RobustPieces.Rterm, RobustPieces.Rcoef, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    change E.eps (E.T + (t : ℕ) + 1) ω * (2 / (E.m : ℝ) * K j ω t s * E.eps ((s : ℕ) + 1) ω)
      = 2 * (E.eps (E.T + (t : ℕ) + 1) ω * (K j ω t s * E.eps ((s : ℕ) + 1) ω) / E.m)
    ring
  rw [hC, h1, h2, h3]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

section MFStoch2
variable {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {J : ℕ}
    {K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {sigEps δ Cmom : ℝ}
    {SL SQ : Finset (Fin J)} {ρL ρQ : Matrix (Fin J) (Fin J) ℝ}

/-- `D − D_0 = o_p(1)` (proof of Corollary K.1). -/
lemma MergedConditions.D_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    LittleOP P (fun n ω => (E n).mgD ω - (E n).mgD0 sigEps ω) := by
  have hσ : 0 < sigEps := (h.homosk 0).sigEps_pos
  have h1 := littleOP_D_div_mse0 E h.m_tendsto h.homosk h.fourth
  have hb : BigOP P (fun n ω => (E n).mse0 sigEps ω) := h.F_bdd.add' (BigOP.const' sigEps)
  refine (LittleOP.Bmul hb h1).congr_mf fun n ω => ?_
  have hpos := (E n).mse0_pos hσ ω
  have e1 : (E n).mgD0 sigEps ω = (E n).mse0 sigEps ω := rfl
  have e2 : (E n).mgD ω = ((E n).sample ω).D := rfl
  rw [e1, e2]
  field_simp

/-- The term `H_jj = ‖K̂_jf_B‖²/m = O_p(1)`, from `H_jj ≤ 2F + 2𝓑̂_j`. -/
lemma MergedConditions.Hh_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : BigOP P (fun n ω => ((K n j ω *ᵥ ((E n).sample ω).fIS)
      ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m) := by
  refine BigOP.of_abs_le' ((h.F_bdd.add' (h.B_bdd j)).mul' (BigOP.const' 2)) fun n ω => ?_
  have h0 : 0 ≤ ((K n j ω *ᵥ ((E n).sample ω).fIS)
      ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg h0]
  refine le_trans ?_ (le_abs_self _)
  have := (E n).mf_Hh_le (K n) j ω
  linarith

lemma MergedConditions.G_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : BigOP P (fun n ω => (((E n).sample ω).fO
      ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m) :=
  BigOP.of_abs_le' (h.F_bdd.add' (h.Hh_mf j)) fun n ω =>
    ((E n).mf_G_abs (K n) j ω).trans (le_abs_self _)

/-- `C_j − G_j = o_p(1)` (proof of Corollary K.1). -/
lemma MergedConditions.C_mf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : LittleOP P (fun n ω => (E n).mgC (K n) j ω
      - (((E n).sample ω).fO ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m) := by
  have hH := fun n => h.assHet_mf n j
  have hminv := h.minv_mf
  have hsqC : BigOP P (fun n (_ : Ω) => √(3 * sigEps ^ 2)) := BigOP.const' _
  -- coefficients
  have hY1 : ∀ n (t : Fin (E n).m), Measurable[(E n).H]
      (fun ω => (K n j ω *ᵥ ((E n).sample ω).fIS) t / (E n).m) := fun n t => by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun s _ =>
      (h.K_meas n j t s).mul ((h.homosk n).f_meas _)).div_const _
  have hY2 : ∀ n (s : Fin (E n).T), Measurable[(E n).H]
      (fun ω => ((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) s / (E n).m) := fun n s => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (Finset.measurable_sum _ fun t _ =>
      (h.K_meas n j t s).mul ((h.homosk n).f_meas _)).div_const _
  have hL1 : LittleOP P (fun n ω => ∑ t : Fin (E n).m, (E n).eps ((E n).T + t + 1) ω
      * ((K n j ω *ᵥ ((E n).sample ω).fIS) t / (E n).m)) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le) (fun n => ?_) (fun n => ?_)
      (fun n => (hH n).garch_cs_fin (E n).T Finset.univ
        (fun t ω => (K n j ω *ᵥ ((E n).sample ω).fIS) t / (E n).m)
        (fun t ω => ((K n j ω *ᵥ ((E n).sample ω).fIS) t / (E n).m) ^ 4)
        (fun t _ => (hY1 n t).mono ((E n).H_le_G _) le_rfl)
        (fun t _ => (hY1 n t).pow_const 4) (fun _ _ _ _ => le_rfl))
      ((LittleOP.Bmul hsqC (hminv.mulB (h.Hh_mf j))).congr_mf fun n ω => ?_)
    · exact Finset.measurable_sum _ fun t _ => ((hH n).eps_meas _).mul
        ((hY1 n t).mono (hH n).H_le le_rfl)
    · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ =>
        ((hY1 n t).pow_const 4).sqrt)
    · simp only [sqrt_pow_four]
      congr 1
      rw [dotProduct, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  have hL2 : LittleOP P (fun n ω => ∑ s : Fin (E n).T, (E n).eps ((s : ℕ) + 1) ω
      * (((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) s / (E n).m)) := by
    refine LittleOP.of_condLE_sq (fun n => (hH n).H_le) (fun n => ?_) (fun n => ?_)
      (fun n => (hH n).garch_cs_fin0 Finset.univ
        (fun s ω => ((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) s / (E n).m)
        (fun s ω => (((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) s / (E n).m) ^ 4)
        (fun s _ => (hY2 n s).mono ((E n).H_le_G _) le_rfl)
        (fun s _ => (hY2 n s).pow_const 4) (fun _ _ _ _ => le_rfl))
      (LittleOP.of_abs_le_ev_mf (LittleOP.Bmul hsqC ((h.opA_mf j).mulB h.F_bdd)) ?_)
    · exact Finset.measurable_sum _ fun s _ => ((hH n).eps_meas _).mul
        ((hY2 n s).mono (hH n).H_le le_rfl)
    · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ =>
        ((hY2 n s).pow_const 4).sqrt)
    · filter_upwards [h.m_tendsto.eventually_gt_atTop 0] with n hn ω
      have hm' : (0 : ℝ) < (E n).m := Nat.cast_pos.2 hn
      have hKt : ((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) ⬝ᵥ ((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO)
          ≤ ((E n).m : ℝ) * opNorm (((E n).withK (K n j)).sample ω).A
            * (((E n).sample ω).fO ⬝ᵥ ((E n).sample ω).fO) :=
        (((E n).withK (K n j)).sample ω).Kt_mulVec_le ((E n).sample ω).fO
      have hF : ((E n).sample ω).fO ⬝ᵥ ((E n).sample ω).fO = (E n).m * (E n).mgF ω := by
        show _ = (E n).m * ((∑ t, ((E n).sample ω).fO t ^ 2) / (E n).m)
        rw [dotProduct]; field_simp
      have hF0 : 0 ≤ (E n).mgF ω := (E n).a_nonneg ω
      have hA0 := opNorm_nonneg (((E n).withK (K n j)).sample ω).A
      have e1 : ∑ s, √((((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) s / (E n).m) ^ 4)
          = (((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) ⬝ᵥ ((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO))
            / (E n).m ^ 2 := by
        simp only [sqrt_pow_four, dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [abs_of_nonneg (by positivity), e1]
      refine le_trans ?_ (le_abs_self _)
      rw [hF] at hKt
      have hsq := Real.sqrt_nonneg (3 * sigEps ^ 2)
      have : (((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO) ⬝ᵥ ((K n j ω)ᵀ *ᵥ ((E n).sample ω).fO))
          / (E n).m ^ 2 ≤ opNorm (((E n).withK (K n j)).sample ω).A * (E n).mgF ω := by
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ (E n).m * opNorm (((E n).withK (K n j)).sample ω).A
              * ((E n).m * (E n).mgF ω) := hKt
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_left this hsq
  refine ((hL1.add hL2).add ((h.Rterm_mf j).const_mul (1 / 2))).congr_mf fun n ω => ?_
  rw [(E n).mf_C_eq (K n) sigEps j ω]
  simp only [Pi.add_apply]
  ring

end MFStoch2
section MFCore
variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma BigOP.of_sub_mf {X Y : ℕ → Ω → ℝ} (hXY : LittleOP P (fun n ω => X n ω - Y n ω))
    (hY : BigOP P Y) : BigOP P X :=
  BigOP.of_abs_le' (hXY.bigOP.add' hY) fun n ω => le_of_eq (by simp only [sub_add_cancel])

/-- `1/D = O_p(1)` and `1/D − 1/D_0 = o_p(1)` if `D − D_0 = o_p(1)` and `D_0 ≥ σ > 0`. -/
lemma inv_mf {σ : ℝ} (hσ : 0 < σ) {D D0 : ℕ → Ω → ℝ} (hD0 : ∀ n ω, σ ≤ D0 n ω)
    (heD : LittleOP P (fun n ω => D n ω - D0 n ω)) :
    BigOP P (fun n ω => 1 / D n ω) ∧ LittleOP P (fun n ω => 1 / D n ω - 1 / D0 n ω) := by
  have hB := heD (σ / 2) (half_pos hσ)
  have hoff : ∀ n ω, ω ∉ {ω | σ / 2 ≤ |D n ω - D0 n ω|} → σ / 2 < D n ω := fun n ω hω => by
    simp only [Set.mem_ofPred_eq, not_le] at hω
    have := neg_abs_le (D n ω - D0 n ω)
    linarith [hD0 n ω]
  have hiD : BigOP P (fun n ω => 1 / D n ω) := by
    refine BigOP.of_abs_le_off (BigOP.const' (2 / σ)) hB fun n ω hω => ?_
    have h1 := hoff n ω hω
    rw [abs_of_pos (one_div_pos.2 (by linarith)), abs_of_pos (by positivity)]
    calc 1 / D n ω ≤ 1 / (σ / 2) := one_div_le_one_div_of_le (half_pos hσ) h1.le
      _ = 2 / σ := by field_simp
  have hiD0 : BigOP P (fun n ω => 1 / D0 n ω) := by
    refine BigOP.of_abs_le' (BigOP.const' (1 / σ)) fun n ω => ?_
    rw [abs_of_pos (one_div_pos.2 (by linarith [hD0 n ω])), abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hσ (hD0 n ω)
  refine ⟨hiD, LittleOP.of_eq_off ((heD.mulB (hiD.mul' hiD0)).const_mul (-1)) hB
    fun n ω hω => ?_⟩
  have h1 := hoff n ω hω
  have h2 : 0 < D0 n ω := by linarith [hD0 n ω]
  have h3 : D n ω ≠ 0 := by linarith
  field_simp
  ring

/-- The `o_p` algebra of the proof of Corollary K.1, in abstract form:
`Σ_jj`'s upper envelope `(2σ⁴τ + 4σ²ν)/D_0²` minus `Σ̂⁺_jj(x_*)` is `o_p(1)`. -/
lemma feasible_core_mf {σ : ℝ} (hσ : 0 < σ)
    {x D D0 α αh F Fx c C G Hh Hx k2 B Bx τ τh : ℕ → Ω → ℝ}
    (hx0 : ∀ n ω, 0 ≤ x n ω) (hxσ : ∀ n ω, x n ω ≤ σ)
    (hex : LittleOP P (fun n ω => σ - x n ω))
    (hD0 : ∀ n ω, σ ≤ D0 n ω)
    (heD : LittleOP P (fun n ω => D n ω - D0 n ω))
    (hα : BigOP P α) (heα : LittleOP P (fun n ω => αh n ω - α n ω))
    (hF : BigOP P F) (heF : LittleOP P (fun n ω => Fx n ω - F n ω))
    (hc0 : ∀ n ω, 0 ≤ c n ω) (hc1 : ∀ n ω, c n ω ≤ 1)
    (hG : BigOP P G) (heC : LittleOP P (fun n ω => C n ω - G n ω))
    (hH : BigOP P Hh) (heH : LittleOP P (fun n ω => Hx n ω - Hh n ω))
    (hk : BigOP P k2) (hB : BigOP P B) (heB : LittleOP P (fun n ω => Bx n ω - B n ω))
    (hτ : BigOP P τ) (hτe : ∀ n ω, τh n ω - τ n ω = αh n ω ^ 2 - α n ω ^ 2) :
    LittleOP P (fun n ω =>
      (2 * σ ^ 2 * τ n ω + 4 * σ * (α n ω ^ 2 * F n ω + 2 * α n ω * c n ω * G n ω
          + c n ω ^ 2 * Hh n ω + c n ω ^ 2 * k2 n ω * B n ω)) / D0 n ω ^ 2
      - (2 * x n ω ^ 2 * τh n ω + 4 * x n ω * (αh n ω ^ 2 * Fx n ω
          + 2 * αh n ω * c n ω * C n ω + c n ω ^ 2 * Hx n ω + c n ω ^ 2 * k2 n ω * Bx n ω))
        / D n ω ^ 2) := by
  have hαh := BigOP.of_sub_mf heα hα
  have hFx := BigOP.of_sub_mf heF hF
  have hC := BigOP.of_sub_mf heC hG
  have hc : BigOP P c := BigOP.of_abs_le' (BigOP.const' 1) fun n ω => by
    rw [abs_of_nonneg (hc0 n ω), abs_one]; exact hc1 n ω
  have hxb : BigOP P x := BigOP.of_abs_le' (BigOP.const' σ) fun n ω => by
    rw [abs_of_nonneg (hx0 n ω), abs_of_pos hσ]; exact hxσ n ω
  obtain ⟨hiD, hdiff⟩ := inv_mf hσ hD0 heD
  have hdiff' : LittleOP P (fun n ω => 1 / D0 n ω - 1 / D n ω) :=
    (hdiff.const_mul (-1)).congr_mf fun n ω => by ring
  have hiD0 : BigOP P (fun n ω => 1 / D0 n ω) := BigOP.of_sub_mf hdiff' hiD
  -- `α̂² − α²`
  have hsq : LittleOP P (fun n ω => (αh n ω - α n ω) * (αh n ω + α n ω)) :=
    heα.mulB (hαh.add' hα)
  -- `ν̂⁺(x_*) − ν`
  have hν : LittleOP P (fun n ω => (αh n ω ^ 2 * Fx n ω
          + 2 * αh n ω * c n ω * C n ω + c n ω ^ 2 * Hx n ω + c n ω ^ 2 * k2 n ω * Bx n ω)
        - (α n ω ^ 2 * F n ω + 2 * α n ω * c n ω * G n ω
          + c n ω ^ 2 * Hh n ω + c n ω ^ 2 * k2 n ω * B n ω)) := by
    have p1 := hsq.mulB hFx
    have p2 := LittleOP.Bmul (hα.mul' hα) heF
    have p3 := LittleOP.Bmul hc ((heα.mulB hC).add' (LittleOP.Bmul hα heC))
    have p4 := LittleOP.Bmul (hc.mul' hc) heH
    have p5 := LittleOP.Bmul ((hc.mul' hc).mul' hk) heB
    refine ((((p1.add' p2).add' (p3.const_mul 2)).add' p4).add' p5).congr_mf fun n ω => ?_
    ring
  have hν0 : BigOP P (fun n ω => α n ω ^ 2 * F n ω + 2 * α n ω * c n ω * G n ω
      + c n ω ^ 2 * Hh n ω + c n ω ^ 2 * k2 n ω * B n ω) := by
    have := ((((hα.mul' hα).mul' hF).add' ((((BigOP.const' 2).mul' hα).mul' hc).mul' hG)).add'
      ((hc.mul' hc).mul' hH)).add' (((hc.mul' hc).mul' hk).mul' hB)
    refine BigOP.of_abs_le' this fun n ω => le_of_eq (congrArg abs ?_)
    ring
  -- `N_0 − N̂`
  have hN0 : BigOP P (fun n ω => 2 * σ ^ 2 * τ n ω + 4 * σ * (α n ω ^ 2 * F n ω
      + 2 * α n ω * c n ω * G n ω + c n ω ^ 2 * Hh n ω + c n ω ^ 2 * k2 n ω * B n ω)) :=
    ((BigOP.const' (2 * σ ^ 2)).mul' hτ).add' ((BigOP.const' (4 * σ)).mul' hν0)
  have hdN : LittleOP P (fun n ω => (2 * σ ^ 2 * τ n ω + 4 * σ * (α n ω ^ 2 * F n ω
      + 2 * α n ω * c n ω * G n ω + c n ω ^ 2 * Hh n ω + c n ω ^ 2 * k2 n ω * B n ω))
      - (2 * x n ω ^ 2 * τh n ω + 4 * x n ω * (αh n ω ^ 2 * Fx n ω
          + 2 * αh n ω * c n ω * C n ω + c n ω ^ 2 * Hx n ω + c n ω ^ 2 * k2 n ω * Bx n ω))) := by
    have q1 := hex.mulB (((BigOP.const' σ).add' hxb).mul' hτ)
    have q2 := LittleOP.Bmul (hxb.mul' hxb) hsq
    have q3 := hex.mulB hν0
    have q4 := LittleOP.Bmul hxb hν
    refine ((((q1.const_mul 2).sub' (q2.const_mul 2)).add' (q3.const_mul 4)).sub'
      (q4.const_mul 4)).congr_mf fun n ω => ?_
    have := hτe n ω
    have e : τh n ω = τ n ω + (αh n ω ^ 2 - α n ω ^ 2) := by linarith
    rw [e]
    ring
  -- `1/D_0² − 1/D²`
  have hdD : LittleOP P (fun n ω => (1 / D0 n ω - 1 / D n ω) * (1 / D0 n ω + 1 / D n ω)) :=
    hdiff'.mulB (hiD0.add' hiD)
  refine ((LittleOP.Bmul hN0 hdD).add' (hdN.mulB (hiD.mul' hiD))).congr_mf fun n ω => ?_
  ring

end MFCore
section MFMain
variable {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Experiment Ω} {J : ℕ}
    {K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {sigEps δ Cmom : ℝ}
    {SL SQ : Finset (Fin J)} {ρL ρQ : Matrix (Fin J) (Fin J) ℝ}

/-- First claim of Corollary K.1: `[s_j² − σ̂_j²]_+ →_p 0`. It does not use the CLT. Route:
`C_j = G_j + o_p(1)`, `M_j = 𝓑̂_j + σ_ε²/c_j + o_p(1)`, `D = D_0 + o_p(1)` (conditional
Chebyshev); hence `x_* = min(σ_ε², x̄) →_p σ_ε²` with `x_* ∈ [0, x̄]`, and
`Σ̂⁺_jj(x_*) ≥ s_j² − o_p(1)` by the Cauchy–Schwarz bracket `‖K̂_j'r_j‖² ≤ ‖K̂_j‖² m𝓑̂_j`;
`H_jj ≤ 2F + 2𝓑̂_j` gives `H_jj = O_p(1)`. -/
theorem merged_feasible_a (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) (j : Fin J) :
    LittleOP P (fun n ω =>
      max ((E n).mgs (K n) sigEps j ω ^ 2 - (E n).mgSig2Hat (K n) j ω) 0) := by
  have hσ : 0 < sigEps := (h.homosk 0).sigEps_pos
  have hxbar := fun n ω => (E n).mf_xbar_nonneg (K n) j ω
  have hD0 : ∀ n ω, sigEps ≤ (E n).mgD0 sigEps ω := fun n ω => by
    have := (E n).a_nonneg ω
    show sigEps ≤ ((E n).sample ω).a + sigEps
    linarith
  obtain ⟨hiD, hdiff⟩ := inv_mf (P := P) hσ hD0 h.D_mf
  -- `σ_ε² − x_* = o_p(1)`
  have hex : LittleOP P (fun n ω => sigEps - min sigEps ((E n).mgXbar (K n) ω)) := by
    have hD' : LittleOP P (fun n ω => |(E n).mgD ω - (E n).mgD0 sigEps ω|) :=
      LittleOP.of_abs_le h.D_mf fun n ω => (abs_abs _).le
    have hM' : LittleOP P (fun n ω => ∑ j', |(E n).mgM (K n) j' ω
        - ((E n).mgB (K n) j' ω + sigEps * (1 + (E n).mgL (K n) j' ω))|) :=
      LittleOP.finset_sum Finset.univ fun j' _ =>
        LittleOP.of_abs_le (h.M_mf j') fun n ω => (abs_abs _).le
    refine LittleOP.of_abs_le (hD'.add' hM') fun n ω => ?_
    have h1 := (E n).mf_xbar_ge (K n) sigEps j ω
    have h2 : 0 ≤ |(E n).mgD ω - (E n).mgD0 sigEps ω| + ∑ j', |(E n).mgM (K n) j' ω
        - ((E n).mgB (K n) j' ω + sigEps * (1 + (E n).mgL (K n) j' ω))| :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _)), abs_of_nonneg h2]
    rcases le_total sigEps ((E n).mgXbar (K n) ω) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  -- `α_j = O_p(1)`
  have hα : BigOP P (fun n ω => (E n).mgAlpha (K n) sigEps j ω) := by
    refine BigOP.of_abs_le' ((BigOP.const' 2).add' ((h.B_bdd j).mul' (BigOP.const' (1 / sigEps))))
      fun n ω => ?_
    have hc := (E n).mf_c_pos (K n) j ω
    have hc1 := (E n).mf_c_le_one (K n) j ω
    have hB := (E n).mf_B_nonneg (K n) j ω
    have hD := hD0 n ω
    have hnum : 0 ≤ sigEps + (E n).mgc (K n) j ω * (E n).mgB (K n) j ω := by positivity
    have hle : sigEps + (E n).mgc (K n) j ω * (E n).mgB (K n) j ω
        ≤ sigEps + (E n).mgB (K n) j ω := by nlinarith
    have h1 : (sigEps + (E n).mgc (K n) j ω * (E n).mgB (K n) j ω) / (E n).mgD0 sigEps ω
        ≤ 1 + (E n).mgB (K n) j ω * (1 / sigEps) :=
      calc _ ≤ (sigEps + (E n).mgc (K n) j ω * (E n).mgB (K n) j ω) / sigEps :=
            div_le_div_of_nonneg_left hnum hσ hD
        _ ≤ (sigEps + (E n).mgB (K n) j ω) / sigEps := div_le_div_of_nonneg_right hle hσ.le
        _ = _ := by field_simp
    have h0 : 0 ≤ (sigEps + (E n).mgc (K n) j ω * (E n).mgB (K n) j ω) / (E n).mgD0 sigEps ω :=
      div_nonneg hnum (by linarith)
    have hαe : (E n).mgAlpha (K n) sigEps j ω = (sigEps + (E n).mgc (K n) j ω
        * (E n).mgB (K n) j ω) / (E n).mgD0 sigEps ω - (E n).mgc (K n) j ω := by
      rw [Experiment.mgAlpha, Experiment.mgTheta]; ring
    have hB' : 0 ≤ (E n).mgB (K n) j ω * (1 / sigEps) := by positivity
    rw [hαe, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + (E n).mgB (K n) j ω * (1 / sigEps)),
      abs_le]
    constructor <;> linarith
  -- `α̂_j − α_j = o_p(1)`
  have hc : BigOP P (fun n ω => (E n).mgc (K n) j ω) := BigOP.of_abs_le' (BigOP.const' 1)
    fun n ω => by
      rw [abs_of_pos ((E n).mf_c_pos (K n) j ω), abs_one]; exact (E n).mf_c_le_one (K n) j ω
  have heα : LittleOP P (fun n ω => (E n).mgAlphaHat (K n) j ω
      - (E n).mgAlpha (K n) sigEps j ω) := by
    refine ((LittleOP.Bmul hc ((h.M_mf j).mulB hiD)).add' (LittleOP.Bmul
      ((BigOP.const' sigEps).add' (hc.mul' (h.B_bdd j))) hdiff)).congr_mf fun n ω => ?_
    have hcm := (E n).mf_c_mul (K n) j ω
    simp only [Experiment.mgAlphaHat, Experiment.mgR2, Experiment.mgAlpha, Experiment.mgTheta]
    linear_combination (-(sigEps / (E n).mgD ω)) * hcm
  -- `F_{x_*} − F`, `B_{j,x_*} − 𝓑̂_j`, `H_{jj,x_*} − H_jj`
  have heF : LittleOP P (fun n ω => (E n).mgFx (min sigEps ((E n).mgXbar (K n) ω)) ω
      - (E n).mgF ω) := by
    refine LittleOP.of_abs_le (h.D_mf.add' hex) fun n ω => ?_
    have hF0 : 0 ≤ (E n).mgF ω := (E n).a_nonneg ω
    calc |(E n).mgFx (min sigEps ((E n).mgXbar (K n) ω)) ω - (E n).mgF ω|
        = |max ((E n).mgD ω - min sigEps ((E n).mgXbar (K n) ω)) 0 - max ((E n).mgF ω) 0| := by
          rw [max_eq_left hF0]; rfl
      _ ≤ |(E n).mgD ω - min sigEps ((E n).mgXbar (K n) ω) - (E n).mgF ω| :=
          abs_max_sub_max_le_abs _ _ _
      _ = _ := by
          congr 1
          simp only [Experiment.mgD0]
          ring
  have heB : LittleOP P (fun n ω => (E n).mgBx (K n) j (min sigEps ((E n).mgXbar (K n) ω)) ω
      - (E n).mgB (K n) j ω) := by
    refine LittleOP.of_abs_le ((h.M_mf j).add'
      (hex.mulB ((BigOP.const' 1).add' (h.L_mf j)))) fun n ω => ?_
    have hB0 := (E n).mf_B_nonneg (K n) j ω
    have hxc : min sigEps ((E n).mgXbar (K n) ω) / (E n).mgc (K n) j ω
        = min sigEps ((E n).mgXbar (K n) ω) * (1 + (E n).mgL (K n) j ω) := by
      rw [Experiment.mgc, div_div_eq_mul_div, div_one]
    calc |(E n).mgBx (K n) j (min sigEps ((E n).mgXbar (K n) ω)) ω - (E n).mgB (K n) j ω|
        = |max ((E n).mgM (K n) j ω - min sigEps ((E n).mgXbar (K n) ω) / (E n).mgc (K n) j ω) 0
            - max ((E n).mgB (K n) j ω) 0| := by
          rw [max_eq_left hB0]; rfl
      _ ≤ |(E n).mgM (K n) j ω - min sigEps ((E n).mgXbar (K n) ω) / (E n).mgc (K n) j ω
            - (E n).mgB (K n) j ω| := abs_max_sub_max_le_abs _ _ _
      _ = _ := by
          congr 1
          rw [hxc]
          ring
  have heH : LittleOP P (fun n ω => (E n).mgHx (K n) j j (min sigEps ((E n).mgXbar (K n) ω)) ω
      - ((K n j ω *ᵥ ((E n).sample ω).fIS) ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m) := by
    refine ((((h.M_mf j).sub' h.D_mf).add' ((h.C_mf j).const_mul 2)).add'
      (hex.mulB (h.L_mf j))).congr_mf fun n ω => ?_
    have hBs := (E n).mf_B_split (K n) j ω
    simp only [Experiment.mgHx, (E n).mf_P_eq (K n) j ω, (E n).mf_t_eq (K n) j ω,
      Experiment.mgD0]
    linear_combination (-1 : ℝ) * hBs
  -- `τ = tr(𝖠_j²)/m = O_p(1)`
  have hτ : BigOP P (fun n ω => (E n).mgAlpha (K n) sigEps j ω ^ 2
      + 2 * (E n).mgc (K n) j ω ^ 2 * (E n).mgL (K n) j ω
      + (E n).mgc (K n) j ω ^ 2 * (E n).mgu (K n) j j ω) := by
    refine BigOP.of_abs_le_ev_mf (((hα.mul' hα).add' ((BigOP.const' 2).mul' (h.L_mf j))).add'
      ((h.k2_mf j).mul' (h.L_mf j))) ?_
    filter_upwards [h.m_tendsto.eventually_gt_atTop 0] with n hn ω
    have hc0 := (E n).mf_c_pos (K n) j ω
    have hc1 := (E n).mf_c_le_one (K n) j ω
    have hL := (E n).mf_L_nonneg (K n) j ω
    have hu := (E n).mf_u_le (K n) hn j ω
    have hu0 := (E n).mf_u_nonneg (K n) hn j ω
    have hc2 : (E n).mgc (K n) j ω ^ 2 ≤ 1 := by nlinarith
    have hc20 : 0 ≤ (E n).mgc (K n) j ω ^ 2 := sq_nonneg _
    have e1 : (E n).mgc (K n) j ω ^ 2 * (E n).mgL (K n) j ω ≤ (E n).mgL (K n) j ω :=
      mul_le_of_le_one_left hL hc2
    have e2 : (E n).mgc (K n) j ω ^ 2 * (E n).mgu (K n) j j ω ≤ (E n).mgu (K n) j j ω :=
      mul_le_of_le_one_left hu0 hc2
    have e3 : 0 ≤ (E n).mgc (K n) j ω ^ 2 * (E n).mgL (K n) j ω := mul_nonneg hc20 hL
    have e4 : 0 ≤ (E n).mgc (K n) j ω ^ 2 * (E n).mgu (K n) j j ω := mul_nonneg hc20 hu0
    have e5 := sq_nonneg ((E n).mgAlpha (K n) sigEps j ω)
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  have hcore := feasible_core_mf (P := P) hσ
    (x := fun n ω => min sigEps ((E n).mgXbar (K n) ω))
    (D := fun n ω => (E n).mgD ω) (D0 := fun n ω => (E n).mgD0 sigEps ω)
    (α := fun n ω => (E n).mgAlpha (K n) sigEps j ω)
    (αh := fun n ω => (E n).mgAlphaHat (K n) j ω)
    (F := fun n ω => (E n).mgF ω)
    (Fx := fun n ω => (E n).mgFx (min sigEps ((E n).mgXbar (K n) ω)) ω)
    (c := fun n ω => (E n).mgc (K n) j ω) (C := fun n ω => (E n).mgC (K n) j ω)
    (G := fun n ω => (((E n).sample ω).fO ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m)
    (Hh := fun n ω => ((K n j ω *ᵥ ((E n).sample ω).fIS)
      ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m)
    (Hx := fun n ω => (E n).mgHx (K n) j j (min sigEps ((E n).mgXbar (K n) ω)) ω)
    (k2 := fun n ω => kNorm (K n j ω) ^ 2) (B := fun n ω => (E n).mgB (K n) j ω)
    (Bx := fun n ω => (E n).mgBx (K n) j (min sigEps ((E n).mgXbar (K n) ω)) ω)
    (τ := fun n ω => (E n).mgAlpha (K n) sigEps j ω ^ 2
      + 2 * (E n).mgc (K n) j ω ^ 2 * (E n).mgL (K n) j ω
      + (E n).mgc (K n) j ω ^ 2 * (E n).mgu (K n) j j ω)
    (τh := fun n ω => (E n).mgTau (K n) j j ω)
    (fun n ω => le_min hσ.le (hxbar n ω)) (fun n ω => min_le_left _ _) hex
    hD0 h.D_mf hα heα h.F_bdd heF
    (fun n ω => ((E n).mf_c_pos (K n) j ω).le) (fun n ω => (E n).mf_c_le_one (K n) j ω)
    (h.G_mf j) (h.C_mf j) (h.Hh_mf j) heH (h.k2_mf j) (h.B_bdd j) heB hτ
    (fun n ω => by
      simp only [Experiment.mgTau, (E n).mf_t_eq (K n) j ω]
      ring)
  refine LittleOP.of_abs_le_ev_mf hcore ?_
  filter_upwards [h.m_tendsto.eventually_gt_atTop 0] with n hn ω
  have hx0 : 0 ≤ min sigEps ((E n).mgXbar (K n) ω) := le_min hσ.le (hxbar n ω)
  have hxle : min sigEps ((E n).mgXbar (K n) ω) ≤ (E n).mgXbar (K n) ω := min_le_right _ _
  have hge := (E n).mf_Sig2Hat_ge (K n) j ω hx0 hxle
  rw [Experiment.mgSigHatPlus, (E n).mf_nuPlus_eq (K n) j _ ω] at hge
  have hS0 := (E n).mf_Sigma_eq (K n) sigEps j ω
  rw [(E n).mf_trace (K n) hn sigEps j ω] at hS0
  have hvv := (E n).mf_vv_le (K n) hn sigEps j ω
  have hSig : (E n).mgSigma (K n) sigEps ω j j
      ≤ (2 * sigEps ^ 2 * ((E n).mgAlpha (K n) sigEps j ω ^ 2
          + 2 * (E n).mgc (K n) j ω ^ 2 * (E n).mgL (K n) j ω
          + (E n).mgc (K n) j ω ^ 2 * (E n).mgu (K n) j j ω)
        + 4 * sigEps * ((E n).mgAlpha (K n) sigEps j ω ^ 2 * (E n).mgF ω
          + 2 * (E n).mgAlpha (K n) sigEps j ω * (E n).mgc (K n) j ω
            * ((((E n).sample ω).fO ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m)
          + (E n).mgc (K n) j ω ^ 2 * (((K n j ω *ᵥ ((E n).sample ω).fIS)
              ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m)
          + (E n).mgc (K n) j ω ^ 2 * kNorm (K n j ω) ^ 2 * (E n).mgB (K n) j ω))
        / (E n).mgD0 sigEps ω ^ 2 := by
    rw [hS0]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  have hsh := (E n).mf_Sig2Hat_nonneg (K n) j ω
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (abs_nonneg _)
  rcases le_or_gt 0 ((E n).mgSigma (K n) sigEps ω j j) with h0 | h0
  · rw [Experiment.mgs, Real.sq_sqrt h0]
    refine le_trans ?_ (le_abs_self _)
    linarith
  · rw [Experiment.mgs, Real.sqrt_eq_zero'.2 h0.le]
    have := abs_nonneg ((2 * sigEps ^ 2 * ((E n).mgAlpha (K n) sigEps j ω ^ 2
          + 2 * (E n).mgc (K n) j ω ^ 2 * (E n).mgL (K n) j ω
          + (E n).mgc (K n) j ω ^ 2 * (E n).mgu (K n) j j ω)
        + 4 * sigEps * ((E n).mgAlpha (K n) sigEps j ω ^ 2 * (E n).mgF ω
          + 2 * (E n).mgAlpha (K n) sigEps j ω * (E n).mgc (K n) j ω
            * ((((E n).sample ω).fO ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m)
          + (E n).mgc (K n) j ω ^ 2 * (((K n j ω *ᵥ ((E n).sample ω).fIS)
              ⬝ᵥ (K n j ω *ᵥ ((E n).sample ω).fIS)) / (E n).m)
          + (E n).mgc (K n) j ω ^ 2 * kNorm (K n j ω) ^ 2 * (E n).mgB (K n) j ω))
        / (E n).mgD0 sigEps ω ^ 2
      - (2 * min sigEps ((E n).mgXbar (K n) ω) ^ 2 * (E n).mgTau (K n) j j ω
        + 4 * min sigEps ((E n).mgXbar (K n) ω)
          * ((E n).mgAlphaHat (K n) j ω ^ 2 * (E n).mgFx (min sigEps ((E n).mgXbar (K n) ω)) ω
            + 2 * (E n).mgAlphaHat (K n) j ω * (E n).mgc (K n) j ω * (E n).mgC (K n) j ω
            + (E n).mgc (K n) j ω ^ 2 * (E n).mgHx (K n) j j (min sigEps ((E n).mgXbar (K n) ω)) ω
            + (E n).mgc (K n) j ω ^ 2 * kNorm (K n j ω) ^ 2
              * (E n).mgBx (K n) j (min sigEps ((E n).mgXbar (K n) ω)) ω))
        / (E n).mgD ω ^ 2)
    nlinarith

/-- `[s² − σ̂²]_+ →_p 0` with `σ̂² ≥ 0` gives `σ̂ ≥ s − o_p(1)` (`σ̂ = √σ̂²`, `s = √Σ`). -/
lemma merged_feasible_liminf (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ)
    (j : Fin J) : LiminfGeInProb P (fun n ω => (E n).mgSigHat (K n) j ω)
      (fun n ω => (E n).mgs (K n) sigEps j ω) := by
  intro δ' hδ'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (merged_feasible_a h j (δ' ^ 2) (by positivity)) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h0 := (E n).mf_Sig2Hat_nonneg (K n) j ω
  have h1 : (E n).mgSigHat (K n) j ω ^ 2 = (E n).mgSig2Hat (K n) j ω := Real.sq_sqrt h0
  have h2 : 0 ≤ (E n).mgSigHat (K n) j ω := Real.sqrt_nonneg _
  have h3 : δ' ^ 2 ≤ (E n).mgs (K n) sigEps j ω ^ 2 - (E n).mgSig2Hat (K n) j ω := by
    rw [← h1]
    nlinarith
  exact h3.trans ((le_max_left _ _).trans (le_abs_self _))

end MFMain

/-- Corollary K.1. Under the conditions of Proposition K.2 (`MergedConditions`), with the
feasible variances `σ̂_j² = sup_{0 ≤ x ≤ x̄} Σ̂⁺_jj(x)` of (K.13) (`mgSig2Hat`):
* (a) `[s_j² − σ̂_j²]_+ →_p 0` for every `j`;
* (b) (K.14), `max{0, max_j(R̂²_j − z_{1−γ/J} σ̂_j/√m)}`, is an asymptotic
  one-sided `(1 − γ)` lower confidence bound for `R̃²_*`, `0 < γ < 1/2`.
Part (a) does not use the CLT; part (b) uses case (i) of Proposition K.2. -/
theorem paper_cor_merged_feasible [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    (∀ j, LittleOP P (fun n ω =>
      max ((E n).mgs (K n) sigEps j ω ^ 2 - (E n).mgSig2Hat (K n) j ω) 0)) ∧
      MergedLowerBound P E K sigEps (fun n j ω => (E n).mgSigHat (K n) j ω) := by
  exact ⟨fun j => merged_feasible_a h j,
    (paper_prop_merged_app_case_i hHH E K sigEps δ Cmom SL SQ ρL ρQ h).2.2 _
      fun j => merged_feasible_liminf h j⟩

/-! ## Lemma K.1, identity (K.15): coefficient identification -/

namespace Experiment
variable (E : Experiment Ω) {J : ℕ} (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ)

omit mΩ in
/-- `α_j = −c_j(1 − a_T/b_T)` for kernel `j` (from (K.16)). -/
lemma mgAlpha_eq_lam {sigEps : ℝ} (hσ : 0 < sigEps) (j : Fin J) (ω : Ω) :
    E.mgAlpha K sigEps j ω = -(E.mgc K j ω * (1 - (E.withK (K j)).mseHat sigEps ω
      / (E.withK (K j)).mse0 sigEps ω)) := by
  have hb := ((E.withK (K j)).mse0_pos hσ ω).ne'
  have hL : (1 + ((E.withK (K j)).sample ω).Lhat) ≠ 0 := by
    have := ((E.withK (K j)).sample ω).Lhat_nonneg; positivity
  have hB : E.mgB K j ω = ((E.withK (K j)).sample ω).Bhat := rfl
  have hD : E.mgD0 sigEps ω = (E.withK (K j)).mse0 sigEps ω := rfl
  simp only [mgAlpha, mgTheta, mgc, mgL, hB, hD, mseHat]
  field_simp
  ring

omit mΩ in
/-- `𝖠_j = −m c_j Ã_j`, with `Ã_j = (1 − a_T/b_T)A₁ + A₂ + A₃` the quadratic array of `Λ_T` for
kernel `j` (`lamMat` up to scale), written in the block layout of `E`. -/
lemma mgA_eq_lam {sigEps : ℝ} (hσ : 0 < sigEps) (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    E.mgA K sigEps j ω = (-((E.m : ℝ) * E.mgc K j ω)) •
      ((1 - (E.withK (K j)).mseHat sigEps ω / (E.withK (K j)).mse0 sigEps ω)
        • ((1 / (E.m : ℝ)) • catM 0 0 0 1)
        + (1 / (E.m : ℝ)) • catM ((K j ω)ᵀ * K j ω) 0 0 0
        + (-(1 / (E.m : ℝ))) • catM 0 (K j ω)ᵀ (K j ω) 0) := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [mgA, E.mgAlpha_eq_lam K hσ j ω]
  ext a b
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp; field_simp
    | right b => simp; field_simp
  | right a =>
    induction b using Fin.addCases with
    | left b => simp; field_simp
    | right b =>
      simp only [Matrix.smul_apply, Matrix.add_apply, catM_nn, Matrix.one_apply, smul_eq_mul,
        Matrix.zero_apply]
      split_ifs <;> field_simp <;> ring

omit mΩ in
/-- `v_j = −(m c_j/2)(a₁ + a₂ − (a_T/b_T)a₄)` for kernel `j` (`lamLin` up to scale), written in
the block layout of `E` (`g = r_j`). -/
lemma mgv_eq_lam {sigEps : ℝ} (hσ : 0 < sigEps) (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    E.mgv K sigEps j ω = (-((E.m : ℝ) * E.mgc K j ω / 2)) •
      (catV (-(2 / (E.m : ℝ)) • ((K j ω)ᵀ *ᵥ E.mgr K j ω)) 0
        + catV 0 ((2 / (E.m : ℝ)) • E.mgr K j ω)
        - ((E.withK (K j)).mseHat sigEps ω / (E.withK (K j)).mse0 sigEps ω)
          • catV 0 ((2 / (E.m : ℝ)) • (E.sample ω).fO)) := by
  have hm' : (E.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [mgv, E.mgAlpha_eq_lam K hσ j ω]
  ext a
  induction a using Fin.addCases with
  | left a => simp; field_simp
  | right a =>
    simp [mgr]
    field_simp
    ring

end Experiment

/-- Lemma K.1, identity (K.15): `s_j² = σ²_{R²,j}`, with `σ²_{R²,j}` of (I.13) computed for
kernel `j` (`Experiment.sigR22` of `E.withK (K j)`). An exact identity for every `ω`. The
conditions `σ_ε² > 0`, `T ≥ 1` and `m ≥ 1` are implicit in the paper; without `T, m ≥ 1` Lean's
`x/0 = 0` breaks the identity. -/
theorem paper_lem_merged_pivotal_a (E : Experiment Ω) {J : ℕ}
    (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) {sigEps : ℝ} (hσ : 0 < sigEps)
    (hT : 0 < E.T) (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    E.mgs K sigEps j ω ^ 2 = (E.withK (K j)).sigR22 sigEps ω := by
  set E' := E.withK (K j) with hE'
  set c := E.mgc K j ω with hc
  set r := E'.mseHat sigEps ω / E'.mse0 sigEps ω with hr
  set At : Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ :=
    (1 - r) • ((1 / (E.m : ℝ)) • catM 0 0 0 1) + (1 / (E.m : ℝ)) • catM ((K j ω)ᵀ * K j ω) 0 0 0
      + (-(1 / (E.m : ℝ))) • catM 0 (K j ω)ᵀ (K j ω) 0 with hAt
  set g : Fin (E.T + E.m) → ℝ := catV (-(2 / (E.m : ℝ)) • ((K j ω)ᵀ *ᵥ E.mgr K j ω)) 0
      + catV 0 ((2 / (E.m : ℝ)) • E.mgr K j ω) - r • catV 0 ((2 / (E.m : ℝ)) • (E.sample ω).fO)
    with hg
  have hA : E.mgA K sigEps j ω = (-((E.m : ℝ) * c)) • At := E.mgA_eq_lam K hσ hm j ω
  have hv : E.mgv K sigEps j ω = (-((E.m : ℝ) * c / 2)) • g := E.mgv_eq_lam K hσ hm j ω
  have key : (E.m : ℝ) * (sigEps * eucSq g + 2 * sigEps ^ 2 * (At * At).trace)
      = E'.sigR22 sigEps ω * (1 + (E'.sample ω).Lhat) ^ 2 * E'.mse0 sigEps ω ^ 2 :=
    E'.lam_var_key hσ hT hm ω
  have hsymm : At.IsSymm := by
    have h := E'.mseQuad_isSymm ω
    have h0 : ((1 / (E.m : ℝ)) • catM 0 0 0 1 :
      Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ).IsSymm := h 0
    have h1 : ((1 / (E.m : ℝ)) • catM ((K j ω)ᵀ * K j ω) 0 0 0 :
      Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ).IsSymm := h 1
    have h2 : ((-(1 / (E.m : ℝ))) • catM 0 (K j ω)ᵀ (K j ω) 0 :
      Matrix (Fin (E.T + E.m)) (Fin (E.T + E.m)) ℝ).IsSymm := h 2
    exact ((h0.smul _).add h1).add h2
  have htr := trace_mul_self_nonneg hsymm
  have hgg := eucSq_nonneg g
  have hb : 0 < E'.mse0 sigEps ω := E'.mse0_pos hσ ω
  have hD0 : E.mgD0 sigEps ω = E'.mse0 sigEps ω := rfl
  have hL0 := (E'.sample ω).Lhat_nonneg
  have hcL : c = 1 / (1 + (E'.sample ω).Lhat) := rfl
  have hmR : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hS : E.mgSigma K sigEps ω j j
      = (E.m : ℝ) * c ^ 2 * (sigEps * eucSq g + 2 * sigEps ^ 2 * (At * At).trace)
        / E'.mse0 sigEps ω ^ 2 := by
    simp only [Experiment.mgSigma, hA, hv, hD0, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_smul, ← Experiment.eucSq_eq_dot]
    field_simp
    ring
  have hnn : 0 ≤ E.mgSigma K sigEps ω j j := by rw [hS]; positivity
  rw [Experiment.mgs, Real.sq_sqrt hnn, hS, mul_comm (E.m : ℝ) (c ^ 2), mul_assoc, key, hcL]
  field_simp

/-- `s_j = σ_{R²,j}` (square root of (K.15)). -/
lemma Experiment.mgs_eq_sigR2 (E : Experiment Ω) {J : ℕ}
    (K : Fin J → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) {sigEps : ℝ} (hσ : 0 < sigEps)
    (hT : 0 < E.T) (hm : 0 < E.m) (j : Fin J) (ω : Ω) :
    E.mgs K sigEps j ω = (E.withK (K j)).sigR2 sigEps ω := by
  rw [Experiment.sigR2, ← paper_lem_merged_pivotal_a E K hσ hT hm j ω]
  exact (Real.sqrt_sq (by unfold Experiment.mgs; exact Real.sqrt_nonneg _)).symm

/-- First conjunct of `paper_lem_merged_pivotal_b` (Step 4 of the proof of Lemma K.1): under
case (a) of Theorem I.1 for every kernel (`MainCaseAConditions`, which contains Assumption 11
for `K̂_j`), `σ̂_{R²,j} ≥ s_j − o_p(1)`. From `liminfGe_sigHat_of_caseA` and `s_j = σ_{R²,j}`
(eventually `T, m ≥ 1`). -/
theorem merged_pivotal_liminf {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω)
    {J : ℕ} (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (sigEps δ Cmom : ℝ) {ι : Fin J → Type} [∀ j, Fintype (ι j)]
    (Kg : (n : ℕ) → (j : Fin J) → ι j → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : (j : Fin J) → ι j)
    (hmain : ∀ j, MainCaseAConditions P (fun n => (E n).withK (K n j)) sigEps δ Cmom
      (fun n => Kg n j) (z j)) :
    ∀ j, LiminfGeInProb P (fun n ω => ((E n).withK (K n j)).sigHat (Kg n j) ω)
      (fun n ω => (E n).mgs (K n) sigEps j ω) := by
  intro j
  have h := hmain j
  have hσ : 0 < sigEps := (h.hA 0).sigEps_pos
  have hl := liminfGe_sigHat_of_caseA (fun n => (E n).withK (K n j)) sigEps δ Cmom
    (fun n => Kg n j) (z j) h.hKz h.hm h.hA h.hllg h.hfourth h.hnondeg h.hv h.hratio h.hD
    h.hA1 h.hA2 h.hfK h.hgrid
  obtain ⟨c0, C0, hc0, hrat⟩ := h.hratio
  have hTm : ∀ᶠ n in atTop, 0 < ((E n).withK (K n j)).T ∧ 0 < ((E n).withK (K n j)).m := by
    filter_upwards [hrat, h.hm.eventually_gt_atTop 0] with n h1 hn
    refine ⟨Nat.pos_of_ne_zero fun hT0 => ?_, hn⟩
    have := h1.1
    rw [hT0, Nat.cast_zero, zero_div] at this
    linarith
  intro η hη
  refine (hl η hη).congr' ?_
  filter_upwards [hTm] with n hn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [(E n).mgs_eq_sigR2 (K n) hσ hn.1 hn.2 j ω]

/-- Lemma K.1, consequence. If, for every `j`, the conditions of case (a) of Theorem I.1 hold for
`K̂_j` (`MainCaseAConditions` for `(E n).withK (K n j)`, with its own finite penalty grid
`Kg n j` containing the reporting penalty `z j`), `s_j` is bounded away from zero in
probability, and the conditions of Proposition K.2 hold (`MergedConditions`, which contains the
nondegeneracy of `s_j`), then the pivotal standard errors `σ̂_j = σ̂_{R²,j}` ((I.41) for kernel
`j`, `Experiment.sigHat`) satisfy `σ̂_j ≥ s_j − o_p(1)`, and the conclusions of Proposition K.2
hold with these `σ̂_j`: the joint CLT, `ϑ_j ≤ R̃²_*`, and the case-(i) bound. Case (ii) is
`paper_lem_merged_pivotal_case_ii` in `KappaExampleMerged.lean`. -/
theorem paper_lem_merged_pivotal_b [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    {ι : Fin J → Type} [∀ j, Fintype (ι j)]
    (Kg : (n : ℕ) → (j : Fin J) → ι j → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : (j : Fin J) → ι j)
    (hmain : ∀ j, MainCaseAConditions P (fun n => (E n).withK (K n j)) sigEps δ Cmom
      (fun n => Kg n j) (z j))
    (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    (∀ j, LiminfGeInProb P (fun n ω => ((E n).withK (K n j)).sigHat (Kg n j) ω)
        (fun n ω => (E n).mgs (K n) sigEps j ω)) ∧
      MergedJointCLT P E K sigEps ∧
      (∀ n j ω, (E n).mgTheta (K n) sigEps j ω ≤ (E n).Rtilde2 sigEps ω) ∧
      MergedLowerBound P E K sigEps
        (fun n j ω => ((E n).withK (K n j)).sigHat (Kg n j) ω) := by
  have hl := merged_pivotal_liminf E K sigEps δ Cmom Kg z hmain
  obtain ⟨hclt, hth, hlb⟩ :=
    paper_prop_merged_app_case_i hHH E K sigEps δ Cmom SL SQ ρL ρQ h
  exact ⟨hl, hclt, hth, hlb _ hl⟩

/-- Proposition K.1. For `𝓗`-measurable kernels `K̂_1, …, K̂_J` on common blocks, under the
conditions of Proposition K.2 (`MergedConditions`): the `J` statistics are jointly
asymptotically normal conditionally on `𝓗` (`MergedJointCLT`), and with the feasible pivotal
quantities `σ̂_j` of (K.13) (`mgSigHat`, computed from `y` and the kernels alone), for
`0 < γ < 1/2`, `max{0, max_j(R̂²_j − z_{1−γ/J} σ̂_j/√m)}` (K.1) is an asymptotic one-sided
`(1 − γ)` lower confidence bound for `R̃²_*` (`MergedLowerBound`). -/
theorem paper_prop_merged [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {J : ℕ}
    (K : (n : ℕ) → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    (h : MergedConditions P E K sigEps δ Cmom SL SQ ρL ρQ) :
    MergedJointCLT P E K sigEps ∧
      MergedLowerBound P E K sigEps (fun n j ω => (E n).mgSigHat (K n) j ω) :=
  ⟨(paper_prop_merged_app_case_i hHH E K sigEps δ Cmom SL SQ ρL ρQ h).1,
    (paper_cor_merged_feasible hHH E K sigEps δ Cmom SL SQ ρL ρQ h).2⟩

/-- Corollary K.2, **case (i)**. For each feature map `j`, `K̄_j = (1/6) ∑_{ℓ=1}^6 K̂_{ℓ,j}`
(`lagAvg` of the lag kernels `Kl n ℓ j`) with penalty family
`u ↦ K̄_j(u) = (1/6) ∑_ℓ K̂_{ℓ,j}(u)` (`lagAvg` of `Kgl n j ℓ u`). If the conditions of
Proposition K.2 hold for `(K̄_j)_j` and those of Lemma K.1 hold for each `K̄_j` (case (a) of
Theorem I.1 for `K̄_j` with that penalty family), then (K.10) with `R̂²_j` and
`σ̂_j = σ̂_{R²,j}` computed from `K̄_j` and `q̂ = z_{1−γ/J}` is an asymptotic one-sided
`(1 − γ)` lower confidence bound for `R̃²_*`. The ridge structure of `K̂_{ℓ,j}` (lag windows,
burn-in) is not modeled: as in the proof of Corollary K.2, only the averaging matters. Case (ii)
is `paper_cor_merged_ensemble_case_ii` in `KappaExampleMerged.lean`. -/
theorem paper_cor_merged_ensemble [StandardBorelSpace Ω] (hHH : Assumed.HallHeydeCor31)
    {P : Measure Ω} [IsProbabilityMeasure P] (E : ℕ → Experiment Ω) {J : ℕ}
    (Kl : (n : ℕ) → Fin 6 → Fin J → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    {ι : Fin J → Type} [∀ j, Fintype (ι j)]
    (Kgl : (n : ℕ) → (j : Fin J) → Fin 6 → ι j → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ)
    (z : (j : Fin J) → ι j) (sigEps δ Cmom : ℝ)
    (SL SQ : Finset (Fin J)) (ρL ρQ : Matrix (Fin J) (Fin J) ℝ)
    (h : MergedConditions P E (fun n j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) sigEps δ Cmom
      SL SQ ρL ρQ)
    (hmain : ∀ j, MainCaseAConditions P
      (fun n => (E n).withK (fun ω => lagAvg (fun ℓ => Kl n ℓ j ω))) sigEps δ Cmom
      (fun n u ω => lagAvg (fun ℓ => Kgl n j ℓ u ω)) (z j)) :
    MergedLowerBound P E (fun n j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) sigEps
      (fun n j ω => ((E n).withK (fun ω => lagAvg (fun ℓ => Kl n ℓ j ω))).sigHat
        (fun u ω => lagAvg (fun ℓ => Kgl n j ℓ u ω)) ω) :=
  (paper_lem_merged_pivotal_b hHH E (fun n j ω => lagAvg (fun ℓ => Kl n ℓ j ω)) sigEps δ Cmom
    SL SQ ρL ρQ (fun n j u ω => lagAvg (fun ℓ => Kgl n j ℓ u ω)) z hmain h).2.2.2

end LimitsToLearning
