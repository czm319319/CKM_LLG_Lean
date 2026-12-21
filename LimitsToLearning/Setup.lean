import LimitsToLearning.CondMoments
import LimitsToLearning.Sample

/-! # Experiments and the paper's assumptions

The structure `Experiment` (one experiment of a sequence, with its filtration `𝒢_t` and realized
sample) and the assumptions on it: Assumption 1 (`Ass1`), Assumption 2 (`AssHet`), the
volatility-mixing part of Assumption 3 (`VolMixing`), Assumption 4 (`AssHomosk`), Assumption 5
(`HetReg`) and the conditions (A.4) (`LlgConditions`). -/

namespace LimitsToLearning

open MeasureTheory Filter Topology
open scoped Matrix

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Experiment `n` of a sequence, in the notation of Assumption 1. -/
structure Experiment (Ω : Type) where
  T : ℕ
  m : ℕ
  H : MeasurableSpace Ω                 -- 𝓗: signal path and fitting randomness
  f : ℕ → Ω → ℝ                         -- f t = f_t
  eps : ℕ → Ω → ℝ                       -- eps t = ε_t (t ≥ 1)
  sig2 : ℕ → Ω → ℝ                      -- sig2 t = σ_t² (a version of E[ε_t² | 𝒢_{t-1}])
  K : Ω → Matrix (Fin m) (Fin T) ℝ      -- 𝒦̂

namespace Experiment
variable (E : Experiment Ω)

/-- `𝒢_t = 𝓗 ∨ σ(ε_1, …, ε_t)`. -/
def G (t : ℕ) : MeasurableSpace Ω :=
  E.H ⊔ ⨆ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ t), MeasurableSpace.comap (E.eps i) inferInstance

/-- The realized sample. -/
def sample (ω : Ω) : Sample E.T E.m where
  K := E.K ω
  fIS s := E.f (s : ℕ) ω
  eIS s := E.eps ((s : ℕ) + 1) ω
  fO t := E.f (E.T + (t : ℕ)) ω
  eO t := E.eps (E.T + (t : ℕ) + 1) ω

/-- `b = E_OOS[σ²]`; evaluation row `T+t` carries `σ²_{T+t+1}`. -/
noncomputable def b (ω : Ω) : ℝ := avgO (fun t : Fin E.m => E.sig2 (E.T + (t : ℕ) + 1) ω)

/-- `N = ∑_{s=1}^T w_s σ_s²`. -/
noncomputable def N (ω : Ω) : ℝ := ∑ s : Fin E.T, (E.sample ω).w s * E.sig2 ((s : ℕ) + 1) ω

/-- `R̃²_* = E_OOS[f²] / (E_OOS[f²] + E_OOS[σ²])`, as in (32). -/
noncomputable def Rstar2 (ω : Ω) : ℝ := (E.sample ω).a / ((E.sample ω).a + E.b ω)

end Experiment

/-- Assumption 2 (= Assumption 1 without `E[ε²_{t+1} | 𝓗] = σ_ε²`), with `C = C_𝓗`. -/
structure AssHet (P : Measure Ω) (E : Experiment Ω) (C : Ω → ℝ) (sigLow : ℝ) : Prop where
  H_le : E.H ≤ mΩ
  f_meas : ∀ t, Measurable[E.H] (E.f t)
  K_meas : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j)
  C_meas : Measurable[E.H] C
  eps_meas : ∀ t, Measurable (E.eps t)
  sig2_meas : ∀ t, Measurable[E.G t] (E.sig2 (t + 1))
  sig2_nonneg : ∀ t ω, 0 ≤ E.sig2 t ω
  /-- `E[ε_{t+1} | 𝒢_t] = 0`, localized on `{C_𝓗 ≤ M}`, as in (7). -/
  mds : ∀ t, CondMeanZeroLoc P (E.G t) (E.eps (t + 1)) C
  /-- `σ²_{t+1} = E[ε²_{t+1} | 𝒢_t]`. -/
  sig2_def : ∀ t, CondEq P (E.G t) (fun ω => E.eps (t + 1) ω ^ 2) (E.sig2 (t + 1))
  /-- `σ²_{t+1} ≥ σ̲² > 0`. -/
  sigLow_pos : 0 < sigLow
  sig2_low : ∀ t ω, sigLow ≤ E.sig2 (t + 1) ω
  /-- `sup_t E[ε⁴_{t+1} | 𝓗] ≤ C_𝓗`. -/
  fourth : ∀ t, CondLE P E.H (fun ω => E.eps (t + 1) ω ^ 4) C

/-- Assumption 1: Assumption 2 plus `E[ε²_{t+1} | 𝓗] = σ_ε²`. -/
structure Ass1 (P : Measure Ω) (E : Experiment Ω) (C : Ω → ℝ) (sigLow sigEps : ℝ) : Prop
    extends AssHet P E C sigLow where
  sigEps_pos : 0 < sigEps
  var_H : ∀ t, CondEq P E.H (fun ω => E.eps (t + 1) ω ^ 2) (fun _ => sigEps)

/-- Assumption 3, volatility-mixing part (A.1), with `C' = C'_𝓗`:
for every `M` and `s`, a.e. on `{C ≤ M}`,
`∑_t |E[(σ²_s − σ_ε²)(σ²_t − σ_ε²) | 𝓗]| ≤ C'`. -/
structure VolMixing (P : Measure Ω) (E : Experiment Ω) (C C' : Ω → ℝ) (sigEps : ℝ) : Prop where
  C'_meas : Measurable[E.H] C'
  integrable : ∀ (M : ℝ) (s t : ℕ), Integrable ({ω | C ω ≤ M}.indicator
    (fun ω => (E.sig2 (s + 1) ω - sigEps) * (E.sig2 (t + 1) ω - sigEps))) P
  bound : ∀ (M : ℝ) (s : ℕ), ∀ᵐ ω ∂P, C ω ≤ M →
    ∑' t : ℕ, ENNReal.ofReal |(P[{ω | C ω ≤ M}.indicator
        (fun ω => (E.sig2 (s + 1) ω - sigEps) * (E.sig2 (t + 1) ω - sigEps)) | E.H]) ω|
      ≤ ENNReal.ofReal (C' ω)

/-- Assumption 4 ((A.2) and (A.3)), constants fixed across `n`. -/
structure AssHomosk (P : Measure Ω) (E : Experiment Ω) (sigEps δ Cmom : ℝ) : Prop where
  H_le : E.H ≤ mΩ
  f_meas : ∀ t, Measurable[E.H] (E.f t)
  K_meas : ∀ i j, Measurable[E.H] (fun ω => E.K ω i j)
  eps_meas : ∀ t, Measurable (E.eps t)
  sigEps_pos : 0 < sigEps
  mds : ∀ t, CondMeanZeroLoc P (E.G t) (E.eps (t + 1)) (fun _ => 0)
  var : ∀ t, CondEq P (E.G t) (fun ω => E.eps (t + 1) ω ^ 2) (fun _ => sigEps)
  δ_pos : 0 < δ
  moment : ∀ t, CondLE P (E.G t) (fun ω => |E.eps (t + 1) ω| ^ (4 + δ)) (fun _ => Cmom)
  sig2_const : ∀ t ω, E.sig2 (t + 1) ω = sigEps

/-- Assumption 5 (sequence level). -/
structure HetReg (P : Measure Ω) (E : ℕ → Experiment Ω) : Prop where
  Lhat : BigOP P (fun n ω => ((E n).sample ω).Lhat)
  opA : LittleOP P (fun n ω => opNorm ((E n).sample ω).A)
  q : BigOP P (fun n ω => ((E n).sample ω).q)
  a : BigOP P (fun n ω => ((E n).sample ω).a)

/-- The three conditions (A.4), as extended-valued expectations
(nonnegative integrands; never silently zero). `g = f_OOS − f̂^s`. -/
structure LlgConditions (P : Measure Ω) (E : ℕ → Experiment Ω) (sigEps : ℝ) : Prop where
  trace : Tendsto (fun n => ENNReal.ofReal (1 / ((E n).m : ℝ) ^ 2) *
    ∫⁻ ω, ENNReal.ofReal ((((E n).K ω)ᵀ * (E n).K ω * (((E n).K ω)ᵀ * (E n).K ω)).trace) ∂P)
    atTop (𝓝 0)
  interaction : Tendsto (fun n => ENNReal.ofReal (sigEps / ((E n).m : ℝ) ^ 2) *
    ∫⁻ ω, ENNReal.ofReal (∑ j, (∑ t, (((E n).sample ω).fO t - ((E n).sample ω).fs t)
        * (E n).K ω t j) ^ 2) ∂P) atTop (𝓝 0)
  bias : Tendsto (fun n => ENNReal.ofReal (sigEps / ((E n).m : ℝ) ^ 2) *
    ∫⁻ ω, ENNReal.ofReal (∑ t, (((E n).sample ω).fO t - ((E n).sample ω).fs t) ^ 2) ∂P)
    atTop (𝓝 0)

/-! ### Kernel-free innovation bundles

In case (b) of Theorem 1, Theorem 2 and Theorem I.1 the forecast weights are functions of the
training innovations, so the clause `K_meas` of `AssHet`/`AssHomosk` cannot hold for the actual
forecast. These bundles are `AssHet` and `AssHomosk` without `K_meas`; every other field is the
same. -/

/-- `AssHet` without `K_meas`: the innovation part of Assumption 2. -/
structure AssHetInnov (P : Measure Ω) (E : Experiment Ω) (C : Ω → ℝ) (sigLow : ℝ) : Prop where
  H_le : E.H ≤ mΩ
  f_meas : ∀ t, Measurable[E.H] (E.f t)
  C_meas : Measurable[E.H] C
  eps_meas : ∀ t, Measurable (E.eps t)
  sig2_meas : ∀ t, Measurable[E.G t] (E.sig2 (t + 1))
  sig2_nonneg : ∀ t ω, 0 ≤ E.sig2 t ω
  mds : ∀ t, CondMeanZeroLoc P (E.G t) (E.eps (t + 1)) C
  sig2_def : ∀ t, CondEq P (E.G t) (fun ω => E.eps (t + 1) ω ^ 2) (E.sig2 (t + 1))
  sigLow_pos : 0 < sigLow
  sig2_low : ∀ t ω, sigLow ≤ E.sig2 (t + 1) ω
  fourth : ∀ t, CondLE P E.H (fun ω => E.eps (t + 1) ω ^ 4) C

/-- `AssHomosk` without `K_meas`: the innovation part of Assumption 4. -/
structure AssHomoskInnov (P : Measure Ω) (E : Experiment Ω) (sigEps δ Cmom : ℝ) : Prop where
  H_le : E.H ≤ mΩ
  f_meas : ∀ t, Measurable[E.H] (E.f t)
  eps_meas : ∀ t, Measurable (E.eps t)
  sigEps_pos : 0 < sigEps
  mds : ∀ t, CondMeanZeroLoc P (E.G t) (E.eps (t + 1)) (fun _ => 0)
  var : ∀ t, CondEq P (E.G t) (fun ω => E.eps (t + 1) ω ^ 2) (fun _ => sigEps)
  δ_pos : 0 < δ
  moment : ∀ t, CondLE P (E.G t) (fun ω => |E.eps (t + 1) ω| ^ (4 + δ)) (fun _ => Cmom)
  sig2_const : ∀ t ω, E.sig2 (t + 1) ω = sigEps

/-- Forget `K_meas`. -/
theorem AssHet.toInnov {P : Measure Ω} {E : Experiment Ω} {C : Ω → ℝ} {sigLow : ℝ}
    (h : AssHet P E C sigLow) : AssHetInnov P E C sigLow :=
  ⟨h.H_le, h.f_meas, h.C_meas, h.eps_meas, h.sig2_meas, h.sig2_nonneg, h.mds, h.sig2_def,
    h.sigLow_pos, h.sig2_low, h.fourth⟩

/-- Forget `K_meas`. -/
theorem AssHomosk.toInnov {P : Measure Ω} {E : Experiment Ω} {sigEps δ Cmom : ℝ}
    (h : AssHomosk P E sigEps δ Cmom) : AssHomoskInnov P E sigEps δ Cmom :=
  ⟨h.H_le, h.f_meas, h.eps_meas, h.sigEps_pos, h.mds, h.var, h.δ_pos, h.moment, h.sig2_const⟩

end LimitsToLearning
