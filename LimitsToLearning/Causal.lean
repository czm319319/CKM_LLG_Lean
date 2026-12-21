import LimitsToLearning.Setup

/-!
# Causal kernels for expanding-window forecasts (Appendix N)

This file sets up the causal kernels of Appendix N: the structure `CausalExperiment`, its
realized sample, and the sequence-level form `CausalHetReg` of Assumption 5.

Paper setup (1-based): evaluation row `r = 1,…,m` is month `T + r − 1`; column
`s = 1,…,T+m` multiplies `y_s`; the kernel is causal, `𝒦̂_{rs} = 0` for `s ≥ T + r`
(N.2). Lean (0-based, as in `Sample.lean`): row `r : Fin m` is evaluation row `T + r`,
which forecasts `y_{T+r+1}`; column `s : Fin (T+m)` carries `y_{s+1} = f_s + ε_{s+1}`. The
paper's condition `s ≥ T + r` becomes `s ≥ T + r` for the 0-based indices (both sides shift
by one), so row `r` uses `y_1, …, y_{T+r}`.

The realized sample is a `Sample (T+m) m` whose training block is the whole vector
`f = (f_0,…,f_{T+m−1})`, `ε = (ε_1,…,ε_{T+m})` (Proposition N.1(i)), so that `A = 𝒦̂'𝒦̂/m`,
`w_s = A_ss`, `𝓛̂ = tr A`, `N̂ = ∑_{s≤T+m} w_s y_s²` and `q = ∑_{s≤T+m} w_s f_{s−1}²` are the
`Sample` definitions, summed over all `T + m` outcomes. The evaluation block is the same as in
`Experiment.sample`, so `MSE_OOS`, `E_OOS[y²]`, `R²_OOS`, `E_OOS[f²]` keep their meaning, and
`b = E_OOS[σ²]` and `R̃²_*` are those of the underlying `Experiment` (they do not involve the
kernel).

The single-split forecast is the case whose last `m` columns vanish. The single-split
field `E.K` of the underlying `Experiment` is not used by the causal objects.
-/

namespace LimitsToLearning

open MeasureTheory Filter Topology

/-- An experiment with a causal kernel `𝒦̂ ∈ ℝ^{m×(T+m)}` (N.2), `𝓗`-measurable. -/
structure CausalExperiment (Ω : Type) where
  E : Experiment Ω
  Kx : Ω → Matrix (Fin E.m) (Fin (E.T + E.m)) ℝ
  /-- `𝒦̂` is `𝓗`-measurable. -/
  Kx_meas : ∀ r s, Measurable[E.H] (fun ω => Kx ω r s)
  /-- (N.2): `𝒦̂_{rs} = 0` for `s ≥ T + r` (0-based, see the module docstring). -/
  causal : ∀ ω (r : Fin E.m) (s : Fin (E.T + E.m)), E.T + (r : ℕ) ≤ (s : ℕ) → Kx ω r s = 0

namespace CausalExperiment
variable {Ω : Type} (X : CausalExperiment Ω)

/-- The realized sample: training block `f = (f_0,…,f_{T+m−1})`, `ε = (ε_1,…,ε_{T+m})`,
evaluation block as in `Experiment.sample`. -/
def sample (ω : Ω) : Sample (X.E.T + X.E.m) X.E.m where
  K := X.Kx ω
  fIS s := X.E.f (s : ℕ) ω
  eIS s := X.E.eps ((s : ℕ) + 1) ω
  fO t := X.E.f (X.E.T + (t : ℕ)) ω
  eO t := X.E.eps (X.E.T + (t : ℕ) + 1) ω

end CausalExperiment

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Assumption 5 (sequence level) for causal kernels: `𝓛̂ = O_p(1)`,
`‖A‖_op = o_p(1)`, `q = O_p(1)`, `E_OOS[f²] = O_p(1)`, with `A`, `𝓛̂`, `q` over `s ≤ T + m`. -/
structure CausalHetReg (P : Measure Ω) (X : ℕ → CausalExperiment Ω) : Prop where
  Lhat : BigOP P (fun n ω => ((X n).sample ω).Lhat)
  opA : LittleOP P (fun n ω => opNorm ((X n).sample ω).A)
  q : BigOP P (fun n ω => ((X n).sample ω).q)
  a : BigOP P (fun n ω => ((X n).sample ω).a)

end LimitsToLearning
