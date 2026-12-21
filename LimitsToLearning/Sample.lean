import Mathlib

/-!
# One realized sample of a linear estimator (Section 2.2)

Training rows are `t = 0,…,T-1`; row `t` carries `y_{t+1}`, `f_t`, `ε_{t+1}`. Evaluation
rows are `t = T,…,T+m-1` (`m = T_OOS`). In Lean `s : Fin T` is training row `s`
(`fIS s = f_s`, `eIS s = ε_{s+1}`) and `t : Fin m` is evaluation row `T+t`
(`fO t = f_{T+t}`, `eO t = ε_{T+t+1}`). Division by zero gives `0` in Lean; every statement
that divides records how the zero-denominator event is handled.
-/

namespace LimitsToLearning

open Matrix

/-- `v ⊤ A v`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

/-- Spectral (ℓ²-operator) norm, via `Matrix.toEuclideanCLM`. -/
noncomputable def opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

/-- Squared Frobenius norm. -/
def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- `E_OOS[v] = (1/m) ∑_t v_t`. -/
noncomputable def avgO {m : ℕ} (v : Fin m → ℝ) : ℝ := (∑ t, v t) / m

structure Sample (T m : ℕ) where
  K   : Matrix (Fin m) (Fin T) ℝ   -- 𝒦̂; row t is 𝒦(S_{T+t}, S)
  fIS : Fin T → ℝ
  eIS : Fin T → ℝ
  fO  : Fin m → ℝ
  eO  : Fin m → ℝ

namespace Sample
variable {T m : ℕ} (x : Sample T m)

def yIS : Fin T → ℝ := x.fIS + x.eIS
def yO : Fin m → ℝ := x.fO + x.eO
def fhat : Fin m → ℝ := x.K *ᵥ x.yIS                                   -- (11)
def fs : Fin m → ℝ := x.K *ᵥ x.fIS                                     -- f̂^s
def fe : Fin m → ℝ := x.K *ᵥ x.eIS                                     -- f̂^ε
noncomputable def mse : ℝ := avgO (fun t => (x.yO t - x.fhat t) ^ 2)   -- (15)
noncomputable def Bhat : ℝ := avgO (fun t => (x.fO t - x.fs t) ^ 2)
noncomputable def Vhat : ℝ := avgO (fun t => x.fe t ^ 2)
noncomputable def Ihat : ℝ :=
  -2 * avgO (fun t => (x.fO t - x.fs t) * (x.fe t - x.eO t) + x.eO t * x.fe t)
noncomputable def D : ℝ := avgO (fun t => x.yO t ^ 2)                  -- E_OOS[y²]
noncomputable def R2 : ℝ := 1 - x.mse / x.D                            -- (16)
noncomputable def A : Matrix (Fin T) (Fin T) ℝ := (1 / (m : ℝ)) • (x.Kᵀ * x.K)
noncomputable def Lhat : ℝ := x.A.trace                                -- (24)
noncomputable def w (s : Fin T) : ℝ := x.A s s
noncomputable def Nhat : ℝ := ∑ s, x.w s * x.yIS s ^ 2                 -- (31)
noncomputable def Lrob : ℝ := x.Nhat / x.D
noncomputable def q : ℝ := ∑ s, x.w s * x.fIS s ^ 2                    -- ∑ w_s f_{s-1}²
noncomputable def a : ℝ := avgO (fun t => x.fO t ^ 2)                  -- E_OOS[f²]
noncomputable def RLB : ℝ := (x.R2 + x.Lhat) / (1 + x.Lhat)            -- (I.11)

end Sample
end LimitsToLearning
