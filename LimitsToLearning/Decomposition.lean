import LimitsToLearning.Sample

namespace LimitsToLearning

/-- Proposition 1, (18)–(20): for the linear estimator `f̂ = 𝒦̂ y`,
`MSE_OOS = E_OOS[ε²] + 𝓑̂ + 𝓘̂ + 𝓥̂`, with `𝓑̂, 𝓥̂ ≥ 0`. Pure algebra. -/
theorem paper_dec {T m : ℕ} (x : Sample T m) :
    x.mse = avgO (fun t => x.eO t ^ 2) + x.Bhat + x.Ihat + x.Vhat ∧
    0 ≤ x.Bhat ∧ 0 ≤ x.Vhat := by
  have hf : ∀ t, x.fhat t = x.fs t + x.fe t := by
    intro t
    simp only [Sample.fhat, Sample.fs, Sample.fe, Sample.yIS, Matrix.mulVec_add, Pi.add_apply]
  have hsq : ∀ t, (x.yO t - x.fhat t) ^ 2 = x.eO t ^ 2 + (x.fO t - x.fs t) ^ 2
      + -2 * ((x.fO t - x.fs t) * (x.fe t - x.eO t) + x.eO t * x.fe t) + x.fe t ^ 2 := by
    intro t
    simp only [Sample.yO, Pi.add_apply, hf]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [Sample.mse, Sample.Bhat, Sample.Ihat, Sample.Vhat, avgO, hsq,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

end LimitsToLearning
