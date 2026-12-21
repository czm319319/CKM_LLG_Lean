import Mathlib

/-!
# Named textbook theorems

Three results from the literature, stated in Lean: the martingale central limit theorem for
arrays (Hall and Heyde (1980), Corollary 3.1), the Efron–Stein inequality (Boucheron, Lugosi and
Massart (2013), Theorem 3.1) and universal approximation (Hornik (1991), Theorem 1).

Each is a `Prop`, never an `axiom`. A theorem that needs one takes it as an explicit
hypothesis. The command `#named_inputs` (Tools/NamedInputs.lean) lists these hypotheses for a
given theorem.
-/

namespace LimitsToLearning.Assumed

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Martingale CLT for arrays.** Hall, P. and Heyde, C. C. (1980), *Martingale Limit Theory
and Its Application*, Academic Press, Section 3.2, Corollary 3.1 together with the remark
following it, pp. 58–59:
when the limit of the conditional variances is a constant, the σ-fields need not be nested.
For each `n`, `F n 0 ≤ F n 1 ≤ …` are sub-σ-algebras and `X n (i+1)` (`i < k n`) are
square-integrable martingale differences. If the conditional variances sum to `1` in
probability and the conditional Lindeberg condition holds, then `∑_i X n (i+1) ⇒ N(0,1)`. -/
def HallHeydeCor31 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (F : ℕ → ℕ → MeasurableSpace Ω) (X : ℕ → ℕ → Ω → ℝ),
    (∀ n i, F n i ≤ ‹MeasurableSpace Ω›) →
    (∀ n i, F n i ≤ F n (i + 1)) →
    (∀ n i, StronglyMeasurable[F n (i + 1)] (X n (i + 1))) →
    (∀ n i, Integrable (fun ω => X n (i + 1) ω ^ 2) P) →
    (∀ n i, P[X n (i + 1) | F n i] =ᵐ[P] 0) →
    TendstoInMeasure P
      (fun n => ∑ i ∈ Finset.range (k n), P[fun ω => X n (i + 1) ω ^ 2 | F n i])
      atTop (fun _ => 1) →
    (∀ ε : ℝ, 0 < ε → TendstoInMeasure P
      (fun n => ∑ i ∈ Finset.range (k n),
        P[{ω | ε < |X n (i + 1) ω|}.indicator (fun ω => X n (i + 1) ω ^ 2) | F n i])
      atTop (fun _ => 0)) →
    TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range (k n), X n (i + 1) ω) atTop id
      (fun _ => P) (gaussianReal 0 1)

/-- **Efron–Stein inequality** (non-symmetric form). Boucheron, S., Lugosi, G. and Massart, P.
(2013), *Concentration Inequalities*, Oxford University Press, Theorem 3.1, p. 54: for
independent `X_1, …, X_n`, not necessarily identically distributed, `Z = f(X)` square
integrable and `X'_i` independent copies of `X_i`, `Var Z ≤ (1/2) ∑_i E(Z − Z'_i)²`.
Let `u₀, …, u_{N−1}` and `u'₀, …, u'_{N−1}` be `2N` mutually independent random variables with
values in a measurable space `β`, with `u'_k` distributed as `u_k`, and let `Φ : β^N → ℝ` be
measurable with `X = Φ(u)` square integrable. With `X^{[k]} = Φ(u)` recomputed with `u_k`
replaced by `u'_k`, `Var X ≤ (1/2) ∑_k E[(X − X^{[k]})²]`. -/
def EfronStein : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) (β : Type) [MeasurableSpace β] (u u' : Fin N → Ω → β) (Φ : (Fin N → β) → ℝ),
    (∀ k, Measurable (u k)) → (∀ k, Measurable (u' k)) → Measurable Φ →
    iIndepFun (fun i : Fin N ⊕ Fin N => Sum.elim u u' i) P →
    (∀ k, IdentDistrib (u' k) (u k) P P) →
    MemLp (fun ω => Φ (fun k => u k ω)) 2 P →
    variance (fun ω => Φ (fun k => u k ω)) P ≤
      (1 / 2) * ∑ k, ∫ ω, (Φ (fun j => u j ω)
        - Φ (Function.update (fun j => u j ω) k (u' k ω))) ^ 2 ∂P

end LimitsToLearning.Assumed

/-! ## Universal approximation (used for Proposition L.1(iv)–(v)) -/

namespace LimitsToLearning.Assumed

open MeasureTheory

/-- **Universal approximation in `L²(μ)`.** Hornik, K. (1991), "Approximation Capabilities of
Multilayer Feedforward Networks", *Neural Networks* 4(2), 251–257,
doi:10.1016/0893-6080(91)90009-T, **Theorem 1, p. 252**: if the activation `ψ` is bounded and
nonconstant, then the single-hidden-layer networks `∑_j β_j ψ(a_j'x − θ_j)` are dense in
`L^p(μ)` for every finite measure `μ` on `ℝ^k`, `1 ≤ p < ∞`.
The statement of Theorem 1 on p. 252 reads "unbounded and nonconstant"; the abstract, the
discussion on p. 253 (which excludes general unbounded activations) and the proof on
pp. 254–255 (which assumes boundedness, via Theorem 5) concern the bounded case, which is the
case stated here.
Specialization used: `p = 2`, `μ` a probability measure on `ℝ^q` (any `q`, including the
elementary `q = 0`), and the activation `σ` additionally **continuous** (a weakening of the
source; both activations used, `tanh` and the clipped ReLU `max(s,0) − max(s−1,0)`, are
continuous). Hidden units have free affine intercepts `b_j = −θ_j`. For every measurable
`F ∈ L²(μ)` and `ε > 0` there are `m`, `a_j ∈ ℝ^q`, `b_j, c_j ∈ ℝ` with
`∫ (F − ∑_j c_j σ(b_j + a_j·x))² dμ < ε`. -/
def Hornik1991Thm1L2 : Prop :=
  ∀ (q : ℕ) (μ : Measure (Fin q → ℝ)) [IsProbabilityMeasure μ] (σ : ℝ → ℝ),
    Continuous σ →
    (∃ C : ℝ, ∀ u, |σ u| ≤ C) →
    (∃ u v, σ u ≠ σ v) →
    ∀ F : (Fin q → ℝ) → ℝ, Measurable F → MemLp F 2 μ →
    ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (a : Fin m → Fin q → ℝ) (b c : Fin m → ℝ),
      (∫ x, (F x - ∑ j, c j * σ (b j + dotProduct (a j) x)) ^ 2 ∂μ) < ε

end LimitsToLearning.Assumed
