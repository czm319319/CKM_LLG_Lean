import LimitsToLearning.PenaltyFeedback
import LimitsToLearning.Merged
import LimitsToLearning.LowRankAlgebra
import LimitsToLearning.GaussianInterp
import LimitsToLearning.RFCoupling

/-!
# Random features: Theorem G.4, Theorem G.5, Theorem I.1(c) and Lemma G.4

* Theorem G.4: `paper_thm_rf_feedback` ((G.8)–(G.10)); the differential (G.11) is
  `paper_eq_rf_dK` (module `RFCoupling`).
* Theorem G.5: `paper_thm_rf_clt`, under Assumption 10 (`AssRFClt`).
* Theorem I.1(c): `paper_main_th_main_text_case_c`.
* Lemma G.4: `paper_lem_penalty_rf`, composed from `rf_gridFacts_of_assRFClt` (Assumption 10 on
  a checked grid gives the facts `RFGridFacts`) and `lem_penalty_rf_of_gridFacts` (`RFCoupling`).

The only named input is `Assumed.HallHeydeCor31` (Hall and Heyde (1980), Corollary 3.1), an
explicit hypothesis of the theorems that need it.

Conventions.
* Shocks are `Gauss.Shock N = Fin N → ℝ` under `Gauss.γ N` (product of standard normals); the
  zero-based coordinate `i` is the paper's shock `i + 1`. Training shock `s : Fin T` is
  `Fin.castAdd m s`, evaluation shock `t : Fin m` is `Fin.natAdd T t`.
* `Gauss.coordDeriv i F` is the coordinate derivative `∂/∂ζ_i` (module `GaussianInterp`); the
  paper's `∂_t = σ_t⁻¹ ∂/∂ζ_t` (`0` if `σ_t = 0`, setup of Theorem G.4) is `sPartial σ t`
  (Lean's `0⁻¹ = 0`).
* Conditional expectations given `𝓗_Z` are the Gaussian fiber integrals at a fixed exogenous
  state (Theorem G.4) or the canonical product-integral versions (`𝒞₁`, `𝒞₂` of
  Assumption 10(iv)). Since the shocks are independent of `𝓗_Z`, these integrals are versions
  of the conditional expectations.
* `sigEps` arguments of the other modules receive the variance `θ = σ²`.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix Set
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ## Shared notation -/

/-- The paper's derivative `∂_t = σ_t⁻¹ ∂/∂ζ_t`, and `∂_t = 0` if `σ_t = 0` (setup of Theorem G.4);
iterating it gives the mixed derivatives `∂_r∂_s`. -/
def sPartial {N : ℕ} (σ : Fin N → ℝ) (i : Fin N) (F : Gauss.Shock N → ℝ) : Gauss.Shock N → ℝ :=
  fun x => (σ i)⁻¹ * Gauss.coordDeriv i F x

/-! ## Theorem G.4 -/

/-- A fixed realization of the exogenous information `𝓗_Z` of Theorem G.4: the conditional
means `f t = f_t`, the scales `σ i = σ_{i+1}` of the innovations
`ε_{i+1} = σ_{i+1} ζ_{i+1}` (`i : Fin (T + m)`), the penalty `z`, and the feature rows as
functions of the shocks: `feat t ζ` is the feature vector `X_t = h(S_t)` of the row with
forecast origin `t` (training row `s` is `feat s`, evaluation row `t` is `feat (T + t)`),
`P = p` features. -/
structure RFFeedbackBlock (T m p : ℕ) where
  f : ℕ → ℝ
  σ : Fin (T + m) → ℝ
  z : ℝ
  feat : ℕ → Gauss.Shock (T + m) → Fin p → ℝ

namespace RFFeedbackBlock

variable {T m p : ℕ} (B : RFFeedbackBlock T m p)

/-- `ε_t = σ_t ζ_t` for `1 ≤ t ≤ T + m` (`0` beyond the sample). -/
def eps (t : ℕ) (x : Gauss.Shock (T + m)) : ℝ :=
  if h : t - 1 < T + m then B.σ ⟨t - 1, h⟩ * x ⟨t - 1, h⟩ else 0

/-- The experiment on the shock space at the fixed exogenous state: ridge regression (12)
with penalty `z` on the features (`K = X_O Q X'/T`, `Q = (zI + X'X/T)⁻¹`). The field `H` is
not used by the statements below. -/
def exp : Experiment (Gauss.Shock (T + m)) where
  T := T
  m := m
  H := ⊥
  f t _ := B.f t
  eps := B.eps
  sig2 t _ := if h : t - 1 < T + m then B.σ ⟨t - 1, h⟩ ^ 2 else 0
  K x := ridgeKernel (fun t => B.feat t x) B.z T m

/-- The realized sample at shocks `x` (`K`, `f_{s-1}`, `ε_s`, `f_{T+t-1}`, `ε_{T+t}`). -/
abbrev smp (x : Gauss.Shock (T + m)) : Sample T m := B.exp.sample x

/-- The feedback term `Ξ` of (G.1) (`feedbackXi`). -/
def xi (x : Gauss.Shock (T + m)) : ℝ := feedbackXi B.exp B.exp.K x

/-- `Φ_s = 2 w_s f_{s-1} − ∑_{r ≠ s} A_{sr} ε_r + (2/m)(K'g)_s`, `g = f_OOS − K f_IS`
(setup of Theorem G.4). -/
def phi (s : Fin T) (x : Gauss.Shock (T + m)) : ℝ :=
  2 * (B.smp x).w s * (B.smp x).fIS s
    - ∑ r : Fin T, (if r ≠ s then (B.smp x).A s r * (B.smp x).eIS r else 0)
    + 2 / (m : ℝ) * (((B.smp x).K)ᵀ *ᵥ ((B.smp x).fO - (B.smp x).fs)) s

/-- The entry `A_{sr}` of `A = K'K/m` as a function of the shocks. -/
def Amat (s r : Fin T) (x : Gauss.Shock (T + m)) : ℝ := (B.smp x).A s r

end RFFeedbackBlock

/-- The hypotheses of the first part of Theorem G.4, at a fixed exogenous state (moments given
`𝓗_Z` are Gaussian integrals over `ζ`): `z > 0`; `σ_t ≥ 0` (standard deviations); the signals
depend on `ζ_t` only through `ε_t = σ_t ζ_t`, so they are constant in `ζ_t` when `σ_t = 0`;
the training and evaluation features are locally Lipschitz in `ζ`; `Ξ`, the `Φ_s` and their
first partial derivatives `∂_t` have finite second moments. -/
structure RFFeedbackHyp {T m p : ℕ} (B : RFFeedbackBlock T m p) : Prop where
  z_pos : 0 < B.z
  σ_nonneg : ∀ t, 0 ≤ B.σ t
  zero_scale : ∀ t, B.σ t = 0 → ∀ r, r < T + m → ∀ (x : Gauss.Shock (T + m)) (c : ℝ),
    B.feat r (Function.update x t c) = B.feat r x
  lip : ∀ r, r < T + m → ∀ j, LocallyLipschitz (fun x => B.feat r x j)
  xi_L2 : MemLp B.xi 2 (Gauss.γ (T + m))
  phi_L2 : ∀ s, MemLp (B.phi s) 2 (Gauss.γ (T + m))
  dxi_L2 : ∀ t, MemLp (sPartial B.σ t B.xi) 2 (Gauss.γ (T + m))
  dphi_L2 : ∀ t s, MemLp (sPartial B.σ t (B.phi s)) 2 (Gauss.γ (T + m))

/-- The additional hypotheses of (G.10): `f_t = 0` for all `t`; the features have
locally Lipschitz first derivatives; for training `r ≠ s`, `∂_r∂_s A_{sr}` and the products
`ε_r σ_s ∂_s A_{sr}` have finite first moments. -/
structure RFFeedbackNull {T m p : ℕ} (B : RFFeedbackBlock T m p) : Prop where
  f_zero : ∀ t, B.f t = 0
  smooth : ∀ r, r < T + m → ∀ j,
    Differentiable ℝ (fun x => B.feat r x j) ∧
      LocallyLipschitz (fderiv ℝ (fun x => B.feat r x j))
  mixed : ∀ s r : Fin T, s ≠ r →
    Integrable (sPartial B.σ (Fin.castAdd m r) (sPartial B.σ (Fin.castAdd m s) (B.Amat s r)))
      (Gauss.γ (T + m))
  prod : ∀ s r : Fin T, s ≠ r →
    Integrable (fun x => B.eps ((r : ℕ) + 1) x * B.σ (Fin.castAdd m s)
      * sPartial B.σ (Fin.castAdd m s) (B.Amat s r) x) (Gauss.γ (T + m))

/-! ### Proof of Theorem G.4 -/

/-! ### Local Lipschitz calculus for real functions -/

section LocLip

variable {α : Type*} [PseudoEMetricSpace α]

theorem locallyLipschitz_pi' {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, PseudoEMetricSpace (β i)] {f : ∀ i, α → β i} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x i => f i x) := by
  intro x
  choose K t ht hK using fun i => hf i x
  refine ⟨∑ i, K i, ⋂ i, t i, Filter.iInter_mem.2 ht, ?_⟩
  intro y hy z hz
  rw [edist_pi_le_iff]
  intro i
  calc edist (f i y) (f i z) ≤ K i * edist y z :=
        hK i (Set.mem_iInter.1 hy i) (Set.mem_iInter.1 hz i)
    _ ≤ ((∑ j, K j : NNReal) : ℝ≥0∞) * edist y z := by
        gcongr
        exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)

theorem LocallyLipschitz.mul' {f g : α → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) := by
  have h : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 * q.2) := contDiff_fst.mul contDiff_snd
  have := h.locallyLipschitz.comp (hf.prodMk hg)
  simpa only [Function.comp_def] using this

theorem LocallyLipschitz.const_mul' {f : α → ℝ} (c : ℝ) (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x => c * f x) :=
  LocallyLipschitz.mul' (LocallyLipschitz.const c) hf

theorem LocallyLipschitz.sub' {f g : α → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x - g x) := by
  have := hf.add (LocallyLipschitz.const_mul' (-1) hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

theorem LocallyLipschitz.finsum' {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) : LocallyLipschitz (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem locallyLipschitz_apply {ι : Type*} [Fintype ι] (i : ι) :
    LocallyLipschitz (fun x : ι → ℝ => x i) :=
  (LipschitzWith.eval i).locallyLipschitz

end LocLip

/-! ### The zero-scale derivative convention -/

theorem coordDeriv_eq_mul_sPartial {N : ℕ} (σ : Fin N → ℝ) (i : Fin N) (F : Gauss.Shock N → ℝ)
    (x : Gauss.Shock N) (hinv : σ i = 0 → ∀ c, F (Function.update x i c) = F x) :
    Gauss.coordDeriv i F x = σ i * sPartial σ i F x := by
  by_cases hσ : σ i = 0
  · have h : (fun t => F (Function.update x i t)) = fun _ => F x := funext (hinv hσ)
    simp [sPartial, hσ, Gauss.coordDeriv, h]
  · simp only [sPartial]
    rw [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]

theorem ridgeKernel_congr {p : ℕ} {Sg Sg' : ℕ → Fin p → ℝ} {z : ℝ} {T m : ℕ}
    (h : ∀ r, r < T + m → Sg r = Sg' r) : ridgeKernel Sg z T m = ridgeKernel Sg' z T m := by
  have h1 : sigTrain Sg T = sigTrain Sg' T := by
    ext τ k; simp [sigTrain, h τ (by omega)]
  have h2 : sigEval Sg T m = sigEval Sg' T m := by
    ext t k; simp [sigEval, h (T + t) (by omega)]
  simp only [ridgeKernel, h1, h2]

namespace RFFeedbackBlock

variable {T m p : ℕ} (B : RFFeedbackBlock T m p)

theorem eIS_eq (x : Gauss.Shock (T + m)) (s : Fin T) :
    (B.smp x).eIS s = B.σ (Fin.castAdd m s) * x (Fin.castAdd m s) := by
  have h : (s : ℕ) + 1 - 1 < T + m := by omega
  have e : (⟨(s : ℕ) + 1 - 1, h⟩ : Fin (T + m)) = Fin.castAdd m s := Fin.ext (by simp)
  show B.eps ((s : ℕ) + 1) x = _
  rw [RFFeedbackBlock.eps, dite_eq_left_of_eq_true (eq_true h), e]

theorem eO_eq (x : Gauss.Shock (T + m)) (t : Fin m) :
    (B.smp x).eO t = B.σ (Fin.natAdd T t) * x (Fin.natAdd T t) := by
  have h : T + (t : ℕ) + 1 - 1 < T + m := by omega
  have e : (⟨T + (t : ℕ) + 1 - 1, h⟩ : Fin (T + m)) = Fin.natAdd T t := Fin.ext (by simp)
  show B.eps (T + (t : ℕ) + 1) x = _
  rw [RFFeedbackBlock.eps, dite_eq_left_of_eq_true (eq_true h), e]

/-- The algebra behind `Ξ = ∑_s ε_s Φ_s`, for any sample. -/
theorem sample_xi_identity (S : Sample T m) :
    2 * ∑ s : Fin T, S.w s * S.fIS s * S.eIS s
      - ∑ s : Fin T, ∑ r : Fin T, (if s ≠ r then S.A s r * S.eIS s * S.eIS r else 0)
      + 2 * (((S.fO - S.fs) ⬝ᵥ (S.K *ᵥ S.eIS)) / (m : ℝ))
    = ∑ s : Fin T, S.eIS s * (2 * S.w s * S.fIS s
        - ∑ r : Fin T, (if r ≠ s then S.A s r * S.eIS r else 0)
        + 2 / (m : ℝ) * (S.Kᵀ *ᵥ (S.fO - S.fs)) s) := by
  have hdot : (S.fO - S.fs) ⬝ᵥ (S.K *ᵥ S.eIS) = ∑ s, S.eIS s * (S.Kᵀ *ᵥ (S.fO - S.fs)) s := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have hX2 : ∑ s : Fin T, ∑ r : Fin T,
      (if s ≠ r then S.A s r * S.eIS s * S.eIS r else 0)
      = ∑ s : Fin T, S.eIS s * ∑ r : Fin T, (if r ≠ s then S.A s r * S.eIS r else 0) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hsr : s = r
    · simp [hsr]
    · simp only [ne_eq, hsr, not_false_eq_true, ite_true, Ne.symm hsr]; ring
  rw [hdot, hX2]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; ring

/-- `Ξ = ∑_s ε_s Φ_s`. -/
theorem xi_eq (x : Gauss.Shock (T + m)) :
    B.xi x = ∑ s : Fin T, (B.smp x).eIS s * B.phi s x := by
  have h := feedbackXi_eq B.exp B.exp.K x
  have e1 : feedbackX1 B.exp B.exp.K x
      = ∑ s : Fin T, (B.smp x).w s * (B.smp x).fIS s * (B.smp x).eIS s := rfl
  have e2 : feedbackX2 B.exp B.exp.K x = ∑ s : Fin T, ∑ r : Fin T,
      (if s ≠ r then (B.smp x).A s r * (B.smp x).eIS s * (B.smp x).eIS r else 0) := rfl
  have e3 : feedbackX3 B.exp B.exp.K x
      = ((B.smp x).fO - (B.smp x).fs) ⬝ᵥ ((B.smp x).K *ᵥ (B.smp x).eIS) / (m : ℝ) := rfl
  rw [RFFeedbackBlock.xi, h, e1, e2, e3, sample_xi_identity]
  rfl

/-- At zero scale the sample does not move with `ζ_t`. -/
theorem smp_update (h : RFFeedbackHyp B) (x : Gauss.Shock (T + m)) (t : Fin (T + m))
    (ht : B.σ t = 0) (c : ℝ) : B.smp (Function.update x t c) = B.smp x := by
  have hK : B.exp.K (Function.update x t c) = B.exp.K x :=
    ridgeKernel_congr fun r hr => h.zero_scale t ht r hr x c
  have he : ∀ k, B.exp.eps k (Function.update x t c) = B.exp.eps k x := by
    intro k
    show B.eps k _ = B.eps k x
    unfold RFFeedbackBlock.eps
    split_ifs with hk
    · by_cases e : (⟨k - 1, hk⟩ : Fin (T + m)) = t
      · rw [e, ht]; simp
      · rw [Function.update_of_ne e]
    · rfl
  have hf : ∀ k, B.exp.f k (Function.update x t c) = B.exp.f k x := fun _ => rfl
  simp only [RFFeedbackBlock.smp, Experiment.sample, hK, he, hf]
  rfl

theorem phi_update (h : RFFeedbackHyp B) (s : Fin T) (x : Gauss.Shock (T + m)) (t : Fin (T + m))
    (ht : B.σ t = 0) (c : ℝ) : B.phi s (Function.update x t c) = B.phi s x := by
  unfold RFFeedbackBlock.phi
  rw [B.smp_update h x t ht c]

theorem xi_update (h : RFFeedbackHyp B) (x : Gauss.Shock (T + m)) (t : Fin (T + m))
    (ht : B.σ t = 0) (c : ℝ) : B.xi (Function.update x t c) = B.xi x := by
  rw [B.xi_eq, B.xi_eq, B.smp_update h x t ht c]
  simp only [B.phi_update h _ x t ht c]

theorem A_apply (S : Sample T m) (s r : Fin T) :
    S.A s r = 1 / (m : ℝ) * ∑ t, S.K t s * S.K t r := by
  simp [Sample.A, Matrix.mul_apply, Matrix.transpose_apply]

theorem K_locLip (h : RFFeedbackHyp B) (i : Fin m) (j : Fin T) :
    LocallyLipschitz (fun x => (B.smp x).K i j) := by
  have hg : LocallyLipschitz (fun x : Gauss.Shock (T + m) =>
      ((fun τ k => B.feat (τ : ℕ) x k : Fin T → Fin p → ℝ),
        (fun t k => B.feat (T + (t : ℕ)) x k : Fin m → Fin p → ℝ))) :=
    LocallyLipschitz.prodMk
      (locallyLipschitz_pi' fun τ : Fin T => locallyLipschitz_pi' fun k =>
        h.lip τ (by omega) k)
      (locallyLipschitz_pi' fun t : Fin m => locallyLipschitz_pi' fun k =>
        h.lip (T + t) (by omega) k)
  have hc : ContDiff ℝ 1 (fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
      rfK B.z (Matrix.of XO.1) (Matrix.of XO.2) i j) :=
    (contDiff_rfK h.z_pos i j).of_le (WithTop.coe_le_coe.mpr le_top)
  have e : (fun x => (B.smp x).K i j)
      = (fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
          rfK B.z (Matrix.of XO.1) (Matrix.of XO.2) i j) ∘
        (fun x : Gauss.Shock (T + m) =>
          ((fun τ k => B.feat (τ : ℕ) x k : Fin T → Fin p → ℝ),
            (fun t k => B.feat (T + (t : ℕ)) x k : Fin m → Fin p → ℝ))) := by
    funext x
    show ridgeKernel (fun t => B.feat t x) B.z T m i j = _
    rw [ridgeKernel_eq_rfK]
    rfl
  rw [e]
  exact hc.locallyLipschitz.comp hg

theorem A_locLip (h : RFFeedbackHyp B) (s r : Fin T) :
    LocallyLipschitz (fun x => (B.smp x).A s r) := by
  have e : (fun x => (B.smp x).A s r)
      = fun x => 1 / (m : ℝ) * ∑ t, (B.smp x).K t s * (B.smp x).K t r :=
    funext fun x => A_apply _ s r
  rw [e]
  exact LocallyLipschitz.const_mul' _ (LocallyLipschitz.finsum' _ fun t _ =>
    LocallyLipschitz.mul' (B.K_locLip h t s) (B.K_locLip h t r))

theorem eIS_locLip (s : Fin T) : LocallyLipschitz (fun x => (B.smp x).eIS s) := by
  have e : (fun x => (B.smp x).eIS s)
      = fun x : Gauss.Shock (T + m) => B.σ (Fin.castAdd m s) * x (Fin.castAdd m s) :=
    funext fun x => B.eIS_eq x s
  rw [e]
  exact LocallyLipschitz.const_mul' _ (locallyLipschitz_apply _)

theorem fIS_eq (x : Gauss.Shock (T + m)) (s : Fin T) : (B.smp x).fIS s = B.f s := rfl

theorem fO_eq (x : Gauss.Shock (T + m)) (t : Fin m) : (B.smp x).fO t = B.f (T + t) := rfl

theorem Kg_apply (S : Sample T m) (s : Fin T) :
    (S.Kᵀ *ᵥ (S.fO - S.fs)) s = ∑ t, S.K t s * (S.fO t - ∑ j, S.K t j * S.fIS j) := by
  simp [Matrix.mulVec, dotProduct, Sample.fs]

theorem Kg_locLip (h : RFFeedbackHyp B) (s : Fin T) :
    LocallyLipschitz (fun x => ((B.smp x).Kᵀ *ᵥ ((B.smp x).fO - (B.smp x).fs)) s) := by
  have e : (fun x => ((B.smp x).Kᵀ *ᵥ ((B.smp x).fO - (B.smp x).fs)) s)
      = fun x => ∑ t, (B.smp x).K t s * (B.f (T + t) - ∑ j, (B.smp x).K t j * B.f j) :=
    funext fun x => by rw [Kg_apply]; rfl
  rw [e]
  exact LocallyLipschitz.finsum' _ fun t _ => LocallyLipschitz.mul' (B.K_locLip h t s)
    (LocallyLipschitz.sub' (LocallyLipschitz.const _) (LocallyLipschitz.finsum' _ fun j _ =>
      LocallyLipschitz.mul' (B.K_locLip h t j) (LocallyLipschitz.const _)))

theorem phi_eq (s : Fin T) : B.phi s = fun x =>
    2 * (B.smp x).A s s * B.f s
      - ∑ r : Fin T, (if r ≠ s then (B.smp x).A s r * (B.smp x).eIS r else 0)
      + 2 / (m : ℝ) * (((B.smp x).K)ᵀ *ᵥ ((B.smp x).fO - (B.smp x).fs)) s := rfl

theorem phi_locLip (h : RFFeedbackHyp B) (s : Fin T) : LocallyLipschitz (B.phi s) := by
  rw [phi_eq]
  refine LocallyLipschitz.add (LocallyLipschitz.sub' ?_ (LocallyLipschitz.finsum' _ fun r _ => ?_))
    (LocallyLipschitz.const_mul' _ (B.Kg_locLip h s))
  · exact LocallyLipschitz.mul' (LocallyLipschitz.const_mul' 2 (B.A_locLip h s s))
      (LocallyLipschitz.const _)
  · by_cases hrs : r ≠ s
    · have e : (fun x => if r ≠ s then (B.smp x).A s r * (B.smp x).eIS r else 0)
          = fun x => (B.smp x).A s r * (B.smp x).eIS r := funext fun x => by simp [hrs]
      rw [e]
      exact LocallyLipschitz.mul' (B.A_locLip h s r) (B.eIS_locLip r)
    · have e : (fun x => if r ≠ s then (B.smp x).A s r * (B.smp x).eIS r else 0)
          = fun _ => (0 : ℝ) := funext fun x => by simp [hrs]
      rw [e]
      exact LocallyLipschitz.const _

theorem xi_locLip (h : RFFeedbackHyp B) : LocallyLipschitz B.xi := by
  have e : B.xi = fun x => ∑ s : Fin T, (B.smp x).eIS s * B.phi s x := funext B.xi_eq
  rw [e]
  exact LocallyLipschitz.finsum' _ fun s _ =>
    LocallyLipschitz.mul' (B.eIS_locLip s) (B.phi_locLip h s)

end RFFeedbackBlock

theorem memLp_coord {N : ℕ} (i : Fin N) :
    MemLp (fun x : Gauss.Shock N => x i) 2 (Gauss.γ N) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
  exact h

theorem integrable_coord_mul {N : ℕ} (i : Fin N) {F : Gauss.Shock N → ℝ}
    (hF : MemLp F 2 (Gauss.γ N)) : Integrable (fun x => x i * F x) (Gauss.γ N) :=
  (memLp_coord i).integrable_mul hF

namespace RFFeedbackBlock

variable {T m p : ℕ} (B : RFFeedbackBlock T m p)

/-- For `Φ_s`: `∂/∂ζ_t Φ_s = σ_t ∂_t Φ_s`. -/
theorem coordDeriv_phi (h : RFFeedbackHyp B) (s : Fin T) (t : Fin (T + m)) (x) :
    Gauss.coordDeriv t (B.phi s) x = B.σ t * sPartial B.σ t (B.phi s) x :=
  coordDeriv_eq_mul_sPartial _ _ _ _ fun ht c => B.phi_update h s x t ht c

theorem coordDeriv_xi (h : RFFeedbackHyp B) (t : Fin (T + m)) (x) :
    Gauss.coordDeriv t B.xi x = B.σ t * sPartial B.σ t B.xi x :=
  coordDeriv_eq_mul_sPartial _ _ _ _ fun ht c => B.xi_update h x t ht c

/-- One Stein step for each training shock. -/
theorem integral_eIS_phi (h : RFFeedbackHyp B) (s : Fin T) :
    ∫ x, (B.smp x).eIS s * B.phi s x ∂Gauss.γ (T + m)
      = B.σ (Fin.castAdd m s) ^ 2
        * ∫ x, sPartial B.σ (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m) := by
  set i := Fin.castAdd m s
  have e : (fun x => (B.smp x).eIS s * B.phi s x) = fun x => B.σ i * (x i * B.phi s x) :=
    funext fun x => by rw [B.eIS_eq]; ring
  have hd : Integrable (Gauss.coordDeriv i (B.phi s)) (Gauss.γ (T + m)) := by
    have : Gauss.coordDeriv i (B.phi s) = fun x => B.σ i * sPartial B.σ i (B.phi s) x :=
      funext (B.coordDeriv_phi h s i)
    rw [this]
    exact ((h.dphi_L2 i s).integrable one_le_two).const_mul _
  rw [e, integral_const_mul,
    Gauss.gaussian_coord_ibp i _ (B.phi_locLip h s) (integrable_coord_mul i (h.phi_L2 s)) hd]
  simp only [B.coordDeriv_phi h s i]
  rw [integral_const_mul]
  ring

theorem integrable_eIS_phi (h : RFFeedbackHyp B) (s : Fin T) :
    Integrable (fun x => (B.smp x).eIS s * B.phi s x) (Gauss.γ (T + m)) := by
  have e : (fun x => (B.smp x).eIS s * B.phi s x)
      = fun x => B.σ (Fin.castAdd m s) * (x (Fin.castAdd m s) * B.phi s x) :=
    funext fun x => by rw [B.eIS_eq]; ring
  rw [e]
  exact (integrable_coord_mul _ (h.phi_L2 s)).const_mul _

/-- (G.8). -/
theorem rf_mean (h : RFFeedbackHyp B) :
    (∫ x, B.xi x ∂Gauss.γ (T + m)) =
      ∑ s : Fin T, B.σ (Fin.castAdd m s) ^ 2 *
        ∫ x, sPartial B.σ (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m) := by
  simp only [B.xi_eq]
  rw [integral_finsetSum _ fun s _ => B.integrable_eIS_phi h s]
  exact Finset.sum_congr rfl fun s _ => B.integral_eIS_phi h s

/-- (G.9). -/
theorem rf_var (h : RFFeedbackHyp B) :
    variance B.xi (Gauss.γ (T + m)) ≤
      ∑ t : Fin (T + m), B.σ t ^ 2 *
        ∫ x, (sPartial B.σ t B.xi x) ^ 2 ∂Gauss.γ (T + m) := by
  have hd : ∀ t, Gauss.coordDeriv t B.xi = fun x => B.σ t * sPartial B.σ t B.xi x :=
    fun t => funext (B.coordDeriv_xi h t)
  have hP := Gauss.gaussian_poincare B.xi (B.xi_locLip h) h.xi_L2
    (fun t => by rw [hd t]; exact (h.dxi_L2 t).const_mul _)
  refine hP.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hd t, ← integral_const_mul]
  congr 1; funext x; ring

end RFFeedbackBlock


/-! ### The null identity (G.10) -/

theorem hasDerivAt_coordDeriv {N : ℕ} {f : Gauss.Shock N → ℝ} (hf : Differentiable ℝ f)
    (x : Gauss.Shock N) (i : Fin N) :
    HasDerivAt (fun t => f (Function.update x i t)) (Gauss.coordDeriv i f x) (x i) :=
  ((hf _).hasFDerivAt.comp_hasDerivAt (x i)
    (hasDerivAt_update x i (x i))).differentiableAt.hasDerivAt

theorem coordDeriv_locLip {N : ℕ} {f : Gauss.Shock N → ℝ} (hf : Differentiable ℝ f)
    (hd : LocallyLipschitz (fderiv ℝ f)) (i : Fin N) :
    LocallyLipschitz (Gauss.coordDeriv i f) := by
  have e : Gauss.coordDeriv i f = fun x => fderiv ℝ f x (Pi.single i 1) :=
    funext fun x => by rw [Gauss.coordDeriv_eq_lineDeriv, (hf x).lineDeriv_eq_fderiv]
  rw [e]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).lipschitzWith.locallyLipschitz.comp hd

theorem coordDeriv_const_mul {N : ℕ} (c : ℝ) (F : Gauss.Shock N → ℝ) (i : Fin N)
    (x : Gauss.Shock N) :
    Gauss.coordDeriv i (fun y => c * F y) x = c * Gauss.coordDeriv i F x := by
  simp only [Gauss.coordDeriv]
  exact deriv_const_mul_field c

namespace RFFeedbackBlock

variable {T m p : ℕ} (B : RFFeedbackBlock T m p)

/-- The training and evaluation feature matrices as one point of a finite-dimensional space. -/
def featPair (x : Gauss.Shock (T + m)) : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) :=
  ((fun τ k => B.feat (τ : ℕ) x k), (fun t k => B.feat (T + (t : ℕ)) x k))

/-- `A_{sr}` as a smooth function of the feature matrices. -/
def Phi (s r : Fin T) (XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ)) : ℝ :=
  1 / (m : ℝ) * ∑ t : Fin m, rfK B.z (Matrix.of XO.1) (Matrix.of XO.2) t s
    * rfK B.z (Matrix.of XO.1) (Matrix.of XO.2) t r

/-- The coordinate derivatives of the feature matrices. -/
def vs (i : Fin (T + m)) (x : Gauss.Shock (T + m)) :
    (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) :=
  ((fun τ k => Gauss.coordDeriv i (fun y => B.feat (τ : ℕ) y k) x),
    (fun t k => Gauss.coordDeriv i (fun y => B.feat (T + (t : ℕ)) y k) x))

theorem K_eq (x : Gauss.Shock (T + m)) (i : Fin m) (j : Fin T) :
    (B.smp x).K i j = rfK B.z (Matrix.of (B.featPair x).1) (Matrix.of (B.featPair x).2) i j := by
  show ridgeKernel (fun t => B.feat t x) B.z T m i j = _
  rw [ridgeKernel_eq_rfK]
  rfl

theorem A_eq (x : Gauss.Shock (T + m)) (s r : Fin T) : B.Amat s r x = B.Phi s r (B.featPair x) := by
  unfold RFFeedbackBlock.Amat
  rw [A_apply]
  simp only [B.K_eq]
  rfl

theorem Phi_contDiff (hz : 0 < B.z) (s r : Fin T) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B.Phi s r) :=
  contDiff_const.mul (ContDiff.sum fun t _ =>
    (contDiff_rfK hz t s).mul (contDiff_rfK hz t r))

theorem featPair_locLip (h : RFFeedbackHyp B) : LocallyLipschitz B.featPair :=
  LocallyLipschitz.prodMk
    (locallyLipschitz_pi' fun τ : Fin T => locallyLipschitz_pi' fun k =>
      h.lip τ (by omega) k)
    (locallyLipschitz_pi' fun t : Fin m => locallyLipschitz_pi' fun k =>
      h.lip (T + t) (by omega) k)

theorem vs_locLip (hn : RFFeedbackNull B) (i : Fin (T + m)) : LocallyLipschitz (B.vs i) :=
  LocallyLipschitz.prodMk
    (locallyLipschitz_pi' fun τ : Fin T => locallyLipschitz_pi' fun k =>
      coordDeriv_locLip (hn.smooth τ (by omega) k).1 (hn.smooth τ (by omega) k).2 i)
    (locallyLipschitz_pi' fun t : Fin m => locallyLipschitz_pi' fun k =>
      coordDeriv_locLip (hn.smooth (T + t) (by omega) k).1 (hn.smooth (T + t) (by omega) k).2 i)

theorem hasDerivAt_featPair (hn : RFFeedbackNull B) (x : Gauss.Shock (T + m))
    (i : Fin (T + m)) :
    HasDerivAt (fun t => B.featPair (Function.update x i t)) (B.vs i x) (x i) := by
  refine HasDerivAt.prodMk ?_ ?_
  · rw [hasDerivAt_pi]; intro τ; rw [hasDerivAt_pi]; intro k
    exact hasDerivAt_coordDeriv (hn.smooth τ (by omega) k).1 x i
  · rw [hasDerivAt_pi]; intro t; rw [hasDerivAt_pi]; intro k
    exact hasDerivAt_coordDeriv (hn.smooth (T + t) (by omega) k).1 x i

theorem hasDerivAt_A (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) (s r : Fin T)
    (x : Gauss.Shock (T + m)) (i : Fin (T + m)) :
    HasDerivAt (fun t => B.Amat s r (Function.update x i t))
      (fderiv ℝ (B.Phi s r) (B.featPair x) (B.vs i x)) (x i) := by
  have hΦ : HasFDerivAt (B.Phi s r) (fderiv ℝ (B.Phi s r) (B.featPair x))
      (B.featPair (Function.update x i (x i))) := by
    rw [Function.update_eq_self]
    exact ((B.Phi_contDiff h.z_pos s r).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e : (fun t => B.Amat s r (Function.update x i t))
      = B.Phi s r ∘ fun t => B.featPair (Function.update x i t) :=
    funext fun t => B.A_eq _ s r
  rw [e]
  exact hΦ.comp_hasDerivAt (x i) (B.hasDerivAt_featPair hn x i)

theorem coordDeriv_A (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) (s r : Fin T)
    (i : Fin (T + m)) :
    Gauss.coordDeriv i (B.Amat s r)
      = fun x => fderiv ℝ (B.Phi s r) (B.featPair x) (B.vs i x) :=
  funext fun x => (B.hasDerivAt_A h hn s r x i).deriv

theorem dA_locLip (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) (s r : Fin T)
    (i : Fin (T + m)) : LocallyLipschitz (Gauss.coordDeriv i (B.Amat s r)) := by
  rw [B.coordDeriv_A h hn s r i]
  have happ : LocallyLipschitz (fun q : (((Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ)) →L[ℝ] ℝ)
      × ((Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ)) => q.1 q.2) :=
    (isBoundedBilinearMap_apply.contDiff (n := 1)).locallyLipschitz
  have h1 : LocallyLipschitz (fun x => fderiv ℝ (B.Phi s r) (B.featPair x)) :=
    (((B.Phi_contDiff h.z_pos s r).fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).locallyLipschitz).comp (B.featPair_locLip h)
  exact happ.comp (h1.prodMk (B.vs_locLip hn i))

theorem phi_null (hn : RFFeedbackNull B) (s : Fin T) (x : Gauss.Shock (T + m)) :
    B.phi s x = -∑ r : Fin T, (if r ≠ s then B.Amat s r x * (B.smp x).eIS r else 0) := by
  have h1 : (B.smp x).fIS = 0 := funext fun s => hn.f_zero s
  have h2 : (B.smp x).fO = 0 := funext fun t => hn.f_zero _
  rw [phi_eq]
  simp only [hn.f_zero, Sample.fs, h1, h2, Matrix.mulVec_zero, sub_zero, mul_zero, zero_sub,
    Pi.zero_apply, add_zero]
  rfl

/-- The derivative of `Φ_s` in its own shock under the null. -/
theorem coordDeriv_phi_null (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) (s : Fin T)
    (x : Gauss.Shock (T + m)) :
    Gauss.coordDeriv (Fin.castAdd m s) (B.phi s) x
      = -∑ r : Fin T, (if r ≠ s then
          Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r else 0) := by
  set i := Fin.castAdd m s
  have e : (fun t => B.phi s (Function.update x i t))
      = fun t => -∑ r : Fin T, (if r ≠ s then
          B.Amat s r (Function.update x i t) * (B.smp x).eIS r else 0) := by
    funext t
    rw [B.phi_null hn]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrs : r ≠ s
    · have hne : Fin.castAdd m r ≠ i := fun he => hrs (Fin.castAdd_inj.1 he)
      simp only [hrs, ne_eq, not_false_eq_true, ite_true, B.eIS_eq,
        Function.update_of_ne hne]
    · simp only [hrs, ite_false]
  have hd : HasDerivAt (fun t => B.phi s (Function.update x i t))
      (-∑ r : Fin T, (if r ≠ s then
          Gauss.coordDeriv i (B.Amat s r) x * (B.smp x).eIS r else 0)) (x i) := by
    rw [e]
    refine HasDerivAt.neg (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun r t => if r ≠ s then B.Amat s r (Function.update x i t) * (B.smp x).eIS r else 0)
      (A' := fun r => if r ≠ s then
        Gauss.coordDeriv i (B.Amat s r) x * (B.smp x).eIS r else 0) fun r _ => ?_)
    by_cases hrs : r ≠ s
    · simp only [hrs, ne_eq, not_false_eq_true, ite_true]
      rw [B.coordDeriv_A h hn s r i]
      exact (B.hasDerivAt_A h hn s r x i).mul_const _
    · simp only [hrs, ite_false]
      exact hasDerivAt_const _ _
  exact hd.deriv

end RFFeedbackBlock


namespace RFFeedbackBlock

variable {T m p : ℕ} (B : RFFeedbackBlock T m p)

theorem eps_succ_eq (x : Gauss.Shock (T + m)) (r : Fin T) :
    B.eps ((r : ℕ) + 1) x = (B.smp x).eIS r := rfl

/-- The product `ε_r ∂/∂ζ_s A_{sr}` is integrable for `σ_s ≠ 0`: it equals `ε_r σ_s ∂_s A_{sr}`,
which is integrable by a hypothesis of (G.10). -/
theorem integrable_dA_eIS (hn : RFFeedbackNull B) (s r : Fin T) (hrs : r ≠ s)
    (hσs : B.σ (Fin.castAdd m s) ≠ 0) :
    Integrable (fun x => Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r)
      (Gauss.γ (T + m)) := by
  have e : (fun x => Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r)
      = fun x => B.eps ((r : ℕ) + 1) x * B.σ (Fin.castAdd m s)
        * sPartial B.σ (Fin.castAdd m s) (B.Amat s r) x := by
    funext x
    rw [B.eps_succ_eq]
    simp only [sPartial]
    field_simp
  rw [e]
  exact hn.prod s r (Ne.symm hrs)

/-- The second Stein step for one ordered pair `r ≠ s`. -/
theorem integral_dA_eIS (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) (s r : Fin T)
    (hrs : r ≠ s) (hσs : B.σ (Fin.castAdd m s) ≠ 0) :
    ∫ x, Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r ∂Gauss.γ (T + m)
      = B.σ (Fin.castAdd m r) ^ 2 * B.σ (Fin.castAdd m s) *
        ∫ x, sPartial B.σ (Fin.castAdd m r) (sPartial B.σ (Fin.castAdd m s) (B.Amat s r)) x
          ∂Gauss.γ (T + m) := by
  by_cases hσr : B.σ (Fin.castAdd m r) = 0
  · simp [B.eIS_eq, hσr]
  have e1 : (fun x => Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r)
      = fun x => B.σ (Fin.castAdd m r)
        * (x (Fin.castAdd m r) * Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x) :=
    funext fun x => by rw [B.eIS_eq]; ring
  have hprod : Integrable (fun x => x (Fin.castAdd m r)
      * Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x) (Gauss.γ (T + m)) := by
    have e : (fun x => x (Fin.castAdd m r) * Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x)
        = fun x => (B.σ (Fin.castAdd m r))⁻¹
          * (Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r) :=
      funext fun x => by rw [B.eIS_eq]; field_simp
    rw [e]
    exact (B.integrable_dA_eIS hn s r hrs hσs).const_mul _
  have hin : sPartial B.σ (Fin.castAdd m s) (B.Amat s r)
      = fun y => (B.σ (Fin.castAdd m s))⁻¹ * Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) y :=
    rfl
  have e2 : Gauss.coordDeriv (Fin.castAdd m r) (Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r))
      = fun x => B.σ (Fin.castAdd m r) * B.σ (Fin.castAdd m s)
        * sPartial B.σ (Fin.castAdd m r) (sPartial B.σ (Fin.castAdd m s) (B.Amat s r)) x := by
    funext x
    rw [sPartial, hin, coordDeriv_const_mul]
    field_simp
  have hd : Integrable (Gauss.coordDeriv (Fin.castAdd m r)
      (Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r))) (Gauss.γ (T + m)) := by
    rw [e2]
    exact (hn.mixed s r (Ne.symm hrs)).const_mul _
  rw [e1, integral_const_mul, Gauss.gaussian_coord_ibp (Fin.castAdd m r) _
    (B.dA_locLip h hn s r (Fin.castAdd m s)) hprod hd, e2, integral_const_mul]
  ring

/-- One summand of (G.10). -/
theorem null_term (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) (s : Fin T) :
    B.σ (Fin.castAdd m s) ^ 2 *
        ∫ x, sPartial B.σ (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m)
      = -∑ r : Fin T, if s ≠ r then
          B.σ (Fin.castAdd m s) ^ 2 * B.σ (Fin.castAdd m r) ^ 2 *
            ∫ x, sPartial B.σ (Fin.castAdd m r)
              (sPartial B.σ (Fin.castAdd m s) (B.Amat s r)) x ∂Gauss.γ (T + m)
        else 0 := by
  by_cases hσs : B.σ (Fin.castAdd m s) = 0
  · simp [hσs]
  have e1 : B.σ (Fin.castAdd m s) ^ 2
        * ∫ x, sPartial B.σ (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m)
      = B.σ (Fin.castAdd m s)
        * ∫ x, Gauss.coordDeriv (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (B.coordDeriv_phi h s (Fin.castAdd m s))),
      integral_const_mul]
    ring
  have e2 : (∫ x, Gauss.coordDeriv (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m))
      = ∫ x, -∑ r : Fin T, (if r ≠ s then Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x
          * (B.smp x).eIS r else 0) ∂Gauss.γ (T + m) :=
    integral_congr_ae (Filter.Eventually.of_forall (B.coordDeriv_phi_null h hn s))
  have hint : ∀ r ∈ Finset.univ, Integrable (fun x => if r ≠ s then
      Gauss.coordDeriv (Fin.castAdd m s) (B.Amat s r) x * (B.smp x).eIS r else 0)
      (Gauss.γ (T + m)) := by
    intro r _
    by_cases hrs : r ≠ s
    · simp only [hrs, ne_eq, not_false_eq_true, ite_true]
      exact B.integrable_dA_eIS hn s r hrs hσs
    · simp only [hrs, ite_false]
      exact integrable_zero _ _ _
  rw [e1, e2, integral_neg, integral_finsetSum _ hint, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hrs : r ≠ s
  · simp only [hrs, ne_eq, not_false_eq_true, ite_true, Ne.symm hrs]
    rw [B.integral_dA_eIS h hn s r hrs hσs]
    ring
  · have hrs' : r = s := not_not.1 hrs
    subst hrs'
    simp

/-- (G.10). -/
theorem rf_null (h : RFFeedbackHyp B) (hn : RFFeedbackNull B) :
    (∫ x, B.xi x ∂Gauss.γ (T + m)) =
      -∑ s : Fin T, ∑ r : Fin T,
        if s ≠ r then
          B.σ (Fin.castAdd m s) ^ 2 * B.σ (Fin.castAdd m r) ^ 2 *
            ∫ x, sPartial B.σ (Fin.castAdd m r)
              (sPartial B.σ (Fin.castAdd m s) (B.Amat s r)) x ∂Gauss.γ (T + m)
        else 0 := by
  rw [B.rf_mean h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => B.null_term h hn s

end RFFeedbackBlock

/-- **Theorem G.4**, (G.8)–(G.10), at a fixed exogenous state: the conditional expectations and
variances given `𝓗_Z` are the Gaussian integrals over `ζ`, which are versions of the
conditional expectations because `ζ` is independent of `𝓗_Z`. With `ε_t = σ_t ζ_t`,
`ζ ∼ N(0, I_{T+m})`:
* (G.8) `E[Ξ | 𝓗_Z] = ∑_s σ_s² E[∂_s Φ_s | 𝓗_Z]`;
* (G.9) `Var(Ξ | 𝓗_Z) ≤ ∑_{t ≤ T+m} σ_t² E[(∂_t Ξ)² | 𝓗_Z]`;
* (G.10) under `RFFeedbackNull`,
  `E[Ξ | 𝓗_Z] = −∑_{s ≠ r} σ_s² σ_r² E[∂_r∂_s A_{sr} | 𝓗_Z]` (ordered pairs).
The differential (G.11) is `paper_eq_rf_dK` (module `RFCoupling`). The paper's description of
the signals as determined by exogenous variables and `ε_1, …, ε_t` is not used by the proof and
is not assumed; only its consequence that the signals are constant in `ζ_t` when `σ_t = 0` is
(`RFFeedbackHyp.zero_scale`). -/
theorem paper_thm_rf_feedback {T m p : ℕ} (B : RFFeedbackBlock T m p)
    (h : RFFeedbackHyp B) :
    (∫ x, B.xi x ∂Gauss.γ (T + m)) =
        ∑ s : Fin T, B.σ (Fin.castAdd m s) ^ 2 *
          ∫ x, sPartial B.σ (Fin.castAdd m s) (B.phi s) x ∂Gauss.γ (T + m) ∧
    variance B.xi (Gauss.γ (T + m)) ≤
        ∑ t : Fin (T + m), B.σ t ^ 2 *
          ∫ x, (sPartial B.σ t B.xi x) ^ 2 ∂Gauss.γ (T + m) ∧
    (RFFeedbackNull B →
      (∫ x, B.xi x ∂Gauss.γ (T + m)) =
        -∑ s : Fin T, ∑ r : Fin T,
          if s ≠ r then
            B.σ (Fin.castAdd m s) ^ 2 * B.σ (Fin.castAdd m r) ^ 2 *
              ∫ x, sPartial B.σ (Fin.castAdd m r)
                (sPartial B.σ (Fin.castAdd m s) (B.Amat s r)) x ∂Gauss.γ (T + m)
          else 0) :=
  ⟨B.rf_mean h, B.rf_var h, fun hn => B.rf_null h hn⟩

/-! ## Theorem G.5 and Theorem I.1(c): the design -/

/-- Index set of the base vector `W_n` (setup of Theorem G.5): seven scalar coordinates
`inl 0, …, inl 6 = E_OOS[f²], σ_V², E_OOS[f f̂^s], Q₀, 𝖭₂, 𝖭₃, 𝖭₄` and three per grid position
`inr (0, u), inr (1, u), inr (2, u) = 𝓑̂(u), 𝓛̂(u), 𝖭₁(u)`. -/
abbrev WIndex (ι : Type) := Fin 7 ⊕ (Fin 3 × ι)
abbrev WSpace (ι : Type) := WIndex ι → ℝ

/-- The random-feature design of Appendix G, experiment `n` of the array. Grid positions
`u : ι` (a fixed finite type: the grid of bounded cardinality, padded as in the proof of
Theorem G.5) carry the penalties `pen n u`; `z` is the reporting position. `zeta n t` is `ζ_t`
(`t ≥ 1`), `zeta' n` the independent copy `ζ'` of `(ζ_1, …, ζ_{T+m})`, `feat n t ω υ` the
features `h_t(υ)` of the row with forecast origin `t` at the exogenous state `ω` (the features
of experiment `n` have dimension `p n`), `σ n` the deterministic scale of the innovations
`ε_t = σ_n ζ_t` of experiment `n`, `f n t = f_t`, `H n = 𝓗_Z`. -/
structure RFCltDesign (Ω : Type) (ι : Type) where
  T : ℕ → ℕ
  m : ℕ → ℕ
  p : ℕ → ℕ
  H : ℕ → MeasurableSpace Ω
  σ : ℕ → ℝ
  f : ℕ → ℕ → Ω → ℝ
  zeta : ℕ → ℕ → Ω → ℝ
  zeta' : (n : ℕ) → Ω → Gauss.Shock (T n + m n)
  feat : (n : ℕ) → ℕ → Ω → Gauss.Shock (T n + m n) → Fin (p n) → ℝ
  pen : ℕ → ι → Ω → ℝ
  z : ι

namespace RFCltDesign

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] (R : RFCltDesign Ω ι)

/-- `N = T + T_OOS`, the number of shocks. -/
abbrev N (n : ℕ) : ℕ := R.T n + R.m n

/-- The label shocks `(ζ_1, …, ζ_{T+m})` (zero-based coordinates). -/
def zv (n : ℕ) (ω : Ω) : Gauss.Shock (R.N n) := fun i => R.zeta n ((i : ℕ) + 1) ω

/-- Ridge weights `K_u(υ) = X_O Q X'/T` at grid position `u`, feature argument `υ`. -/
def Kat (n : ℕ) (u : ι) (ω : Ω) (v : Gauss.Shock (R.N n)) : Matrix (Fin (R.m n)) (Fin (R.T n)) ℝ :=
  ridgeKernel (fun t => R.feat n t ω v) (R.pen n u ω) (R.T n) (R.m n)

/-- The sample with labels driven by `x` and features by `υ`, at grid position `u`:
`y_IS = f + σ x_{1:T}`, `y_OOS = f_O + σ x_{T+1:T+m}`, weights `K_u(υ)`. -/
def sampleAt (n : ℕ) (u : ι) (ω : Ω) (x v : Gauss.Shock (R.N n)) : Sample (R.T n) (R.m n) where
  K := R.Kat n u ω v
  fIS s := R.f n s ω
  eIS s := R.σ n * x (Fin.castAdd (R.m n) s)
  fO t := R.f n (R.T n + t) ω
  eO t := R.σ n * x (Fin.natAdd (R.T n) t)

/-- The base vector `W_n(x, υ)` of Theorem G.5, labels driven by `x`, features by `υ`; `θ = σ²`,
`MSE(0) = E_OOS[f²] + θ`, `\widehat{MSE}(u) = 𝓑̂(u) + θ(1 + 𝓛̂(u))`, `g = f_O − K f`,
`r = y_OOS − K y_IS`, quantities without `u` at the reporting penalty `z`. -/
def W (n : ℕ) (ω : Ω) (q : Gauss.ShockPair (R.N n)) : WSpace ι :=
  let θ : ℝ := R.σ n ^ 2
  let mR : ℝ := R.m n
  let TR : ℝ := R.T n
  let S : ι → Sample (R.T n) (R.m n) := fun u => R.sampleAt n u ω q.1 q.2
  let K := (S R.z).K
  let Q0 : ℝ := TR / mR ^ 2 * (eucSq (Kᵀ *ᵥ ((S R.z).fO - (S R.z).fs))
    + θ * (Kᵀ * (1 + K * Kᵀ) * K).trace)
  Sum.elim
    ![(S R.z).a,
      2 * TR / mR ^ 2 * (Kᵀ * K * (Kᵀ * K)).trace,
      avgO (fun t => (S R.z).fO t * (S R.z).fs t),
      Q0,
      Real.sqrt mR * ((S R.z).D - ((S R.z).a + θ)),
      ((S R.z).yO ⬝ᵥ (K *ᵥ (S R.z).yIS) - (S R.z).fO ⬝ᵥ (K *ᵥ (S R.z).fIS)) / Real.sqrt mR,
      Real.sqrt mR * (TR / mR ^ 2 * eucSq (Kᵀ *ᵥ ((S R.z).yO - (S R.z).fhat)) - Q0)]
    (fun ju => ![(S ju.2).Bhat, (S ju.2).Lhat,
      Real.sqrt mR * ((S ju.2).mse - ((S ju.2).Bhat + θ * (1 + (S ju.2).Lhat)))] ju.1)

/-- The decoupled base vector `W⁰ = W_n(ζ, ζ')`. -/
def W0 (n : ℕ) (ω : Ω) : WSpace ι := R.W n ω (R.zv n ω, R.zeta' n ω)

/-- The actual base vector `W¹ = W_n(ζ, ζ)`. -/
def W1 (n : ℕ) (ω : Ω) : WSpace ι := R.W n ω (R.zv n ω, R.zv n ω)

section Coupling
variable [Fintype ι]

/-- `𝖲⁽¹⁾_a = ∑_t ∂^υ_t ∂^ζ_t W_a`. -/
def S1 (n : ℕ) (ω : Ω) (a : WIndex ι) (q : Gauss.ShockPair (R.N n)) : ℝ :=
  ∑ t, Gauss.mixedPartial t (fun q' => R.W n ω q' a) q

/-- `𝖲⁽²⁾_{ab} = ∑_t ∂^ζ_t W_a ∂^υ_t W_b`. -/
def S2 (n : ℕ) (ω : Ω) (a b : WIndex ι) (q : Gauss.ShockPair (R.N n)) : ℝ :=
  ∑ t, Gauss.dx t (fun q' => R.W n ω q' a) q * Gauss.dv t (fun q' => R.W n ω q' b) q

/-- Euclidean norm of `𝖲⁽¹⁾` and Frobenius norm of `𝖲⁽²⁾`. -/
def S1norm (n : ℕ) (ω : Ω) (q : Gauss.ShockPair (R.N n)) : ℝ :=
  Real.sqrt (∑ a, R.S1 n ω a q ^ 2)

def S2norm (n : ℕ) (ω : Ω) (q : Gauss.ShockPair (R.N n)) : ℝ :=
  Real.sqrt (∑ a, ∑ b, R.S2 n ω a b q ^ 2)

/-- `𝒞₁ = sup_{0 ≤ ρ < 1} E[‖𝖲⁽¹⁾(ζ, υ^ρ)‖ | 𝓗_Z]`, `υ^ρ = ρζ + √(1−ρ²)ζ'`, with the
conditional expectation as the canonical Gaussian fiber integral (as in the paper),
`ℝ≥0∞`-valued (no integrability or boundedness is presupposed). -/
def C1 (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ ρ : Ico (0 : ℝ) 1, ∫⁻ q, ENNReal.ofReal (R.S1norm n ω (q.1, Gauss.interp ρ.1 q.1 q.2))
    ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))

/-- `𝒞₂ = sup_{0 ≤ ρ < 1} E[‖𝖲⁽²⁾(ζ, υ^ρ)‖_F | 𝓗_Z]`, as `C1`. -/
def C2 (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ ρ : Ico (0 : ℝ) 1, ∫⁻ q, ENNReal.ofReal (R.S2norm n ω (q.1, Gauss.interp ρ.1 q.1 q.2))
    ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))

end Coupling

/-- `ε_t = σ ζ_t`. -/
def epsAt (n t : ℕ) (ω : Ω) : ℝ := R.σ n * R.zeta n t ω

/-- The **decoupled** experiment: labels `f + σζ`, features driven by `ζ'`, exogenous field
`𝓗_Z ∨ σ(ζ')` (Assumption 10(iii)), reporting weights `K_z(ζ')`. -/
def E0 (n : ℕ) : Experiment Ω where
  T := R.T n
  m := R.m n
  H := R.H n ⊔ MeasurableSpace.comap (R.zeta' n) inferInstance
  f := R.f n
  eps := R.epsAt n
  sig2 _ _ := R.σ n ^ 2
  K ω := R.Kat n R.z ω (R.zeta' n ω)

/-- Decoupled grid weights `K_u(ζ')`. -/
def Kg0 (n : ℕ) (u : ι) (ω : Ω) : Matrix (Fin (R.m n)) (Fin (R.T n)) ℝ :=
  R.Kat n u ω (R.zeta' n ω)

/-- Actual grid weights `K_u(ζ)`. -/
def Kg1 (n : ℕ) (u : ι) (ω : Ω) : Matrix (Fin (R.m n)) (Fin (R.T n)) ℝ :=
  R.Kat n u ω (R.zv n ω)

/-- The **actual** experiment: the same labels, weights `K_z(ζ)`. (Never assert `AssHomosk`
for it with the field of `E0`: its weights depend on the label shocks.) -/
def E1 (n : ℕ) : Experiment Ω := (R.E0 n).withK (R.Kg1 n R.z)

/-- `√T_OOS (R̃²_* − R̂²_LB)` of the actual forecast, `R̃²_* = 1 − σ²/MSE(0)` (37),
`R̂²_LB = (R²_OOS + 𝓛̂)/(1 + 𝓛̂)` (I.1). -/
def num (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (R.m n : ℝ) * ((R.E1 n).Rtilde2 (R.σ n ^ 2) ω - ((R.E1 n).sample ω).RLB)

/-- The pivotal estimator `σ̂_{R²}` of (I.41) of the actual forecast on the
actual grid. -/
def hat (n : ℕ) (ω : Ω) : ℝ := (R.E1 n).sigHat (R.Kg1 n) ω

/-- The confidence conclusion (I.3), as in case (a): for `0 < γ ≤ 1/2`
and `Φ(z_{1−γ}) = 1 − γ`, `liminf P(R̂²_LB − z_{1−γ} σ̂_{R²}/√T_OOS ≤ R̃²_*) ≥ 1 − γ`. -/
def Confidence (P : Measure Ω) : Prop :=
  ∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
    ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
        ((R.E1 n).sample ω).RLB - zq * R.hat n ω / Real.sqrt (R.m n : ℝ)
          ≤ (R.E1 n).Rtilde2 (R.σ n ^ 2) ω}) atTop

/-- The design restricted to a sub-grid `e : ι' → ι` with reporting position `z'`. -/
def restrict {ι' : Type} (e : ι' → ι) (z' : ι') : RFCltDesign Ω ι' :=
  { R with pen := fun n u => R.pen n (e u), z := z' }

/-- The **normalized** design: labels and means
divided by `σ_n`, scale `1`; shocks, features, penalties and hence all weights unchanged. -/
def std : RFCltDesign Ω ι :=
  { R with σ := fun _ => 1, f := fun n t ω => R.f n t ω / R.σ n }

end RFCltDesign

/-- **Assumption 10**, for the design `R`:
* (i) `ε_t = σ_n ζ_t`, `(ζ_1, …, ζ_{T+m})` and the copy `ζ'` jointly `N(0, I) ⊗ N(0, I)` and
  independent of `𝓗_Z` (stated for the shocks of each experiment, which may depend on `n`);
  `σ_n` deterministic, `0 < σ_min ≤ σ_n ≤ σ_max`; `f_t`, the penalties (the grid and `z`) and
  the feature maps `h_t` are `𝓗_Z`-measurable; the penalties are a.s. positive (the paper's grid
  lies in `[z₀, ∞)` with `z₀ > 0`, Appendix I.4); `T_OOS/T` bounded away from zero and infinity
  is the field `hratio` of `AssRFClt.dec`; the grid, padded as in the proof of Theorem G.5, is
  the fixed finite type `ι`;
* (ii) given `𝓗_Z`, each feature map `h_t` (rows of the sample) is globally Lipschitz;
* (iii) the conditions of case (a) of Theorem I.1 for the decoupled forecasts with
  `𝓗_Z ∨ σ(ζ')` as exogenous field, in their scale-free form: `MainCaseAConditions` of the
  decoupled experiment of the normalized design `R.std` (labels and means divided by `σ_n`,
  variance `1`, the same weights; for constant `σ_n = σ` this is case (a) at variance `σ²`), and
  `W_n(ζ, ζ') = O_p(1)` (every coordinate, original scale);
* (iv) `𝒞₁ + 𝒞₂ = o_p(1)` (all entries; outer probabilities, as elsewhere). -/
structure AssRFClt {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (R : RFCltDesign Ω ι) (δ Cmom : ℝ) : Prop where
  H_le : ∀ n, R.H n ≤ mΩ
  zeta_meas : ∀ n t, Measurable (R.zeta n t)
  zeta'_meas : ∀ n, Measurable (R.zeta' n)
  law : ∀ n, HasLaw (fun ω => (R.zv n ω, R.zeta' n ω))
    ((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))) P
  indep : ∀ n, Indep (R.H n)
    (MeasurableSpace.comap (fun ω => (R.zv n ω, R.zeta' n ω)) inferInstance) P
  σ_bounds : ∃ c C : ℝ, 0 < c ∧ ∀ n, c ≤ R.σ n ∧ R.σ n ≤ C
  f_meas : ∀ n t, Measurable[R.H n] (R.f n t)
  pen_meas : ∀ n u, Measurable[R.H n] (R.pen n u)
  pen_pos : ∀ n u, ∀ᵐ ω ∂P, 0 < R.pen n u ω
  feat_meas : ∀ n t j,
    Measurable[(R.H n).prod (inferInstance : MeasurableSpace (Gauss.Shock (R.N n)))]
    (fun q : Ω × Gauss.Shock (R.N n) => R.feat n t q.1 q.2 j)
  lip : ∀ n t, t < R.N n → ∀ ω, ∃ L, LipschitzWith L (R.feat n t ω)
  dec : MainCaseAConditions P R.std.E0 1 δ Cmom R.std.Kg0 R.z
  tight : ∀ a, BigOP P (fun n ω => R.W0 n ω a)
  coupling : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ R.C1 n ω + R.C2 n ω}) atTop (𝓝 0)

/-- **Assumption 10 with a constant scale** (helper): as `AssRFClt`, but
`σ_n = σ₀` for all `n` and (iii) is `MainCaseAConditions` of the decoupled experiment itself
with variance `σ₀²`. Theorem G.5 and Theorem I.1(c) are derived from the constant-scale theorems
`rf_clt_const`, `rf_case_c_const` applied to the normalized design (`assRFCltConst_std`). -/
structure AssRFCltConst {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ) : Prop where
  H_le : ∀ n, R.H n ≤ mΩ
  zeta_meas : ∀ n t, Measurable (R.zeta n t)
  zeta'_meas : ∀ n, Measurable (R.zeta' n)
  law : ∀ n, HasLaw (fun ω => (R.zv n ω, R.zeta' n ω))
    ((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))) P
  indep : ∀ n, Indep (R.H n)
    (MeasurableSpace.comap (fun ω => (R.zv n ω, R.zeta' n ω)) inferInstance) P
  σ0_pos : 0 < σ0
  σ_const : ∀ n, R.σ n = σ0
  f_meas : ∀ n t, Measurable[R.H n] (R.f n t)
  pen_meas : ∀ n u, Measurable[R.H n] (R.pen n u)
  pen_pos : ∀ n u, ∀ᵐ ω ∂P, 0 < R.pen n u ω
  feat_meas : ∀ n t j,
    Measurable[(R.H n).prod (inferInstance : MeasurableSpace (Gauss.Shock (R.N n)))]
    (fun q : Ω × Gauss.Shock (R.N n) => R.feat n t q.1 q.2 j)
  lip : ∀ n t, t < R.N n → ∀ ω, ∃ L, LipschitzWith L (R.feat n t ω)
  dec : MainCaseAConditions P R.E0 (σ0 ^ 2) δ Cmom R.Kg0 R.z
  tight : ∀ a, BigOP P (fun n ω => R.W0 n ω a)
  coupling : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ R.C1 n ω + R.C2 n ω}) atTop (𝓝 0)

namespace Experiment

variable {Ω : Type} [MeasurableSpace Ω]

/-- The centered statistic `𝖳_n = (𝖭₁(z) − \widehat{MSE} 𝖭₂/MSE(0))/(D(1 + 𝓛̂))`,
`𝖭₁ = √T_OOS (MSE_OOS − \widehat{MSE})`, `𝖭₂ = √T_OOS (D − MSE(0))`, variance `θ`. -/
def rfTc (E : Experiment Ω) (θ : ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt (E.m : ℝ) * ((E.sample ω).mse - E.mseHat θ ω)
      - E.mseHat θ ω * (Real.sqrt (E.m : ℝ) * ((E.sample ω).D - E.mse0 θ ω)) / E.mse0 θ ω)
    / ((E.sample ω).D * (1 + (E.sample ω).Lhat))

end Experiment

/-! ### Normalization to unit scale -/

/-! ### Proof of the scale invariance (`RFCltDesign.std_stats`) -/

namespace RFStd

/-- A sample with all labels and means scaled by `c` (weights unchanged). -/
def scaleBy {T m : ℕ} (c : ℝ) (S : Sample T m) : Sample T m where
  K := S.K
  fIS := c • S.fIS
  eIS := c • S.eIS
  fO := c • S.fO
  eO := c • S.eO

variable {T m : ℕ} (c : ℝ) (S : Sample T m)

theorem avgO_const_mul {m : ℕ} (v : Fin m → ℝ) : avgO (fun t => c * v t) = c * avgO v := by
  simp [avgO, ← Finset.mul_sum, mul_div_assoc]

theorem eucSq_smul {n : ℕ} (v : Fin n → ℝ) : eucSq (c • v) = c ^ 2 * eucSq v := by
  simp only [eucSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem yIS_scale : (scaleBy c S).yIS = c • S.yIS := by
  simp [scaleBy, Sample.yIS, smul_add]

theorem yO_scale : (scaleBy c S).yO = c • S.yO := by
  simp [scaleBy, Sample.yO, smul_add]

theorem fhat_scale : (scaleBy c S).fhat = c • S.fhat := by
  rw [Sample.fhat, Sample.fhat, yIS_scale, Matrix.mulVec_smul]; rfl

theorem fs_scale : (scaleBy c S).fs = c • S.fs := by
  show S.K *ᵥ (c • S.fIS) = c • (S.K *ᵥ S.fIS)
  rw [Matrix.mulVec_smul]

theorem mse_scale : (scaleBy c S).mse = c ^ 2 * S.mse := by
  rw [Sample.mse, Sample.mse, yO_scale, fhat_scale, ← avgO_const_mul]
  congr 1; funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Bhat_scale : (scaleBy c S).Bhat = c ^ 2 * S.Bhat := by
  rw [Sample.Bhat, Sample.Bhat, fs_scale, ← avgO_const_mul]
  congr 1; funext t; simp only [scaleBy, Pi.smul_apply, smul_eq_mul]; ring

theorem D_scale : (scaleBy c S).D = c ^ 2 * S.D := by
  rw [Sample.D, Sample.D, yO_scale, ← avgO_const_mul]
  congr 1; funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem a_scale : (scaleBy c S).a = c ^ 2 * S.a := by
  rw [Sample.a, Sample.a, ← avgO_const_mul]
  congr 1; funext t; simp only [scaleBy, Pi.smul_apply, smul_eq_mul]; ring

theorem Lhat_scale : (scaleBy c S).Lhat = S.Lhat := rfl

theorem RLB_scale (hc : c ≠ 0) : (scaleBy c S).RLB = S.RLB := by
  simp only [Sample.RLB, Sample.R2, mse_scale, D_scale, Lhat_scale,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Reindexing the supremum of the pivotal polynomial by `x = k y`. -/
theorem iSup_Icc_scale {X k A B : ℝ} (hk : 0 < k) :
    (⨆ x : Icc (0 : ℝ) (k * X), max 0 (k ^ 2 * A * (x : ℝ) ^ 2 + k ^ 3 * B * x))
      = k ^ 4 * ⨆ y : Icc (0 : ℝ) X, max 0 (A * (y : ℝ) ^ 2 + B * y) := by
  let e : Icc (0 : ℝ) X ≃ Icc (0 : ℝ) (k * X) :=
    { toFun := fun y => ⟨k * y, mul_nonneg hk.le y.2.1, mul_le_mul_of_nonneg_left y.2.2 hk.le⟩
      invFun := fun x => ⟨x / k, div_nonneg x.2.1 hk.le,
        (div_le_iff₀ hk).2 (by have := x.2.2; linarith)⟩
      left_inv := fun y => by ext; simp only; field_simp
      right_inv := fun x => by ext; simp only; field_simp }
  rw [Real.mul_iSup_of_nonneg (by positivity), ← e.iSup_comp]
  congr 1; funext y
  show max 0 (k ^ 2 * A * (k * (y : ℝ)) ^ 2 + k ^ 3 * B * (k * y)) = _
  rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ k ^ 4)]
  congr 1 <;> ring

/-- `‖𝒦̂'(f̂ − y_OOS)‖²` of a sample. -/
def qS (S : Sample T m) : ℝ := eucSq (S.Kᵀ *ᵥ (S.fhat - S.yO))

/-- `C = D − E_OOS[y f̂]` of a sample. -/
def pC (S : Sample T m) : ℝ := S.D - avgO (fun t => S.yO t * S.fhat t)

/-- `A₂` of a sample, with `s = T_OOS/T` and `σ_V² = V`. -/
def pA2 (S : Sample T m) (s V : ℝ) : ℝ :=
  S.D ^ 2 * (2 - s * V - 4 * (1 + S.Lhat)) - 2 * S.mse ^ 2 + 4 * S.D * S.mse

/-- `A₁` of a sample, with `s = T_OOS/T`, `Q̂ = Qh` and `C`. -/
def pA1 (S : Sample T m) (s Qh C : ℝ) : ℝ :=
  S.D ^ 2 * (4 * s * Qh + 4 * S.mse) + 4 * S.mse ^ 2 * S.D - 8 * S.D * S.mse * C

variable {c S} {S' : Sample T m}

theorem mse_of_eq (h : S = scaleBy c S') : S.mse = c ^ 2 * S'.mse := by rw [h, mse_scale]
theorem Bhat_of_eq (h : S = scaleBy c S') : S.Bhat = c ^ 2 * S'.Bhat := by rw [h, Bhat_scale]
theorem D_of_eq (h : S = scaleBy c S') : S.D = c ^ 2 * S'.D := by rw [h, D_scale]
theorem a_of_eq (h : S = scaleBy c S') : S.a = c ^ 2 * S'.a := by rw [h, a_scale]
theorem Lhat_of_eq (h : S = scaleBy c S') : S.Lhat = S'.Lhat := by rw [h, Lhat_scale]
theorem RLB_of_eq (h : S = scaleBy c S') (hc : c ≠ 0) : S.RLB = S'.RLB := by
  rw [h, RLB_scale _ _ hc]

theorem ratio_of_eq (h : S = scaleBy c S') :
    S.mse / (1 + S.Lhat) = c ^ 2 * (S'.mse / (1 + S'.Lhat)) := by
  rw [h, mse_scale, Lhat_scale, mul_div_assoc]

theorem qS_of_eq (h : S = scaleBy c S') : qS S = c ^ 2 * qS S' := by
  subst h
  simp only [qS]
  rw [fhat_scale, yO_scale, ← smul_sub, Matrix.mulVec_smul, ← eucSq_smul]
  rfl

theorem pC_of_eq (h : S = scaleBy c S') : pC S = c ^ 2 * pC S' := by
  subst h
  simp only [pC]
  rw [D_scale, yO_scale, fhat_scale, mul_sub, ← avgO_const_mul]
  congr 2; funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem pA2_of_eq (h : S = scaleBy c S') (s V : ℝ) :
    pA2 S s V = (c ^ 2) ^ 2 * pA2 S' s V := by
  subst h
  simp only [pA2]
  rw [D_scale, mse_scale, Lhat_scale]
  ring

theorem pA1_of_eq (h : S = scaleBy c S') (s Qh C : ℝ) :
    pA1 S s (c ^ 2 * Qh) (c ^ 2 * C) = (c ^ 2) ^ 3 * pA1 S' s Qh C := by
  subst h
  simp only [pA1]
  rw [D_scale, mse_scale]
  ring

end RFStd

namespace RFCltDesign

variable {Ω ι : Type} (R : RFCltDesign Ω ι)

/-- The samples of the design are the samples of the normalized design scaled by `σ_n`. -/
theorem sample_withK_std (n : ℕ) (hσ : R.σ n ≠ 0)
    (K : Ω → Matrix (Fin (R.m n)) (Fin (R.T n)) ℝ) (ω : Ω) :
    ((R.E1 n).withK K).sample ω
      = RFStd.scaleBy (R.σ n) (((R.std.E1 n).withK K).sample ω) := by
  simp only [Experiment.sample, Experiment.withK, RFStd.scaleBy, E1, E0, std, epsAt,
    Sample.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> funext t <;> show _ = R.σ n * _ <;> field_simp

theorem sample_E1_std (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).sample ω = RFStd.scaleBy (R.σ n) ((R.std.E1 n).sample ω) := by
  simp only [Experiment.sample, Experiment.withK, RFStd.scaleBy, E1, E0, std, epsAt,
    Sample.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> funext t <;> show _ = R.σ n * _ <;> field_simp

theorem std_xbar (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).xbar (R.Kg1 n) ω = R.σ n ^ 2 * (R.std.E1 n).xbar (R.std.Kg1 n) ω := by
  simp only [Experiment.xbar]
  rw [Real.mul_iInf_of_nonneg (by positivity)]
  congr 1; funext u
  exact RFStd.ratio_of_eq (R.sample_withK_std n hσ (R.Kg1 n u) ω)

theorem std_pivC (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).pivC ω = R.σ n ^ 2 * (R.std.E1 n).pivC ω :=
  RFStd.pC_of_eq (R.sample_E1_std n hσ ω)

theorem std_Qhat (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).Qhat ω = R.σ n ^ 2 * (R.std.E1 n).Qhat ω := by
  have h3 : RFStd.qS ((R.E1 n).sample ω) = R.σ n ^ 2 * RFStd.qS ((R.std.E1 n).sample ω) :=
    RFStd.qS_of_eq (R.sample_E1_std n hσ ω)
  show (R.T n : ℝ) / (R.m n : ℝ) ^ 2 * RFStd.qS ((R.E1 n).sample ω)
    = R.σ n ^ 2 * ((R.T n : ℝ) / (R.m n : ℝ) ^ 2 * RFStd.qS ((R.std.E1 n).sample ω))
  rw [h3]; ring

theorem std_pivA2 (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).pivA2 ω = (R.σ n ^ 2) ^ 2 * (R.std.E1 n).pivA2 ω :=
  RFStd.pA2_of_eq (R.sample_E1_std n hσ ω) ((R.m n : ℝ) / R.T n)
    ((R.E1 n).sigV2 ω)

theorem std_pivA1 (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).pivA1 ω = (R.σ n ^ 2) ^ 3 * (R.std.E1 n).pivA1 ω := by
  have e : (R.E1 n).pivA1 ω = RFStd.pA1 ((R.E1 n).sample ω) ((R.m n : ℝ) / R.T n)
      ((R.E1 n).Qhat ω) ((R.E1 n).pivC ω) := rfl
  rw [e, R.std_Qhat n hσ ω, R.std_pivC n hσ ω]
  exact RFStd.pA1_of_eq (R.sample_E1_std n hσ ω) _ _ _

theorem std_sigHat2 (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    (R.E1 n).sigHat2 (R.Kg1 n) ω = (R.std.E1 n).sigHat2 (R.std.Kg1 n) ω := by
  have hk : 0 < R.σ n ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hσ).symm
  have hL : ((R.E1 n).sample ω).Lhat = ((R.std.E1 n).sample ω).Lhat :=
    RFStd.Lhat_of_eq (R.sample_E1_std n hσ ω)
  have hD : ((R.E1 n).sample ω).D = R.σ n ^ 2 * ((R.std.E1 n).sample ω).D :=
    RFStd.D_of_eq (R.sample_E1_std n hσ ω)
  simp only [Experiment.sigHat2]
  rw [R.std_xbar n hσ ω, R.std_pivA2 n hσ ω, R.std_pivA1 n hσ ω, RFStd.iSup_Icc_scale hk, hL,
    hD, mul_pow,
    show ∀ x y : ℝ, (1 + x) ^ 2 * ((R.σ n ^ 2) ^ 4 * y) = (R.σ n ^ 2) ^ 4 * ((1 + x) ^ 2 * y)
      from fun x y => by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 hk.ne')]

theorem rfTc_alg {k s M B a D L : ℝ} (hk : k ≠ 0) :
    (s * (k * M - (k * B + k * (1 + L)))
        - (k * B + k * (1 + L)) * (s * (k * D - (k * a + k))) / (k * a + k)) / (k * D * (1 + L))
      = (s * (M - (B + 1 * (1 + L)))
        - (B + 1 * (1 + L)) * (s * (D - (a + 1))) / (a + 1)) / (D * (1 + L)) := by
  have h1 : k * B + k * (1 + L) = k * (B + 1 * (1 + L)) := by ring
  have h2 : k * a + k = k * (a + 1) := by ring
  rw [h1, h2]
  generalize B + 1 * (1 + L) = H
  generalize a + 1 = Z
  have h3 : k * H * (s * (k * D - k * Z)) / (k * Z) = k * (H * (s * (D - Z)) / Z) := by
    rw [show k * H * (s * (k * D - k * Z)) = k * (k * (H * (s * (D - Z)))) by ring,
      mul_div_mul_left _ _ hk, mul_div_assoc]
  rw [h3, show s * (k * M - k * H) - k * (H * (s * (D - Z)) / Z)
      = k * (s * (M - H) - H * (s * (D - Z)) / Z) by ring, mul_assoc k D,
    mul_div_mul_left _ _ hk]

end RFCltDesign


/-! ### Proof of the hypothesis transport (`assRFCltConst_std`) -/

namespace RFStd

variable {ι : Type}

/-- The base vector of a family of samples (the body of `RFCltDesign.W`), variance `θ`. -/
def wGen {T m : ℕ} (θ : ℝ) (S : ι → Sample T m) (z : ι) : WSpace ι :=
  let mR : ℝ := m
  let TR : ℝ := T
  let K := (S z).K
  let Q0 : ℝ := TR / mR ^ 2 * (eucSq (Kᵀ *ᵥ ((S z).fO - (S z).fs))
    + θ * (Kᵀ * (1 + K * Kᵀ) * K).trace)
  Sum.elim
    ![(S z).a,
      2 * TR / mR ^ 2 * (Kᵀ * K * (Kᵀ * K)).trace,
      avgO (fun t => (S z).fO t * (S z).fs t),
      Q0,
      Real.sqrt mR * ((S z).D - ((S z).a + θ)),
      ((S z).yO ⬝ᵥ (K *ᵥ (S z).yIS) - (S z).fO ⬝ᵥ (K *ᵥ (S z).fIS)) / Real.sqrt mR,
      Real.sqrt mR * (TR / mR ^ 2 * eucSq (Kᵀ *ᵥ ((S z).yO - (S z).fhat)) - Q0)]
    (fun ju => ![(S ju.2).Bhat, (S ju.2).Lhat,
      Real.sqrt mR * ((S ju.2).mse - ((S ju.2).Bhat + θ * (1 + (S ju.2).Lhat)))] ju.1)

/-- The coordinate scale factors of the base vector: `1` for `σ_V²` and `𝓛̂(u)`, `c²` else. -/
def wκ (c : ℝ) : WIndex ι → ℝ
  | Sum.inl i => if i = 1 then 1 else c ^ 2
  | Sum.inr ju => if ju.1 = 1 then 1 else c ^ 2

theorem wκ_pos {c : ℝ} (hc : c ≠ 0) (a : WIndex ι) : 0 < wκ c a := by
  have : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hc).symm
  rcases a with i | ju <;> simp only [wκ] <;> split_ifs <;> first | exact one_pos | exact this

theorem wκ_inv_le {c c0 : ℝ} (hc0 : 0 < c0) (hc : c0 ≤ c) (a : WIndex ι) :
    (wκ c a)⁻¹ ≤ max 1 (c0 ^ 2)⁻¹ := by
  have h : (c ^ 2)⁻¹ ≤ (c0 ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le hc 2)
  rcases a with i | ju <;> simp only [wκ] <;> split_ifs <;>
    first | exact h.trans (le_max_right _ _) | simp

theorem wGen_scale {T m : ℕ} {c θ θ' : ℝ} (hθ : θ' = c ^ 2 * θ) {S S' : ι → Sample T m}
    (hS : ∀ u, S u = scaleBy c (S' u)) (z : ι) (a : WIndex ι) :
    wGen θ' S z a = wκ c a * wGen θ S' z a := by
  subst hθ
  obtain rfl : S = fun u => scaleBy c (S' u) := funext hS
  have hK : ∀ u, (scaleBy c (S' u)).K = (S' u).K := fun _ => rfl
  have hfO : ∀ u, (scaleBy c (S' u)).fO = c • (S' u).fO := fun _ => rfl
  have hfI : ∀ u, (scaleBy c (S' u)).fIS = c • (S' u).fIS := fun _ => rfl
  rcases a with i | ⟨j, u⟩
  · fin_cases i
    · simp [wGen, wκ, a_scale]
    · simp [wGen, wκ, hK]
    · simp only [wGen, wκ, Sum.elim_inl]
      simp [hfO, fs_scale, ← avgO_const_mul]
      congr 1; funext t; ring
    · simp [wGen, wκ, hK, hfO, fs_scale, ← smul_sub, Matrix.mulVec_smul, eucSq_smul]
      ring
    · simp [wGen, wκ, D_scale, a_scale]
      ring
    · simp [wGen, wκ, hK, hfO, hfI, yO_scale, yIS_scale, Matrix.mulVec_smul]
      ring
    · simp [wGen, wκ, hK, hfO, fs_scale, yO_scale, fhat_scale, ← smul_sub, Matrix.mulVec_smul,
        eucSq_smul]
      ring
  · fin_cases j
    · simp [wGen, wκ, Bhat_scale]
    · simp [wGen, wκ, Lhat_scale]
    · simp [wGen, wκ, mse_scale, Bhat_scale, Lhat_scale]
      ring

end RFStd

theorem dx_const_mul {N : ℕ} (k : ℝ) (i : Fin N) (G : Gauss.ShockPair N → ℝ) :
    Gauss.dx i (fun p => k * G p) = fun p => k * Gauss.dx i G p := by
  funext p; exact coordDeriv_const_mul k _ i p.1

theorem dv_const_mul {N : ℕ} (k : ℝ) (i : Fin N) (G : Gauss.ShockPair N → ℝ) :
    Gauss.dv i (fun p => k * G p) = fun p => k * Gauss.dv i G p := by
  funext p; exact coordDeriv_const_mul k _ i p.2

theorem mixedPartial_const_mul {N : ℕ} (k : ℝ) (i : Fin N) (G : Gauss.ShockPair N → ℝ) :
    Gauss.mixedPartial i (fun p => k * G p) = fun p => k * Gauss.mixedPartial i G p := by
  simp only [Gauss.mixedPartial, dx_const_mul, dv_const_mul]

namespace RFCltDesign

variable {Ω ι : Type} (R : RFCltDesign Ω ι)

theorem sampleAt_std (n : ℕ) (hσ : R.σ n ≠ 0) (u : ι) (ω : Ω) (x v : Gauss.Shock (R.N n)) :
    R.sampleAt n u ω x v = RFStd.scaleBy (R.σ n) (R.std.sampleAt n u ω x v) := by
  simp only [sampleAt, RFStd.scaleBy, std, Sample.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> funext t <;> show _ = R.σ n * _ <;> field_simp

theorem W_std (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) (q : Gauss.ShockPair (R.N n))
    (a : WIndex ι) : R.W n ω q a = RFStd.wκ (R.σ n) a * R.std.W n ω q a :=
  RFStd.wGen_scale (θ' := R.σ n ^ 2) (θ := 1 ^ 2) (by ring)
    (S := fun u => R.sampleAt n u ω q.1 q.2) (S' := fun u => R.std.sampleAt n u ω q.1 q.2)
    (fun u => R.sampleAt_std n hσ u ω q.1 q.2) R.z a

theorem W_std' (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) (a : WIndex ι) :
    (fun q : Gauss.ShockPair (R.N n) => R.std.W n ω q a)
      = fun q => (RFStd.wκ (R.σ n) a)⁻¹ * R.W n ω q a := by
  funext q
  rw [R.W_std n hσ ω q a, ← mul_assoc, inv_mul_cancel₀ (RFStd.wκ_pos hσ a).ne', one_mul]

theorem S1_std (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) (a : WIndex ι)
    (q : Gauss.ShockPair (R.N n)) :
    R.std.S1 n ω a q = (RFStd.wκ (R.σ n) a)⁻¹ * R.S1 n ω a q := by
  show ∑ t : Fin (R.N n), Gauss.mixedPartial t
      (fun q' : Gauss.ShockPair (R.N n) => R.std.W n ω q' a) q = _
  rw [R.W_std' n hσ ω a, S1, Finset.mul_sum]
  simp only [mixedPartial_const_mul]

theorem S2_std (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) (a b : WIndex ι)
    (q : Gauss.ShockPair (R.N n)) :
    R.std.S2 n ω a b q
      = (RFStd.wκ (R.σ n) a)⁻¹ * (RFStd.wκ (R.σ n) b)⁻¹ * R.S2 n ω a b q := by
  show ∑ t : Fin (R.N n), Gauss.dx t
      (fun q' : Gauss.ShockPair (R.N n) => R.std.W n ω q' a) q
      * Gauss.dv t (fun q' : Gauss.ShockPair (R.N n) => R.std.W n ω q' b) q = _
  rw [R.W_std' n hσ ω a, R.W_std' n hσ ω b, S2, Finset.mul_sum]
  simp only [dx_const_mul, dv_const_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

variable [Fintype ι]

theorem S1norm_std {M : ℝ} (n : ℕ) (hσ : R.σ n ≠ 0) (hM : ∀ a : WIndex ι, (RFStd.wκ (R.σ n) a)⁻¹ ≤ M)
    (ω : Ω) (q : Gauss.ShockPair (R.N n)) :
    R.std.S1norm n ω q ≤ M * R.S1norm n ω q := by
  have hM0 : 0 ≤ M := (inv_nonneg.2 (RFStd.wκ_pos hσ (Sum.inl 0)).le).trans (hM _)
  show Real.sqrt (∑ a, R.std.S1 n ω a q ^ 2) ≤ _
  rw [S1norm, ← Real.sqrt_sq hM0, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [R.S1_std n hσ ω a q, mul_pow]
  have h0 : 0 ≤ (RFStd.wκ (R.σ n) a)⁻¹ := inv_nonneg.2 (RFStd.wκ_pos hσ a).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (hM a) 2) (sq_nonneg _)

theorem S2norm_std {M : ℝ} (n : ℕ) (hσ : R.σ n ≠ 0) (hM : ∀ a : WIndex ι, (RFStd.wκ (R.σ n) a)⁻¹ ≤ M)
    (ω : Ω) (q : Gauss.ShockPair (R.N n)) :
    R.std.S2norm n ω q ≤ M ^ 2 * R.S2norm n ω q := by
  have hM0 : 0 ≤ M := (inv_nonneg.2 (RFStd.wκ_pos hσ (Sum.inl 0)).le).trans (hM _)
  show Real.sqrt (∑ a, ∑ b, R.std.S2 n ω a b q ^ 2) ≤ _
  rw [S2norm, ← Real.sqrt_sq (by positivity : 0 ≤ M ^ 2), ← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [R.S2_std n hσ ω a b q, mul_pow, mul_pow]
  have ha : 0 ≤ (RFStd.wκ (R.σ n) a)⁻¹ := inv_nonneg.2 (RFStd.wκ_pos hσ a).le
  have hb : 0 ≤ (RFStd.wκ (R.σ n) b)⁻¹ := inv_nonneg.2 (RFStd.wκ_pos hσ b).le
  have h1 := pow_le_pow_left₀ ha (hM a) 2
  have h2 := pow_le_pow_left₀ hb (hM b) 2
  calc (RFStd.wκ (R.σ n) a)⁻¹ ^ 2 * (RFStd.wκ (R.σ n) b)⁻¹ ^ 2 * R.S2 n ω a b q ^ 2
      ≤ M ^ 2 * M ^ 2 * R.S2 n ω a b q ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
          (sq_nonneg _)
    _ = (M ^ 2) ^ 2 * R.S2 n ω a b q ^ 2 := by ring

theorem C_std {M : ℝ} (hM1 : 1 ≤ M) (n : ℕ) (hσ : R.σ n ≠ 0)
    (hM : ∀ a : WIndex ι, (RFStd.wκ (R.σ n) a)⁻¹ ≤ M) (ω : Ω) :
    R.std.C1 n ω + R.std.C2 n ω ≤ ENNReal.ofReal (M ^ 2) * (R.C1 n ω + R.C2 n ω) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hMM : M ≤ M ^ 2 := by nlinarith
  rw [mul_add]
  refine add_le_add ?_ ?_
  · show (⨆ ρ : Ico (0 : ℝ) 1, ∫⁻ q, ENNReal.ofReal (R.std.S1norm n ω
        (q.1, Gauss.interp ρ.1 q.1 q.2)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) ≤ _
    rw [C1, ENNReal.mul_iSup]
    refine iSup_mono fun ρ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((R.S1norm_std n hσ hM ω _).trans
      (mul_le_mul_of_nonneg_right hMM (Real.sqrt_nonneg _)))
  · show (⨆ ρ : Ico (0 : ℝ) 1, ∫⁻ q, ENNReal.ofReal (R.std.S2norm n ω
        (q.1, Gauss.interp ρ.1 q.1 q.2)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) ≤ _
    rw [C2, ENNReal.mul_iSup]
    refine iSup_mono fun ρ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (R.S2norm_std n hσ hM ω _)

end RFCltDesign

/-- Assumption 10 for a design gives the constant-scale Assumption 10 (scale `1`) for its
normalized design: (iii) is the same condition, and the normalized base vector is
`W_std = A_n W` for the diagonal matrix `A_n` with entries in `{1, σ_n^{-2}}`; the coupling sums
transform as `S1_std = A_n S1` and `S2_std = A_n S2 A_nᵀ` (entries with factors up to
`σ_n^{-4}`), so tightness and (iv) transfer under `0 < σ_min ≤ σ_n ≤ σ_max`. -/
theorem assRFCltConst_std {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (R : RFCltDesign Ω ι) (δ Cmom : ℝ) (h : AssRFClt P R δ Cmom) :
    AssRFCltConst P R.std 1 δ Cmom := by
  obtain ⟨c, C, hc, hcC⟩ := h.σ_bounds
  have hσ : ∀ n, R.σ n ≠ 0 := fun n => (hc.trans_le (hcC n).1).ne'
  have hM1 : 1 ≤ max 1 (c ^ 2)⁻¹ := le_max_left _ _
  have hM0 : 0 ≤ max 1 (c ^ 2)⁻¹ := zero_le_one.trans hM1
  have hM : ∀ n (a : WIndex ι), (RFStd.wκ (R.σ n) a)⁻¹ ≤ max 1 (c ^ 2)⁻¹ :=
    fun n a => RFStd.wκ_inv_le hc (hcC n).1 a
  refine
    { H_le := h.H_le
      zeta_meas := h.zeta_meas
      zeta'_meas := h.zeta'_meas
      law := h.law
      indep := h.indep
      σ0_pos := one_pos
      σ_const := fun _ => rfl
      f_meas := fun n t => (h.f_meas n t).div_const _
      pen_meas := h.pen_meas
      pen_pos := h.pen_pos
      feat_meas := h.feat_meas
      lip := h.lip
      dec := by rw [one_pow]; exact h.dec
      tight := fun a => ?_
      coupling := ?_ }
  · refine BigOP.of_abs_le' ((h.tight a).const_mul (max 1 (c ^ 2)⁻¹)) fun n ω => ?_
    have e : R.std.W0 n ω a = (RFStd.wκ (R.σ n) a)⁻¹ * R.W0 n ω a :=
      congrFun (R.W_std' n (hσ n) ω a) (R.zv n ω, R.zeta' n ω)
    rw [e, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (RFStd.wκ_pos (hσ n) a).le),
      abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM n a) (abs_nonneg _)
  · intro ε hε
    have hM2 : 0 < max 1 (c ^ 2)⁻¹ ^ 2 := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.coupling (ε / max 1 (c ^ 2)⁻¹ ^ 2) (div_pos hε hM2)) (fun n => zero_le)
      (fun n => measure_mono fun ω hω => ?_)
    show ENNReal.ofReal _ ≤ _
    rw [ENNReal.ofReal_div_of_pos hM2]
    exact ENNReal.div_le_of_le_mul' (hω.trans (R.C_std hM1 n (hσ n) (hM n) ω))

/-- The target, `R̂²_LB`, the pivotal estimator and the centered statistic are invariant under
the normalization (for `σ_n ≠ 0`). -/
theorem RFCltDesign.std_stats {Ω ι : Type} [MeasurableSpace Ω] (R : RFCltDesign Ω ι)
    (n : ℕ) (hσ : R.σ n ≠ 0) (ω : Ω) :
    R.std.num n ω = R.num n ω ∧ R.std.hat n ω = R.hat n ω ∧
      ((R.std.E1 n).sample ω).RLB = ((R.E1 n).sample ω).RLB ∧
      (R.std.E1 n).Rtilde2 1 ω = (R.E1 n).Rtilde2 (R.σ n ^ 2) ω ∧
      (R.std.E1 n).rfTc 1 ω = (R.E1 n).rfTc (R.σ n ^ 2) ω := by
  have hS := R.sample_E1_std n hσ ω
  have hk : R.σ n ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hRLB : ((R.std.E1 n).sample ω).RLB = ((R.E1 n).sample ω).RLB :=
    (RFStd.RLB_of_eq hS hσ).symm
  have ha : ((R.E1 n).sample ω).a = R.σ n ^ 2 * ((R.std.E1 n).sample ω).a := RFStd.a_of_eq hS
  have hM : ((R.E1 n).sample ω).mse = R.σ n ^ 2 * ((R.std.E1 n).sample ω).mse :=
    RFStd.mse_of_eq hS
  have hB : ((R.E1 n).sample ω).Bhat = R.σ n ^ 2 * ((R.std.E1 n).sample ω).Bhat :=
    RFStd.Bhat_of_eq hS
  have hD : ((R.E1 n).sample ω).D = R.σ n ^ 2 * ((R.std.E1 n).sample ω).D := RFStd.D_of_eq hS
  have hL : ((R.E1 n).sample ω).Lhat = ((R.std.E1 n).sample ω).Lhat := RFStd.Lhat_of_eq hS
  have hRt : (R.std.E1 n).Rtilde2 1 ω = (R.E1 n).Rtilde2 (R.σ n ^ 2) ω := by
    simp only [Experiment.Rtilde2]
    rw [ha, ← mul_add_one (R.σ n ^ 2), div_mul_cancel_left₀ hk, one_div]
  have hσ1 : R.std.σ n = 1 := rfl
  refine ⟨?_, ?_, hRLB, hRt, ?_⟩
  · rw [RFCltDesign.num, RFCltDesign.num, hσ1, one_pow, hRt, hRLB]; rfl
  · exact congrArg Real.sqrt (R.std_sigHat2 n hσ ω).symm
  · simp only [Experiment.rfTc, Experiment.mseHat, Experiment.mse0]
    rw [hM, hB, hD, ha, hL, RFCltDesign.rfTc_alg hk]
    rfl

/-! ## Results used for Lemma G.4

`rf_actual_tight` (tightness of the actual base vector), `rf_centered_identity`,
`rf_clamped_continuous` (with agreement on the true range in `rf_clamped_eq`),
`rf_shifted_limsup` (the shifted centered-tail bound) and `rf_hat_away` (the pivotal estimator
is bounded away from zero). `rf_coupling_subgrid` (sub-grid inheritance of the coupling
condition) is proved here but not used by the theorems. -/


/-- **Centered-statistic identities** (proof of Theorem G.5): for `θ > 0` and `D > 0`,
* `√T_OOS (R̃²_* − R̂²_LB) = 𝖳 + √T_OOS 𝓑̂/(MSE(0)(1 + 𝓛̂))` (so `≥ 𝖳`);
* `𝖳 = √T_OOS/(1 + 𝓛̂) (MSE_OOS/D − \widehat{MSE}/MSE(0))`;
* `𝖳/σ_{R²} = (MSE(0)/D) Λ_T` (total division). -/
theorem rf_centered_identity {Ω : Type} [MeasurableSpace Ω] (E : Experiment Ω) {θ : ℝ}
    (hθ : 0 < θ) (ω : Ω) (hD : 0 < (E.sample ω).D) :
    Real.sqrt (E.m : ℝ) * (E.Rtilde2 θ ω - (E.sample ω).RLB)
        = E.rfTc θ ω + Real.sqrt (E.m : ℝ) * (E.sample ω).Bhat
          / (E.mse0 θ ω * (1 + (E.sample ω).Lhat)) ∧
    E.rfTc θ ω = Real.sqrt (E.m : ℝ) / (1 + (E.sample ω).Lhat)
        * ((E.sample ω).mse / (E.sample ω).D - E.mseHat θ ω / E.mse0 θ ω) ∧
    E.rfTc θ ω / E.sigR2 θ ω = E.mse0 θ ω / (E.sample ω).D * E.LambdaT θ ω := by
  have hL : 0 ≤ (E.sample ω).Lhat := Sample.Lhat_nonneg _
  have hb : 0 < E.mse0 θ ω := E.mse0_pos hθ ω
  have hL1 : (1 + (E.sample ω).Lhat) ≠ 0 := by positivity
  have hD' := hD.ne'
  have hb' : (E.sample ω).a + θ ≠ 0 := hb.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [Experiment.Rtilde2, Sample.RLB, Sample.R2, Experiment.rfTc, Experiment.mseHat,
      Experiment.mse0]
    field_simp
    ring
  · simp only [Experiment.rfTc, Experiment.mseHat, Experiment.mse0]
    field_simp
    ring
  · rcases eq_or_ne (E.sigR2 θ ω) 0 with h0 | h0
    · simp [Experiment.LambdaT, h0]
    · simp only [Experiment.rfTc, Experiment.LambdaT, Experiment.mseHat, Experiment.mse0]
      field_simp

/-! ### Clamped reconstruction maps (Step 4 of the proof of Theorem G.5)

Arguments: the clamp `d > 0` for `D`, the variance `θ > 0`, `l = T_OOS^{-1/2}`,
`s = T_OOS/T`, the reporting position `z`, a point `w` of `WSpace ι`. On the range of `W_n`
the positive parts do nothing, and on `{D ≥ d}` the maps reconstruct `𝖳_n` and `σ̂_{R²}`
(`rf_clamped_eq`). -/

namespace RFClamp

variable {ι : Type} [Fintype ι]

/-- `𝓛̂(u)⁺`. -/
def Lp (w : WSpace ι) (u : ι) : ℝ := max (w (Sum.inr (1, u))) 0

/-- `MSE(0) = E_OOS[f²]⁺ + θ`. -/
def b0 (θ : ℝ) (w : WSpace ι) : ℝ := max (w (Sum.inl 0)) 0 + θ

/-- `max{D, d}`, `D = MSE(0) + l 𝖭₂`. -/
def Dd (d θ l : ℝ) (w : WSpace ι) : ℝ := max (b0 θ w + l * w (Sum.inl 4)) d

/-- `M(u) = MSE_OOS(f̂(u)) = 𝓑̂(u) + θ(1 + 𝓛̂(u)⁺) + l 𝖭₁(u)`. -/
def Mu (θ l : ℝ) (w : WSpace ι) (u : ι) : ℝ :=
  w (Sum.inr (0, u)) + θ * (1 + Lp w u) + l * w (Sum.inr (2, u))

/-- `A₂` of (I.40) with `D` replaced by `max{D, d}`. -/
def A2 (d θ l s : ℝ) (z : ι) (w : WSpace ι) : ℝ :=
  Dd d θ l w ^ 2 * (2 - s * w (Sum.inl 1) - 4 * (1 + Lp w z))
    - 2 * Mu θ l w z ^ 2 + 4 * Dd d θ l w * Mu θ l w z

/-- `A₁` of (I.40) with `D` replaced by `max{D, d}`; `Q̂ = Q₀ + l 𝖭₄`,
`C = max{D, d} − (E_OOS[f f̂^s] + l 𝖭₃)`. -/
def A1 (d θ l s : ℝ) (z : ι) (w : WSpace ι) : ℝ :=
  Dd d θ l w ^ 2 * (4 * s * (w (Sum.inl 3) + l * w (Sum.inl 6)) + 4 * Mu θ l w z)
    + 4 * Mu θ l w z ^ 2 * Dd d θ l w
    - 8 * Dd d θ l w * Mu θ l w z * (Dd d θ l w - (w (Sum.inl 2) + l * w (Sum.inl 5)))

/-- `x̄⁺ = max{0, min_u M(u)/(1 + 𝓛̂(u)⁺)}`. -/
def xc (θ l : ℝ) (w : WSpace ι) : ℝ := max 0 (⨅ u, Mu θ l w u / (1 + Lp w u))

/-- The clamped pivotal estimator `σ̃_n` ((I.41) with the clamps). -/
def sigd (d θ l s : ℝ) (z : ι) (w : WSpace ι) : ℝ :=
  Real.sqrt ((⨆ x : Icc (0 : ℝ) (xc θ l w),
      max 0 (A2 d θ l s z w * (x : ℝ) ^ 2 + A1 d θ l s z w * x))
    / ((1 + Lp w z) ^ 2 * Dd d θ l w ^ 4))

/-- The clamped centered statistic `𝖳̃_n`. -/
def Td (d θ l : ℝ) (z : ι) (w : WSpace ι) : ℝ :=
  (w (Sum.inr (2, z)) - (w (Sum.inr (0, z)) + θ * (1 + Lp w z)) * w (Sum.inl 4) / b0 θ w)
    / (Dd d θ l w * (1 + Lp w z))

end RFClamp

/-! ### Continuity of the clamped maps

`supP` and its Lipschitz-type estimate are the same as `supPoly` and `abs_supPoly_sub_le`
(module `MainCaseB`, which this module does not import). -/

namespace RFClamp

/-- `S(A₂, A₁, x̄) = sup_{0 ≤ x ≤ x̄} max{0, A₂x² + A₁x}` (as `supPoly`). -/
noncomputable def supP (A2 A1 xb : ℝ) : ℝ :=
  ⨆ x : Set.Icc (0 : ℝ) xb, max 0 (A2 * (x : ℝ) ^ 2 + A1 * x)

theorem supP_bdd (A2 A1 xb : ℝ) : BddAbove (Set.range fun y : Set.Icc (0 : ℝ) xb =>
    max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)) := by
  refine ⟨|A2| * xb ^ 2 + |A1| * xb, ?_⟩
  rintro _ ⟨⟨y, hy0, hy1⟩, rfl⟩
  have hxb : 0 ≤ xb := hy0.trans hy1
  refine max_le (by positivity) ?_
  have h1 : A2 * y ^ 2 ≤ |A2| * xb ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2)
                                (abs_nonneg _))
  have h2 : A1 * y ≤ |A1| * xb :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                              exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
  show A2 * y ^ 2 + A1 * y ≤ _
  linarith

theorem supP_nonneg {A2 A1 xb : ℝ} (hxb : 0 ≤ xb) : 0 ≤ supP A2 A1 xb :=
  (le_max_left _ _).trans (le_ciSup (supP_bdd A2 A1 xb) (⟨0, le_rfl, hxb⟩ : Set.Icc (0 : ℝ) xb))

theorem supP_le_add {A2 A1 A2' A1' xb xb' X : ℝ} (hxb : 0 ≤ xb) (hxb' : 0 ≤ xb')
    (hX : xb ≤ X) (hX' : xb' ≤ X) :
    supP A2' A1' xb' ≤ supP A2 A1 xb + (|A2' - A2| * X ^ 2 + |A1' - A1| * X
      + |xb' - xb| * (2 * X * |A2| + |A1|)) := by
  have : Nonempty (Set.Icc (0 : ℝ) xb') := ⟨⟨0, le_rfl, hxb'⟩⟩
  have hX0 : 0 ≤ X := hxb.trans hX
  have hS0 := supP_nonneg (A2 := A2) (A1 := A1) hxb
  refine ciSup_le fun ⟨y, hy0, hy1⟩ => ?_
  have hyX : y ≤ X := hy1.trans hX'
  have hE : 0 ≤ |A2' - A2| * X ^ 2 + |A1' - A1| * X + |xb' - xb| * (2 * X * |A2| + |A1|) := by
    positivity
  refine max_le (by linarith) ?_
  have hd : A2' * y ^ 2 + A1' * y
      ≤ A2 * y ^ 2 + A1 * y + (|A2' - A2| * X ^ 2 + |A1' - A1| * X) := by
    have e : A2' * y ^ 2 + A1' * y
        = A2 * y ^ 2 + A1 * y + ((A2' - A2) * y ^ 2 + (A1' - A1) * y) := by ring
    rw [e]
    have k1 : (A2' - A2) * y ^ 2 ≤ |A2' - A2| * X ^ 2 :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyX 2)
                                  (abs_nonneg _))
    have k2 : (A1' - A1) * y ≤ |A1' - A1| * X :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hy0]
                                exact mul_le_mul_of_nonneg_left hyX (abs_nonneg _))
    linarith
  have hp := poly_le_iSup_add (A1 := A1) (A2 := A2) hy0 hxb
  have hq : max 0 (y - xb) * (2 * y * |A2| + |A1|) ≤ |xb' - xb| * (2 * X * |A2| + |A1|) := by
    refine mul_le_mul (max_le (abs_nonneg _) ?_) ?_ (by positivity) (abs_nonneg _)
    · exact (by linarith : y - xb ≤ xb' - xb).trans (le_abs_self _)
    · nlinarith [abs_nonneg A2]
  have : supP A2 A1 xb = ⨆ y : Set.Icc (0 : ℝ) xb, max 0 (A2 * (y : ℝ) ^ 2 + A1 * y) := rfl
  rw [this]
  show A2' * y ^ 2 + A1' * y ≤ _
  linarith

/-- The estimate `abs_supPoly_sub_le` for `supP`. -/
theorem abs_supP_sub_le {A2 A1 A2' A1' xb xb' : ℝ} (hxb : 0 ≤ xb) (hxb' : 0 ≤ xb') :
    |supP A2' A1' xb' - supP A2 A1 xb| ≤ |A2' - A2| * ((xb + xb') * (xb + xb'))
      + |A1' - A1| * (xb + xb')
      + |xb' - xb| * (2 * (xb + xb') * (|A2| + |A2'|) + |A1| + |A1'|) := by
  have h1 := supP_le_add (A2 := A2) (A1 := A1) (A2' := A2') (A1' := A1') hxb hxb'
    (X := xb + xb') (by linarith) (by linarith)
  have h2 := supP_le_add (A2 := A2') (A1 := A1') (A2' := A2) (A1' := A1) hxb' hxb
    (X := xb + xb') (by linarith) (by linarith)
  rw [abs_sub_comm A2 A2', abs_sub_comm A1 A1', abs_sub_comm xb xb'] at h2
  rw [sq] at h1 h2
  have hX : 0 ≤ xb + xb' := by linarith
  have k1 : |xb' - xb| * (2 * (xb + xb') * |A2| + |A1|)
      ≤ |xb' - xb| * (2 * (xb + xb') * (|A2| + |A2'|) + |A1| + |A1'|) :=
    mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg A2', abs_nonneg A1']) (abs_nonneg _)
  have k2 : |xb' - xb| * (2 * (xb + xb') * |A2'| + |A1'|)
      ≤ |xb' - xb| * (2 * (xb + xb') * (|A2| + |A2'|) + |A1| + |A1'|) :=
    mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg A2, abs_nonneg A1]) (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- `(A₂, A₁, x) ↦ S(A₂, A₁, max{0, x})` is continuous. -/
theorem continuous_supP :
    Continuous (fun p : ℝ × ℝ × ℝ => supP p.1 p.2.1 (max 0 p.2.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let G : ℝ × ℝ × ℝ → ℝ := fun p' =>
    |p'.1 - p.1| * ((max 0 p.2.2 + max 0 p'.2.2) * (max 0 p.2.2 + max 0 p'.2.2))
      + |p'.2.1 - p.2.1| * (max 0 p.2.2 + max 0 p'.2.2)
      + |max 0 p'.2.2 - max 0 p.2.2|
        * (2 * (max 0 p.2.2 + max 0 p'.2.2) * (|p.1| + |p'.1|) + |p.2.1| + |p'.2.1|)
  have hG : Continuous G := by fun_prop
  have hG0 : G p = 0 := by simp [G]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p' => ?_) (hG0 ▸ hG.tendsto p)
  rw [Real.dist_eq]
  exact abs_supP_sub_le (le_max_left _ _) (le_max_left _ _)

/-- A finite infimum of continuous real functions is continuous. -/
theorem continuous_ciInf {X ι : Type*} [TopologicalSpace X] [Fintype ι] [Nonempty ι]
    {f : ι → X → ℝ} (hf : ∀ u, Continuous (f u)) : Continuous (fun x => ⨅ u, f u x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hG : Continuous (fun y => ∑ u, |f u y - f u x|) :=
    continuous_finsetSum _ fun u _ => ((hf u).sub continuous_const).abs
  have hG0 : (∑ u, |f u x - f u x|) = 0 := by simp
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) (hG0 ▸ hG.tendsto x)
  rw [Real.dist_eq]
  exact abs_ciInf_sub_ciInf_le _ _

end RFClamp

/-- **Continuity of the clamped maps** (Step 4 of the proof of Theorem G.5): for `d, θ > 0` the
clamped `𝖳̃` and `σ̃` are continuous jointly in `(l, s, w)`. -/
theorem rf_clamped_continuous {ι : Type} [Fintype ι] (z : ι) {d θ : ℝ} (hd : 0 < d)
    (hθ : 0 < θ) :
    Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.Td d θ q.1 z q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.sigd d θ q.1 q.2.1 z q.2.2) := by
  have : Nonempty ι := ⟨z⟩
  have cw : ∀ a : WIndex ι, Continuous (fun q : ℝ × ℝ × WSpace ι => q.2.2 a) :=
    fun a => (continuous_apply a).comp (continuous_snd.comp continuous_snd)
  have cl : Continuous (fun q : ℝ × ℝ × WSpace ι => q.1) := continuous_fst
  have cs : Continuous (fun q : ℝ × ℝ × WSpace ι => q.2.1) := continuous_fst.comp continuous_snd
  have cLp : ∀ u, Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.Lp q.2.2 u) :=
    fun u => (cw _).max continuous_const
  have cb0 : Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.b0 θ q.2.2) :=
    ((cw _).max continuous_const).add continuous_const
  have cDd : Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.Dd d θ q.1 q.2.2) :=
    (cb0.add (cl.mul (cw _))).max continuous_const
  have cMu : ∀ u, Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.Mu θ q.1 q.2.2 u) :=
    fun u => ((cw _).add (continuous_const.mul (continuous_const.add (cLp u)))).add
      (cl.mul (cw _))
  have hb0 : ∀ q : ℝ × ℝ × WSpace ι, RFClamp.b0 θ q.2.2 ≠ 0 :=
    fun q => (add_pos_of_nonneg_of_pos (le_max_right _ _) hθ).ne'
  have hDd : ∀ q : ℝ × ℝ × WSpace ι, 0 < RFClamp.Dd d θ q.1 q.2.2 :=
    fun q => lt_of_lt_of_le hd (le_max_right _ _)
  have hLp1 : ∀ (q : ℝ × ℝ × WSpace ι) u, 0 < 1 + RFClamp.Lp q.2.2 u :=
    fun q u => add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · refine Continuous.div ?_ (cDd.mul (continuous_const.add (cLp z)))
      (fun q => (mul_pos (hDd q) (hLp1 q z)).ne')
    exact (cw _).sub ((((cw _).add (continuous_const.mul (continuous_const.add (cLp z)))).mul
      (cw _)).div cb0 hb0)
  · have cA2 : Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.A2 d θ q.1 q.2.1 z q.2.2) :=
      ((cDd.pow 2).mul ((continuous_const.sub (cs.mul (cw _))).sub
        (continuous_const.mul (continuous_const.add (cLp z))))).sub
        (continuous_const.mul ((cMu z).pow 2)) |>.add
        ((continuous_const.mul cDd).mul (cMu z))
    have cA1 : Continuous (fun q : ℝ × ℝ × WSpace ι => RFClamp.A1 d θ q.1 q.2.1 z q.2.2) :=
      (((cDd.pow 2).mul (((continuous_const.mul cs).mul ((cw _).add (cl.mul (cw _)))).add
        (continuous_const.mul (cMu z)))).add
        ((continuous_const.mul ((cMu z).pow 2)).mul cDd)).sub
        (((continuous_const.mul cDd).mul (cMu z)).mul
          (cDd.sub ((cw _).add (cl.mul (cw _)))))
    have cinf : Continuous (fun q : ℝ × ℝ × WSpace ι =>
        ⨅ u, RFClamp.Mu θ q.1 q.2.2 u / (1 + RFClamp.Lp q.2.2 u)) :=
      RFClamp.continuous_ciInf fun u => (cMu u).div (continuous_const.add (cLp u))
        (fun q => (hLp1 q u).ne')
    have cS := RFClamp.continuous_supP.comp (cA2.prodMk (cA1.prodMk cinf))
    refine Continuous.sqrt (Continuous.div cS (((continuous_const.add (cLp z)).pow 2).mul
      (cDd.pow 4)) (fun q => ?_))
    exact (mul_pos (pow_pos (hLp1 q z) 2) (pow_pos (hDd q) 4)).ne'

/-- The reconstruction identities behind `rf_clamped_eq`, for a generic experiment `E` with grid
weights `Kg` (reporting position `z`, `Kg z = E.K`) and a point `w` with the coordinates of the
base vector. -/
theorem RFClamp.clamped_eq_gen {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (E : Experiment Ω)
    (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (z : ι) (hKz : Kg z = E.K) (ω : Ω) {θ d : ℝ}
    (hm : 0 < E.m) (hD : d ≤ (E.sample ω).D) (w : WSpace ι)
    (wB : ∀ u, w (Sum.inr (0, u)) = ((E.withK (Kg u)).sample ω).Bhat)
    (wL : ∀ u, w (Sum.inr (1, u)) = ((E.withK (Kg u)).sample ω).Lhat)
    (wN : ∀ u, w (Sum.inr (2, u)) = Real.sqrt (E.m : ℝ) *
      (((E.withK (Kg u)).sample ω).mse
        - (((E.withK (Kg u)).sample ω).Bhat + θ * (1 + ((E.withK (Kg u)).sample ω).Lhat))))
    (w0 : w (Sum.inl 0) = (E.sample ω).a)
    (w1 : w (Sum.inl 1) = E.sigV2 ω)
    (w2 : w (Sum.inl 2) = avgO (fun t => (E.sample ω).fO t * (E.sample ω).fs t))
    (w4 : w (Sum.inl 4) = Real.sqrt (E.m : ℝ) * ((E.sample ω).D - ((E.sample ω).a + θ)))
    (w5 : w (Sum.inl 5) = ((E.sample ω).yO ⬝ᵥ ((E.sample ω).K *ᵥ (E.sample ω).yIS)
      - (E.sample ω).fO ⬝ᵥ ((E.sample ω).K *ᵥ (E.sample ω).fIS)) / Real.sqrt (E.m : ℝ))
    (w6 : w (Sum.inl 6) = Real.sqrt (E.m : ℝ) * ((E.T : ℝ) / (E.m : ℝ) ^ 2
      * eucSq ((E.sample ω).Kᵀ *ᵥ ((E.sample ω).yO - (E.sample ω).fhat)) - w (Sum.inl 3))) :
    RFClamp.Td d θ (1 / Real.sqrt (E.m : ℝ)) z w = E.rfTc θ ω ∧
    RFClamp.sigd d θ (1 / Real.sqrt (E.m : ℝ)) ((E.m : ℝ) / E.T) z w = E.sigHat Kg ω := by
  set S := E.sample ω with hSdef
  set l : ℝ := 1 / Real.sqrt (E.m : ℝ) with hldef
  have hmR : (0 : ℝ) < E.m := Nat.cast_pos.2 hm
  have hsq : 0 < Real.sqrt (E.m : ℝ) := Real.sqrt_pos.2 hmR
  have hl : ∀ x : ℝ, l * (Real.sqrt (E.m : ℝ) * x) = x := fun x => by
    rw [hldef]; field_simp
  have hl2 : ∀ x : ℝ, l * (x / Real.sqrt (E.m : ℝ)) = x / E.m := fun x => by
    rw [hldef, div_mul_div_comm, one_mul, Real.mul_self_sqrt hmR.le]
  have hSz : (E.withK (Kg z)).sample ω = S := by rw [hKz]; rfl
  -- the clamps do nothing on the range of `W`
  have hLp : ∀ u, RFClamp.Lp w u = ((E.withK (Kg u)).sample ω).Lhat := fun u => by
    rw [RFClamp.Lp, wL, max_eq_left (Sample.Lhat_nonneg _)]
  have hLz : RFClamp.Lp w z = S.Lhat := by rw [hLp, hSz]; rfl
  have hb0 : RFClamp.b0 θ w = S.a + θ := by
    rw [RFClamp.b0, w0, max_eq_left (E.a_nonneg ω)]
  have hDd : RFClamp.Dd d θ l w = S.D := by
    rw [RFClamp.Dd, hb0, w4, hl, add_sub_cancel, max_eq_left hD]
  have hMu : ∀ u, RFClamp.Mu θ l w u = ((E.withK (Kg u)).sample ω).mse := fun u => by
    rw [RFClamp.Mu, wB, hLp, wN, hl]; ring
  have hMz : RFClamp.Mu θ l w z = S.mse := by rw [hMu, hSz]; rfl
  refine ⟨?_, ?_⟩
  · rw [RFClamp.Td, hLz, hDd, hb0, wN z, wB z, w4, hSz]
    simp only [Experiment.rfTc, Experiment.mseHat, Experiment.mse0]
    rfl
  · have hxc : RFClamp.xc θ l w = E.xbar Kg ω := by
      have : Nonempty ι := ⟨z⟩
      rw [RFClamp.xc]
      simp_rw [hMu, hLp]
      exact max_eq_right (E.xbar_nonneg Kg ω)
    have hA2 : RFClamp.A2 d θ l ((E.m : ℝ) / E.T) z w = E.pivA2 ω := by
      rw [RFClamp.A2, hDd, hMz, hLz, w1]; rfl
    have hQ : w (Sum.inl 3) + l * w (Sum.inl 6) = E.Qhat ω := by
      rw [w6, hl, add_sub_cancel]
      show _ = (E.T : ℝ) / (E.m : ℝ) ^ 2 * eucSq (S.Kᵀ *ᵥ (S.fhat - S.yO))
      rw [← neg_sub S.yO, Matrix.mulVec_neg]
      simp only [eucSq, Pi.neg_apply, neg_sq]
    have hC : RFClamp.Dd d θ l w - (w (Sum.inl 2) + l * w (Sum.inl 5)) = E.pivC ω := by
      rw [hDd, w2, w5, hl2]
      show _ = S.D - avgO (fun t => S.yO t * S.fhat t)
      congr 1
      simp only [avgO, dotProduct, Sample.fhat, Sample.fs]
      field_simp
      ring
    have hA1 : RFClamp.A1 d θ l ((E.m : ℝ) / E.T) z w = E.pivA1 ω := by
      rw [RFClamp.A1, hQ, hC, hDd, hMz]; rfl
    rw [RFClamp.sigd, hxc, hA2, hA1, hLz, hDd]
    rfl

/-- **The clamped maps reconstruct the actual statistics**: if `T_OOS > 0` and
`D ≥ d > 0`, then at `W¹`, `l = T_OOS^{-1/2}`, `s = T_OOS/T`, the clamped maps equal the
actual `𝖳_n` and `σ̂_{R²}`. -/
theorem rf_clamped_eq {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (R : RFCltDesign Ω ι)
    {d : ℝ} (hd : 0 < d) (n : ℕ) (hm : 0 < R.m n) (ω : Ω)
    (hD : d ≤ ((R.E1 n).sample ω).D) :
    RFClamp.Td d (R.σ n ^ 2) (1 / Real.sqrt (R.m n : ℝ)) R.z (R.W1 n ω)
        = (R.E1 n).rfTc (R.σ n ^ 2) ω ∧
    RFClamp.sigd d (R.σ n ^ 2) (1 / Real.sqrt (R.m n : ℝ)) ((R.m n : ℝ) / R.T n) R.z (R.W1 n ω)
        = R.hat n ω := by
  have _ := hd  -- `d > 0` is used by the continuity statement, not by the identities
  exact RFClamp.clamped_eq_gen (R.E1 n) (R.Kg1 n) R.z rfl ω hm hD (R.W1 n ω) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl

/-! ## Theorem G.5, Step 1: the Gaussian-interpolation transfer

Steps 1–2 of the proof of Theorem G.5. At a fixed exogenous
state the base vector is `W(x, υ) = W_f(f, x, K(υ))` (`RFCltDesign.W_eq_tWf`), a polynomial
(temperate growth, `RFCltDesign.htg_tWf`) in the means `f`, the label shocks `x` and the grid
weights `K = (K_u(υ))_u`; the weights have polynomially bounded values and increments
(`RFCltDesign.polyLip_tKX`) and are differentiable a.e. (`ae_differentiableAt_tKX`).
Then `g ∘ W` satisfies Lemma G.1 (`RFTransfer.gaussInterpHyp_lift`), the mixed chain rule
gives the contraction by `𝖲⁽¹⁾`, `𝖲⁽²⁾` (`RFTransfer.mixed_sum_bound`) and Lemma G.1 gives
the fiber comparison (`RFTransfer.fiber_bound`, `RFCltDesign.fiber_tW`). -/

namespace RFTransfer

open Gauss

/-! ### Temperate growth: coordinate maps -/

section TG
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

@[fun_prop] theorem htg_fst {f : E → F × G} (hf : f.HasTemperateGrowth) :
    (fun x => (f x).1).HasTemperateGrowth :=
  (ContinuousLinearMap.fst ℝ F G).hasTemperateGrowth.comp hf

@[fun_prop] theorem htg_snd {f : E → F × G} (hf : f.HasTemperateGrowth) :
    (fun x => (f x).2).HasTemperateGrowth :=
  (ContinuousLinearMap.snd ℝ F G).hasTemperateGrowth.comp hf

theorem htg_apply {ι : Type*} [Fintype ι] {f : E → ι → F}
    (hf : f.HasTemperateGrowth) (i : ι) : (fun x => f x i).HasTemperateGrowth :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).hasTemperateGrowth.comp hf

@[fun_prop] theorem htg_prodMk {f : E → F} {g : E → G} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : (fun x => (f x, g x)).HasTemperateGrowth := by
  have h : (fun x => (f x, g x)) = fun x => ContinuousLinearMap.inl ℝ F G (f x)
      + ContinuousLinearMap.inr ℝ F G (g x) := by
    funext x; simp
  rw [h]
  exact ((ContinuousLinearMap.inl ℝ F G).hasTemperateGrowth.comp hf).add
    ((ContinuousLinearMap.inr ℝ F G).hasTemperateGrowth.comp hg)

@[fun_prop] theorem htg_eval {ι : Type*} [Fintype ι] (i : ι) :
    (fun f : ι → F => f i).HasTemperateGrowth :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).hasTemperateGrowth

/-- A function into `a → ℝ` has temperate growth if all its coordinates have. -/
theorem htg_pi {a : Type*} [Fintype a] [DecidableEq a] {f : E → a → ℝ}
    (hf : ∀ b, (fun x => f x b).HasTemperateGrowth) : f.HasTemperateGrowth := by
  have h : f = fun x => ∑ b, f x b • (Pi.single b 1 : a → ℝ) := by
    funext x
    exact pi_eq_sum_univ' (f x)
  rw [h]
  exact Function.HasTemperateGrowth.sum fun b _ =>
    (hf b).smul (Function.HasTemperateGrowth.const _)

/-- The derivative in a fixed direction of a function of temperate growth. -/
theorem htg_fderiv_apply {f : E → ℝ} (hf : f.HasTemperateGrowth) (w : E) :
    (fun p => fderiv ℝ f p w).HasTemperateGrowth := by
  have h1 : (fderiv ℝ f).HasTemperateGrowth := by
    refine ⟨(contDiff_infty_iff_fderiv.1 hf.1).2, fun n => ?_⟩
    obtain ⟨k, C, h⟩ := hf.2 (n + 1)
    exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasTemperateGrowth.comp h1

/-- Polynomial bounds on a function of temperate growth and its first two derivatives. -/
theorem htg_bound {f : E → ℝ} (hf : f.HasTemperateGrowth) :
    ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ p, ‖f p‖ ≤ A * (1 + ‖p‖) ^ k ∧
      ‖fderiv ℝ f p‖ ≤ A * (1 + ‖p‖) ^ k ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ A * (1 + ‖p‖) ^ k := by
  obtain ⟨k, C, hC, h⟩ := hf.norm_iteratedFDeriv_le_uniform 2
  refine ⟨C, k, hC, fun p => ⟨?_, ?_, ?_⟩⟩
  · simpa [norm_iteratedFDeriv_zero] using h 0 (by norm_num) p
  · simpa [norm_iteratedFDeriv_one] using h 1 (by norm_num) p
  · have := h 2 le_rfl p
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
    exact this

theorem htg_contDiff {f : E → F} (hf : f.HasTemperateGrowth) (n : ℕ) : ContDiff ℝ n f :=
  contDiff_infty.1 hf.1 n

theorem htg_differentiable {f : E → F} (hf : f.HasTemperateGrowth) : Differentiable ℝ f :=
  hf.1.differentiable (by simp)

end TG

/-! ### Functions of `(x, K(υ))` -/

section Calc
variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `G(x, υ) = Φ(x, K(υ))`. -/
def lift (Φ : Shock N × F → ℝ) (KX : Shock N → F) : ShockPair N → ℝ := fun q => Φ (q.1, KX q.2)

/-- `K` has polynomial growth and polynomially Lipschitz increments. -/
def PolyLip (KX : Shock N → F) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ v v' : Shock N, ‖KX v‖ ≤ C * (1 + ‖v‖) ^ k ∧
    ‖KX v' - KX v‖ ≤ C * (1 + ‖v‖ + ‖v'‖) ^ k * ‖v' - v‖

theorem PolyLip.locallyLipschitz {KX : Shock N → F} (h : PolyLip KX) : LocallyLipschitz KX := by
  obtain ⟨C, k, hC, h⟩ := h
  intro v
  refine ⟨(C * (3 + 2 * ‖v‖) ^ k).toNNReal, Metric.ball v 1, Metric.ball_mem_nhds v one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Metric.mem_ball, dist_eq_norm] at ha hb
  have ha' : ‖a‖ ≤ ‖v‖ + 1 := by linarith [norm_le_norm_add_norm_sub' a v]
  have hb' : ‖b‖ ≤ ‖v‖ + 1 := by linarith [norm_le_norm_add_norm_sub' b v]
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hab : 1 + ‖b‖ + ‖a‖ ≤ 3 + 2 * ‖v‖ := by linarith
  calc ‖KX a - KX b‖ ≤ C * (1 + ‖b‖ + ‖a‖) ^ k * ‖a - b‖ := (h b a).2
    _ ≤ C * (3 + 2 * ‖v‖) ^ k * ‖a - b‖ := by gcongr

theorem PolyLip.continuous {KX : Shock N → F} (h : PolyLip KX) : Continuous KX :=
  h.locallyLipschitz.continuous

theorem hasDerivAt_pair_update (x : Shock N) (i : Fin N) (t : ℝ) (K : F) :
    HasDerivAt (fun s => (Function.update x i s, K)) ((Pi.single i 1 : Shock N), (0 : F)) t :=
  (hasDerivAt_update x i t).prodMk (hasDerivAt_const t K)

/-- `∂ˣᵢ Φ(x, K(υ)) = DΦ(x, K(υ))[eᵢ, 0]`. -/
theorem dx_lift {Φ : Shock N × F → ℝ} (hΦ : Differentiable ℝ Φ) (KX : Shock N → F) (i : Fin N) :
    dx i (lift Φ KX) = lift (fun p => fderiv ℝ Φ p ((Pi.single i 1 : Shock N), (0 : F))) KX := by
  funext q
  have h := (hΦ _).hasFDerivAt.comp_hasDerivAt (q.1 i)
    (hasDerivAt_pair_update q.1 i (q.1 i) (KX q.2))
  simp only [Function.update_eq_self] at h
  exact h.deriv

/-- At a differentiability point of `K`: `∂ᵛᵢ Φ(x, K(υ)) = DΦ(x, K(υ))[0, DK(υ)eᵢ]`. -/
theorem dv_lift {Φ : Shock N × F → ℝ} (hΦ : Differentiable ℝ Φ) {KX : Shock N → F} (i : Fin N)
    (x : Shock N) {v : Shock N} (hK : DifferentiableAt ℝ KX v) :
    dv i (lift Φ KX) (x, v) =
      fderiv ℝ Φ (x, KX v) ((0 : Shock N), fderiv ℝ KX v (Pi.single i 1)) := by
  have hK2 : HasFDerivAt KX (fderiv ℝ KX v) (Function.update v i (v i)) := by
    rw [Function.update_eq_self]; exact hK.hasFDerivAt
  have h3 := hK2.comp_hasDerivAt (v i) (hasDerivAt_update v i (v i))
  have h4 := (hasDerivAt_const (v i) x).prodMk h3
  have h5 := (hΦ _).hasFDerivAt.comp_hasDerivAt (v i) h4
  simp only [Function.comp_apply, Function.update_eq_self] at h5
  exact h5.deriv

theorem dv_eq_lineDeriv (i : Fin N) (G : ShockPair N → ℝ) (p : ShockPair N) :
    dv i G p = lineDeriv ℝ G p ((0 : Shock N), (Pi.single i 1 : Shock N)) := by
  simp only [dv, coordDeriv_eq_lineDeriv, lineDeriv]
  congr 1
  funext t
  congr 1
  ext <;> simp

theorem measurable_dv (i : Fin N) {G : ShockPair N → ℝ} (hG : Continuous G) :
    Measurable (dv i G) := by
  rw [funext (dv_eq_lineDeriv i G)]
  exact measurable_lineDeriv hG

theorem norm_update_sub_le (v : Shock N) (i : Fin N) (t t' : ℝ) :
    ‖Function.update v i t - Function.update v i t'‖ ≤ |t - t'| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [Real.norm_eq_abs]
  · simp [Function.update_of_ne hj]

theorem norm_update_le (v : Shock N) (i : Fin N) {t : ℝ} (ht : |t - v i| ≤ 1) :
    ‖Function.update v i t‖ ≤ ‖v‖ + 1 := by
  have h := norm_update_sub_le v i t (v i)
  rw [Function.update_eq_self] at h
  linarith [norm_le_norm_add_norm_sub' (Function.update v i t) v]

/-- Mean-value bound in the second argument. -/
theorem seg_bound {Φ : Shock N × F → ℝ} (hΦ : Differentiable ℝ Φ) {A : ℝ} {a : ℕ} (hA : 0 ≤ A)
    (hd : ∀ p, ‖fderiv ℝ Φ p‖ ≤ A * (1 + ‖p‖) ^ a) (x : Shock N) (K1 K2 : F) :
    |Φ (x, K2) - Φ (x, K1)| ≤ A * (2 * (1 + ‖x‖ + ‖K1‖ + ‖K2‖)) ^ a * ‖K2 - K1‖ := by
  have hxK : ‖((x, K1) : Shock N × F)‖ ≤ ‖x‖ + ‖K1‖ := by
    rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg K1]) (by linarith [norm_nonneg x])
  have hs : ∀ q ∈ Metric.closedBall ((x, K1) : Shock N × F) ‖K2 - K1‖,
      ‖fderiv ℝ Φ q‖ ≤ A * (2 * (1 + ‖x‖ + ‖K1‖ + ‖K2‖)) ^ a := by
    intro q hq
    rw [mem_closedBall_iff_norm] at hq
    have h1 : ‖q‖ ≤ ‖x‖ + ‖K1‖ + ‖K2 - K1‖ := by
      linarith [norm_le_norm_add_norm_sub' q (x, K1)]
    have h2 : ‖K2 - K1‖ ≤ ‖K1‖ + ‖K2‖ := by linarith [norm_sub_le K2 K1]
    refine (hd q).trans ?_
    gcongr
    linarith [norm_nonneg x, norm_nonneg K1, norm_nonneg K2]
  have hy : ((x, K2) : Shock N × F) ∈ Metric.closedBall ((x, K1) : Shock N × F) ‖K2 - K1‖ := by
    rw [mem_closedBall_iff_norm]; simp [Prod.norm_def]
  have := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun q _ => hΦ q) hs
    (Metric.mem_closedBall_self (norm_nonneg _)) hy
  simpa [Prod.norm_def, Real.norm_eq_abs] using this

/-- `1 + ‖(x, K)‖ ≤ (1 + C)(1 + ‖p‖)^{k+1}` when `‖K‖ ≤ C(1 + ‖υ‖)^k`, `p = (x, υ)`. -/
theorem one_add_norm_pair_le {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (p : ShockPair N) {K : F}
    (hK : ‖K‖ ≤ C * (1 + ‖p.2‖) ^ k) :
    1 + ‖((p.1, K) : Shock N × F)‖ ≤ (1 + C) * (1 + ‖p‖) ^ (k + 1) := by
  have hR : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hxK : ‖((p.1, K) : Shock N × F)‖ ≤ ‖p.1‖ + ‖K‖ := by
    rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg K]) (by linarith [norm_nonneg p.1])
  have hk1 : 1 + ‖p‖ ≤ (1 + ‖p‖) ^ (k + 1) := by
    calc 1 + ‖p‖ = (1 + ‖p‖) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hk2 : (1 + ‖p.2‖) ^ k ≤ (1 + ‖p‖) ^ (k + 1) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) k).trans (pow_le_pow_right₀ hR (by omega))
  nlinarith [mul_le_mul_of_nonneg_left hk2 hC]

/-- A polynomially bounded `Φ` composed with `(x, K(υ))` has polynomial growth. -/
theorem polyGrowth_lift {Φ : Shock N × F → ℝ} {A : ℝ} {a : ℕ} (hA : 0 ≤ A)
    (hb : ∀ p, ‖Φ p‖ ≤ A * (1 + ‖p‖) ^ a) {KX : Shock N → F} (hK : PolyLip KX) :
    PolyGrowth (lift Φ KX) := by
  obtain ⟨C, k, hC, h⟩ := hK
  refine ⟨A * (1 + C) ^ a, (k + 1) * a, by positivity, fun p => ?_⟩
  have hp := one_add_norm_pair_le hC p (h p.2 p.2).1
  calc |lift Φ KX p| ≤ A * (1 + ‖((p.1, KX p.2) : Shock N × F)‖) ^ a := by
        rw [← Real.norm_eq_abs]; exact hb _
    _ ≤ A * ((1 + C) * (1 + ‖p‖) ^ (k + 1)) ^ a := by gcongr
    _ = A * (1 + C) ^ a * (1 + ‖p‖) ^ ((k + 1) * a) := by rw [mul_pow, ← pow_mul]; ring

/-- The `υᵢ`-derivative of `Φ(x, K(υ))` (where it exists) has polynomial growth. -/
theorem polyGrowth_dv_lift {Φ : Shock N × F → ℝ} (hΦ : Differentiable ℝ Φ) {A : ℝ} {a : ℕ}
    (hA : 0 ≤ A) (hd : ∀ p, ‖fderiv ℝ Φ p‖ ≤ A * (1 + ‖p‖) ^ a) {KX : Shock N → F}
    (hK : PolyLip KX) (i : Fin N) : PolyGrowth (dv i (lift Φ KX)) := by
  obtain ⟨C, k, hC, h⟩ := hK
  set B : ℝ := A * (2 * (1 + 2 * (C * 2 ^ k))) ^ a * (C * 3 ^ k)
  refine ⟨B, (k + 1) * a + k, by positivity, fun p => ?_⟩
  obtain ⟨x, v⟩ := p
  have hR : 1 ≤ 1 + ‖((x, v) : ShockPair N)‖ := by linarith [norm_nonneg ((x, v) : ShockPair N)]
  set R := 1 + ‖((x, v) : ShockPair N)‖ with hRdef
  have hx : ‖x‖ ≤ ‖((x, v) : ShockPair N)‖ := norm_fst_le (x, v)
  have hv : ‖v‖ ≤ ‖((x, v) : ShockPair N)‖ := norm_snd_le (x, v)
  set L : ℝ := A * (2 * (1 + ‖x‖ + 2 * (C * (2 + ‖v‖) ^ k))) ^ a * (C * (3 + 2 * ‖v‖) ^ k)
  have hL0 : 0 ≤ L := by positivity
  -- Lipschitz bound of `t ↦ Φ(x, K(update υ i t))` near `υᵢ`
  have hlip : LipschitzOnWith L.toNNReal (fun t => Φ (x, KX (Function.update v i t)))
      (Icc (v i - 1) (v i + 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    have hut : ‖Function.update v i t‖ ≤ ‖v‖ + 1 :=
      norm_update_le v i (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hut' : ‖Function.update v i t'‖ ≤ ‖v‖ + 1 :=
      norm_update_le v i (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
    have hK1 : ‖KX (Function.update v i t)‖ ≤ C * (2 + ‖v‖) ^ k :=
      (h (Function.update v i t) 0).1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) k) hC)
    have hK2 : ‖KX (Function.update v i t')‖ ≤ C * (2 + ‖v‖) ^ k :=
      (h (Function.update v i t') 0).1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) k) hC)
    have hKd : ‖KX (Function.update v i t) - KX (Function.update v i t')‖
        ≤ C * (3 + 2 * ‖v‖) ^ k * |t - t'| := by
      refine (h _ _).2.trans ?_
      have h3 : 1 + ‖Function.update v i t'‖ + ‖Function.update v i t‖ ≤ 3 + 2 * ‖v‖ := by
        linarith
      have h4 := norm_update_sub_le v i t t'
      gcongr
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
    have hsum : 1 + ‖x‖ + ‖KX (Function.update v i t')‖ + ‖KX (Function.update v i t)‖
        ≤ 1 + ‖x‖ + 2 * (C * (2 + ‖v‖) ^ k) := by linarith
    calc |Φ (x, KX (Function.update v i t)) - Φ (x, KX (Function.update v i t'))|
        ≤ A * (2 * (1 + ‖x‖ + ‖KX (Function.update v i t')‖ + ‖KX (Function.update v i t)‖))
            ^ a * ‖KX (Function.update v i t) - KX (Function.update v i t')‖ :=
          seg_bound hΦ hA hd x _ _
      _ ≤ A * (2 * (1 + ‖x‖ + 2 * (C * (2 + ‖v‖) ^ k))) ^ a
            * (C * (3 + 2 * ‖v‖) ^ k * |t - t'|) := by gcongr
      _ = L * |t - t'| := by ring
  have hderiv : |dv i (lift Φ KX) (x, v)| ≤ L := by
    have := norm_deriv_le_of_lipschitzOn
      (Icc_mem_nhds (show v i - 1 < v i by linarith) (show v i < v i + 1 by linarith)) hlip
    rw [Real.coe_toNNReal _ hL0, Real.norm_eq_abs] at this
    exact this
  refine hderiv.trans ?_
  -- `L ≤ B R^{(k+1)a + k}`
  have h2v : 2 + ‖v‖ ≤ 2 * R := by linarith
  have h3v : 3 + 2 * ‖v‖ ≤ 3 * R := by linarith
  have hRk : R ^ k ≤ R ^ (k + 1) := pow_le_pow_right₀ hR (by omega)
  have hR1 : R ≤ R ^ (k + 1) := by
    calc R = R ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hA1 : 1 + ‖x‖ + 2 * (C * (2 + ‖v‖) ^ k) ≤ (1 + 2 * (C * 2 ^ k)) * R ^ (k + 1) := by
    have : (2 + ‖v‖) ^ k ≤ 2 ^ k * R ^ k := by rw [← mul_pow]; gcongr
    have : C * (2 + ‖v‖) ^ k ≤ C * 2 ^ k * R ^ (k + 1) := by
      calc C * (2 + ‖v‖) ^ k ≤ C * (2 ^ k * R ^ k) := by gcongr
        _ ≤ C * (2 ^ k * R ^ (k + 1)) := by gcongr
        _ = _ := by ring
    nlinarith
  calc L = A * (2 * (1 + ‖x‖ + 2 * (C * (2 + ‖v‖) ^ k))) ^ a * (C * (3 + 2 * ‖v‖) ^ k) := rfl
    _ ≤ A * (2 * ((1 + 2 * (C * 2 ^ k)) * R ^ (k + 1))) ^ a * (C * (3 * R) ^ k) := by
        gcongr
    _ = B * R ^ ((k + 1) * a + k) := by
        simp only [B, mul_pow, pow_add, pow_mul]; ring

end Calc

/-! ### Lemma G.1 hypotheses for `Φ(x, K(υ))` -/

section Hyp
variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lift_continuous {Φ : Shock N × F → ℝ} (hΦ : Continuous Φ) {KX : Shock N → F}
    (hK : PolyLip KX) : Continuous (lift Φ KX) :=
  hΦ.comp (continuous_fst.prodMk (hK.continuous.comp continuous_snd))

theorem lift_locLip {Φ : Shock N × F → ℝ} (hΦ : LocallyLipschitz Φ) {KX : Shock N → F}
    (hK : PolyLip KX) : LocallyLipschitz (lift Φ KX) :=
  hΦ.comp (LocallyLipschitz.prodMk LipschitzWith.prod_fst.locallyLipschitz
    (hK.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz))

theorem htg_polyGrowth_lift {Φ : Shock N × F → ℝ} (hΦ : Φ.HasTemperateGrowth) {KX : Shock N → F}
    (hK : PolyLip KX) : PolyGrowth (lift Φ KX) := by
  obtain ⟨A, a, hA, h⟩ := htg_bound hΦ
  exact polyGrowth_lift hA (fun p => (h p).1) hK

theorem htg_polyGrowth_dv_lift {Φ : Shock N × F → ℝ} (hΦ : Φ.HasTemperateGrowth)
    {KX : Shock N → F} (hK : PolyLip KX) (i : Fin N) : PolyGrowth (dv i (lift Φ KX)) := by
  obtain ⟨A, a, hA, h⟩ := htg_bound hΦ
  exact polyGrowth_dv_lift (htg_differentiable hΦ) hA (fun p => (h p).2.1) hK i

/-- `Φ(x, K(υ))` satisfies the hypotheses of Lemma G.1 when `Φ` has temperate growth and `K`
has polynomially Lipschitz increments. -/
theorem gaussInterpHyp_lift {Φ : Shock N × F → ℝ} (hΦ : Φ.HasTemperateGrowth)
    {KX : Shock N → F} (hK : PolyLip KX) : GaussInterpHyp (lift Φ KX) := by
  have hd := htg_differentiable hΦ
  let e : Fin N → Shock N × F := fun i => ((Pi.single i 1 : Shock N), (0 : F))
  have h1 : ∀ i, (fun p => fderiv ℝ Φ p (e i)).HasTemperateGrowth :=
    fun i => htg_fderiv_apply hΦ _
  have h2 : ∀ i, (fun p => fderiv ℝ (fun p => fderiv ℝ Φ p (e i)) p (e i)).HasTemperateGrowth :=
    fun i => htg_fderiv_apply (h1 i) _
  have hdx : ∀ i, dx i (lift Φ KX) = lift (fun p => fderiv ℝ Φ p (e i)) KX :=
    fun i => dx_lift hd KX i
  have hdxx : ∀ i, dx i (dx i (lift Φ KX))
      = lift (fun p => fderiv ℝ (fun p => fderiv ℝ Φ p (e i)) p (e i)) KX := fun i => by
    rw [hdx i, dx_lift (htg_differentiable (h1 i))]
  refine ⟨fun v => ?_, lift_continuous hΦ.1.continuous hK, fun i => ?_, fun i => ?_,
    fun i => ?_, htg_polyGrowth_lift hΦ hK, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · show ContDiff ℝ 2 (fun x => Φ (x, KX v))
    exact (htg_contDiff hΦ 2).comp (contDiff_id.prodMk contDiff_const)
  · rw [hdx i]; exact lift_continuous (h1 i).1.continuous hK
  · rw [hdxx i]; exact lift_continuous (h2 i).1.continuous hK
  · rw [hdx i]; exact lift_locLip (htg_contDiff (h1 i) 1).locallyLipschitz hK
  · rw [hdx i]; exact htg_polyGrowth_lift (h1 i) hK
  · rw [hdxx i]; exact htg_polyGrowth_lift (h2 i) hK
  · show PolyGrowth (dv i (dx i (lift Φ KX)))
    rw [hdx i]; exact htg_polyGrowth_dv_lift (h1 i) hK i

end Hyp

/-! ### The mixed chain rule and the contraction -/

section Contraction
variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Euclidean norm of `𝖲⁽¹⁾ = ∑ₜ ∂ᵛₜ∂ˣₜ W`. -/
noncomputable def S1g (W : ShockPair N → a → ℝ) (q : ShockPair N) : ℝ :=
  Real.sqrt (∑ b, (∑ t, mixedPartial t (fun q' => W q' b) q) ^ 2)

/-- Frobenius norm of `𝖲⁽²⁾ = ∑ₜ ∂ˣₜW (∂ᵛₜW)'`. -/
noncomputable def S2g (W : ShockPair N → a → ℝ) (q : ShockPair N) : ℝ :=
  Real.sqrt (∑ b, ∑ c, (∑ t, dx t (fun q' => W q' b) q * dv t (fun q' => W q' c) q) ^ 2)

/-- `sup_{0 ≤ ρ < 1} E[S(ζ, υ^ρ)]`, `ℝ≥0∞`-valued. -/
noncomputable def Cg (S : ShockPair N → ℝ) : ℝ≥0∞ :=
  ⨆ ρ : Ico (0 : ℝ) 1, ∫⁻ q, ENNReal.ofReal (S (q.1, interp ρ.1 q.1 q.2)) ∂((γ N).prod (γ N))

theorem fderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → a → ℝ}
    {p : E} (hf : DifferentiableAt ℝ f p) (b : a) (w : E) :
    fderiv ℝ (fun q => f q b) p w = fderiv ℝ f p w b := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : a => ℝ) b).hasFDerivAt.comp p
    hf.hasFDerivAt
  rw [show (fun q => f q b) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : a => ℝ) b) ∘ f
    from rfl, h.fderiv]
  rfl

/-- Second derivative of a composite in two fixed directions. -/
theorem fderiv_fderiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (a → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) {f : E → a → ℝ} (hf : ContDiff ℝ 2 f) (e w p : E) :
    fderiv ℝ (fun p' => fderiv ℝ (fun q => g (f q)) p' e) p w
      = fderiv ℝ g (f p) (fderiv ℝ (fun p' => fderiv ℝ f p' e) p w)
        + fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p w) (fderiv ℝ f p e) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hf1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have heq : (fun p' => fderiv ℝ (fun q => g (f q)) p' e)
      = fun p' => fderiv ℝ g (f p') (fderiv ℝ f p' e) := by
    funext p'
    rw [fderiv_fun_comp p' (hgd _) (hfd _)]
    rfl
  rw [heq]
  have hc : HasFDerivAt (fun p' => fderiv ℝ g (f p'))
      ((fderiv ℝ (fderiv ℝ g) (f p)).comp (fderiv ℝ f p)) p :=
    (hg1 _).hasFDerivAt.comp p (hfd p).hasFDerivAt
  have hu : HasFDerivAt (fun p' => fderiv ℝ f p' e) (fderiv ℝ (fun p' => fderiv ℝ f p' e) p) p :=
    ((hf1 p).clm_apply (differentiableAt_const e)).hasFDerivAt
  rw [(hc.clm_apply hu).fderiv]
  simp

theorem bilin_expand (H : (a → ℝ) →L[ℝ] (a → ℝ) →L[ℝ] ℝ) (u w : a → ℝ) :
    H u w = ∑ b, ∑ c, u b * w c * H (Pi.single b 1) (Pi.single c 1) := by
  have hw : ∀ y, H y w = ∑ c, w c * H y (Pi.single c 1) := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum, map_smul]
  have hu : H u w = ∑ b, u b * H (Pi.single b 1) w := by
    show H.flip w u = _
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp [map_sum, map_smul]
  rw [hu]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem abs_le_sqrt_sum (s : a → ℝ) (b : a) : |s b| ≤ Real.sqrt (∑ c, s c ^ 2) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun c => s c ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ b))

theorem norm_le_sqrt_sum (s : a → ℝ) : ‖s‖ ≤ Real.sqrt (∑ c, s c ^ 2) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b => by
    rw [Real.norm_eq_abs]; exact abs_le_sqrt_sum s b

theorem abs_le_sqrt_sum2 (s : a → a → ℝ) (b c : a) :
    |s b c| ≤ Real.sqrt (∑ b', ∑ c', s b' c' ^ 2) := by
  refine Real.abs_le_sqrt ?_
  calc s b c ^ 2 ≤ ∑ c', s b c' ^ 2 :=
        Finset.single_le_sum (f := fun c' => s b c' ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ c)
    _ ≤ ∑ b', ∑ c', s b' c' ^ 2 :=
        Finset.single_le_sum (f := fun b' => ∑ c', s b' c' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)

/-- **Mixed chain rule and contraction** (Step 1 of the proof of Theorem G.5): at a point where
`K` is differentiable, `∑ₜ ∂ᵛₜ∂ˣₜ g(W) = Dg(W)[𝖲⁽¹⁾] + ∑_{bc} D²g(W)[e_b, e_c] 𝖲⁽²⁾_{cb}`, summed
over `t` before norms are taken, hence `|∑ₜ ∂ᵛₜ∂ˣₜ g(W)| ≤ M₁ ‖𝖲⁽¹⁾‖ + M₂ k² ‖𝖲⁽²⁾‖_F`. -/
theorem mixed_sum_bound (Wf : Shock N × F → a → ℝ)
    (hW : ∀ b, (fun p => Wf p b).HasTemperateGrowth) (KX : Shock N → F)
    {g : (a → ℝ) → ℝ} (hg : g.HasTemperateGrowth) {M1 M2 : ℝ}
    (h1 : ∀ w, ‖fderiv ℝ g w‖ ≤ M1) (h2 : ∀ w, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ M2)
    (x v : Shock N) (hK : DifferentiableAt ℝ KX v) :
    |∑ t, mixedPartial t (lift (fun p => g (Wf p)) KX) (x, v)|
      ≤ M1 * S1g (fun q => Wf (q.1, KX q.2)) (x, v)
        + M2 * (Fintype.card a : ℝ) ^ 2 * S2g (fun q => Wf (q.1, KX q.2)) (x, v) := by
  have hWt : Wf.HasTemperateGrowth := htg_pi hW
  have hW2 : ContDiff ℝ 2 Wf := by exact_mod_cast htg_contDiff hWt 2
  have hg2 : ContDiff ℝ 2 g := by exact_mod_cast htg_contDiff hg 2
  have hWd : Differentiable ℝ Wf := htg_differentiable hWt
  have hW1 : Differentiable ℝ (fderiv ℝ Wf) :=
    (hW2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hM1 : 0 ≤ M1 := (norm_nonneg (fderiv ℝ g 0)).trans (h1 0)
  have hM2 : 0 ≤ M2 := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h2 0)
  have hΨ : (fun p => g (Wf p)).HasTemperateGrowth := hg.comp hWt
  have hUd : ∀ t : Fin N, Differentiable ℝ
      (fun p' => fderiv ℝ Wf p' ((Pi.single t 1 : Shock N), (0 : F))) :=
    fun t => hW1.clm_apply (differentiable_const _)
  -- coordinates of the first and mixed derivatives of `W`
  have hA : ∀ t b, dx t (fun q' => Wf (q'.1, KX q'.2) b) (x, v)
      = fderiv ℝ Wf (x, KX v) ((Pi.single t 1 : Shock N), (0 : F)) b := by
    intro t b
    have := congrFun (dx_lift (htg_differentiable (hW b)) KX t) (x, v)
    show dx t (lift (fun p => Wf p b) KX) (x, v) = _
    rw [this]
    exact fderiv_coord (hWd _) b _
  have hB : ∀ t b, dv t (fun q' => Wf (q'.1, KX q'.2) b) (x, v)
      = fderiv ℝ Wf (x, KX v) ((0 : Shock N), fderiv ℝ KX v (Pi.single t 1)) b := by
    intro t b
    rw [show (fun q' : ShockPair N => Wf (q'.1, KX q'.2) b) = lift (fun p' => Wf p' b) KX
      from rfl, dv_lift (htg_differentiable (hW b)) t x hK, fderiv_coord (hWd _)]
  have hV : ∀ t b, mixedPartial t (fun q' => Wf (q'.1, KX q'.2) b) (x, v)
      = fderiv ℝ (fun p' => fderiv ℝ Wf p' ((Pi.single t 1 : Shock N), (0 : F))) (x, KX v)
          ((0 : Shock N), fderiv ℝ KX v (Pi.single t 1)) b := by
    intro t b
    have hU : (fun p' => fderiv ℝ (fun p'' => Wf p'' b) p' ((Pi.single t 1 : Shock N), (0 : F)))
        = fun p' => fderiv ℝ Wf p' ((Pi.single t 1 : Shock N), (0 : F)) b :=
      funext fun p' => fderiv_coord (hWd _) b _
    simp only [mixedPartial]
    rw [show (fun q' : ShockPair N => Wf (q'.1, KX q'.2) b) = lift (fun p' => Wf p' b) KX
      from rfl, dx_lift (htg_differentiable (hW b)) KX t, hU,
      dv_lift (differentiable_pi.1 (hUd t) b) t x hK, fderiv_coord ((hUd t) _)]
  have hD : ∀ t, mixedPartial t (lift (fun p => g (Wf p)) KX) (x, v)
      = fderiv ℝ g (Wf (x, KX v))
          (fderiv ℝ (fun p' => fderiv ℝ Wf p' ((Pi.single t 1 : Shock N), (0 : F))) (x, KX v)
            ((0 : Shock N), fderiv ℝ KX v (Pi.single t 1)))
        + fderiv ℝ (fderiv ℝ g) (Wf (x, KX v))
          (fderiv ℝ Wf (x, KX v) ((0 : Shock N), fderiv ℝ KX v (Pi.single t 1)))
          (fderiv ℝ Wf (x, KX v) ((Pi.single t 1 : Shock N), (0 : F))) := by
    intro t
    simp only [mixedPartial]
    rw [dx_lift (htg_differentiable hΨ) KX t,
      dv_lift (htg_differentiable (htg_fderiv_apply hΨ _)) t x hK, fderiv_fderiv_comp hg2 hW2]
  set H := fderiv ℝ (fderiv ℝ g) (Wf (x, KX v)) with hH
  set Dg := fderiv ℝ g (Wf (x, KX v)) with hDg
  set s1 : a → ℝ := fun b => ∑ t, mixedPartial t (fun q' => Wf (q'.1, KX q'.2) b) (x, v)
  set s2 : a → a → ℝ := fun b c =>
    ∑ t, dx t (fun q' => Wf (q'.1, KX q'.2) b) (x, v) * dv t (fun q' => Wf (q'.1, KX q'.2) c) (x, v)
  have hsum : ∑ t, mixedPartial t (lift (fun p => g (Wf p)) KX) (x, v)
      = Dg s1 + ∑ b, ∑ c, H (Pi.single b 1) (Pi.single c 1) * s2 c b := by
    simp only [hD, Finset.sum_add_distrib]
    congr 1
    · rw [← map_sum]
      congr 1
      funext b
      rw [Finset.sum_apply]
      simp only [s1, hV]
    · simp only [bilin_expand H (fderiv ℝ Wf (x, KX v) _) (fderiv ℝ Wf (x, KX v) _), s2, hA, hB,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  rw [hsum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    refine (Dg.le_opNorm s1).trans (mul_le_mul (h1 _) (norm_le_sqrt_sum s1) (norm_nonneg _) hM1)
  · have hS : ∀ b c, |H (Pi.single b 1) (Pi.single c 1) * s2 c b|
        ≤ M2 * S2g (fun q => Wf (q.1, KX q.2)) (x, v) := by
      intro b c
      rw [abs_mul]
      refine mul_le_mul ?_ (abs_le_sqrt_sum2 s2 c b) (abs_nonneg _) hM2
      rw [← Real.norm_eq_abs]
      refine (H.le_opNorm₂ _ _).trans ?_
      simp only [Pi.norm_single, norm_one, mul_one]
      exact h2 _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hS b c).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end Contraction

/-! ### Fiber comparison at a fixed exogenous state (Step 1 of the proof of Theorem G.5) -/

section Fiber
variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a : Type*} [Fintype a] [DecidableEq a]

theorem norm_interp_le {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (x y : Shock N) :
    ‖interp ρ x y‖ ≤ ‖x‖ + ‖y‖ := by
  unfold interp
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hρ.2
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    calc Real.sqrt (1 - ρ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [hρ.1])
      _ = 1 := Real.sqrt_one

theorem polyGrowth_comp_interp {f : ShockPair N → ℝ} (hf : PolyGrowth f) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : PolyGrowth (fun q : ShockPair N => f (q.1, interp ρ q.1 q.2)) := by
  obtain ⟨C, k, hC, h⟩ := hf
  refine ⟨C * 2 ^ k, k, by positivity, fun q => (h _).trans ?_⟩
  have h1 : ‖((q.1, interp ρ q.1 q.2) : ShockPair N)‖ ≤ 2 * ‖q‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · linarith [norm_fst_le q, norm_nonneg q]
    · linarith [norm_interp_le hρ q.1 q.2, norm_fst_le q, norm_snd_le q]
  have h2 : 1 + ‖((q.1, interp ρ q.1 q.2) : ShockPair N)‖ ≤ 2 * (1 + ‖q‖) := by linarith
  calc C * (1 + ‖((q.1, interp ρ q.1 q.2) : ShockPair N)‖) ^ k ≤ C * (2 * (1 + ‖q‖)) ^ k := by
        gcongr
    _ = C * 2 ^ k * (1 + ‖q‖) ^ k := by rw [mul_pow]; ring

theorem measurable_interp (ρ : ℝ) : Measurable (fun q : ShockPair N => interp ρ q.1 q.2) := by
  have : Continuous (fun q : ShockPair N => interp ρ q.1 q.2) := by unfold interp; fun_prop
  exact this.measurable

/-- **Fiber comparison** at a fixed exogenous state (Step 1 of the proof of Theorem G.5): for
`W(x, υ) = W_f(x, K(υ))` with `W_f` of temperate growth, `K` polynomially Lipschitz and a.e.
differentiable, and a test `g` of temperate growth with `‖Dg‖ ≤ M₁`, `‖D²g‖ ≤ M₂`,
`|E g(W(ζ, ζ)) − E g(W(ζ, ζ'))| ≤ M₁ 𝒞₁ + M₂ k² 𝒞₂` (`ℝ≥0∞`; Lemma G.1 through
`gauss_interp_endpoint`). -/
theorem fiber_bound (Wf : Shock N × F → a → ℝ) (hW : ∀ b, (fun p => Wf p b).HasTemperateGrowth)
    {KX : Shock N → F} (hK : PolyLip KX) (hKd : ∀ᵐ v ∂(γ N), DifferentiableAt ℝ KX v)
    {g : (a → ℝ) → ℝ} (hg : g.HasTemperateGrowth) {M1 M2 : ℝ}
    (h1 : ∀ w, ‖fderiv ℝ g w‖ ≤ M1) (h2 : ∀ w, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ M2) :
    ENNReal.ofReal |gaussInterp (lift (fun p => g (Wf p)) KX) 1
        - gaussInterp (lift (fun p => g (Wf p)) KX) 0|
      ≤ ENNReal.ofReal M1 * Cg (S1g (fun q => Wf (q.1, KX q.2)))
        + ENNReal.ofReal (M2 * (Fintype.card a : ℝ) ^ 2)
          * Cg (S2g (fun q => Wf (q.1, KX q.2))) := by
  set W : ShockPair N → a → ℝ := fun q => Wf (q.1, KX q.2) with hWdef
  set G := lift (fun p => g (Wf p)) KX with hGdef
  have hWt := htg_pi hW
  have hG : GaussInterpHyp G := gaussInterpHyp_lift (hg.comp hWt) hK
  set RHS := ENNReal.ofReal M1 * Cg (S1g W)
    + ENNReal.ofReal (M2 * (Fintype.card a : ℝ) ^ 2) * Cg (S2g W) with hRHS
  rcases eq_or_ne RHS ⊤ with hR | hR
  · rw [hR]; exact le_top
  have hM1 : 0 ≤ M1 := (norm_nonneg (fderiv ℝ g 0)).trans (h1 0)
  have hM2 : 0 ≤ M2 := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h2 0)
  have hWb : ∀ b, Continuous (fun q => W q b) := fun b => lift_continuous (hW b).1.continuous hK
  have hdxW : ∀ t b, Continuous (dx t (fun q => W q b)) := fun t b => by
    rw [show (fun q => W q b) = lift (fun p => Wf p b) KX from rfl,
      dx_lift (htg_differentiable (hW b))]
    exact lift_continuous (htg_fderiv_apply (hW b) _).1.continuous hK
  have hS1m : Measurable (S1g W) := by
    unfold S1g
    exact Measurable.sqrt (Finset.measurable_sum _ fun b _ =>
      (Finset.measurable_sum _ fun t _ => measurable_dv t (hdxW t b)).pow_const 2)
  have hS2m : Measurable (S2g W) := by
    unfold S2g
    exact Measurable.sqrt (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
      (Finset.measurable_sum _ fun t _ =>
        (hdxW t b).measurable.mul (measurable_dv t (hWb c))).pow_const 2)
  have key : ∀ ρ ∈ Ioo (0 : ℝ) 1, |∑ i, gaussInterp (mixedPartial i G) ρ| ≤ RHS.toReal := by
    intro ρ hρ
    have hρI : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
    have hmeas : Measurable (fun q : ShockPair N => ((q.1, interp ρ q.1 q.2) : ShockPair N)) :=
      measurable_fst.prodMk (measurable_interp ρ)
    have hmix : ∀ i, Measurable (mixedPartial i G) := fun i => measurable_dv i (hG.contX i)
    have hint : ∀ i, Integrable (fun q : ShockPair N => mixedPartial i G (q.1, interp ρ q.1 q.2))
        ((γ N).prod (γ N)) := fun i =>
      integrable_of_polyGrowth_prod ((hmix i).comp hmeas).aestronglyMeasurable
        (polyGrowth_comp_interp (hG.growthVX i) hρI)
    have hsum : ∑ i, gaussInterp (mixedPartial i G) ρ
        = ∫ q, ∑ i, mixedPartial i G (q.1, interp ρ q.1 q.2) ∂((γ N).prod (γ N)) := by
      rw [integral_finsetSum _ fun i _ => hint i]; rfl
    rw [hsum, ← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hR ?_)
    have hae : ∀ᵐ q ∂((γ N).prod (γ N)), DifferentiableAt ℝ KX (interp ρ q.1 q.2) :=
      ae_of_ae_map (measurable_interp ρ).aemeasurable (by rw [map_interp_eq_gaussian hρI]; exact hKd)
    have hc : (0 : ℝ) ≤ M2 * (Fintype.card a : ℝ) ^ 2 := by positivity
    calc ∫⁻ q, ENNReal.ofReal ‖∑ i, mixedPartial i G (q.1, interp ρ q.1 q.2)‖ ∂((γ N).prod (γ N))
        ≤ ∫⁻ q, (ENNReal.ofReal M1 * ENNReal.ofReal (S1g W (q.1, interp ρ q.1 q.2))
            + ENNReal.ofReal (M2 * (Fintype.card a : ℝ) ^ 2)
              * ENNReal.ofReal (S2g W (q.1, interp ρ q.1 q.2))) ∂((γ N).prod (γ N)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with q hq
          have hb := mixed_sum_bound Wf hW KX hg h1 h2 q.1 (interp ρ q.1 q.2) hq
          have hs1 : 0 ≤ S1g W (q.1, interp ρ q.1 q.2) := Real.sqrt_nonneg _
          have hs2 : 0 ≤ S2g W (q.1, interp ρ q.1 q.2) := Real.sqrt_nonneg _
          calc ENNReal.ofReal ‖∑ i, mixedPartial i G (q.1, interp ρ q.1 q.2)‖
              ≤ ENNReal.ofReal (M1 * S1g W (q.1, interp ρ q.1 q.2)
                  + M2 * (Fintype.card a : ℝ) ^ 2 * S2g W (q.1, interp ρ q.1 q.2)) :=
                ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hb)
            _ = _ := by
                rw [ENNReal.ofReal_add (mul_nonneg hM1 hs1) (mul_nonneg hc hs2),
                  ENNReal.ofReal_mul hM1, ENNReal.ofReal_mul hc]
      _ = ENNReal.ofReal M1 * ∫⁻ q, ENNReal.ofReal (S1g W (q.1, interp ρ q.1 q.2))
              ∂((γ N).prod (γ N))
            + ENNReal.ofReal (M2 * (Fintype.card a : ℝ) ^ 2)
              * ∫⁻ q, ENNReal.ofReal (S2g W (q.1, interp ρ q.1 q.2)) ∂((γ N).prod (γ N)) := by
          have hm1 : Measurable (fun q : ShockPair N =>
              ENNReal.ofReal (S1g W (q.1, interp ρ q.1 q.2))) := (hS1m.comp hmeas).ennreal_ofReal
          have hm2 : Measurable (fun q : ShockPair N =>
              ENNReal.ofReal (S2g W (q.1, interp ρ q.1 q.2))) := (hS2m.comp hmeas).ennreal_ofReal
          rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
            lintegral_const_mul _ hm2]
      _ ≤ RHS := by
          rw [hRHS]
          gcongr
          · exact le_iSup (fun ρ' : Ico (0 : ℝ) 1 => ∫⁻ q, ENNReal.ofReal
              (S1g W (q.1, interp ρ'.1 q.1 q.2)) ∂((γ N).prod (γ N))) ⟨ρ, hρ.1.le, hρ.2⟩
          · exact le_iSup (fun ρ' : Ico (0 : ℝ) 1 => ∫⁻ q, ENNReal.ofReal
              (S2g W (q.1, interp ρ'.1 q.1 q.2)) ∂((γ N).prod (γ N))) ⟨ρ, hρ.1.le, hρ.2⟩
  exact ENNReal.ofReal_le_of_le_toReal (gauss_interp_endpoint hG key)

end Fiber

end RFTransfer

/-! ### The base vector as a polynomial in labels, means and weights -/

namespace RFCltDesign
open RFTransfer
noncomputable section
variable {Ω ι : Type} [MeasurableSpace Ω] (R : RFCltDesign Ω ι)

/-- The means `f_0, …, f_{N-1}` of experiment `n` at the state `ω`. -/
def tfvec (n : ℕ) (ω : Ω) : Fin (R.N n) → ℝ := fun t => R.f n t ω

/-- The grid weights `u ↦ K_u(υ)` (entries), the feature argument of the base vector. -/
def tKX (n : ℕ) (ω : Ω) (v : Gauss.Shock (R.N n)) : ι → Fin (R.m n) → Fin (R.T n) → ℝ :=
  fun u => R.Kat n u ω v

/-- The sample with means `fv`, labels driven by `x` and weights `K`. -/
def tSampleF (n : ℕ) (fv : Fin (R.N n) → ℝ) (x : Gauss.Shock (R.N n))
    (K : Matrix (Fin (R.m n)) (Fin (R.T n)) ℝ) : Sample (R.T n) (R.m n) where
  K := K
  fIS s := fv (Fin.castAdd (R.m n) s)
  eIS s := R.σ n * x (Fin.castAdd (R.m n) s)
  fO t := fv (Fin.natAdd (R.T n) t)
  eO t := R.σ n * x (Fin.natAdd (R.T n) t)

/-- The base vector as a function of the means, the label shocks and the grid weights. -/
def tWf (n : ℕ)
    (p : (Fin (R.N n) → ℝ) × Gauss.Shock (R.N n) × (ι → Fin (R.m n) → Fin (R.T n) → ℝ)) :
    WSpace ι :=
  let θ : ℝ := R.σ n ^ 2
  let mR : ℝ := R.m n
  let TR : ℝ := R.T n
  let S : ι → Sample (R.T n) (R.m n) := fun u => R.tSampleF n p.1 p.2.1 (Matrix.of (p.2.2 u))
  let K := (S R.z).K
  let Q0 : ℝ := TR / mR ^ 2 * (eucSq (Kᵀ *ᵥ ((S R.z).fO - (S R.z).fs))
    + θ * (Kᵀ * (1 + K * Kᵀ) * K).trace)
  Sum.elim
    ![(S R.z).a,
      2 * TR / mR ^ 2 * (Kᵀ * K * (Kᵀ * K)).trace,
      avgO (fun t => (S R.z).fO t * (S R.z).fs t),
      Q0,
      Real.sqrt mR * ((S R.z).D - ((S R.z).a + θ)),
      ((S R.z).yO ⬝ᵥ (K *ᵥ (S R.z).yIS) - (S R.z).fO ⬝ᵥ (K *ᵥ (S R.z).fIS)) / Real.sqrt mR,
      Real.sqrt mR * (TR / mR ^ 2 * eucSq (Kᵀ *ᵥ ((S R.z).yO - (S R.z).fhat)) - Q0)]
    (fun ju => ![(S ju.2).Bhat, (S ju.2).Lhat,
      Real.sqrt mR * ((S ju.2).mse - ((S ju.2).Bhat + θ * (1 + (S ju.2).Lhat)))] ju.1)

theorem W_eq_tWf (n : ℕ) (ω : Ω) :
    R.W n ω = fun q => R.tWf n (R.tfvec n ω, q.1, R.tKX n ω q.2) := rfl

/-- Every coordinate of the base vector is a polynomial in the means, labels and weights. -/
theorem htg_tWf [Fintype ι] (n : ℕ) (b : WIndex ι) : (fun p => R.tWf n p b).HasTemperateGrowth := by
  rcases b with k | ⟨j, u⟩
  · fin_cases k <;>
    simp only [tWf, tSampleF, Sum.elim_inl, Sample.a, Sample.D, Sample.yO,
      Sample.yIS, Sample.mse, Sample.fhat, Sample.fs, Sample.Bhat, Sample.Lhat, Sample.A,
      avgO, eucSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply] <;>
    fun_prop
  · fin_cases j <;>
    simp only [tWf, tSampleF, Sum.elim_inr, Sample.a, Sample.D, Sample.yO,
      Sample.yIS, Sample.mse, Sample.fhat, Sample.fs, Sample.Bhat, Sample.Lhat, Sample.A,
      avgO, eucSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply] <;>
    fun_prop

end
end RFCltDesign

/-! ### Ridge weights: polynomial growth and increments -/

namespace RFTransfer

theorem abs_entry_le_of_opBound {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ} {c : ℝ}
    (h : OpBound M c) (i : Fin a) (j : Fin b) : |M i j| ≤ c := by
  have h1 := h.2 (Pi.single j 1)
  have he : vnorm (Pi.single j (1 : ℝ) : Fin b → ℝ) = 1 := by
    simp [vnorm, dotProduct, Pi.single_apply]
  have hcol : (M *ᵥ Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [he, mul_one] at h1
  calc |M i j| = |(M *ᵥ Pi.single j 1) i| := by rw [hcol]
    _ ≤ vnorm (M *ᵥ Pi.single j 1) := abs_apply_le_vnorm _ i
    _ ≤ c := h1

theorem frob_le_of_abs_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c) : frob M ≤ Real.sqrt (a * b) * c := by
  rw [frob]
  calc Real.sqrt (∑ i, ∑ j, M i j ^ 2) ≤ Real.sqrt (∑ _i : Fin a, ∑ _j : Fin b, c ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = Real.sqrt (a * b) * c := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

theorem opBound_of_entries {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c) : OpBound M (Real.sqrt (a * b) * c) :=
  (opBound_frob M).mono (frob_le_of_abs_le M hc h)

theorem opBound_rfK {T m p : ℕ} {z : ℝ} (hz : 0 < z) {X : RFMat T p} {O : RFMat m p} {x o : ℝ}
    (hX : OpBound X x) (hO : OpBound O o) :
    OpBound (rfK z X O) (|1 / (T : ℝ)| * (o * (1 / z) * x)) :=
  ((hO.mul (resolvent_opBound X hz)).mul hX.transpose).smul _

/-- Resolvent identity for the ridge weights: `K' − K = ((O' − O)Q'X'' + O(Q' − Q)X'' +
OQ(X' − X)')/T`, `Q' − Q = Q'(A − A')Q`. -/
theorem opBound_rfK_sub {T m p : ℕ} {z : ℝ} (hz : 0 < z) {X X' : RFMat T p} {O O' : RFMat m p}
    {x x' o dx dO : ℝ} (hX : OpBound X x) (hX' : OpBound X' x') (hO : OpBound O o)
    (hdX : OpBound (X' - X) dx) (hdO : OpBound (O' - O) dO) :
    OpBound (rfK z X' O' - rfK z X O)
      (|1 / (T : ℝ)| * (dO * (1 / z) * x'
        + o * ((1 / z) * (|-(1 / (T : ℝ))| * (dx * x + x' * dx)) * (1 / z)) * x'
        + o * (1 / z) * dx)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin p) (Fin p) ℝ,
      A = z • (1 : Matrix (Fin p) (Fin p) ℝ) + (1 / (T : ℝ)) • (Xᵀ * X) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin p) (Fin p) ℝ,
      A' = z • (1 : Matrix (Fin p) (Fin p) ℝ) + (1 / (T : ℝ)) • (X'ᵀ * X') := ⟨_, rfl⟩
  have hAd : IsUnit A.det := hA ▸ isUnit_det_reg X hz (by positivity)
  have hA'd : IsUnit A'.det := hA' ▸ isUnit_det_reg X' hz (by positivity)
  have hQ : ridgeResolvent z (psiHat X) = A⁻¹ := by rw [hA]; rfl
  have hQ' : ridgeResolvent z (psiHat X') = A'⁻¹ := by rw [hA']; rfl
  have hbQ : OpBound A⁻¹ (1 / z) := hQ ▸ resolvent_opBound X hz
  have hbQ' : OpBound A'⁻¹ (1 / z) := hQ' ▸ resolvent_opBound X' hz
  have hres : A'⁻¹ - A⁻¹ = A'⁻¹ * (A - A') * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul A' hA'd, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAd, Matrix.mul_one]
  have hAA : A - A' = (-(1 / (T : ℝ))) • ((X' - X)ᵀ * X + X'ᵀ * (X' - X)) := by
    rw [hA, hA', add_sub_add_left_eq_sub, neg_smul, ← smul_sub, ← smul_neg]
    congr 1
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hdiff : rfK z X' O' - rfK z X O = (1 / (T : ℝ)) • ((O' - O) * A'⁻¹ * X'ᵀ
      + O * (A'⁻¹ - A⁻¹) * X'ᵀ + O * A⁻¹ * (X' - X)ᵀ) := by
    simp only [rfK, hQ, hQ']
    rw [← smul_sub]
    congr 1
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hbAA : OpBound (A - A') (|-(1 / (T : ℝ))| * (dx * x + x' * dx)) := by
    rw [hAA]
    exact ((hdX.transpose.mul hX).add (hX'.transpose.mul hdX)).smul _
  have hbres : OpBound (A'⁻¹ - A⁻¹) ((1 / z) * (|-(1 / (T : ℝ))| * (dx * x + x' * dx)) * (1 / z)) := by
    rw [hres]; exact (hbQ'.mul hbAA).mul hbQ
  rw [hdiff]
  exact ((((hdO.mul hbQ').mul hX'.transpose).add ((hO.mul hbres).mul hX'.transpose)).add
    ((hO.mul hbQ).mul hdX.transpose)).smul _

/-- Entry bounds for the ridge weights from entry bounds `Q` on the features and `δ` on their
increments. -/
theorem rfK_bounds {T m p : ℕ} {z : ℝ} (hz : 0 < z) {X X' : RFMat T p} {O O' : RFMat m p}
    {Q δ : ℝ} (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hX : ∀ i j, |X i j| ≤ Q) (hX' : ∀ i j, |X' i j| ≤ Q)
    (hO : ∀ i j, |O i j| ≤ Q) (hdX : ∀ i j, |X' i j - X i j| ≤ δ)
    (hdO : ∀ i j, |O' i j - O i j| ≤ δ) (i : Fin m) (j : Fin T) :
    |rfK z X O i j| ≤ (1 / T) * (1 / z) * Real.sqrt (T * p) * Real.sqrt (m * p)
        * (2 + 2 * (1 / T) * (1 / z) * Real.sqrt (T * p) ^ 2) * Q ^ 2 ∧
    |rfK z X' O' i j - rfK z X O i j| ≤ (1 / T) * (1 / z) * Real.sqrt (T * p) * Real.sqrt (m * p)
        * (2 + 2 * (1 / T) * (1 / z) * Real.sqrt (T * p) ^ 2) * (Q + Q ^ 3) * δ := by
  set s1 := Real.sqrt (T * p)
  set s2 := Real.sqrt (m * p)
  have hs1 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hit : 0 ≤ 1 / (T : ℝ) := by positivity
  have hw : 0 ≤ 1 / z := by positivity
  have hX1 := opBound_of_entries X hQ hX
  have hX1' := opBound_of_entries X' hQ hX'
  have hO1 := opBound_of_entries O hQ hO
  have hdX1 := opBound_of_entries (X' - X) hδ (fun i j => by simpa using hdX i j)
  have hdO1 := opBound_of_entries (O' - O) hδ (fun i j => by simpa using hdO i j)
  have ha : 0 ≤ (1 / T) * (1 / z) * s1 ^ 2 := by positivity
  constructor
  · refine (abs_entry_le_of_opBound (opBound_rfK hz hX1 hO1) i j).trans ?_
    rw [abs_of_nonneg hit]
    have hc1 : (1 : ℝ) ≤ 2 + 2 * (1 / T) * (1 / z) * s1 ^ 2 := by nlinarith
    calc 1 / (T : ℝ) * (s2 * Q * (1 / z) * (s1 * Q))
        = (1 / T) * (1 / z) * s1 * s2 * Q ^ 2 * 1 := by ring
      _ ≤ (1 / T) * (1 / z) * s1 * s2 * Q ^ 2 * (2 + 2 * (1 / T) * (1 / z) * s1 ^ 2) := by
          gcongr
      _ = _ := by ring
  · refine (abs_entry_le_of_opBound (opBound_rfK_sub hz hX1 hX1' hO1 hdX1 hdO1) i j).trans ?_
    rw [abs_of_nonneg hit, abs_neg, abs_of_nonneg hit]
    have hkey : 2 * Q + 2 * ((1 / T) * (1 / z) * s1 ^ 2) * Q ^ 3
        ≤ (2 + 2 * (1 / T) * (1 / z) * s1 ^ 2) * (Q + Q ^ 3) := by
      nlinarith [pow_nonneg hQ 3, mul_nonneg ha hQ]
    calc 1 / (T : ℝ) * (s2 * δ * (1 / z) * (s1 * Q)
          + s2 * Q * (1 / z * (1 / T * (s1 * δ * (s1 * Q) + s1 * Q * (s1 * δ))) * (1 / z)) * (s1 * Q)
          + s2 * Q * (1 / z) * (s1 * δ))
        = (1 / T) * (1 / z) * s1 * s2 * δ
            * (2 * Q + 2 * ((1 / T) * (1 / z) * s1 ^ 2) * Q ^ 3) := by ring
      _ ≤ (1 / T) * (1 / z) * s1 * s2 * δ
            * ((2 + 2 * (1 / T) * (1 / z) * s1 ^ 2) * (Q + Q ^ 3)) := by gcongr
      _ = _ := by ring

end RFTransfer

namespace RFCltDesign
open RFTransfer
noncomputable section
variable {Ω ι : Type} [MeasurableSpace Ω] (R : RFCltDesign Ω ι)

theorem tKX_apply (n : ℕ) (ω : Ω) (v : Gauss.Shock (R.N n)) (u : ι) (i : Fin (R.m n))
    (j : Fin (R.T n)) :
    R.tKX n ω v u i j = rfK (R.pen n u ω) (sigTrain (fun t => R.feat n t ω v) (R.T n))
      (sigEval (fun t => R.feat n t ω v) (R.T n) (R.m n)) i j := rfl

/-- **Polynomial growth and increments of the grid weights** (Step 1 of the proof of
Theorem G.5): for positive penalties and globally Lipschitz feature rows, `υ ↦ (K_u(υ))_u` has
polynomially bounded values and increments. -/
theorem polyLip_tKX [Fintype ι] (n : ℕ) (ω : Ω) (hz : ∀ u, 0 < R.pen n u ω)
    (hl : ∀ t, t < R.N n → ∃ L, LipschitzWith L (R.feat n t ω)) : PolyLip (R.tKX n ω) := by
  classical
  choose! Lf hLf using hl
  set L : ℝ := ∑ t : Fin (R.N n), (Lf t : ℝ) with hLdef
  set c0 : ℝ := ∑ t : Fin (R.N n), ‖R.feat n t ω 0‖ with hc0def
  have hL : 0 ≤ L := Finset.sum_nonneg fun t _ => NNReal.coe_nonneg _
  have hc0 : 0 ≤ c0 := Finset.sum_nonneg fun t _ => norm_nonneg _
  have hrow : ∀ t : Fin (R.N n), ∀ v v' : Gauss.Shock (R.N n),
      ‖R.feat n t ω v' - R.feat n t ω v‖ ≤ L * ‖v' - v‖ := fun t v v' =>
    ((hLf t t.2).norm_sub_le v' v).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun t : Fin (R.N n) => (Lf t : ℝ))
        (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ t)) (norm_nonneg _))
  have hrow0 : ∀ t : Fin (R.N n), ∀ v : Gauss.Shock (R.N n),
      ‖R.feat n t ω v‖ ≤ c0 + L * ‖v‖ := fun t v => by
    have h1 := hrow t 0 v
    have h2 : ‖R.feat n t ω 0‖ ≤ c0 :=
      Finset.single_le_sum (f := fun t : Fin (R.N n) => ‖R.feat n t ω 0‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
    rw [sub_zero] at h1
    linarith [norm_le_norm_add_norm_sub' (R.feat n t ω v) (R.feat n t ω 0)]
  -- entry bounds on the feature matrices
  have hXe : ∀ v (τ : Fin (R.T n)) (l : Fin (R.p n)),
      |sigTrain (fun t => R.feat n t ω v) (R.T n) τ l| ≤ c0 + L * ‖v‖ := fun v τ l =>
    (norm_le_pi_norm (R.feat n τ ω v) l).trans (hrow0 (Fin.castAdd (R.m n) τ) v)
  have hOe : ∀ v (τ : Fin (R.m n)) (l : Fin (R.p n)),
      |sigEval (fun t => R.feat n t ω v) (R.T n) (R.m n) τ l| ≤ c0 + L * ‖v‖ := fun v τ l =>
    (norm_le_pi_norm (R.feat n (R.T n + τ) ω v) l).trans (hrow0 (Fin.natAdd (R.T n) τ) v)
  have hdXe : ∀ v v' (τ : Fin (R.T n)) (l : Fin (R.p n)),
      |sigTrain (fun t => R.feat n t ω v') (R.T n) τ l
        - sigTrain (fun t => R.feat n t ω v) (R.T n) τ l| ≤ L * ‖v' - v‖ := fun v v' τ l =>
    (norm_le_pi_norm (R.feat n τ ω v' - R.feat n τ ω v) l).trans
      (hrow (Fin.castAdd (R.m n) τ) v v')
  have hdOe : ∀ v v' (τ : Fin (R.m n)) (l : Fin (R.p n)),
      |sigEval (fun t => R.feat n t ω v') (R.T n) (R.m n) τ l
        - sigEval (fun t => R.feat n t ω v) (R.T n) (R.m n) τ l| ≤ L * ‖v' - v‖ :=
    fun v v' τ l => (norm_le_pi_norm (R.feat n (R.T n + τ) ω v' - R.feat n (R.T n + τ) ω v) l).trans
      (hrow (Fin.natAdd (R.T n) τ) v v')
  -- the constant of `rfK_bounds`, summed over the grid
  set cK : ℝ := ∑ u, (1 / (R.T n : ℝ)) * (1 / R.pen n u ω) * Real.sqrt (R.T n * R.p n)
      * Real.sqrt (R.m n * R.p n)
      * (2 + 2 * (1 / (R.T n : ℝ)) * (1 / R.pen n u ω) * Real.sqrt (R.T n * R.p n) ^ 2)
    with hcKdef
  have hcKu : ∀ u, (1 / (R.T n : ℝ)) * (1 / R.pen n u ω) * Real.sqrt (R.T n * R.p n)
      * Real.sqrt (R.m n * R.p n)
      * (2 + 2 * (1 / (R.T n : ℝ)) * (1 / R.pen n u ω) * Real.sqrt (R.T n * R.p n) ^ 2) ≤ cK :=
    fun u => Finset.single_le_sum (f := fun u => (1 / (R.T n : ℝ)) * (1 / R.pen n u ω)
      * Real.sqrt (R.T n * R.p n) * Real.sqrt (R.m n * R.p n)
      * (2 + 2 * (1 / (R.T n : ℝ)) * (1 / R.pen n u ω) * Real.sqrt (R.T n * R.p n) ^ 2))
      (fun u _ => by have := hz u; positivity) (Finset.mem_univ u)
  have hcK : 0 ≤ cK := Finset.sum_nonneg fun u _ => by have := hz u; positivity
  set D : ℝ := 1 + c0 + L
  refine ⟨cK * D ^ 3 + 2 * cK * L * D ^ 3, 3, by positivity, fun v v' => ⟨?_, ?_⟩⟩
  · -- values
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs, tKX_apply]
    have hQ : 0 ≤ c0 + L * ‖v‖ := by positivity
    have hb := (rfK_bounds (X' := sigTrain (fun t => R.feat n t ω v) (R.T n))
      (O' := sigEval (fun t => R.feat n t ω v) (R.T n) (R.m n)) (hz u) hQ le_rfl (hXe v) (hXe v)
      (hOe v) (fun τ l => by simp) (fun τ l => by simp) i j).1
    have h1 : (c0 + L * ‖v‖) ^ 2 ≤ D ^ 3 * (1 + ‖v‖) ^ 3 := by
      have hA : c0 + L * ‖v‖ ≤ D * (1 + ‖v‖) := by nlinarith [norm_nonneg v]
      have hB : 1 ≤ D * (1 + ‖v‖) := by nlinarith [norm_nonneg v]
      calc (c0 + L * ‖v‖) ^ 2 ≤ (D * (1 + ‖v‖)) ^ 2 := by gcongr
        _ ≤ (D * (1 + ‖v‖)) ^ 3 := pow_le_pow_right₀ hB (by norm_num)
        _ = D ^ 3 * (1 + ‖v‖) ^ 3 := by ring
    refine hb.trans ?_
    calc _ ≤ cK * (c0 + L * ‖v‖) ^ 2 := by gcongr; exact hcKu u
      _ ≤ cK * (D ^ 3 * (1 + ‖v‖) ^ 3) := by gcongr
      _ ≤ (cK * D ^ 3 + 2 * cK * L * D ^ 3) * (1 + ‖v‖) ^ 3 := by
          nlinarith [mul_nonneg (mul_nonneg hcK hL) (pow_nonneg (by positivity : (0:ℝ) ≤ D) 3),
            pow_nonneg (by positivity : (0:ℝ) ≤ 1 + ‖v‖) 3]
  · -- increments
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, tKX_apply, tKX_apply]
    set Q : ℝ := c0 + L * (‖v‖ + ‖v'‖)
    have hQ : 0 ≤ Q := by positivity
    have hQv : c0 + L * ‖v‖ ≤ Q := by nlinarith [norm_nonneg v']
    have hQv' : c0 + L * ‖v'‖ ≤ Q := by nlinarith [norm_nonneg v]
    have hb := (rfK_bounds (hz u) hQ (by positivity) (fun τ l => (hXe v τ l).trans hQv)
      (fun τ l => (hXe v' τ l).trans hQv') (fun τ l => (hOe v τ l).trans hQv)
      (hdXe v v') (hdOe v v') i j).2
    have h1 : Q + Q ^ 3 ≤ 2 * (D ^ 3 * (1 + ‖v‖ + ‖v'‖) ^ 3) := by
      have hA : 1 + Q ≤ D * (1 + ‖v‖ + ‖v'‖) := by nlinarith [norm_nonneg v, norm_nonneg v']
      have hQ1 : Q ≤ (1 + Q) ^ 3 := by nlinarith [pow_nonneg hQ 2, pow_nonneg hQ 3]
      have hQ3 : Q ^ 3 ≤ (1 + Q) ^ 3 := pow_le_pow_left₀ hQ (by linarith) 3
      have h13 : (1 + Q) ^ 3 ≤ (D * (1 + ‖v‖ + ‖v'‖)) ^ 3 := pow_le_pow_left₀ (by positivity) hA 3
      nlinarith
    refine hb.trans ?_
    calc _ ≤ cK * (Q + Q ^ 3) * (L * ‖v' - v‖) := by gcongr; exact hcKu u
      _ ≤ cK * (2 * (D ^ 3 * (1 + ‖v‖ + ‖v'‖) ^ 3)) * (L * ‖v' - v‖) := by gcongr
      _ ≤ (cK * D ^ 3 + 2 * cK * L * D ^ 3) * (1 + ‖v‖ + ‖v'‖) ^ 3 * ‖v' - v‖ := by
          have h0 : 0 ≤ cK * D ^ 3 * (1 + ‖v‖ + ‖v'‖) ^ 3 * ‖v' - v‖ := by positivity
          nlinarith

/-- The grid weights are differentiable wherever all feature rows are. -/
theorem differentiableAt_tKX (n : ℕ) (ω : Ω) (hz : ∀ u, 0 < R.pen n u ω) {v : Gauss.Shock (R.N n)}
    (hv : ∀ t : Fin (R.N n), DifferentiableAt ℝ (R.feat n t ω) v) :
    DifferentiableAt ℝ (R.tKX n ω) v := by
  rw [differentiableAt_pi]; intro u
  rw [differentiableAt_pi]; intro i
  rw [differentiableAt_pi]; intro j
  have hXO : DifferentiableAt ℝ (fun v : Gauss.Shock (R.N n) =>
      ((fun (τ : Fin (R.T n)) (l : Fin (R.p n)) => R.feat n τ ω v l),
        (fun (τ : Fin (R.m n)) (l : Fin (R.p n)) => R.feat n (R.T n + τ) ω v l))) v := by
    refine DifferentiableAt.prodMk ?_ ?_
    · rw [differentiableAt_pi]; intro τ
      exact hv (Fin.castAdd (R.m n) τ)
    · rw [differentiableAt_pi]; intro τ
      exact hv (Fin.natAdd (R.T n) τ)
  have h := ((contDiff_rfK (hz u) i j).differentiable (by simp) _).comp v hXO
  simp only [tKX_apply, sigTrain, sigEval]
  exact h

/-- The grid weights are differentiable `γ`-a.e. (Rademacher). -/
theorem ae_differentiableAt_tKX (n : ℕ) (ω : Ω) (hz : ∀ u, 0 < R.pen n u ω)
    (hl : ∀ t, t < R.N n → ∃ L, LipschitzWith L (R.feat n t ω)) :
    ∀ᵐ v ∂(Gauss.γ (R.N n)), DifferentiableAt ℝ (R.tKX n ω) v := by
  have h : ∀ᵐ v ∂(volume : Measure (Gauss.Shock (R.N n))),
      ∀ t : Fin (R.N n), DifferentiableAt ℝ (R.feat n t ω) v := by
    rw [ae_all_iff]
    intro t
    obtain ⟨L, hL⟩ := hl t t.2
    exact hL.ae_differentiableAt
  filter_upwards [Gauss.gaussian_absolutelyContinuous.ae_le h] with v hv
  exact R.differentiableAt_tKX n ω hz hv

/-- **Fiber comparison for the base vector** (Step 1 of the proof of Theorem G.5 at a fixed
exogenous state): for positive penalties, globally Lipschitz feature rows and
a test `g` of temperate growth with `‖Dg‖ ≤ M₁`, `‖D²g‖ ≤ M₂`,
`|E[g(W(ζ, ζ))] − E[g(W(ζ, ζ'))]| ≤ M₁ 𝒞₁ + M₂ k² 𝒞₂` (Gaussian fiber integrals). -/
theorem fiber_tW [Fintype ι] (n : ℕ) (ω : Ω) (hz : ∀ u, 0 < R.pen n u ω)
    (hl : ∀ t, t < R.N n → ∃ L, LipschitzWith L (R.feat n t ω))
    {g : WSpace ι → ℝ} (hg : g.HasTemperateGrowth) {M1 M2 : ℝ}
    (h1 : ∀ w, ‖fderiv ℝ g w‖ ≤ M1) (h2 : ∀ w, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ M2) :
    ENNReal.ofReal |(∫ q, g (R.W n ω (q.1, q.1)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))))
        - ∫ q, g (R.W n ω q) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))|
      ≤ ENNReal.ofReal M1 * R.C1 n ω
        + ENNReal.ofReal (M2 * (Fintype.card (WIndex ι) : ℝ) ^ 2) * R.C2 n ω := by
  classical
  have hW : ∀ b, (fun p : Gauss.Shock (R.N n) × (ι → Fin (R.m n) → Fin (R.T n) → ℝ) =>
      R.tWf n (R.tfvec n ω, p.1, p.2) b).HasTemperateGrowth := fun b => by
    have hf : (fun p : Gauss.Shock (R.N n) × (ι → Fin (R.m n) → Fin (R.T n) → ℝ) =>
        (R.tfvec n ω, p.1, p.2)).HasTemperateGrowth := by fun_prop
    have := (R.htg_tWf n b).comp hf
    simp only [Function.comp_def] at this
    exact this
  have h := fiber_bound (fun p => R.tWf n (R.tfvec n ω, p.1, p.2)) hW (R.polyLip_tKX n ω hz hl)
    (R.ae_differentiableAt_tKX n ω hz hl) hg h1 h2
  have e1 : Gauss.gaussInterp (lift (fun p => g (R.tWf n (R.tfvec n ω, p.1, p.2))) (R.tKX n ω)) 1
      = ∫ q, g (R.W n ω (q.1, q.1)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))) := by
    simp [Gauss.gaussInterp, Gauss.interp, lift, W_eq_tWf]
  have e0 : Gauss.gaussInterp (lift (fun p => g (R.tWf n (R.tfvec n ω, p.1, p.2))) (R.tKX n ω)) 0
      = ∫ q, g (R.W n ω q) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))) := by
    simp [Gauss.gaussInterp, Gauss.interp, lift, W_eq_tWf]
  rw [e1, e0] at h
  exact h

end
end RFCltDesign

/-! ### Steps 1–2 at the level of the design: freezing, the smooth-test comparison and
the closed/open transfer

`RFTransfer.integral_freeze` (independence of `(ζ, ζ')` and `𝓗_Z`), `RFCltDesign.measurable_tW`
(joint measurability), `RFTransferHyp.smooth_comparison` (from `RFCltDesign.fiber_tW` and
Assumption 10(iv) by bounded convergence), `RFTransfer.tight_transfer`,
`RFTransfer.event_transfer` (with smooth bumps in place of the paper's mollifier) and
`RFTransferHyp.transfer` (the augmented vector `(cₙ, Wₙ)`). `RFTransferHyp` collects the fields
of Assumption 10 that the transfer uses (constructors `AssRFClt.transferHyp`,
`AssRFCltConst.transferHyp`). -/

namespace RFTransfer

/-! ### Freezing under independence -/

/-- **Freezing**: if `X` and `Z` are independent and `φ` is bounded and measurable, then
`E[φ(X, Z)] = E[∫ φ(X, z) d(law Z)(z)]`. -/
theorem integral_freeze {Ω Ω' β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Ω'} {Z : Ω → β}
    (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P) {φ : Ω' × β → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ p, |φ p| ≤ C) :
    ∫ ω, φ (X ω, Z ω) ∂P = ∫ ω, (∫ b, φ (X ω, b) ∂(P.map Z)) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).1 hind
  have hint : Integrable φ ((P.map X).prod (P.map Z)) :=
    (integrable_const C).mono' hφ.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hC p)
  calc ∫ ω, φ (X ω, Z ω) ∂P = ∫ p, φ p ∂(P.map (fun ω => (X ω, Z ω))) :=
        (integral_map (hX.prodMk hZ).aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ p, φ p ∂((P.map X).prod (P.map Z)) := by rw [hmap]
    _ = ∫ x, ∫ b, φ (x, b) ∂(P.map Z) ∂(P.map X) := integral_prod φ hint
    _ = ∫ ω, ∫ b, φ (X ω, b) ∂(P.map Z) ∂P :=
        integral_map hX.aemeasurable (hφ.stronglyMeasurable.integral_prod_right').aestronglyMeasurable

/-! ### Measurability of the ridge weights (as `CaseB.measurable_ridgeKernel`) -/

theorem measurable_ridgeKernel' {Ω : Type*} {m0 : MeasurableSpace Ω} {P : ℕ}
    (Sg : ℕ → Ω → Fin P → ℝ)
    (hS : ∀ t i, Measurable[m0] (fun ω => Sg t ω i)) {z : Ω → ℝ} (hz : Measurable[m0] z)
    (T m : ℕ) (i : Fin m) (j : Fin T) :
    Measurable[m0] (fun ω => ridgeKernel (fun t => Sg t ω) (z ω) T m i j) := by
  let _ : MeasurableSpace Ω := m0
  have hinv : Measurable (fun A : Matrix (Fin P) (Fin P) ℝ => A⁻¹) := by
    have : (fun A : Matrix (Fin P) (Fin P) ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
      funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hM : Measurable (fun ω => z ω • (1 : Matrix (Fin P) (Fin P) ℝ)
      + psiHat (sigTrain (fun t => Sg t ω) T)) := by
    refine Measurable.of_eval_matrix _ fun a c => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, psiHat, Matrix.mul_apply,
      Matrix.transpose_apply, sigTrain, Matrix.of_apply, smul_eq_mul]
    exact (hz.mul measurable_const).add (Measurable.const_mul
      (Finset.measurable_sum _ fun k _ => (hS _ _).mul (hS _ _)) _)
  have hR : Measurable (fun ω => ridgeResolvent (z ω) (psiHat (sigTrain (fun t => Sg t ω) T))) :=
    hinv.comp hM
  have hK : Measurable (fun ω => ridgeKernel (fun t => Sg t ω) (z ω) T m) := by
    refine Measurable.of_eval_matrix _ fun a c => ?_
    simp only [ridgeKernel, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, sigEval,
      sigTrain, Matrix.of_apply, smul_eq_mul]
    exact Measurable.const_mul (Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_sum _ fun l _ => (hS _ _).mul hR.eval_matrix).mul (hS _ _)) _
  exact hK.eval_matrix

end RFTransfer

/-- **Joint measurability of the base vector**: for any measurable space structure `mH` on
the exogenous states for which the means, penalties and features are measurable, and measurable
shock arguments `x(q)`, `υ(q)`, the map `(ω, q) ↦ W_n(ω; x(q), υ(q))` is measurable. -/
theorem RFCltDesign.measurable_tW {Ω ι : Type} [mH : MeasurableSpace Ω] [Fintype ι]
    (R : RFCltDesign Ω ι) (n : ℕ) (hf : ∀ t, Measurable (R.f n t))
    (hpen : ∀ u, Measurable (R.pen n u))
    (hfeat : ∀ t j, Measurable (fun q : Ω × Gauss.Shock (R.N n) => R.feat n t q.1 q.2 j))
    {Q : Type*} [MeasurableSpace Q] {X V : Q → Gauss.Shock (R.N n)} (hX : Measurable X)
    (hV : Measurable V) : Measurable (fun p : Ω × Q => R.W n p.1 (X p.2, V p.2)) := by
  classical
  rw [show (fun p : Ω × Q => R.W n p.1 (X p.2, V p.2))
      = fun p => R.tWf n (R.tfvec n p.1, X p.2, R.tKX n p.1 (V p.2)) from rfl]
  have hW : Continuous (R.tWf n) := (RFTransfer.htg_pi (R.htg_tWf n)).1.continuous
  refine hW.measurable.comp ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk (hX.comp measurable_snd) ?_)
  · exact measurable_pi_iff.2 fun t => (hf t).comp measurable_fst
  · refine measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun j => ?_
    exact RFTransfer.measurable_ridgeKernel' (fun t (p : Ω × Q) => R.feat n t p.1 (V p.2))
      (fun t j => (hfeat t j).comp (measurable_fst.prodMk (hV.comp measurable_snd)))
      ((hpen u).comp measurable_fst) (R.T n) (R.m n) i j

namespace RFTransfer

/-! ### Closed/open event transfer from smooth tests -/

section Abstract
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tightness (`O_p(1)`) of a sequence of random vectors. -/
def Tight (P : Measure Ω) (Y : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, P {ω | R < ‖Y n ω‖} ≤ ENNReal.ofReal ε

omit [IsProbabilityMeasure P] in
theorem meas_le_ofReal_integral {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ}
    (hf : Integrable f P) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω ∈ S, 1 ≤ f ω) [IsFiniteMeasure P] :
    P S ≤ ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P S) (integral_nonneg h0),
    ← measureReal_def, ← integral_indicator_one hS]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hS) hf fun ω => ?_
  by_cases hω : ω ∈ S
  · simp [hω, h1 ω hω]
  · simp [hω, h0 ω]

omit [IsProbabilityMeasure P] in
theorem ofReal_integral_le_meas {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ}
    (hf : Integrable f P) (h : ∀ ω, f ω ≤ S.indicator 1 ω) [IsFiniteMeasure P] :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ P S := by
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P S), ← measureReal_def,
    ← integral_indicator_one hS]
  exact integral_mono hf ((integrable_const (1 : ℝ)).indicator hS) h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smooth bump with values in `[0,1]`, equal to `1` on a closed `F` and `0` off an open
`U ⊇ F` contained in a ball (`exists_contDiff_support_eq_eq_one_iff`); compact support. -/
theorem exists_bump {F U : Set E} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U) {R : ℝ}
    (hUR : U ⊆ Metric.ball 0 R) :
    ∃ h : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h ∧
      (∀ y, h y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ F, h y = 1) ∧ (∀ y, y ∉ U → h y = 0) := by
  obtain ⟨h, hd, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hF hFU
  have h0 : ∀ y, y ∉ U → h y = 0 := fun y hy => by
    by_contra hne
    exact hy (hs ▸ Function.mem_support.2 hne)
  refine ⟨h, hd, ?_, fun y => hr ⟨y, rfl⟩, fun y hy => (h1 y).1 hy, h0⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun y hy => h0 y fun hyU => ?_
  exact hy (Metric.ball_subset_closedBall (hUR hyU))

theorem integrable_comp_bump {Y : Ω → E} (hY : Measurable Y) {h : E → ℝ} (hc : Continuous h)
    (h01 : ∀ y, h y ∈ Icc (0 : ℝ) 1) : Integrable (fun ω => h (Y ω)) P :=
  (integrable_const (1 : ℝ)).mono' (hc.measurable.comp hY).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]; exact (h01 _).2)

/-- **Transfer of tightness and of closed/open events** (Step 2 of the proof of Theorem G.5,
without mollifiers): if `E h(Y¹ₙ) − E h(Y⁰ₙ) → 0` for every smooth compactly
supported `h` with values in `[0,1]` and `Y⁰` is tight, then `Y¹` is tight and
`limsup P(Y¹ ∈ F) ≤ limsup P(Y⁰ ∈ U)` for closed `F ⊆` open `U`. -/
theorem tight_transfer {Y0 Y1 : ℕ → Ω → E}
    (hY0 : ∀ n, Measurable (Y0 n)) (hY1 : ∀ n, Measurable (Y1 n))
    (hcomp : ∀ h : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      (∀ y, h y ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun n => ∫ ω, h (Y1 n ω) ∂P - ∫ ω, h (Y0 n ω) ∂P) atTop (𝓝 0)) (htight : Tight P Y0) :
    Tight P Y1 := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := htight (ε / 2) (by positivity)
  set R := max R0 0
  obtain ⟨h, hd, hc, h01, h1, h0⟩ := exists_bump (F := Metric.closedBall (0 : E) R)
    (U := Metric.ball (0 : E) (R + 1)) Metric.isClosed_closedBall Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith)) le_rfl
  have hlim := hcomp h hd hc h01
  have hev : ∀ᶠ n in atTop,
      dist (∫ ω, h (Y1 n ω) ∂P - ∫ ω, h (Y0 n ω) ∂P) 0 < ε / 2 :=
    Metric.tendsto_nhds.1 hlim _ (by positivity)
  refine ⟨R + 1, ?_⟩
  filter_upwards [hR0, hev] with n hn hdn
  rw [Real.dist_eq, sub_zero] at hdn
  have hint0 := integrable_comp_bump (P := P) (hY0 n) hd.continuous h01
  have hint1 := integrable_comp_bump (P := P) (hY1 n) hd.continuous h01
  have e0 : ∫ ω, (1 - h (Y0 n ω)) ∂P = 1 - ∫ ω, h (Y0 n ω) ∂P := by
    rw [integral_sub (integrable_const 1) hint0]; simp
  have e1 : ∫ ω, (1 - h (Y1 n ω)) ∂P = 1 - ∫ ω, h (Y1 n ω) ∂P := by
    rw [integral_sub (integrable_const 1) hint1]; simp
  -- `1 − E h(Y⁰) ≤ ε/2`
  have i0 : ENNReal.ofReal (1 - ∫ ω, h (Y0 n ω) ∂P) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← e0]
    refine (ofReal_integral_le_meas (S := {ω | R0 < ‖Y0 n ω‖})
      (measurableSet_lt measurable_const (hY0 n).norm) ((integrable_const 1).sub hint0)
      fun ω => ?_).trans hn
    simp only [Pi.sub_apply]
    by_cases hω : R0 < ‖Y0 n ω‖
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | R0 < ‖Y0 n ω‖} from hω), Pi.one_apply]
      linarith [(h01 (Y0 n ω)).1]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | R0 < ‖Y0 n ω‖} from hω)]
      rw [h1 _ (mem_closedBall_zero_iff.2 ((not_lt.1 hω).trans (le_max_left _ _)))]
      simp
  have i0' : 1 - ∫ ω, h (Y0 n ω) ∂P ≤ ε / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 i0
  calc P {ω | R + 1 < ‖Y1 n ω‖} ≤ ENNReal.ofReal (∫ ω, (1 - h (Y1 n ω)) ∂P) := by
        refine meas_le_ofReal_integral (measurableSet_lt measurable_const (hY1 n).norm)
          ((integrable_const 1).sub hint1) (fun ω => by linarith [(h01 (Y1 n ω)).2])
          fun ω hω => ?_
        rw [h0 _ (fun hb => by
          rw [Metric.mem_ball, dist_zero_right] at hb
          exact absurd hω (not_lt.2 hb.le))]
        simp
    _ ≤ ENNReal.ofReal ε := by
        rw [e1]
        have hab := neg_abs_le (∫ ω, h (Y1 n ω) ∂P - ∫ ω, h (Y0 n ω) ∂P)
        exact ENNReal.ofReal_le_ofReal (by linarith)

theorem event_transfer {Y0 Y1 : ℕ → Ω → E}
    (hY0 : ∀ n, Measurable (Y0 n)) (hY1 : ∀ n, Measurable (Y1 n))
    (hcomp : ∀ h : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      (∀ y, h y ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun n => ∫ ω, h (Y1 n ω) ∂P - ∫ ω, h (Y0 n ω) ∂P) atTop (𝓝 0)) (tight1 : Tight P Y1) {F U : Set E} (hF : IsClosed F)
    (hU : IsOpen U) (hFU : F ⊆ U) :
    limsup (fun n => P {ω | Y1 n ω ∈ F}) atTop ≤ limsup (fun n => P {ω | Y0 n ω ∈ U}) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨R0, hR0⟩ := tight1 ε (by exact_mod_cast hε)
  set R := max R0 0
  obtain ⟨h, hd, hc, h01, h1, h0⟩ := exists_bump
    (F := F ∩ Metric.closedBall (0 : E) R) (U := U ∩ Metric.ball (0 : E) (R + 1))
    (hF.inter Metric.isClosed_closedBall) (hU.inter Metric.isOpen_ball)
    (inter_subset_inter hFU (Metric.closedBall_subset_ball (by linarith))) inter_subset_right
  have hlim := hcomp h hd hc h01
  set d : ℕ → ℝ := fun n => ∫ ω, h (Y1 n ω) ∂P - ∫ ω, h (Y0 n ω) ∂P
  have key : ∀ n, P {ω | Y1 n ω ∈ F} ≤ P {ω | R0 < ‖Y1 n ω‖}
      + (P {ω | Y0 n ω ∈ U} + ENNReal.ofReal |d n|) := by
    intro n
    have hint0 := integrable_comp_bump (P := P) (hY0 n) hd.continuous h01
    have hint1 := integrable_comp_bump (P := P) (hY1 n) hd.continuous h01
    have s1 : {ω | Y1 n ω ∈ F} ⊆ {ω | R0 < ‖Y1 n ω‖}
        ∪ {ω | Y1 n ω ∈ F ∩ Metric.closedBall (0 : E) R} := by
      intro ω hω
      by_cases hr : R0 < ‖Y1 n ω‖
      · exact Or.inl hr
      · exact Or.inr ⟨hω, mem_closedBall_zero_iff.2 ((not_lt.1 hr).trans (le_max_left _ _))⟩
    have s2 : P {ω | Y1 n ω ∈ F ∩ Metric.closedBall (0 : E) R}
        ≤ ENNReal.ofReal (∫ ω, h (Y1 n ω) ∂P) :=
      meas_le_ofReal_integral ((hF.inter Metric.isClosed_closedBall).measurableSet.preimage
        (hY1 n)) hint1 (fun ω => (h01 _).1) fun ω hω => (h1 _ hω).ge
    have s3 : ENNReal.ofReal (∫ ω, h (Y0 n ω) ∂P) ≤ P {ω | Y0 n ω ∈ U} := by
      refine (ofReal_integral_le_meas (S := {ω | Y0 n ω ∈ U ∩ Metric.ball (0 : E) (R + 1)})
        ((hU.inter Metric.isOpen_ball).measurableSet.preimage (hY0 n)) hint0
        fun ω => ?_).trans (measure_mono fun ω hω => hω.1)
      by_cases hω : Y0 n ω ∈ U ∩ Metric.ball (0 : E) (R + 1)
      · rw [Set.indicator_of_mem (show ω ∈ {ω | Y0 n ω ∈ U ∩ Metric.ball (0 : E) (R + 1)}
          from hω)]
        exact (h01 _).2
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | Y0 n ω ∈ U ∩ Metric.ball (0 : E) (R + 1)}
          from hω), h0 _ hω]
    have s4 : ENNReal.ofReal (∫ ω, h (Y1 n ω) ∂P)
        ≤ ENNReal.ofReal (∫ ω, h (Y0 n ω) ∂P) + ENNReal.ofReal |d n| := by
      rw [← ENNReal.ofReal_add (integral_nonneg fun ω => (h01 _).1) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (d n)])
    calc P {ω | Y1 n ω ∈ F}
        ≤ P ({ω | R0 < ‖Y1 n ω‖} ∪ {ω | Y1 n ω ∈ F ∩ Metric.closedBall (0 : E) R}) :=
          measure_mono s1
      _ ≤ P {ω | R0 < ‖Y1 n ω‖} + P {ω | Y1 n ω ∈ F ∩ Metric.closedBall (0 : E) R} :=
          measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl (s2.trans (s4.trans (add_le_add s3 le_rfl)))
  have hd0 : Tendsto (fun n => ENNReal.ofReal |d n|) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal (hlim.abs))
    simpa using this
  calc limsup (fun n => P {ω | Y1 n ω ∈ F}) atTop
      ≤ limsup (fun n => P {ω | R0 < ‖Y1 n ω‖}
          + (P {ω | Y0 n ω ∈ U} + ENNReal.ofReal |d n|)) atTop :=
        limsup_le_limsup (Eventually.of_forall key)
    _ ≤ limsup (fun n => P {ω | R0 < ‖Y1 n ω‖}) atTop
          + limsup (fun n => P {ω | Y0 n ω ∈ U} + ENNReal.ofReal |d n|) atTop :=
        ENNReal.limsup_add_le _ _
    _ ≤ limsup (fun n => P {ω | R0 < ‖Y1 n ω‖}) atTop
          + (limsup (fun n => P {ω | Y0 n ω ∈ U}) atTop
            + limsup (fun n => ENNReal.ofReal |d n|) atTop) :=
        add_le_add le_rfl (ENNReal.limsup_add_le _ _)
    _ ≤ ε + (limsup (fun n => P {ω | Y0 n ω ∈ U}) atTop + 0) := by
        have hA : limsup (fun n => P {ω | R0 < ‖Y1 n ω‖}) atTop ≤ ε := by
          refine limsup_le_of_le (by isBoundedDefault) ?_
          filter_upwards [hR0] with n hn
          simpa using hn
        exact add_le_add hA (add_le_add le_rfl hd0.limsup_eq.le)
    _ = limsup (fun n => P {ω | Y0 n ω ∈ U}) atTop + ε := by rw [add_zero, add_comm]

end Abstract

end RFTransfer

/-! ### Smooth-test comparison for the design -/

namespace RFTransfer

theorem slice_iteratedFDeriv_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {h : E × W → ℝ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (k : ℕ) {M : ℝ}
    (hM : ∀ p, ‖iteratedFDeriv ℝ k h p‖ ≤ M) (c : E) (w : W) :
    ‖iteratedFDeriv ℝ k (fun w => h (c, w)) w‖ ≤ M := by
  have hL : (fun w => h (c, w))
      = (fun p : E × W => h (p + (c, 0))) ∘ (ContinuousLinearMap.inr ℝ E W) := by
    funext w; simp
  have hdk : ContDiff ℝ k (fun p : E × W => h (p + (c, 0))) :=
    contDiff_infty.1 (hd.comp (contDiff_id.add contDiff_const)) k
  rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_right _ hdk w le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  have hn : ‖ContinuousLinearMap.inr ℝ E W‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Prod.norm_def]
  calc ‖iteratedFDeriv ℝ k h (ContinuousLinearMap.inr ℝ E W w + (c, 0))‖
        * ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ E W‖ ≤ M * 1 :=
        mul_le_mul (hM _) (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hn)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hM 0))
    _ = M := mul_one M

theorem exists_bound_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hc : HasCompactSupport h)
    (k : ℕ) : ∃ M, ∀ p, ‖iteratedFDeriv ℝ k h p‖ ≤ M :=
  ((contDiff_infty.1 hd k).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (hc.iteratedFDeriv k)

end RFTransfer

/-- The hypotheses of Assumption 10 used by the transfer: measurability, the joint law
and independence of `(ζ, ζ')`, positive penalties, Lipschitz features, tightness of `W⁰` and
the coupling condition (iv). Common to `AssRFClt` and `AssRFCltConst`. -/
structure RFTransferHyp {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (R : RFCltDesign Ω ι) : Prop where
  H_le : ∀ n, R.H n ≤ mΩ
  zeta_meas : ∀ n t, Measurable (R.zeta n t)
  zeta'_meas : ∀ n, Measurable (R.zeta' n)
  law : ∀ n, HasLaw (fun ω => (R.zv n ω, R.zeta' n ω))
    ((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))) P
  indep : ∀ n, Indep (R.H n)
    (MeasurableSpace.comap (fun ω => (R.zv n ω, R.zeta' n ω)) inferInstance) P
  f_meas : ∀ n t, Measurable[R.H n] (R.f n t)
  pen_meas : ∀ n u, Measurable[R.H n] (R.pen n u)
  pen_pos : ∀ n u, ∀ᵐ ω ∂P, 0 < R.pen n u ω
  feat_meas : ∀ n t j,
    Measurable[(R.H n).prod (inferInstance : MeasurableSpace (Gauss.Shock (R.N n)))]
    (fun q : Ω × Gauss.Shock (R.N n) => R.feat n t q.1 q.2 j)
  lip : ∀ n t, t < R.N n → ∀ ω, ∃ L, LipschitzWith L (R.feat n t ω)
  tight : ∀ a, BigOP P (fun n ω => R.W0 n ω a)
  coupling : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ R.C1 n ω + R.C2 n ω}) atTop (𝓝 0)

theorem AssRFClt.transferHyp {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {R : RFCltDesign Ω ι} {δ Cmom : ℝ} (h : AssRFClt P R δ Cmom) : RFTransferHyp P R :=
  ⟨h.H_le, h.zeta_meas, h.zeta'_meas, h.law, h.indep, h.f_meas, h.pen_meas, h.pen_pos,
    h.feat_meas, h.lip, h.tight, h.coupling⟩

theorem AssRFCltConst.transferHyp {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {R : RFCltDesign Ω ι} {σ0 δ Cmom : ℝ} (h : AssRFCltConst P R σ0 δ Cmom) :
    RFTransferHyp P R :=
  ⟨h.H_le, h.zeta_meas, h.zeta'_meas, h.law, h.indep, h.f_meas, h.pen_meas, h.pen_pos,
    h.feat_meas, h.lip, h.tight, h.coupling⟩

namespace RFTransferHyp

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
  [IsProbabilityMeasure P] {R : RFCltDesign Ω ι}

theorem measurable_zpair (hT : RFTransferHyp P R) (n : ℕ) :
    Measurable (fun ω => (R.zv n ω, R.zeta' n ω)) :=
  (measurable_pi_iff.2 fun _ => hT.zeta_meas n _).prodMk (hT.zeta'_meas n)

/-- Freezing the shocks: `E[g(W(ζ, x(ζ, ζ'), υ(ζ, ζ')))] = E[∫ g(W(x(q), υ(q))) dγ⊗γ(q)]`. -/
theorem integral_eq_fiber (hT : RFTransferHyp P R) (n : ℕ) {g : WSpace ι → ℝ}
    (hg : Continuous g) (h01 : ∀ w, g w ∈ Icc (0 : ℝ) 1)
    {X V : Gauss.ShockPair (R.N n) → Gauss.Shock (R.N n)} (hX : Measurable X)
    (hV : Measurable V) :
    ∫ ω, g (R.W n ω (X (R.zv n ω, R.zeta' n ω), V (R.zv n ω, R.zeta' n ω))) ∂P
      = ∫ ω, (∫ q, g (R.W n ω (X q, V q)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) ∂P := by
  have hφ := hg.measurable.comp (@RFCltDesign.measurable_tW Ω ι (R.H n) _ R n (hT.f_meas n)
    (hT.pen_meas n) (hT.feat_meas n) _ _ X V hX hV)
  have hind := (IndepFun_iff_Indep (mβ := R.H n) id (fun ω => (R.zv n ω, R.zeta' n ω)) P).2
    (by rw [MeasurableSpace.comap_id]; exact hT.indep n)
  have := @RFTransfer.integral_freeze Ω Ω (Gauss.ShockPair (R.N n)) mΩ (R.H n) _ P _ id
    (fun ω => (R.zv n ω, R.zeta' n ω)) (measurable_id'' (hT.H_le n)) (hT.measurable_zpair n)
    hind _ hφ 1 (fun p => by
      simp only [Function.comp_apply]
      rw [abs_of_nonneg (h01 _).1]; exact (h01 _).2)
  rw [(hT.law n).map_eq] at this
  exact this

end RFTransferHyp

namespace RFTransferHyp

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
  [IsProbabilityMeasure P] {R : RFCltDesign Ω ι}

theorem measurable_fiber (hT : RFTransferHyp P R) (n : ℕ) {g : WSpace ι → ℝ}
    (hg : Continuous g) {X V : Gauss.ShockPair (R.N n) → Gauss.Shock (R.N n)}
    (hX : Measurable X) (hV : Measurable V) :
    Measurable (fun ω => ∫ q, g (R.W n ω (X q, V q))
      ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) := by
  have hprod : (R.H n).prod (inferInstance : MeasurableSpace (Gauss.Shock (R.N n)))
      ≤ mΩ.prod (inferInstance : MeasurableSpace (Gauss.Shock (R.N n))) :=
    sup_le_sup_right (MeasurableSpace.comap_mono (hT.H_le n)) _
  have hm := hg.measurable.comp (@RFCltDesign.measurable_tW Ω ι mΩ _ R n
    (fun t => (hT.f_meas n t).mono (hT.H_le n) le_rfl)
    (fun u => (hT.pen_meas n u).mono (hT.H_le n) le_rfl)
    (fun t j => (hT.feat_meas n t j).mono hprod le_rfl) _ _ X V hX hV)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_fiber_le (n : ℕ) {g : WSpace ι → ℝ} (h01 : ∀ w, g w ∈ Icc (0 : ℝ) 1) (ω : Ω)
    (X V : Gauss.ShockPair (R.N n) → Gauss.Shock (R.N n)) :
    (∫ q, g (R.W n ω (X q, V q)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))))
      ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun q => (h01 _).1, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := (Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))
    (f := fun q => g (R.W n ω (X q, V q))) (C := 1) (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]; exact (h01 _).2)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- **Smooth-test comparison** (Step 1 of the proof of Theorem G.5): under the transfer
hypotheses, for any deterministic `cₙ` and smooth compactly supported `h` with values in `[0,1]`,
`E h(cₙ, W¹ₙ) − E h(cₙ, W⁰ₙ) → 0`. -/
theorem smooth_comparison (hT : RFTransferHyp P R) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℕ → E) {h : E × WSpace ι → ℝ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hc : HasCompactSupport h)
    (h01 : ∀ y, h y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∫ ω, h (c n, R.W1 n ω) ∂P - ∫ ω, h (c n, R.W0 n ω) ∂P) atTop (𝓝 0) := by
  classical
  obtain ⟨M1, hB1⟩ := RFTransfer.exists_bound_iteratedFDeriv hd hc 1
  obtain ⟨M2, hB2⟩ := RFTransfer.exists_bound_iteratedFDeriv hd hc 2
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (hB1 0)
  have hM2 : 0 ≤ M2 := (norm_nonneg _).trans (hB2 0)
  set g : ℕ → WSpace ι → ℝ := fun n w => h (c n, w) with hgdef
  have hgc : ∀ n, Continuous (g n) := fun n =>
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  have hg01 : ∀ n w, g n w ∈ Icc (0 : ℝ) 1 := fun n w => h01 _
  have hgd : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g n) := fun n =>
    hd.comp (contDiff_const.prodMk contDiff_id)
  have hgs : ∀ n, HasCompactSupport (g n) := by
    intro n
    refine HasCompactSupport.intro (hc.image continuous_snd) fun w hw => ?_
    by_contra hne
    exact hw ⟨(c n, w), subset_tsupport _ (Function.mem_support.2 hne), rfl⟩
  have hgt : ∀ n, (g n).HasTemperateGrowth := fun n => (hgs n).hasTemperateGrowth (hgd n)
  have hg1 : ∀ n w, ‖fderiv ℝ (g n) w‖ ≤ M1 := fun n w => by
    rw [← norm_iteratedFDeriv_one]; exact RFTransfer.slice_iteratedFDeriv_le hd 1 hB1 (c n) w
  have hg2 : ∀ n w, ‖fderiv ℝ (fderiv ℝ (g n)) w‖ ≤ M2 := fun n w => by
    have := RFTransfer.slice_iteratedFDeriv_le hd 2 hB2 (c n) w
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
    exact this
  set Δ : ℕ → Ω → ℝ := fun n ω =>
    (∫ q, g n (R.W n ω (q.1, q.1)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))))
      - ∫ q, g n (R.W n ω (q.1, q.2)) ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n))) with hΔdef
  have hm1 : ∀ n, Measurable (fun ω => ∫ q, g n (R.W n ω (q.1, q.1))
      ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) := fun n =>
    hT.measurable_fiber n (hgc n) measurable_fst measurable_fst
  have hm0 : ∀ n, Measurable (fun ω => ∫ q, g n (R.W n ω (q.1, q.2))
      ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) := fun n =>
    hT.measurable_fiber n (hgc n) measurable_fst measurable_snd
  have hΔm : ∀ n, Measurable (Δ n) := fun n => (hm1 n).sub (hm0 n)
  have hΔbd : ∀ n ω, |Δ n ω| ≤ 1 := fun n ω => by
    have a := abs_fiber_le (R := R) n (hg01 n) ω (fun q => q.1) (fun q => q.1)
    have b := abs_fiber_le (R := R) n (hg01 n) ω (fun q => q.1) (fun q => q.2)
    rw [abs_le]; constructor <;> simp only [hΔdef] <;> linarith [a.1, a.2, b.1, b.2]
  have hint : ∀ n {X V : Gauss.ShockPair (R.N n) → Gauss.Shock (R.N n)},
      Measurable X → Measurable V → Integrable (fun ω => ∫ q, g n (R.W n ω (X q, V q))
        ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) P := fun n X V hX hV =>
    (integrable_const (1 : ℝ)).mono' (hT.measurable_fiber n (hgc n) hX hV).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have := abs_fiber_le (R := R) n (hg01 n) ω X V
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hdiff : ∀ n, ∫ ω, h (c n, R.W1 n ω) ∂P - ∫ ω, h (c n, R.W0 n ω) ∂P = ∫ ω, Δ n ω ∂P := by
    intro n
    have e1 := hT.integral_eq_fiber n (hgc n) (hg01 n) (X := fun q => q.1) (V := fun q => q.1)
      measurable_fst measurable_fst
    have e0 := hT.integral_eq_fiber n (hgc n) (hg01 n) (X := fun q => q.1) (V := fun q => q.2)
      measurable_fst measurable_snd
    have e1' : ∫ ω, h (c n, R.W1 n ω) ∂P = ∫ ω, (∫ q, g n (R.W n ω (q.1, q.1))
        ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) ∂P := e1
    have e0' : ∫ ω, h (c n, R.W0 n ω) ∂P = ∫ ω, (∫ q, g n (R.W n ω (q.1, q.2))
        ∂((Gauss.γ (R.N n)).prod (Gauss.γ (R.N n)))) ∂P := e0
    rw [e1', e0', ← integral_sub (hint n measurable_fst measurable_fst)
      (hint n measurable_fst measurable_snd)]
  set K : ℝ := M1 + M2 * (Fintype.card (WIndex ι) : ℝ) ^ 2 + 1 with hKdef
  have hK : 0 < K := by positivity
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |Δ n ω|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hT.coupling (ε / K) (by positivity)) (fun n => zero_le) (fun n => ?_)
    have hgood : ∀ᵐ ω ∂P, ∀ u, 0 < R.pen n u ω := ae_all_iff.2 (hT.pen_pos n)
    refine measure_mono_ae ?_
    filter_upwards [hgood] with ω hω hεω
    have hfb := R.fiber_tW n ω hω (fun t ht => hT.lip n t ht ω) (hgt n) (hg1 n) (hg2 n)
    have hk1 : ENNReal.ofReal M1 ≤ ENNReal.ofReal K :=
      ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (Fintype.card (WIndex ι) : ℝ)])
    have hk2 : ENNReal.ofReal (M2 * (Fintype.card (WIndex ι) : ℝ) ^ 2) ≤ ENNReal.ofReal K :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal ε ≤ ENNReal.ofReal K * (R.C1 n ω + R.C2 n ω) := by
      calc ENNReal.ofReal ε ≤ ENNReal.ofReal |Δ n ω| := ENNReal.ofReal_le_ofReal hεω
        _ ≤ ENNReal.ofReal M1 * R.C1 n ω
            + ENNReal.ofReal (M2 * (Fintype.card (WIndex ι) : ℝ) ^ 2) * R.C2 n ω := hfb
        _ ≤ ENNReal.ofReal K * R.C1 n ω + ENNReal.ofReal K * R.C2 n ω := by gcongr
        _ = _ := (mul_add _ _ _).symm
    show ENNReal.ofReal (ε / K) ≤ R.C1 n ω + R.C2 n ω
    rw [ENNReal.ofReal_div_of_pos hK]
    exact ENNReal.div_le_of_le_mul (by rwa [mul_comm] at h2)
  have hlim := tendsto_integral_min_one_abs Δ (fun n => (hΔm n).aestronglyMeasurable) hprob
  rw [show (fun n => ∫ ω, h (c n, R.W1 n ω) ∂P - ∫ ω, h (c n, R.W0 n ω) ∂P)
    = fun n => ∫ ω, Δ n ω ∂P from funext hdiff]
  refine squeeze_zero_norm (fun n => (norm_integral_le_integral_norm _).trans_eq ?_) hlim
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact (min_eq_right (hΔbd n ω)).symm

end RFTransferHyp

namespace RFTransferHyp

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
  [IsProbabilityMeasure P] {R : RFCltDesign Ω ι}

omit [IsProbabilityMeasure P] in
theorem tight_of_coords {Y : ℕ → Ω → WSpace ι} (h : ∀ a, BigOP P (fun n ω => Y n ω a)) :
    RFTransfer.Tight P Y := by
  intro ε hε
  set k : ℕ := Fintype.card (WIndex ι)
  have h' : ∀ a, ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < |Y n ω a|} ≤ ENNReal.ofReal (ε / (k + 1)) := fun a => h a _ (by positivity)
  choose M hM using h'
  refine ⟨∑ a, |M a|, ?_⟩
  filter_upwards [eventually_all.2 hM] with n hn
  have hsub : {ω | ∑ a, |M a| < ‖Y n ω‖} ⊆ ⋃ a, {ω | M a < |Y n ω a|} := by
    intro ω hω
    by_contra hne
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hne
    have : ‖Y n ω‖ ≤ ∑ a, |M a| :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)).2 fun a => by
        rw [Real.norm_eq_abs]
        exact (hne a).trans ((le_abs_self _).trans (Finset.single_le_sum
          (f := fun a => |M a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
    exact absurd hω (not_lt.2 this)
  calc P {ω | ∑ a, |M a| < ‖Y n ω‖} ≤ P (⋃ a, {ω | M a < |Y n ω a|}) := measure_mono hsub
    _ ≤ ∑ a, P {ω | M a < |Y n ω a|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : WIndex ι, ENNReal.ofReal (ε / (k + 1)) := Finset.sum_le_sum fun a _ => hn a
    _ = ENNReal.ofReal (k * (ε / (k + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

omit [IsProbabilityMeasure P] in
theorem tight_pair {E : Type*} [NormedAddCommGroup E] (c : ℕ → E)
    (hc : ∃ C, ∀ᶠ n in atTop, ‖c n‖ ≤ C) {Y : ℕ → Ω → WSpace ι} (hY : RFTransfer.Tight P Y) :
    RFTransfer.Tight P (fun n ω => (c n, Y n ω)) := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := hY ε hε
  obtain ⟨C, hC⟩ := hc
  refine ⟨max R0 C, ?_⟩
  filter_upwards [hR0, hC] with n hn hcn
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [mem_ofPred_eq, Prod.norm_def] at hω ⊢
  rcases lt_max_iff.1 hω with h1 | h1
  · linarith [le_max_right R0 C]
  · exact (le_max_left R0 C).trans_lt h1

omit [IsProbabilityMeasure P] in
theorem bigOP_of_tight_pair {E : Type*} [NormedAddCommGroup E] (c : ℕ → E)
    {Y : ℕ → Ω → WSpace ι} (hY : RFTransfer.Tight P (fun n ω => (c n, Y n ω))) (a : WIndex ι) :
    BigOP P (fun n ω => Y n ω a) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [mem_ofPred_eq, Prod.norm_def] at hω ⊢
  exact hω.trans_le ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (Y n ω) a).trans (le_max_right _ _))

theorem measurable_W1 (hT : RFTransferHyp P R) (n : ℕ) : Measurable (R.W1 n) := by
  have := (@RFCltDesign.measurable_tW Ω ι mΩ _ R n
    (fun t => (hT.f_meas n t).mono (hT.H_le n) le_rfl)
    (fun u => (hT.pen_meas n u).mono (hT.H_le n) le_rfl)
    (fun t j => (hT.feat_meas n t j).mono
      (sup_le_sup_right (MeasurableSpace.comap_mono (hT.H_le n)) _) le_rfl) _ _
    (fun q : Gauss.ShockPair (R.N n) => q.1) (fun q => q.1) measurable_fst measurable_fst)
  have h2 := this.comp (measurable_id.prodMk (hT.measurable_zpair n))
  rw [show R.W1 n = fun ω => R.W n ω (R.zv n ω, R.zv n ω) from rfl]
  exact h2

theorem measurable_W0 (hT : RFTransferHyp P R) (n : ℕ) : Measurable (R.W0 n) := by
  have := (@RFCltDesign.measurable_tW Ω ι mΩ _ R n
    (fun t => (hT.f_meas n t).mono (hT.H_le n) le_rfl)
    (fun u => (hT.pen_meas n u).mono (hT.H_le n) le_rfl)
    (fun t j => (hT.feat_meas n t j).mono
      (sup_le_sup_right (MeasurableSpace.comap_mono (hT.H_le n)) _) le_rfl) _ _
    (fun q : Gauss.ShockPair (R.N n) => q.1) (fun q => q.2) measurable_fst measurable_snd)
  have h2 := this.comp (measurable_id.prodMk (hT.measurable_zpair n))
  rw [show R.W0 n = fun ω => R.W n ω (R.zv n ω, R.zeta' n ω) from rfl]
  exact h2

/-- **The transfer of Step 2** of the proof of Theorem G.5, for the base vector augmented by
deterministic, eventually bounded coordinates `cₙ`: `(cₙ, W¹ₙ)` is tight and
`limsup P((cₙ, W¹ₙ) ∈ F) ≤ limsup P((cₙ, W⁰ₙ) ∈ U)` for closed `F ⊆` open `U`. -/
theorem transfer (hT : RFTransferHyp P R) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : ℕ → E)
    (hc : ∃ C, ∀ᶠ n in atTop, ‖c n‖ ≤ C) :
    RFTransfer.Tight P (fun n ω => (c n, R.W1 n ω)) ∧
    ∀ F U : Set (E × WSpace ι), IsClosed F → IsOpen U → F ⊆ U →
      limsup (fun n => P {ω | (c n, R.W1 n ω) ∈ F}) atTop
        ≤ limsup (fun n => P {ω | (c n, R.W0 n ω) ∈ U}) atTop := by
  have hY0 : ∀ n, Measurable (fun ω => (c n, R.W0 n ω)) := fun n =>
    measurable_const.prodMk (hT.measurable_W0 n)
  have hY1 : ∀ n, Measurable (fun ω => (c n, R.W1 n ω)) := fun n =>
    measurable_const.prodMk (hT.measurable_W1 n)
  have hcomp : ∀ h : E × WSpace ι → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      HasCompactSupport h → (∀ y, h y ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun n => ∫ ω, h (c n, R.W1 n ω) ∂P - ∫ ω, h (c n, R.W0 n ω) ∂P) atTop (𝓝 0) :=
    fun h hd hcs h01 => hT.smooth_comparison c hd hcs h01
  have ht0 : RFTransfer.Tight P (fun n ω => (c n, R.W0 n ω)) :=
    tight_pair c hc (tight_of_coords hT.tight)
  have ht1 := RFTransfer.tight_transfer hY0 hY1 hcomp ht0
  exact ⟨ht1, fun F U hF hU hFU => RFTransfer.event_transfer hY0 hY1 hcomp ht1 hF hU hFU⟩

end RFTransferHyp

/-- **Tightness of the actual base vector** (Step 2 of the proof of Theorem G.5): under
Assumption 10, `W_n(ζ, ζ) = O_p(1)` (every coordinate). -/
theorem rf_actual_tight {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (R : RFCltDesign Ω ι) (δ Cmom : ℝ)
    (h : AssRFClt P R δ Cmom) :
    ∀ a, BigOP P (fun n ω => R.W1 n ω a) := by
  intro a
  have ht := (h.transferHyp.transfer (E := ℝ) (fun _ => (0 : ℝ))
    ⟨0, Eventually.of_forall fun n => by simp⟩).1
  exact RFTransferHyp.bigOP_of_tight_pair _ ht a

/-! ### Proof of the sub-grid inheritance (`rf_coupling_subgrid`) -/

/-- Case (a) conditions restrict to a sub-grid containing the reporting position (`E'` is `E`
with the weights of the reporting position of the sub-grid). -/
theorem MainCaseAConditions.subgrid {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E E' : ℕ → Experiment Ω} {σ2 δ Cmom : ℝ} {ι ι' : Type}
    {Kg : (n : ℕ) → ι → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {z : ι}
    {Kg' : (n : ℕ) → ι' → Ω → Matrix (Fin (E' n).m) (Fin (E' n).T) ℝ}
    (h : MainCaseAConditions P E σ2 δ Cmom Kg z) (e : ι' → ι) (he : Function.Injective e)
    (z' : ι') (hz : e z' = z) (hE : E' = E) (hKg : HEq Kg' (fun n u => Kg n (e u))) :
    MainCaseAConditions P E' σ2 δ Cmom Kg' z' := by
  subst hz hE
  obtain rfl := eq_of_heq hKg
  exact
    { hKz := h.hKz
      hm := h.hm, hA := h.hA, hllg := h.hllg, hthird := h.hthird, hfourth := h.hfourth,
      hLam := h.hLam, hnondeg := h.hnondeg, hv := h.hv, hratio := h.hratio, hD := h.hD,
      hA1 := h.hA1, hA2 := h.hA2, hfK := h.hfK
      hgrid := fun u hu => h.hgrid (e u) fun h' => hu (he h') }

namespace RFStd

variable {ι ι' : Type}

/-- The coordinates of a sub-grid base vector inside the base vector of the grid. -/
def wφ (e : ι' → ι) : WIndex ι' → WIndex ι
  | Sum.inl i => Sum.inl i
  | Sum.inr ju => Sum.inr (ju.1, e ju.2)

theorem wφ_injective {e : ι' → ι} (he : Function.Injective e) : Function.Injective (wφ e) := by
  rintro (i | ⟨j, u⟩) (i' | ⟨j', u'⟩) h <;> simp [wφ] at h ⊢
  · exact h
  · exact ⟨h.1, he h.2⟩

theorem wGen_comp {T m : ℕ} (θ : ℝ) (S : ι → Sample T m) (e : ι' → ι) (z' : ι')
    (a : WIndex ι') : wGen θ (fun u => S (e u)) z' a = wGen θ S (e z') (wφ e a) := by
  rcases a with i | ⟨j, u⟩ <;> rfl

/-- A sum over an injective reindexing is at most the full sum (nonnegative terms). -/
theorem sum_comp_le {α β : Type} [Fintype α] [Fintype β] {φ : α → β}
    (hφ : Function.Injective φ) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ a, f (φ a) ≤ ∑ b, f b := by
  classical
  have h := Finset.sum_map Finset.univ ⟨φ, hφ⟩ f
  simp only [Function.Embedding.coeFn_mk] at h
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf b

end RFStd

namespace RFCltDesign

variable {Ω ι ι' : Type} (R : RFCltDesign Ω ι)

theorem W_restrict {e : ι' → ι} {z' : ι'} (hz : e z' = R.z) (n : ℕ) (ω : Ω)
    (q : Gauss.ShockPair (R.N n)) (a : WIndex ι') :
    (R.restrict e z').W n ω q a = R.W n ω q (RFStd.wφ e a) := by
  have h1 : (R.restrict e z').W n ω q a = RFStd.wGen (R.σ n ^ 2)
      (fun u => R.sampleAt n u ω q.1 q.2) (e z') (RFStd.wφ e a) :=
    RFStd.wGen_comp (R.σ n ^ 2) (fun u => R.sampleAt n u ω q.1 q.2) e z' a
  rw [h1, hz]
  rfl

theorem W_restrict' {e : ι' → ι} {z' : ι'} (hz : e z' = R.z) (n : ℕ) (ω : Ω)
    (a : WIndex ι') :
    (fun q : Gauss.ShockPair (R.N n) => (R.restrict e z').W n ω q a)
      = fun q => R.W n ω q (RFStd.wφ e a) :=
  funext fun q => R.W_restrict hz n ω q a

theorem S1_restrict [Fintype ι] [Fintype ι'] {e : ι' → ι} {z' : ι'} (hz : e z' = R.z)
    (n : ℕ) (ω : Ω) (a : WIndex ι') (q : Gauss.ShockPair (R.N n)) :
    (R.restrict e z').S1 n ω a q = R.S1 n ω (RFStd.wφ e a) q := by
  show ∑ t : Fin (R.N n), Gauss.mixedPartial t
      (fun q' : Gauss.ShockPair (R.N n) => (R.restrict e z').W n ω q' a) q = _
  rw [R.W_restrict' hz n ω a]
  rfl

theorem S2_restrict [Fintype ι] [Fintype ι'] {e : ι' → ι} {z' : ι'} (hz : e z' = R.z)
    (n : ℕ) (ω : Ω) (a b : WIndex ι') (q : Gauss.ShockPair (R.N n)) :
    (R.restrict e z').S2 n ω a b q = R.S2 n ω (RFStd.wφ e a) (RFStd.wφ e b) q := by
  show ∑ t : Fin (R.N n), Gauss.dx t
      (fun q' : Gauss.ShockPair (R.N n) => (R.restrict e z').W n ω q' a) q
      * Gauss.dv t (fun q' : Gauss.ShockPair (R.N n) => (R.restrict e z').W n ω q' b) q = _
  rw [R.W_restrict' hz n ω a, R.W_restrict' hz n ω b]
  rfl

theorem S1norm_restrict [Fintype ι] [Fintype ι'] {e : ι' → ι} (he : Function.Injective e)
    {z' : ι'} (hz : e z' = R.z) (n : ℕ) (ω : Ω) (q : Gauss.ShockPair (R.N n)) :
    (R.restrict e z').S1norm n ω q ≤ R.S1norm n ω q := by
  simp only [S1norm]
  refine Real.sqrt_le_sqrt ?_
  rw [show ∑ a, (R.restrict e z').S1 n ω a q ^ 2 = ∑ a, R.S1 n ω (RFStd.wφ e a) q ^ 2 from
    Finset.sum_congr rfl fun a _ => by rw [R.S1_restrict hz]]
  exact RFStd.sum_comp_le (RFStd.wφ_injective he) (f := fun b => R.S1 n ω b q ^ 2)
    fun _ => sq_nonneg _

theorem S2norm_restrict [Fintype ι] [Fintype ι'] {e : ι' → ι} (he : Function.Injective e)
    {z' : ι'} (hz : e z' = R.z) (n : ℕ) (ω : Ω) (q : Gauss.ShockPair (R.N n)) :
    (R.restrict e z').S2norm n ω q ≤ R.S2norm n ω q := by
  have hφ := RFStd.wφ_injective he
  simp only [S2norm]
  refine Real.sqrt_le_sqrt ?_
  rw [show ∑ a, ∑ b, (R.restrict e z').S2 n ω a b q ^ 2
      = ∑ a, ∑ b, R.S2 n ω (RFStd.wφ e a) (RFStd.wφ e b) q ^ 2 from
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [R.S2_restrict hz]]
  refine (Finset.sum_le_sum fun a _ => RFStd.sum_comp_le hφ
    (f := fun b => R.S2 n ω (RFStd.wφ e a) b q ^ 2) fun _ => sq_nonneg _).trans ?_
  exact RFStd.sum_comp_le hφ (f := fun a => ∑ b, R.S2 n ω a b q ^ 2)
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem C_restrict [Fintype ι] [Fintype ι'] {e : ι' → ι} (he : Function.Injective e) {z' : ι'}
    (hz : e z' = R.z) (n : ℕ) (ω : Ω) :
    (R.restrict e z').C1 n ω + (R.restrict e z').C2 n ω ≤ R.C1 n ω + R.C2 n ω :=
  add_le_add
    (iSup_mono fun _ => lintegral_mono fun _ =>
      ENNReal.ofReal_le_ofReal (R.S1norm_restrict he hz n ω _))
    (iSup_mono fun _ => lintegral_mono fun _ =>
      ENNReal.ofReal_le_ofReal (R.S2norm_restrict he hz n ω _))

end RFCltDesign

/-- **Sub-grid inheritance** (Step 6 of the proof of Lemma G.4): Assumption 10 on a grid implies
Assumption 10 on every sub-grid containing the reporting penalty (`e` injective, `e z' = z`):
the restricted base vector and coupling sums are coordinate projections and principal
submatrices. -/
theorem rf_coupling_subgrid {Ω ι ι' : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype ι'] (R : RFCltDesign Ω ι) (δ Cmom : ℝ) (e : ι' → ι) (z' : ι')
    (he : Function.Injective e) (hz : e z' = R.z) (h : AssRFClt P R δ Cmom) :
    AssRFClt P (R.restrict e z') δ Cmom := by
  refine
    { H_le := h.H_le
      zeta_meas := h.zeta_meas
      zeta'_meas := h.zeta'_meas
      law := h.law
      indep := h.indep
      σ_bounds := h.σ_bounds
      f_meas := h.f_meas
      pen_meas := fun n u => h.pen_meas n (e u)
      pen_pos := fun n u => h.pen_pos n (e u)
      feat_meas := h.feat_meas
      lip := h.lip
      dec := MainCaseAConditions.subgrid h.dec e he z' hz (funext fun n => by
        simp only [RFCltDesign.E0, RFCltDesign.restrict, RFCltDesign.std, RFCltDesign.Kat, hz]
        rfl)
        HEq.rfl
      tight := fun a => (h.tight (RFStd.wφ e a)).congr' fun n ω =>
        R.W_restrict hz n ω (R.zv n ω, R.zeta' n ω) a
      coupling := fun ε hε => ?_ }
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.coupling ε hε)
    (fun n => zero_le) (fun n => measure_mono fun ω hω => ?_)
  exact le_trans hω (R.C_restrict he hz n ω)

/-! ### The decoupled CLT, the event transfer, the shifted tail bound and the bound on `σ̂` -/

namespace RFClt

/-- Right-continuity of `Φ`: a bound by `Φ(x + ε)` for every `ε > 0` is a bound by `Φ(x)`. -/
theorem le_cdf_of_forall_pos {L : ℝ≥0∞} {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → L ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (x + ε))) :
    L ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) x) := by
  have hg : Tendsto (fun ε : ℝ => x + ε) (𝓝[>] 0) (𝓝[Set.Ici x] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ε : ℝ => x + ε) (𝓝 (0 : ℝ)) (𝓝 (x + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact le_add_of_nonneg_right (le_of_lt (Set.mem_Ioi.1 hε))
  have hcdf := ((cdf (gaussianReal 0 1)).right_continuous x).tendsto.comp hg
  refine ge_of_tendsto (ENNReal.tendsto_ofReal hcdf) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

theorem D_withK {Ω : Type} [MeasurableSpace Ω] (E : Experiment Ω)
    (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).D = (E.sample ω).D := rfl

theorem D_nonneg {T m : ℕ} (S : Sample T m) : 0 ≤ S.D := by
  simp only [Sample.D, avgO]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- `𝖳/σ_{R²} = (MSE(0)/D) Λ_T` for every state, under total division (as in
`rf_centered_identity`). -/
theorem rfTc_div_sigR2 {Ω : Type} [MeasurableSpace Ω] (E : Experiment Ω) {θ : ℝ} (hθ : 0 < θ)
    (ω : Ω) : E.rfTc θ ω / E.sigR2 θ ω = E.mse0 θ ω / (E.sample ω).D * E.LambdaT θ ω := by
  rcases (D_nonneg (E.sample ω)).lt_or_eq with hD | hD
  · exact (rf_centered_identity E hθ ω hD).2.2
  · simp [Experiment.rfTc, ← hD]

end RFClt

/-- **Closed/open event transfer** (Step 2 of the proof of Theorem G.5, with the augmented
coordinates `(T_OOS^{-1/2}, T_OOS/T, W)`): under Assumption 10 with a
constant scale, for closed `F ⊆` open `U`,
`limsup P((T_OOS^{-1/2}, T_OOS/T, W¹) ∈ F) ≤ limsup P((T_OOS^{-1/2}, T_OOS/T, W⁰) ∈ U)`.
Proved through `RFTransferHyp.transfer`, from the smooth-test comparison
(`RFTransferHyp.smooth_comparison`) by bump-function approximation of the indicators of `F` and
`U`. -/
theorem rf_event_transfer {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ)
    (h : AssRFCltConst P R σ0 δ Cmom) {F U : Set (ℝ × ℝ × WSpace ι)} (hF : IsClosed F)
    (hU : IsOpen U) (hFU : F ⊆ U) :
    limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω) ∈ F})
        atTop
      ≤ limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W0 n ω) ∈ U})
        atTop := by
  obtain ⟨c, C, hc, hev⟩ := h.dec.hratio
  have hbd : ∃ C', ∀ᶠ n in atTop,
      ‖((1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n) : ℝ × ℝ)‖ ≤ C' := by
    refine ⟨max 1 (1 / c), ?_⟩
    filter_upwards [hev] with n hn
    have h1 : c ≤ (R.T n : ℝ) / R.m n := hn.1
    have hm : (1 : ℝ) ≤ R.m n := by
      rcases Nat.eq_zero_or_pos (R.m n) with h0 | h0
      · rw [h0, Nat.cast_zero, div_zero] at h1; linarith
      · exact_mod_cast h0
    have hT : 0 < (R.T n : ℝ) := by
      rcases Nat.eq_zero_or_pos (R.T n) with h0 | h0
      · rw [h0, Nat.cast_zero, zero_div] at h1; linarith
      · exact_mod_cast h0
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine le_trans ?_ (le_max_left _ _)
      have hs : 1 ≤ Real.sqrt (R.m n : ℝ) := Real.one_le_sqrt.2 hm
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).2 hs
    · refine le_trans ?_ (le_max_right _ _)
      show ‖(R.m n : ℝ) / R.T n‖ ≤ 1 / c
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show (R.m n : ℝ) / R.T n = 1 / ((R.T n : ℝ) / R.m n) by rw [one_div_div]]
      exact one_div_le_one_div_of_le hc h1
  have key := (h.transferHyp.transfer (E := ℝ × ℝ)
    (fun n => (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n)) hbd).2
    ((fun y : (ℝ × ℝ) × WSpace ι => (y.1.1, y.1.2, y.2)) ⁻¹' F)
    ((fun y : (ℝ × ℝ) × WSpace ι => (y.1.1, y.1.2, y.2)) ⁻¹' U)
    (hF.preimage (by fun_prop)) (hU.preimage (by fun_prop)) (fun y hy => hFU hy)
  exact key

/-- The clamped maps reconstruct the decoupled statistics (at `W⁰`). -/
theorem rf_clamped_eq0 {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (R : RFCltDesign Ω ι)
    {d : ℝ} (n : ℕ) (hm : 0 < R.m n) (ω : Ω) (hD : d ≤ ((R.E0 n).sample ω).D) :
    RFClamp.Td d (R.σ n ^ 2) (1 / Real.sqrt (R.m n : ℝ)) R.z (R.W0 n ω)
        = (R.E0 n).rfTc (R.σ n ^ 2) ω ∧
    RFClamp.sigd d (R.σ n ^ 2) (1 / Real.sqrt (R.m n : ℝ)) ((R.m n : ℝ) / R.T n) R.z (R.W0 n ω)
        = (R.E0 n).sigHat (R.Kg0 n) ω :=
  RFClamp.clamped_eq_gen (R.E0 n) (R.Kg0 n) R.z rfl ω hm hD (R.W0 n ω) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl

/-- **Decoupled conservative estimator** (no CLT): `σ̂⁰ ≥ σ⁰_{R²} − o_p(1)`. -/
theorem rf_decoupled_close {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ)
    (h : AssRFCltConst P R σ0 δ Cmom) :
    LiminfGeInProb P (fun n ω => (R.E0 n).sigHat (R.Kg0 n) ω)
      (fun n ω => (R.E0 n).sigR2 (σ0 ^ 2) ω) :=
  liminfGe_sigHat_of_caseA R.E0 (σ0 ^ 2) δ Cmom R.Kg0 R.z h.dec.hKz h.dec.hm h.dec.hA
    h.dec.hllg h.dec.hfourth h.dec.hnondeg h.dec.hv h.dec.hratio h.dec.hD h.dec.hA1 h.dec.hA2
    h.dec.hfK h.dec.hgrid

/-- **Decoupled centered CLT** (uses the martingale CLT `hHH`): `𝖳⁰/σ⁰_{R²} ⇒ N(0, 1)`. -/
theorem rf_decoupled_clt (hHH : Assumed.HallHeydeCor31) {Ω ι : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] (R : RFCltDesign Ω ι)
    (σ0 δ Cmom : ℝ) (h : AssRFCltConst P R σ0 δ Cmom) :
    TendstoInDistribution (fun n ω => (R.E0 n).rfTc (σ0 ^ 2) ω / (R.E0 n).sigR2 (σ0 ^ 2) ω)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hd := h.dec
  obtain ⟨c0, C0, hc0, hrat⟩ := hd.hratio
  have hTm : ∀ᶠ n in atTop, 0 < (R.E0 n).T ∧ 0 < (R.E0 n).m := by
    filter_upwards [hrat, hd.hm.eventually_gt_atTop 0] with n h1 hn
    refine ⟨Nat.pos_of_ne_zero fun hT0 => ?_, hn⟩
    have := h1.1
    rw [hT0, Nat.cast_zero, zero_div] at this
    linarith
  have hΛD := lambdaT_tendsto_of_caseA hHH R.E0 (σ0 ^ 2) δ Cmom hTm hd.hA hd.hthird hd.hfourth
    hd.hLam
  have hσ : 0 < σ0 ^ 2 := (hd.hA 0).sigEps_pos
  have hR := littleOP_D_div_mse0 R.E0 hd.hm hd.hA hd.hfourth
  have hHle : ∀ n, (R.E0 n).H ≤ mΩ := fun n => (hd.hA n).H_le
  have hfm : ∀ n t, Measurable ((R.E0 n).f t) := fun n t =>
    ((hd.hA n).f_meas t).mono (hHle n) le_rfl
  set Y : ℕ → Ω → ℝ := fun n ω => (R.E0 n).mse0 (σ0 ^ 2) ω / ((R.E0 n).sample ω).D with hY_def
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    (((R.E0 n).measurable_mse0 (hd.hA n).f_meas (σ0 ^ 2)).mono (hHle n) le_rfl).div
      ((R.E0 n).measurable_D (hfm n) (hd.hA n).eps_meas)
  have hY : TendstoInMeasure P Y atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hR _ (lt_min one_half_pos (half_pos hε))) (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra hlt
    exact absurd hω (not_le.2 (abs_div_sub_one_lt ((R.E0 n).mse0_pos hσ ω) hε (not_le.1 hlt)))
  have hW := TendstoInDistribution.mul_of_tendstoInMeasure_one hΛD hY
    (fun n => (hYm n).aemeasurable)
  exact hW.congr (fun n => ae_of_all _ fun ω => (RFClt.rfTc_div_sigR2 (R.E0 n) hσ ω).symm)
    (ae_of_all _ fun _ => rfl)

/-- The shifted centered-tail bound (`rf_shifted_limsup`) for the constant-scale design (uses
`hHH`). -/
theorem rf_shifted_limsup_const (hHH : Assumed.HallHeydeCor31) {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] (R : RFCltDesign Ω ι)
    (σ0 δ Cmom : ℝ) (h : AssRFCltConst P R σ0 δ Cmom) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ α t : ℝ, α ≤ 0 → 0 ≤ t →
      limsup (fun n => P {ω | (R.E1 n).rfTc (σ0 ^ 2) ω < α * R.hat n ω + t}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + t / c0)) := by
  have hZ := rf_decoupled_clt hHH R σ0 δ Cmom h
  have hclose := rf_decoupled_close R σ0 δ Cmom h
  obtain ⟨c0, hc0, hσc⟩ := h.dec.hnondeg
  obtain ⟨d, hd, hDd⟩ := h.dec.hD
  refine ⟨c0, hc0, fun α t hα ht => ?_⟩
  have hm : ∀ᶠ n in atTop, 0 < R.m n := h.dec.hm.eventually_gt_atTop 0
  have hθ : 0 < σ0 ^ 2 := pow_pos h.σ0_pos 2
  have hθσ : ∀ n, R.σ n ^ 2 = σ0 ^ 2 := fun n => by rw [h.σ_const]
  obtain ⟨hcT, hcS⟩ := rf_clamped_continuous R.z hd hθ
  set G : ℝ × ℝ × WSpace ι → ℝ := fun y =>
    RFClamp.Td d (σ0 ^ 2) y.1 R.z y.2.2 - α * RFClamp.sigd d (σ0 ^ 2) y.1 y.2.1 R.z y.2.2
    with hGdef
  have hG : Continuous G := hcT.sub (continuous_const.mul hcS)
  refine RFClt.le_cdf_of_forall_pos fun ε hε => ?_
  set s : ℝ := c0 * ε / 2 with hs
  set η : ℝ := c0 * ε / (2 * (|α| + 1)) with hη
  have hs0 : 0 < s := by positivity
  have hη0 : 0 < η := by positivity
  set x : ℝ := α + (t + s + |α| * η) / c0 with hx
  have hxle : x ≤ α + t / c0 + ε := by
    have h1 : |α| * η ≤ c0 * ε / 2 := by
      have hq : |α| / (|α| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc |α| * η = c0 * ε / 2 * (|α| / (|α| + 1)) := by rw [hη]; field_simp
        _ ≤ c0 * ε / 2 := mul_le_of_le_one_right (by positivity) hq
    have h2 : (t + s + |α| * η) / c0 ≤ t / c0 + ε := by
      rw [div_le_iff₀ hc0, add_mul, div_mul_cancel₀ _ hc0.ne']
      linarith
    linarith
  -- (1) the actual event, outside `{D < d}`, is a closed event of `(m^{-1/2}, m/T, W¹)`
  have h1 : ∀ᶠ n in atTop, P {ω | (R.E1 n).rfTc (σ0 ^ 2) ω < α * R.hat n ω + t}
      ≤ P {ω | ((R.E0 n).sample ω).D < d}
        + P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω) ∈ {y | G y ≤ t}} := by
    filter_upwards [hm] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hDω : ((R.E0 n).sample ω).D < d
    · exact Or.inl hDω
    · right
      have hD1 : d ≤ ((R.E1 n).sample ω).D := by
        rw [show ((R.E1 n).sample ω).D = ((R.E0 n).sample ω).D from
          RFClt.D_withK (R.E0 n) (R.Kg1 n R.z) ω]
        exact not_lt.1 hDω
      obtain ⟨e1, e2⟩ := rf_clamped_eq R hd n hn ω hD1
      rw [hθσ n] at e1 e2
      show RFClamp.Td d (σ0 ^ 2) (1 / Real.sqrt (R.m n : ℝ)) R.z (R.W1 n ω)
        - α * RFClamp.sigd d (σ0 ^ 2) (1 / Real.sqrt (R.m n : ℝ)) ((R.m n : ℝ) / R.T n) R.z
          (R.W1 n ω) ≤ t
      rw [e1, e2]
      linarith
  -- (2) transfer to `W⁰`
  have h2 := rf_event_transfer R σ0 δ Cmom h (isClosed_le hG continuous_const)
    (isOpen_lt hG continuous_const) (fun y (hy : G y ≤ t) => show G y < t + s by linarith)
  -- (3) the decoupled open event, outside small events, is a CLT event
  have h3 : ∀ᶠ n in atTop,
      P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W0 n ω) ∈ {y | G y < t + s}}
      ≤ P {ω | (R.E0 n).rfTc (σ0 ^ 2) ω / (R.E0 n).sigR2 (σ0 ^ 2) ω ≤ x}
        + (P {ω | ((R.E0 n).sample ω).D < d}
          + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
            + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - η})) := by
    filter_upwards [hm] with n hn
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_union_le _ _)))))
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨hC, hB, hS, hH⟩ := hcon
    obtain ⟨e1, e2⟩ := rf_clamped_eq0 R n hn ω hB
    rw [hθσ n] at e1 e2
    have hω' : (R.E0 n).rfTc (σ0 ^ 2) ω - α * (R.E0 n).sigHat (R.Kg0 n) ω < t + s := by
      have h' : RFClamp.Td d (σ0 ^ 2) (1 / Real.sqrt (R.m n : ℝ)) R.z (R.W0 n ω)
          - α * RFClamp.sigd d (σ0 ^ 2) (1 / Real.sqrt (R.m n : ℝ)) ((R.m n : ℝ) / R.T n) R.z
            (R.W0 n ω) < t + s := hω
      rwa [e1, e2] at h'
    have hσp : 0 < (R.E0 n).sigR2 (σ0 ^ 2) ω := lt_of_lt_of_le hc0 hS
    have k1 : α * (R.E0 n).sigHat (R.Kg0 n) ω ≤ α * ((R.E0 n).sigR2 (σ0 ^ 2) ω - η) :=
      mul_le_mul_of_nonpos_left hH hα
    have k2 : t + s + |α| * η ≤ (t + s + |α| * η) / c0 * (R.E0 n).sigR2 (σ0 ^ 2) ω := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left hS (by positivity)
    have k3 : -α * η = |α| * η := by rw [abs_of_nonpos hα]
    refine absurd ?_ (not_le.2 hC)
    rw [div_le_iff₀ hσp, hx, add_mul]
    nlinarith
  have hB : Tendsto (fun n => P {ω | ((R.E0 n).sample ω).D < d}) atTop (𝓝 0) := hDd
  have hrest : Tendsto (fun n => P {ω | ((R.E0 n).sample ω).D < d}
      + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
        + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - η})) atTop (𝓝 0) := by
    simpa using hDd.add (hσc.add (hclose η hη0))
  have hlim := TendstoInDistribution.limsup_measure_le_Iic hZ x
  rw [← ofReal_cdf] at hlim
  calc limsup (fun n => P {ω | (R.E1 n).rfTc (σ0 ^ 2) ω < α * R.hat n ω + t}) atTop
      ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}
        + P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω) ∈ {y | G y ≤ t}})
          atTop := limsup_le_limsup h1
    _ ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}) atTop
        + limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω)
          ∈ {y | G y ≤ t}}) atTop := ENNReal.limsup_add_le _ _
    _ = limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω)
          ∈ {y | G y ≤ t}}) atTop := by rw [hB.limsup_eq, zero_add]
    _ ≤ limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W0 n ω)
          ∈ {y | G y < t + s}}) atTop := h2
    _ ≤ limsup (fun n => P {ω | (R.E0 n).rfTc (σ0 ^ 2) ω / (R.E0 n).sigR2 (σ0 ^ 2) ω ≤ x}
        + (P {ω | ((R.E0 n).sample ω).D < d}
          + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
            + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - η}))) atTop :=
        limsup_le_limsup h3
    _ ≤ limsup (fun n => P {ω | (R.E0 n).rfTc (σ0 ^ 2) ω / (R.E0 n).sigR2 (σ0 ^ 2) ω ≤ x})
          atTop
        + limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}
          + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
            + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - η})) atTop :=
        ENNReal.limsup_add_le _ _
    _ = limsup (fun n => P {ω | (R.E0 n).rfTc (σ0 ^ 2) ω / (R.E0 n).sigR2 (σ0 ^ 2) ω ≤ x})
          atTop := by rw [hrest.limsup_eq, add_zero]
    _ ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) x) := hlim
    _ ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + t / c0 + ε)) :=
        ENNReal.ofReal_le_ofReal (monotone_cdf _ hxle)

/-- The lower bound on the pivotal estimator (`rf_hat_away`) for the constant-scale design (no
CLT). -/
theorem rf_hat_away_const {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ)
    (h : AssRFCltConst P R σ0 δ Cmom) : AwayFromZeroInProb P R.hat := by
  have hclose := rf_decoupled_close R σ0 δ Cmom h
  obtain ⟨c0, hc0, hσc⟩ := h.dec.hnondeg
  obtain ⟨d, hd, hDd⟩ := h.dec.hD
  have hm : ∀ᶠ n in atTop, 0 < R.m n := h.dec.hm.eventually_gt_atTop 0
  have hθ : 0 < σ0 ^ 2 := pow_pos h.σ0_pos 2
  have hθσ : ∀ n, R.σ n ^ 2 = σ0 ^ 2 := fun n => by rw [h.σ_const]
  obtain ⟨-, hcS⟩ := rf_clamped_continuous R.z hd hθ
  set G : ℝ × ℝ × WSpace ι → ℝ := fun y => RFClamp.sigd d (σ0 ^ 2) y.1 y.2.1 R.z y.2.2
    with hGdef
  refine ⟨c0 / 4, by positivity, ?_⟩
  have h1 : ∀ᶠ n in atTop, P {ω | R.hat n ω < c0 / 4}
      ≤ P {ω | ((R.E0 n).sample ω).D < d}
        + P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω)
          ∈ {y | G y ≤ c0 / 4}} := by
    filter_upwards [hm] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hDω : ((R.E0 n).sample ω).D < d
    · exact Or.inl hDω
    · right
      have hD1 : d ≤ ((R.E1 n).sample ω).D := by
        rw [show ((R.E1 n).sample ω).D = ((R.E0 n).sample ω).D from
          RFClt.D_withK (R.E0 n) (R.Kg1 n R.z) ω]
        exact not_lt.1 hDω
      obtain ⟨-, e2⟩ := rf_clamped_eq R hd n hn ω hD1
      rw [hθσ n] at e2
      show RFClamp.sigd d (σ0 ^ 2) (1 / Real.sqrt (R.m n : ℝ)) ((R.m n : ℝ) / R.T n) R.z
          (R.W1 n ω) ≤ c0 / 4
      rw [e2]
      exact hω.le
  have hG : Continuous G := hcS
  have h2 := rf_event_transfer R σ0 δ Cmom h (isClosed_le hG continuous_const)
    (isOpen_lt hG continuous_const)
    (fun y (hy : G y ≤ c0 / 4) => show G y < c0 / 2 by linarith)
  have h3 : ∀ᶠ n in atTop,
      P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W0 n ω) ∈ {y | G y < c0 / 2}}
      ≤ P {ω | ((R.E0 n).sample ω).D < d}
        + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
          + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - c0 / 2}) := by
    filter_upwards [hm] with n hn
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _)))
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hS, hH⟩ := hcon
    obtain ⟨-, e2⟩ := rf_clamped_eq0 R n hn ω hB
    rw [hθσ n] at e2
    have h' : RFClamp.sigd d (σ0 ^ 2) (1 / Real.sqrt (R.m n : ℝ)) ((R.m n : ℝ) / R.T n) R.z
        (R.W0 n ω) < c0 / 2 := hω
    rw [e2] at h'
    linarith
  have hrest : Tendsto (fun n => P {ω | ((R.E0 n).sample ω).D < d}
      + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
        + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - c0 / 2})) atTop
      (𝓝 0) := by
    simpa using hDd.add (hσc.add (hclose (c0 / 2) (by positivity)))
  have hB : Tendsto (fun n => P {ω | ((R.E0 n).sample ω).D < d}) atTop (𝓝 0) := hDd
  have hlim : limsup (fun n => P {ω | R.hat n ω < c0 / 4}) atTop ≤ 0 :=
    calc limsup (fun n => P {ω | R.hat n ω < c0 / 4}) atTop
        ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}
          + P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω)
            ∈ {y | G y ≤ c0 / 4}}) atTop := limsup_le_limsup h1
      _ ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}) atTop
          + limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω)
            ∈ {y | G y ≤ c0 / 4}}) atTop := ENNReal.limsup_add_le _ _
      _ = limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W1 n ω)
            ∈ {y | G y ≤ c0 / 4}}) atTop := by rw [hB.limsup_eq, zero_add]
      _ ≤ limsup (fun n => P {ω | (1 / Real.sqrt (R.m n : ℝ), (R.m n : ℝ) / R.T n, R.W0 n ω)
            ∈ {y | G y < c0 / 2}}) atTop := h2
      _ ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}
          + (P {ω | (R.E0 n).sigR2 (σ0 ^ 2) ω < c0}
            + P {ω | (R.E0 n).sigHat (R.Kg0 n) ω < (R.E0 n).sigR2 (σ0 ^ 2) ω - c0 / 2}))
            atTop := limsup_le_limsup h3
      _ = 0 := hrest.limsup_eq
  exact tendsto_of_le_liminf_of_limsup_le zero_le hlim

/-- **Shifted centered-tail bound** (Steps 3–4 of the proof of Theorem G.5): under Assumption 10
there is `c₀ > 0` with, for every `α ≤ 0` and `t ≥ 0`,
`limsup P(𝖳¹_n < α σ̂¹_{R²} + t) ≤ Φ(α + t/c₀)` (actual design). -/
theorem rf_shifted_limsup (hHH : Assumed.HallHeydeCor31)
    {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    (R : RFCltDesign Ω ι) (δ Cmom : ℝ) (h : AssRFClt P R δ Cmom) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ α t : ℝ, α ≤ 0 → 0 ≤ t →
      limsup (fun n => P {ω | (R.E1 n).rfTc (R.σ n ^ 2) ω < α * R.hat n ω + t}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + t / c0)) := by
  obtain ⟨c, C, hc, hcC⟩ := h.σ_bounds
  have hσ : ∀ n, R.σ n ≠ 0 := fun n => (hc.trans_le (hcC n).1).ne'
  obtain ⟨c0, hc0, H⟩ :=
    rf_shifted_limsup_const hHH R.std 1 δ Cmom (assRFCltConst_std R δ Cmom h)
  refine ⟨c0, hc0, fun α t hα ht => le_of_eq_of_le
    (Filter.limsup_congr (Eventually.of_forall fun n => congrArg P (Set.ext fun ω => ?_)))
    (H α t hα ht)⟩
  obtain ⟨-, hh, -, -, hT⟩ := R.std_stats n (hσ n) ω
  simp only [Set.mem_ofPred_eq]
  rw [one_pow, hT, hh]

/-- **The actual pivotal estimator is bounded away from zero** (proof of Theorem I.1 in case (c)):
`P(σ̂¹_{R²} < c) → 0` for some `c > 0` (no CLT is needed: Assumption 11, the conservative
comparison `σ̂⁰ ≥ σ⁰_{R²} − o_p(1)` and the transfer of Step 2). -/
theorem rf_hat_away
    {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    (R : RFCltDesign Ω ι) (δ Cmom : ℝ) (h : AssRFClt P R δ Cmom) :
    AwayFromZeroInProb P R.hat := by
  obtain ⟨c, C, hc, hcC⟩ := h.σ_bounds
  have hσ : ∀ n, R.σ n ≠ 0 := fun n => (hc.trans_le (hcC n).1).ne'
  obtain ⟨c0, hc0, H⟩ := rf_hat_away_const R.std 1 δ Cmom (assRFCltConst_std R δ Cmom h)
  refine ⟨c0, hc0, H.congr fun n => congrArg P (Set.ext fun ω => ?_)⟩
  show R.std.hat n ω < c0 ↔ R.hat n ω < c0
  rw [(R.std_stats n (hσ n) ω).2.1]


/-! ## Theorem G.5 and Theorem I.1(c): assembly -/

/-- The two limsup bounds of the constant-scale theorems: the bound
`√T_OOS (R̃²_* − R̂²_LB) ≥ 𝖳` of `rf_centered_identity` off `{D < d}` and the shifted tail bound
at `t = 0`; then the event conversion with the lower bound on `σ̂_{R²}`. -/
theorem rf_case_c_bound_const (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ)
    (h : AssRFCltConst P R σ0 δ Cmom) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.num n ω < α * R.hat n ω}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.hat n ω = 0 ∨ R.num n ω / R.hat n ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) := by
  obtain ⟨c0, hc0, hST⟩ := rf_shifted_limsup_const hHH R σ0 δ Cmom h
  obtain ⟨d, hd, hDd⟩ := h.dec.hD
  obtain ⟨c, hc, hcP⟩ := rf_hat_away_const R σ0 δ Cmom h
  have hθσ : ∀ n, R.σ n ^ 2 = σ0 ^ 2 := fun n => by rw [h.σ_const]
  have hθ : ∀ n, 0 < R.σ n ^ 2 := fun n => by rw [hθσ n]; exact pow_pos h.σ0_pos 2
  have hfirst : ∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.num n ω < α * R.hat n ω}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
    intro α hα
    have hle : ∀ n, P {ω | R.num n ω < α * R.hat n ω}
        ≤ P {ω | ((R.E0 n).sample ω).D < d}
          + P {ω | (R.E1 n).rfTc (σ0 ^ 2) ω < α * R.hat n ω + 0} := by
      intro n
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hDω : ((R.E0 n).sample ω).D < d
      · exact Or.inl hDω
      · right
        have hD1 : 0 < ((R.E1 n).sample ω).D := by
          rw [show ((R.E1 n).sample ω).D = ((R.E0 n).sample ω).D from
            RFClt.D_withK (R.E0 n) (R.Kg1 n R.z) ω]
          exact lt_of_lt_of_le hd (not_lt.1 hDω)
        have hS := (rf_centered_identity (R.E1 n) (hθ n) ω hD1).1
        have hnn : 0 ≤ Real.sqrt ((R.E1 n).m : ℝ) * ((R.E1 n).sample ω).Bhat
            / ((R.E1 n).mse0 (R.σ n ^ 2) ω * (1 + ((R.E1 n).sample ω).Lhat)) :=
          div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((R.E1 n).Bhat_nonneg' ω))
            (mul_nonneg ((R.E1 n).mse0_pos (hθ n) ω).le
              (by linarith [Sample.Lhat_nonneg ((R.E1 n).sample ω)]))
        have hnum : R.num n ω = Real.sqrt ((R.E1 n).m : ℝ)
            * ((R.E1 n).Rtilde2 (R.σ n ^ 2) ω - ((R.E1 n).sample ω).RLB) := rfl
        rw [hθσ n] at hS hnn
        rw [hnum, hθσ n, hS] at hω
        linarith
    have hB : Tendsto (fun n => P {ω | ((R.E0 n).sample ω).D < d}) atTop (𝓝 0) := hDd
    calc limsup (fun n => P {ω | R.num n ω < α * R.hat n ω}) atTop
        ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}
          + P {ω | (R.E1 n).rfTc (σ0 ^ 2) ω < α * R.hat n ω + 0}) atTop :=
          limsup_le_limsup (Eventually.of_forall hle)
      _ ≤ limsup (fun n => P {ω | ((R.E0 n).sample ω).D < d}) atTop
          + limsup (fun n => P {ω | (R.E1 n).rfTc (σ0 ^ 2) ω < α * R.hat n ω + 0}) atTop :=
          ENNReal.limsup_add_le _ _
      _ ≤ 0 + ENNReal.ofReal (cdf (gaussianReal 0 1) (α + 0 / c0)) := by
          rw [hB.limsup_eq]; exact add_le_add le_rfl (hST α 0 hα le_rfl)
      _ = ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by rw [zero_div, add_zero, zero_add]
  refine ⟨hfirst, fun α hα => ?_⟩
  have hle : ∀ n, P {ω | R.hat n ω = 0 ∨ R.num n ω / R.hat n ω < α}
      ≤ P {ω | R.hat n ω < c} + P {ω | R.num n ω < α * R.hat n ω} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hlt : R.hat n ω < c
    · exact Or.inl hlt
    · right
      have hpos : 0 < R.hat n ω := lt_of_lt_of_le hc (not_lt.1 hlt)
      rcases hω with h0 | h1
      · exact absurd h0 hpos.ne'
      · rwa [div_lt_iff₀ hpos] at h1
  calc limsup (fun n => P {ω | R.hat n ω = 0 ∨ R.num n ω / R.hat n ω < α}) atTop
      ≤ limsup (fun n => P {ω | R.hat n ω < c} + P {ω | R.num n ω < α * R.hat n ω}) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ ≤ limsup (fun n => P {ω | R.hat n ω < c}) atTop
        + limsup (fun n => P {ω | R.num n ω < α * R.hat n ω}) atTop := ENNReal.limsup_add_le _ _
    _ ≤ 0 + ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
        rw [hcP.limsup_eq]; exact add_le_add le_rfl (hfirst α hα)
    _ = ENNReal.ofReal (cdf (gaussianReal 0 1) α) := zero_add _

/-- Theorem G.5 with a constant scale (helper). -/
theorem rf_clt_const (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ)
    (h : AssRFCltConst P R σ0 δ Cmom) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.num n ω < α * R.hat n ω}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    R.Confidence P := by
  have hc := rf_case_c_bound_const hHH R σ0 δ Cmom h
  exact ⟨hc.1, liminf_conf_of_limsup (fun n ω => (R.E1 n).Rtilde2 (R.σ n ^ 2) ω)
    (fun n ω => ((R.E1 n).sample ω).RLB) R.hat R.m (h.dec.hm.eventually_gt_atTop 0)
    (fun n ω => Real.sqrt_nonneg _) hc.2⟩

/-- Theorem I.1(c) with a constant scale (helper). -/
theorem rf_case_c_const (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] (R : RFCltDesign Ω ι) (σ0 δ Cmom : ℝ)
    (h : AssRFCltConst P R σ0 δ Cmom) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.hat n ω = 0 ∨ R.num n ω / R.hat n ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    R.Confidence P := by
  have hc := rf_case_c_bound_const hHH R σ0 δ Cmom h
  exact ⟨hc.2, (rf_clt_const hHH R σ0 δ Cmom h).2⟩

/-- **Theorem G.5.** Under Assumption 10, for every `α ≤ 0`,
`limsup P(√T_OOS (R̃²_* − R̂²_LB) < α σ̂_{R²}) ≤ Φ(α)`, and (I.3) is an asymptotic one-sided
`(1 − γ)` confidence bound for `R̃²_*` (`0 < γ ≤ 1/2`). The martingale CLT `hHH` enters through
case (a) of Theorem I.1 for the decoupled design. Probabilities are `ℝ≥0∞`-valued. -/
theorem paper_thm_rf_clt (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] (R : RFCltDesign Ω ι) (δ Cmom : ℝ)
    (h : AssRFClt P R δ Cmom) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.num n ω < α * R.hat n ω}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    R.Confidence P := by
  have hstd := rf_clt_const hHH R.std 1 δ Cmom (assRFCltConst_std R δ Cmom h)
  obtain ⟨c, C, hc, hcC⟩ := h.σ_bounds
  have hσ : ∀ n, R.σ n ≠ 0 := fun n => (hc.trans_le (hcC n).1).ne'
  have hconf : R.Confidence P := by
    intro γ zq h1 h2 h3
    refine (hstd.2 γ zq h1 h2 h3).trans_eq
      (Filter.liminf_congr (Eventually.of_forall fun n => congrArg P (Set.ext fun ω => ?_)))
    obtain ⟨-, hh, hRLB, hRt, -⟩ := R.std_stats n (hσ n) ω
    simp only [Set.mem_ofPred_eq]
    rw [hh, hRLB, show R.std.σ n = 1 from rfl, one_pow, hRt]
    rfl
  refine ⟨fun α hα => le_of_eq_of_le
    (Filter.limsup_congr (Eventually.of_forall fun n => congrArg P (Set.ext fun ω => ?_)))
    (hstd.1 α hα), hconf⟩
  obtain ⟨hnum, hh, -, -, -⟩ := R.std_stats n (hσ n) ω
  simp only [Set.mem_ofPred_eq]
  rw [hnum, hh]

/-- **Theorem I.1, case (c).** `f̂` is ridge regression (12) on features of the signals and
Assumption 10 holds. Then (I.2) holds for every `α ≤ 0`,
`limsup P(σ̂_{R²} = 0 or √T_OOS (R̃²_* − R̂²_LB)/σ̂_{R²} < α) ≤ Φ(α)` (the event `σ̂_{R²} = 0`
counted as a failure, as in case (a)), and so does (I.3). -/
theorem paper_main_th_main_text_case_c (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] (R : RFCltDesign Ω ι) (δ Cmom : ℝ)
    (h : AssRFClt P R δ Cmom) :
    (∀ α : ℝ, α ≤ 0 →
      limsup (fun n => P {ω | R.hat n ω = 0 ∨ R.num n ω / R.hat n ω < α}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
    R.Confidence P := by
  have hstd := rf_case_c_const hHH R.std 1 δ Cmom (assRFCltConst_std R δ Cmom h)
  obtain ⟨c, C, hc, hcC⟩ := h.σ_bounds
  have hσ : ∀ n, R.σ n ≠ 0 := fun n => (hc.trans_le (hcC n).1).ne'
  have hconf : R.Confidence P := by
    intro γ zq h1 h2 h3
    refine (hstd.2 γ zq h1 h2 h3).trans_eq
      (Filter.liminf_congr (Eventually.of_forall fun n => congrArg P (Set.ext fun ω => ?_)))
    obtain ⟨-, hh, hRLB, hRt, -⟩ := R.std_stats n (hσ n) ω
    simp only [Set.mem_ofPred_eq]
    rw [hh, hRLB, show R.std.σ n = 1 from rfl, one_pow, hRt]
    rfl
  refine ⟨fun α hα => le_of_eq_of_le
    (Filter.limsup_congr (Eventually.of_forall fun n => congrArg P (Set.ext fun ω => ?_)))
    (hstd.1 α hα), hconf⟩
  obtain ⟨hnum, hh, -, -, -⟩ := R.std_stats n (hσ n) ω
  simp only [Set.mem_ofPred_eq]
  rw [hnum, hh]

/-! ## Lemma G.4: Assumption 10 on a checked grid gives `RFGridFacts`

Lemma G.4 assumes Assumption 10 on every sufficiently fine checked grid `{v τ̌ : v ∈ V}` with
reporting penalty `z_ref τ̌`. The intermediate form `lem_penalty_rf_of_gridFacts` (`RFCoupling`)
takes instead the facts `RFGridFacts` that the proof of Theorem G.5 derives from it.
`rf_gridFacts_of_assRFClt` is that derivation, and `paper_lem_penalty_rf` combines the two. The
scale is the array's deterministic `σ_n`; the decoupled copy `ζ'` of Assumption 10(iii) is a
parameter (it is not part of `RFArray`). -/

/-- The checked-grid design of an `RFArray`: grid positions `V` (penalties `v τ̌`), reporting
position `z_ref`, scale `σ_n`, decoupled copy `ζ'`. Its label shocks are `ε_t/σ_n`. -/
def RFArray.checkedDesign {Ω : Type} [MeasurableSpace Ω] (R : RFArray Ω)
    (ζ' : (n : ℕ) → Ω → RFVec ((R.E n).T + (R.E n).m)) (V : Finset ℝ) (zref : ℝ)
    (hz : zref ∈ V) : RFCltDesign Ω V where
  T n := (R.E n).T
  m n := (R.E n).m
  p := R.p
  H n := (R.E n).H
  σ := R.σ
  f n := (R.E n).f
  zeta n t ω := (R.E n).eps t ω / R.σ n
  zeta' := ζ'
  feat n t ω v := (R.d n ω).h t v
  pen n u ω := (u : ℝ) * R.tauCheck n ω
  z := ⟨zref, hz⟩

/-- The reporting multiplier belongs to every fine checked grid. -/
theorem RFGrid.zref_mem_fine (g : RFGrid) (h : ℝ) : g.zref ∈ g.fine h :=
  Finset.mem_union_left _ g.hzref

/-! ### Proof of the bridge (`rf_gridFacts_of_assRFClt`) -/

namespace RFClt

theorem sample_ext {T m : ℕ} {S S' : Sample T m} (hK : S.K = S'.K) (h1 : S.fIS = S'.fIS)
    (h2 : S.eIS = S'.eIS) (h3 : S.fO = S'.fO) (h4 : S.eO = S'.eO) : S = S' := by
  cases S; cases S'; simp_all

theorem a_withK {Ω : Type} [MeasurableSpace Ω] (E : Experiment Ω)
    (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).a = (E.sample ω).a := rfl

/-- `σ̂_{R²}` as a function of the reporting sample and the grid samples. -/
noncomputable def sigHatS {T m : ℕ} {ι : Type} (S : Sample T m) (Sg : ι → Sample T m) : ℝ :=
  Real.sqrt ((⨆ x : Icc (0 : ℝ) (⨅ u, (Sg u).mse / (1 + (Sg u).Lhat)),
      max 0 (RFStd.pA2 S ((m : ℝ) / T)
          (2 * (T : ℝ) / (m : ℝ) ^ 2 * (S.Kᵀ * S.K * (S.Kᵀ * S.K)).trace) * (x : ℝ) ^ 2
        + RFStd.pA1 S ((m : ℝ) / T) ((T : ℝ) / (m : ℝ) ^ 2 * RFStd.qS S) (RFStd.pC S) * x))
    / ((1 + S.Lhat) ^ 2 * S.D ^ 4))

theorem sigHat_eq_sigHatS {Ω : Type} [MeasurableSpace Ω] (E : Experiment Ω) {ι : Type}
    (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    E.sigHat Kg ω = sigHatS (E.sample ω) (fun u => (E.withK (Kg u)).sample ω) := rfl

/-- `𝖳` as a function of `T_OOS`, the sample and the variance. -/
noncomputable def rfTcS {T m : ℕ} (S : Sample T m) (θ : ℝ) : ℝ :=
  (Real.sqrt (m : ℝ) * (S.mse - (S.Bhat + θ * (1 + S.Lhat)))
      - (S.Bhat + θ * (1 + S.Lhat)) * (Real.sqrt (m : ℝ) * (S.D - (S.a + θ))) / (S.a + θ))
    / (S.D * (1 + S.Lhat))

theorem rfTc_eq_rfTcS {Ω : Type} [MeasurableSpace Ω] (E : Experiment Ω) (θ : ℝ) (ω : Ω) :
    E.rfTc θ ω = rfTcS (E.sample ω) θ := rfl

end RFClt

/-- **Assumption 10 on a checked grid implies the facts used by Lemma G.4** (Steps 2–4 of the
proof of Theorem G.5): for an `RFArray` satisfying `RFArrayConditions`,
Assumption 10 for the checked-grid design (grid `V`, reporting `z_ref`) gives
`RFGridFacts P R V z_ref`. -/
theorem rf_gridFacts_of_assRFClt (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : RFArray Ω) (hR : RFArrayConditions P R)
    (ζ' : (n : ℕ) → Ω → RFVec ((R.E n).T + (R.E n).m)) (V : Finset ℝ) (zref : ℝ)
    (hz : zref ∈ V) (δ Cmom : ℝ) (h : AssRFClt P (R.checkedDesign ζ' V zref hz) δ Cmom) :
    RFGridFacts P R V zref := by
  set D := R.checkedDesign ζ' V zref hz with hDdef
  obtain ⟨c, C, hc, hcC⟩ := hR.σ_bounds
  have hσ : ∀ n, R.σ n ≠ 0 := fun n => (hc.trans_le (hcC n).1).ne'
  -- the label shocks of the checked design are `ζ`
  have hζ : ∀ n ω, D.zv n ω = R.ζ n ω := fun n ω => by
    funext i
    show (R.E n).eps ((i : ℕ) + 1) ω / R.σ n = R.ζ n ω i
    rw [hR.eps n ω i]
    field_simp [hσ n]
  -- the samples of the checked design are those of the checked experiments
  have hSu : ∀ n ω (u : V), D.sampleAt n u ω (D.zv n ω) (D.zv n ω)
      = ((R.E n).withK (R.Kcheck n u)).sample ω := fun n ω u => by
    rw [hζ n ω]
    refine RFClt.sample_ext rfl rfl ?_ rfl ?_ <;> funext t
    · show R.σ n * R.ζ n ω (Fin.castAdd _ t) = (R.E n).eps ((t : ℕ) + 1) ω
      exact (hR.eps n ω (Fin.castAdd _ t)).symm
    · show R.σ n * R.ζ n ω (Fin.natAdd _ t) = (R.E n).eps ((R.E n).T + (t : ℕ) + 1) ω
      exact (hR.eps n ω (Fin.natAdd _ t)).symm
  have hE1 : ∀ n ω, (D.E1 n).sample ω = (R.Echeck n zref).sample ω := fun n ω => hSu n ω D.z
  have hD' : ∀ n ω, ((D.E1 n).sample ω).D = ((R.E n).sample ω).D := fun n ω =>
    (congrArg Sample.D (hE1 n ω)).trans (RFClt.D_withK (R.E n) (R.Kcheck n zref) ω)
  have ha' : ∀ n ω, ((D.E1 n).sample ω).a = ((R.E n).sample ω).a := fun n ω =>
    (congrArg Sample.a (hE1 n ω)).trans (RFClt.a_withK (R.E n) (R.Kcheck n zref) ω)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `D` away from zero: `D = σ_n² D_std`
    obtain ⟨c', hc', hlim⟩ := h.dec.hD
    have hDs : ∀ n ω, ((R.E n).sample ω).D = R.σ n ^ 2 * ((D.std.E0 n).sample ω).D := by
      intro n ω
      have hy : ∀ t : Fin (R.E n).m, ((R.E n).sample ω).yO t
          = R.σ n * ((D.std.E0 n).sample ω).yO t := fun t => by
        show (R.E n).f ((R.E n).T + t) ω + (R.E n).eps ((R.E n).T + t + 1) ω
          = R.σ n * ((R.E n).f ((R.E n).T + t) ω / R.σ n
            + 1 * ((R.E n).eps ((R.E n).T + t + 1) ω / R.σ n))
        field_simp [hσ n]
      show (∑ t : Fin (R.E n).m, ((R.E n).sample ω).yO t ^ 2) / ((R.E n).m : ℝ)
        = R.σ n ^ 2 * ((∑ t : Fin (R.E n).m, ((D.std.E0 n).sample ω).yO t ^ 2) / ((R.E n).m : ℝ))
      simp only [hy, mul_pow, ← Finset.mul_sum, mul_div_assoc]
    refine ⟨c ^ 2 * c', by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hDs] at hω
    by_contra hge
    push Not at hge
    have hc2 : c ^ 2 ≤ R.σ n ^ 2 := pow_le_pow_left₀ hc.le (hcC n).1 2
    nlinarith
  · -- `𝖭₂` is the coordinate `inl 4` of `W¹`
    refine (rf_actual_tight D δ Cmom h (Sum.inl 4)).congr' fun n ω => ?_
    have eD : (D.sampleAt n D.z ω (D.zv n ω) (D.zv n ω)).D = ((R.E n).sample ω).D :=
      (congrArg Sample.D (hSu n ω D.z)).trans (RFClt.D_withK (R.E n) (R.Kcheck n zref) ω)
    have ea : (D.sampleAt n D.z ω (D.zv n ω) (D.zv n ω)).a = ((R.E n).sample ω).a :=
      (congrArg Sample.a (hSu n ω D.z)).trans (RFClt.a_withK (R.E n) (R.Kcheck n zref) ω)
    show Real.sqrt ((R.E n).m : ℝ) * (((R.E n).sample ω).D - (((R.E n).sample ω).a + R.σ n ^ 2))
      = Real.sqrt ((R.E n).m : ℝ) * ((D.sampleAt n D.z ω (D.zv n ω) (D.zv n ω)).D
        - ((D.sampleAt n D.z ω (D.zv n ω) (D.zv n ω)).a + R.σ n ^ 2))
    rw [eD, ea]
  · intro v hv
    refine (rf_actual_tight D δ Cmom h (Sum.inr (2, ⟨v, hv⟩))).congr' fun n ω => ?_
    have e := hSu n ω ⟨v, hv⟩
    have em := congrArg Sample.mse e
    have eb := congrArg Sample.Bhat e
    have el := congrArg Sample.Lhat e
    show Real.sqrt ((R.E n).m : ℝ) * ((((R.E n).withK (R.Kcheck n v)).sample ω).mse
        - ((((R.E n).withK (R.Kcheck n v)).sample ω).Bhat
          + R.σ n ^ 2 * (1 + (((R.E n).withK (R.Kcheck n v)).sample ω).Lhat)))
      = Real.sqrt ((R.E n).m : ℝ) * ((D.sampleAt n ⟨v, hv⟩ ω (D.zv n ω) (D.zv n ω)).mse
        - ((D.sampleAt n ⟨v, hv⟩ ω (D.zv n ω) (D.zv n ω)).Bhat
          + R.σ n ^ 2 * (1 + (D.sampleAt n ⟨v, hv⟩ ω (D.zv n ω) (D.zv n ω)).Lhat)))
    rw [em, eb, el]
    rfl
  · obtain ⟨c0, hc0, hST⟩ := rf_shifted_limsup hHH D δ Cmom h
    have hTH : ∀ n ω, R.Tcheck n zref ω = (D.E1 n).rfTc (D.σ n ^ 2) ω ∧
        R.sigHatCheck n V zref ω = D.hat n ω := by
      intro n ω
      have e := hE1 n ω
      have hTS : R.Tcheck n zref ω = RFClt.rfTcS ((R.Echeck n zref).sample ω) (R.σ n ^ 2) := by
        simp only [RFArray.Tcheck, RFArray.N1check, RFArray.N2, RFArray.sig2, Experiment.mseHat,
          Experiment.mse0, RFClt.rfTcS]
        rw [show ((R.Echeck n zref).sample ω).D = ((R.E n).sample ω).D from
            RFClt.D_withK (R.E n) (R.Kcheck n zref) ω,
          show ((R.Echeck n zref).sample ω).a = ((R.E n).sample ω).a from
            RFClt.a_withK (R.E n) (R.Kcheck n zref) ω]
        rfl
      have hT : R.Tcheck n zref ω = (D.E1 n).rfTc (D.σ n ^ 2) ω := by
        rw [RFClt.rfTc_eq_rfTcS, e]
        exact hTS
      have hg : (fun u => ((D.E1 n).withK (D.Kg1 n u)).sample ω)
          = fun u : V => ((R.Echeck n zref).withK (R.Kcheck n u)).sample ω :=
        funext fun u => hSu n ω u
      have hH : R.sigHatCheck n V zref ω = D.hat n ω := by
        have h1 := RFClt.sigHat_eq_sigHatS (R.Echeck n zref) (fun u : V => R.Kcheck n u) ω
        have h2 := RFClt.sigHat_eq_sigHatS (D.E1 n) (D.Kg1 n) ω
        rw [RFArray.sigHatCheck, RFCltDesign.hat]
        rw [h1, h2, hg, e]
        rfl
      exact ⟨hT, hH⟩
    refine ⟨c0, hc0, fun α s hα hs => ?_⟩
    have hset : ∀ n, {ω | R.Tcheck n zref ω < α * R.sigHatCheck n V zref ω + s}
        = {ω | (D.E1 n).rfTc (D.σ n ^ 2) ω < α * D.hat n ω + s} := fun n => by
      ext ω
      simp only [Set.mem_ofPred_eq, (hTH n ω).1, (hTH n ω).2]
    simp only [hset]
    exact hST α s hα hs.le

/-- The hypotheses of Lemma G.4 as stated in the paper: `PenaltyRFHyp` with its
field `fine` replaced by Assumption 10 on every sufficiently fine checked grid (with the
decoupled copy `ζ'`). -/
structure PenaltyRFHyp10 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (R : RFArray Ω)
    (g : RFGrid) (ζ' : (n : ℕ) → Ω → RFVec ((R.E n).T + (R.E n).m)) (δ Cmom : ℝ) :
    Prop where
  array : RFArrayConditions P R
  away : AwayFromZeroInProb P R.tauCheck
  energy : ∃ L : ℕ → Ω → ℝ, (∀ n, Measurable[(R.E n).H] (L n)) ∧ BigOP P L ∧
    ∀ n, ∀ᵐ ω ∂P,
      ∫⁻ v, ENNReal.ofReal (∑ t : Fin (R.E n).T,
          Gauss.coordDeriv (Fin.castAdd (R.E n).m t) (R.tauSec n ω) v ^ 2)
        ∂Gauss.γ ((R.E n).T + (R.E n).m)
      ≤ ENNReal.ofReal (L n ω / (R.E n).T)
  kSmall : BigOP P (fun n ω => kNorm (R.Kcheck n (g.u0 / 2) ω))
  y2 : BigOP P (fun n ω => ((R.E n).sample ω).yIS ⬝ᵥ ((R.E n).sample ω).yIS / (R.E n).T)
  yO2 : BigOP P (fun n ω => ((R.E n).sample ω).yO ⬝ᵥ ((R.E n).sample ω).yO / (R.E n).m)
  f2 : BigOP P (fun n ω => ((R.E n).sample ω).fIS ⬝ᵥ ((R.E n).sample ω).fIS / (R.E n).T)
  fO2 : BigOP P (fun n ω => ((R.E n).sample ω).fO ⬝ᵥ ((R.E n).sample ω).fO / (R.E n).m)
  fine : ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h < h0 →
    AssRFClt P (R.checkedDesign ζ' (g.fine h) g.zref (g.zref_mem_fine h)) δ Cmom

/-- **Lemma G.4.** Under the hypotheses of the lemma (`PenaltyRFHyp10`, with Assumption 10 on
every sufficiently fine checked grid), the conclusion of Theorem G.5 holds at the empirical grid
and reporting penalty `z_ref τ̂` (`RFConfidenceBound`). Uses the martingale CLT `hHH`; composed
from `rf_gridFacts_of_assRFClt` and `lem_penalty_rf_of_gridFacts` (`RFCoupling`). -/
theorem paper_lem_penalty_rf (hHH : Assumed.HallHeydeCor31)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {R : RFArray Ω}
    {g : RFGrid} {ζ' : (n : ℕ) → Ω → RFVec ((R.E n).T + (R.E n).m)} {δ Cmom : ℝ}
    (h : PenaltyRFHyp10 P R g ζ' δ Cmom) : RFConfidenceBound P R g := by
  obtain ⟨h0, hh0, hfine⟩ := h.fine
  exact lem_penalty_rf_of_gridFacts
    { array := h.array, away := h.away, energy := h.energy, kSmall := h.kSmall, y2 := h.y2,
      yO2 := h.yO2, f2 := h.f2, fO2 := h.fO2,
      fine := ⟨h0, hh0, fun r hr hr0 => rf_gridFacts_of_assRFClt hHH R h.array ζ'
        (g.fine r) g.zref (g.zref_mem_fine r) δ Cmom (hfine r hr hr0)⟩ }

/-! ## The `𝖭₁` coordinate of `W` and `RFCausalDesign.N1`, `S1`, `S2` (module `RFCoupling`) -/

/-- At a fixed state, if the feature maps of the design are those of a causal design `d`, the
`𝖭₁(z)` coordinate of `W_n` is `d.N1` (at the reporting penalty), and the corresponding entries
of the coupling sums are `d.S1` and `d.S2` (Proposition G.4 bounds exactly these entries). -/
theorem rf_W_N1_eq_causal {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (R : RFCltDesign Ω ι) (n : ℕ) (ω : Ω) (d : RFCausalDesign (R.T n) (R.m n) (R.p n))
    (hd : ∀ t v, d.h t v = R.feat n t ω v) :
    (∀ q : Gauss.ShockPair (R.N n), R.W n ω q (Sum.inr (2, R.z))
        = d.N1 (fun s => R.f n s ω) (fun t => R.f n (R.T n + t) ω) (R.σ n) (R.pen n R.z ω)
          q.1 q.2) ∧
    (∀ q : Gauss.ShockPair (R.N n), R.S1 n ω (Sum.inr (2, R.z)) q
        = d.S1 (fun s => R.f n s ω) (fun t => R.f n (R.T n + t) ω) (R.σ n) (R.pen n R.z ω)
          q.1 q.2) ∧
    (∀ q : Gauss.ShockPair (R.N n), R.S2 n ω (Sum.inr (2, R.z)) (Sum.inr (2, R.z)) q
        = d.S2 (fun s => R.f n s ω) (fun t => R.f n (R.T n + t) ω) (R.σ n) (R.pen n R.z ω)
          q.1 q.2) := by
  have hS : ∀ q : Gauss.ShockPair (R.N n), R.sampleAt n R.z ω q.1 q.2
      = d.sample (fun s => R.f n s ω) (fun t => R.f n (R.T n + t) ω) (R.σ n) (R.pen n R.z ω)
          q.1 q.2 := by
    intro q
    have hf : (fun t => R.feat n t ω q.2) = fun t => d.h t q.2 :=
      funext fun t => (hd t q.2).symm
    simp only [RFCltDesign.sampleAt, RFCltDesign.Kat]
    rw [hf]
    rfl
  have h1 : ∀ q : Gauss.ShockPair (R.N n), R.W n ω q (Sum.inr (2, R.z))
      = d.N1 (fun s => R.f n s ω) (fun t => R.f n (R.T n + t) ω) (R.σ n) (R.pen n R.z ω)
          q.1 q.2 := by
    intro q
    show Real.sqrt (R.m n : ℝ) * ((R.sampleAt n R.z ω q.1 q.2).mse
      - ((R.sampleAt n R.z ω q.1 q.2).Bhat
        + R.σ n ^ 2 * (1 + (R.sampleAt n R.z ω q.1 q.2).Lhat))) = _
    rw [hS q, RFCausalDesign.N1]
    ring
  have hfun : (fun q' : Gauss.ShockPair (R.N n) => R.W n ω q' (Sum.inr (2, R.z)))
      = fun q' => d.N1 (fun s => R.f n s ω) (fun t => R.f n (R.T n + t) ω) (R.σ n)
          (R.pen n R.z ω) q'.1 q'.2 := funext h1
  refine ⟨h1, fun q => ?_, fun q => ?_⟩
  · show ∑ t, Gauss.mixedPartial t
      (fun q' : Gauss.ShockPair (R.N n) => R.W n ω q' (Sum.inr (2, R.z))) q = _
    rw [hfun]
    rfl
  · show ∑ t, Gauss.dx t (fun q' : Gauss.ShockPair (R.N n) => R.W n ω q' (Sum.inr (2, R.z))) q
      * Gauss.dv t (fun q' : Gauss.ShockPair (R.N n) => R.W n ω q' (Sum.inr (2, R.z))) q = _
    rw [hfun]
    rfl

end

end LimitsToLearning
