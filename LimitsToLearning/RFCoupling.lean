import LimitsToLearning.PenaltyFeedback
import LimitsToLearning.Merged
import LimitsToLearning.LowRankAlgebra
import LimitsToLearning.FeedbackPerturbation
import LimitsToLearning.GaussianInterp

/-!
# Random-feature ridge weights: (G.11), Proposition G.4 and Lemma G.4

* (G.11), the derivative of the ridge weights in Theorem G.4: `paper_eq_rf_dK` (entrywise
  derivative of the ridge weights along a path of feature matrices, penalty fixed), the
  smoothness result `contDiff_rfK`, and the operator-norm helpers `opBound_rfQXt`,
  `opBound_kNorm`, `kNorm_le_of_opBound`.
* Proposition G.4: `paper_prop_rf_coupling` (pointwise, wherever the feature partials exist) and
  `paper_prop_rf_coupling_ae` (almost every feature argument under the standard Gaussian law,
  for globally Lipschitz features).
* Lemma G.4: `lem_penalty_rf_of_gridFacts`. The hypothesis "Assumption 10 holds on every
  sufficiently fine checked grid" enters through the facts `RFGridFacts`, which the proof of
  Theorem G.5 establishes from Assumption 10 on a fixed grid (as `CaseBPivotalFacts` does for
  Lemma G.3(ii)). The implication `Assumption 10 ⇒ RFGridFacts` and the public theorem
  `paper_lem_penalty_rf` are in `RFFeedbackClt`.

Conventions. Shock vectors are `Fin N → ℝ` with `N = T + m`; the 0-based coordinate `j`
is the paper's shock `ζ_{j+1}`. Training row `s : Fin T` (paper row `s+1`) has label
`f_s + σ ζ_{s+1}` (coordinate `Fin.castAdd m s`) and features `h_s(υ_1,…,υ_s)` (coordinates
`j < s`); evaluation row `t : Fin m` has label `f_{T+t} + σ ζ_{T+t+1}` (coordinate
`Fin.natAdd T t`) and features `h_{T+t}` (coordinates `j < T + t`). This matches
`Experiment.sample`, `sigTrain`, `sigEval`. Coordinate partial derivatives are
`Gauss.coordDeriv j F v` (module `GaussianInterp`; `0` where the partial does not exist; equal
to `lineDeriv ℝ F v (Pi.single j 1)` by `Gauss.coordDeriv_eq_lineDeriv`), and the standard
Gaussian law on `Fin N → ℝ` is `Gauss.γ N`. Matrix derivatives are stated entrywise, so no
matrix norm instance is chosen.
-/

namespace LimitsToLearning

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

/-! ## Shared notation -/

/-- Real `a × b` matrices. -/
abbrev RFMat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ

/-- Real vectors of length `a` (shock vectors, labels). -/
abbrev RFVec (a : ℕ) := Fin a → ℝ

/-! ## (G.11): the ridge weights and their differential -/

/-- The evaluation weights of ridge regression on features `X` (training, `T × p`) and `O`
(evaluation, `m × p`) at penalty `z`: `K = O Q X'/T`, `Q = (zI + X'X/T)⁻¹`. -/
noncomputable def rfK {T m p : ℕ} (z : ℝ) (X : RFMat T p) (O : RFMat m p) : RFMat m T :=
  (1 / (T : ℝ)) • (O * ridgeResolvent z (psiHat X) * Xᵀ)

/-- `ridgeKernel` is `rfK` at the training and evaluation signal matrices. -/
theorem ridgeKernel_eq_rfK {p : ℕ} (Sg : ℕ → Fin p → ℝ) (z : ℝ) (T m : ℕ) :
    ridgeKernel Sg z T m = rfK z (sigTrain Sg T) (sigEval Sg T m) := rfl

/-- The right side of (G.11): for feature perturbations `U = ∂X`, `V = ∂O`,
`∂K = (V − K U) Q X'/T + O Q U'(I − H)/T`, `H = X Q X'/T` (`ridgeHatM`). -/
noncomputable def rfDK {T m p : ℕ} (z : ℝ) (X : RFMat T p) (O : RFMat m p)
    (U : RFMat T p) (V : RFMat m p) : RFMat m T :=
  (1 / (T : ℝ)) • ((V - rfK z X O * U) * ridgeResolvent z (psiHat X) * Xᵀ)
    + (1 / (T : ℝ)) • (O * ridgeResolvent z (psiHat X) * Uᵀ * (1 - ridgeHatM z X))

/-! ### Entrywise calculus along a real parameter (proof helpers for (G.11)) -/

/-- Entrywise derivative of a matrix path: every entry `r ↦ A r i j` has derivative `A' i j`
at `t`. -/
def MHasDerivAt {m n : Type*} (A : ℝ → Matrix m n ℝ) (A' : Matrix m n ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun r => A r i j) (A' i j) t

namespace MHasDerivAt

variable {l m n : Type*} {t : ℝ}

lemma const (C : Matrix m n ℝ) : MHasDerivAt (fun _ => C) 0 t :=
  fun i j => hasDerivAt_const t (C i j)

lemma add {A B : ℝ → Matrix m n ℝ} {A' B' : Matrix m n ℝ} (hA : MHasDerivAt A A' t)
    (hB : MHasDerivAt B B' t) : MHasDerivAt (fun r => A r + B r) (A' + B') t :=
  fun i j => (hA i j).add (hB i j)

lemma sub {A B : ℝ → Matrix m n ℝ} {A' B' : Matrix m n ℝ} (hA : MHasDerivAt A A' t)
    (hB : MHasDerivAt B B' t) : MHasDerivAt (fun r => A r - B r) (A' - B') t :=
  fun i j => (hA i j).sub (hB i j)

lemma smul {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} (c : ℝ) (hA : MHasDerivAt A A' t) :
    MHasDerivAt (fun r => c • A r) (c • A') t :=
  fun i j => by simpa using (hA i j).const_mul c

lemma transpose {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} (hA : MHasDerivAt A A' t) :
    MHasDerivAt (fun r => (A r)ᵀ) A'ᵀ t :=
  fun i j => hA j i

lemma mul [Fintype m] {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ}
    {B' : Matrix m n ℝ} (hA : MHasDerivAt A A' t) (hB : MHasDerivAt B B' t) :
    MHasDerivAt (fun r => A r * B r) (A' * B t + A t * B') t := by
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA i j).mul (hB j k)

lemma differentiableAt_det [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun r => A r i j) t) :
    DifferentiableAt ℝ (fun r => (A r).det) t := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
  exact DifferentiableAt.fun_finsetProd fun i _ => h _ _

lemma differentiableAt_inv [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun r => A r i j) t) (hdet : (A t).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun r => (A r)⁻¹ i j) t := by
  have e : (fun r => (A r)⁻¹ i j) = fun r => ((A r).det)⁻¹ * (A r).adjugate i j := by
    funext r; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  refine ((differentiableAt_det h).inv hdet).mul ?_
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  by_cases hab : a = j
  · subst hab; simp [Matrix.updateRow_self]
  · simp only [Matrix.updateRow_ne hab]; exact h a b

/-- `(A⁻¹)' = −A⁻¹ A' A⁻¹` along a path of invertible matrices. -/
lemma inv [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    (hA : MHasDerivAt A A' t) (hdet : ∀ r, (A r).det ≠ 0) :
    MHasDerivAt (fun r => (A r)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by
  set N' : Matrix n n ℝ := Matrix.of fun i j => deriv (fun r => (A r)⁻¹ i j) t
  have hN : MHasDerivAt (fun r => (A r)⁻¹) N' t := fun i j =>
    (differentiableAt_inv (fun a b => (hA a b).differentiableAt) (hdet t) i j).hasDerivAt
  have hP := hA.mul hN
  have hone : (fun r => A r * (A r)⁻¹) = fun _ => (1 : Matrix n n ℝ) := by
    funext r; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet r))
  have h0 : A' * (A t)⁻¹ + A t * N' = 0 := by
    ext i j
    have h1 := hP i j
    rw [hone] at h1
    exact (h1.unique (hasDerivAt_const t _)).trans rfl
  have hu : IsUnit (A t).det := isUnit_iff_ne_zero.mpr (hdet t)
  have : N' = -((A t)⁻¹ * A' * (A t)⁻¹) := by
    have h2 := congrArg (fun M => (A t)⁻¹ * M) h0
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at h2
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  rw [← this]; exact hN

lemma trace [Fintype n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    (hA : MHasDerivAt A A' t) : HasDerivAt (fun r => (A r).trace) A'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ => hA i i

end MHasDerivAt

/-- Entrywise derivative of a vector path. -/
def VHasDerivAt {n : Type*} (a : ℝ → n → ℝ) (a' : n → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun r => a r i) (a' i) t

namespace VHasDerivAt

variable {m n : Type*} {t : ℝ}

lemma const (c : n → ℝ) : VHasDerivAt (fun _ => c) 0 t := fun i => hasDerivAt_const t (c i)

lemma add {a b : ℝ → n → ℝ} {a' b' : n → ℝ} (ha : VHasDerivAt a a' t)
    (hb : VHasDerivAt b b' t) : VHasDerivAt (fun r => a r + b r) (a' + b') t :=
  fun i => (ha i).add (hb i)

lemma sub {a b : ℝ → n → ℝ} {a' b' : n → ℝ} (ha : VHasDerivAt a a' t)
    (hb : VHasDerivAt b b' t) : VHasDerivAt (fun r => a r - b r) (a' - b') t :=
  fun i => (ha i).sub (hb i)

lemma mulVec [Fintype n] {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {b : ℝ → n → ℝ}
    {b' : n → ℝ} (hA : MHasDerivAt A A' t) (hb : VHasDerivAt b b' t) :
    VHasDerivAt (fun r => A r *ᵥ b r) (A' *ᵥ b t + A t *ᵥ b') t := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA i j).mul (hb j)

lemma dot [Fintype n] {a b : ℝ → n → ℝ} {a' b' : n → ℝ} (ha : VHasDerivAt a a' t)
    (hb : VHasDerivAt b b' t) :
    HasDerivAt (fun r => a r ⬝ᵥ b r) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (ha j).mul (hb j)

end VHasDerivAt

section ContDiffEntries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : WithTop ℕ∞} {l m n : Type*}

lemma contDiff_det_entry [Fintype n] [DecidableEq n] {A : E → Matrix n n ℝ}
    (h : ∀ i j, ContDiff ℝ k fun x => A x i j) : ContDiff ℝ k fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

lemma contDiff_inv_entry [Fintype n] [DecidableEq n] {A : E → Matrix n n ℝ}
    (h : ∀ i j, ContDiff ℝ k fun x => A x i j) (hdet : ∀ x, (A x).det ≠ 0) (i j : n) :
    ContDiff ℝ k fun x => (A x)⁻¹ i j := by
  have e : (fun x => (A x)⁻¹ i j) = fun x => ((A x).det)⁻¹ * (A x).adjugate i j := by
    funext x; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  refine ((contDiff_det_entry h).inv hdet).mul ?_
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_entry fun a b => ?_
  by_cases hab : a = j
  · subst hab; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hab]; exact h a b

lemma contDiff_mul_entry [Fintype m] {A : E → Matrix l m ℝ} {B : E → Matrix m n ℝ}
    (hA : ∀ i j, ContDiff ℝ k fun x => A x i j) (hB : ∀ i j, ContDiff ℝ k fun x => B x i j)
    (i : l) (j : n) : ContDiff ℝ k fun x => (A x * B x) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun a _ => (hA i a).mul (hB a j)

end ContDiffEntries

/-- (G.11) of Theorem G.4. If the features move along differentiable paths `X(r)`, `O(r)` with
derivatives `U = ∂X`, `V = ∂O` at `r = t`, and the penalty `z > 0` is fixed, then the weights
`K(r) = O(r) Q(r) X(r)'/T` move by
`∂K = (∂X_O − K ∂X) Q X'/T + X_O Q ∂X'(I − H)/T`.
Stated entrywise. The probabilistic hypotheses of Theorem G.4 are not used by this
deterministic identity. -/
theorem paper_eq_rf_dK {T m p : ℕ} {z t : ℝ} (hz : 0 < z)
    {X : ℝ → RFMat T p} {O : ℝ → RFMat m p} {U : RFMat T p} {V : RFMat m p}
    (hX : ∀ i k, HasDerivAt (fun r => X r i k) (U i k) t)
    (hO : ∀ i k, HasDerivAt (fun r => O r i k) (V i k) t) :
    ∀ i j, HasDerivAt (fun r => rfK z (X r) (O r) i j) (rfDK z (X t) (O t) U V i j) t := by
  have hX' : MHasDerivAt X U t := hX
  have hO' : MHasDerivAt O V t := hO
  have hM := (MHasDerivAt.const (t := t) (z • (1 : Matrix (Fin p) (Fin p) ℝ))).add
    ((hX'.transpose.mul hX').smul (1 / (T : ℝ)))
  have hQ := hM.inv (fun r => (isUnit_det_reg (X r) hz (by positivity)).ne_zero)
  have hK := (((hO'.mul hQ).mul hX'.transpose).smul (1 / (T : ℝ)))
  intro i j
  convert hK i j using 1
  · simp only [rfK]; rfl
  · refine congrFun (congrFun ?_ i) j
    simp only [rfDK, rfK, ridgeHatM, ridgeResolvent, psiHat]
    simp only [zero_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      Matrix.mul_assoc, smul_add, smul_sub, smul_neg]
    abel

/-- Smoothness of the ridge weights in the feature matrices: for `z > 0`
every entry of `(X, O) ↦ rfK z X O` is `C^∞` on `ℝ^{T×p} × ℝ^{m×p}` (matrices written as
`Fin a → Fin b → ℝ`). -/
theorem contDiff_rfK {T m p : ℕ} {z : ℝ} (hz : 0 < z) (i : Fin m) (j : Fin T) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
        rfK z (Matrix.of XO.1) (Matrix.of XO.2) i j) := by
  have hX : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) => Matrix.of XO.1 a b :=
    fun a b => by simp only [Matrix.of_apply]; fun_prop
  have hO : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) => Matrix.of XO.2 a b :=
    fun a b => by simp only [Matrix.of_apply]; fun_prop
  have hXt : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) => (Matrix.of XO.1)ᵀ a b :=
    fun a b => hX b a
  have hM : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun XO : (Fin T → Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
        (z • (1 : Matrix (Fin p) (Fin p) ℝ) + psiHat (Matrix.of XO.1)) a b := by
    intro a b
    simp only [psiHat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.add (contDiff_const.mul (contDiff_mul_entry hXt hX a b))
  have hQ := contDiff_inv_entry hM fun XO =>
    (isUnit_det_reg (Matrix.of XO.1) hz (by positivity)).ne_zero
  simp only [rfK, ridgeResolvent, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.mul (contDiff_mul_entry (contDiff_mul_entry hO hQ) hXt i j)

/-- `‖Q X'/T‖_op ≤ 1/(2√(zT))`. -/
theorem opBound_rfQXt {T p : ℕ} {z : ℝ} (hz : 0 < z) (X : RFMat T p) :
    OpBound ((1 / (T : ℝ)) • (ridgeResolvent z (psiHat X) * Xᵀ))
      (1 / (2 * Real.sqrt (z * T))) := by
  have h := (resolvent_mul_transpose_opBound X hz).smul (1 / (T : ℝ))
  convert h using 1
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have hs : Real.sqrt (T : ℝ) ^ 2 = T := Real.sq_sqrt hT'.le
    have h4 : Real.sqrt (4 * z) = 2 * Real.sqrt z := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h1 := Real.sqrt_pos.2 hT'
    have h2 := Real.sqrt_pos.2 hz
    rw [abs_of_pos (by positivity), Real.sqrt_div hT'.le, h4, Real.sqrt_mul hz.le]
    field_simp
    rw [hs]

/-- `kNorm K = ‖K‖_op` is an operator bound for `K`. -/
theorem opBound_kNorm {T m : ℕ} (K : RFMat m T) : OpBound K (kNorm K) := by
  refine OpBound.of_sq (Real.sqrt_nonneg _) fun v => ?_
  have e : (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ ((Kᵀ * K) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  rw [e, MergedAppI.kNorm_sq]
  exact dotProduct_mulVec_le_opNorm _ _

/-- `opNorm A ≤ c` from `‖A‖_op ≤ c` in `OpBound` form; the same statement as
`opNorm_le_of_opBound` (module `GeneralFeedback`, which this module does not import). -/
private lemma rfd_opNorm_le_of_opBound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (h : OpBound A c) : opNorm A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.1 fun x => ?_
  have hn : ∀ w : Fin n → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ = vnorm w :=
    fun w => by rw [vnorm, EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]
  rw [← x.toLp_ofLp, Matrix.toEuclideanCLM_toLp, hn, hn]
  exact h.2 _

/-- `kNorm K` is the least operator bound. -/
theorem kNorm_le_of_opBound {T m : ℕ} {K : RFMat m T} {c : ℝ} (h : OpBound K c) :
    kNorm K ≤ c := by
  have h2 := rfd_opNorm_le_of_opBound (h.transpose.mul h)
  unfold kNorm
  rw [← Real.sqrt_mul_self h.1]
  exact Real.sqrt_le_sqrt h2

/-! ## Proposition G.4: the coupling sums -/

/-- Causal random-feature design for one exogenous realization (given `𝓗_Z`, `h_t` fixed):
the row with forecast origin `t` has features `h t υ ∈ ℝ^p` depending only on the shock
coordinates `j < t` (the paper's `h_t(υ_1, …, υ_t)` in the setup of Theorem G.5). -/
structure RFCausalDesign (T m p : ℕ) where
  h : ℕ → RFVec (T + m) → RFVec p
  past : ∀ (t : ℕ) (v v' : RFVec (T + m)),
    (∀ j : Fin (T + m), j.val < t → v j = v' j) → h t v = h t v'

namespace RFCausalDesign

variable {T m p : ℕ} (d : RFCausalDesign T m p)

/-- Training feature matrix `X(υ)` (row `s` is `h_s(υ)`). -/
def X (v : RFVec (T + m)) : RFMat T p := sigTrain (fun t => d.h t v) T

/-- Evaluation feature matrix `X_O(υ)` (row `t` is `h_{T+t}(υ)`). -/
def O (v : RFVec (T + m)) : RFMat m p := sigEval (fun t => d.h t v) T m

/-- Ridge weights at penalty `z` and feature argument `υ`. -/
noncomputable def K (z : ℝ) (v : RFVec (T + m)) : RFMat m T := rfK z (d.X v) (d.O v)

/-- The realized sample with labels driven by `ζ = x` and features by `υ = v`:
`y = f + σ x_{1:T}`, `y_O = f_O + σ x_{T+1:T+m}`, weights `K(υ)`. -/
noncomputable def sample (f : RFVec T) (fO : RFVec m) (σ z : ℝ) (x v : RFVec (T + m)) :
    Sample T m where
  K := d.K z v
  fIS := f
  eIS s := σ * x (Fin.castAdd m s)
  fO := fO
  eO t := σ * x (Fin.natAdd T t)

variable (f : RFVec T) (fO : RFVec m) (σ z : ℝ)

/-- `𝖭₁ = √m (MSE_OOS − 𝓑̂ − σ²(1 + 𝓛̂))` at the penalty `z`. -/
noncomputable def N1 (x v : RFVec (T + m)) : ℝ :=
  Real.sqrt (m : ℝ) * ((d.sample f fO σ z x v).mse - (d.sample f fO σ z x v).Bhat
    - σ ^ 2 * (1 + (d.sample f fO σ z x v).Lhat))

/-- `MSE_OOS − 𝓑̂ − σ² 𝓛̂`, whose feature partials are the `π_j` of Proposition G.4. -/
noncomputable def piStat (x v : RFVec (T + m)) : ℝ :=
  (d.sample f fO σ z x v).mse - (d.sample f fO σ z x v).Bhat
    - σ ^ 2 * (d.sample f fO σ z x v).Lhat

/-- `π_j = ∂^υ_j (MSE_OOS − 𝓑̂ − σ² 𝓛̂)`. -/
noncomputable def piD (x v : RFVec (T + m)) (j : Fin (T + m)) : ℝ :=
  Gauss.coordDeriv j (fun v' => d.piStat f fO σ z x v') v

/-- Training labels `y_IS = f + σ x_{1:T}`. -/
noncomputable def y (x v : RFVec (T + m)) : RFVec T := (d.sample f fO σ z x v).yIS

/-- Evaluation residuals `r = y_OOS − K y_IS`. -/
noncomputable def r (x v : RFVec (T + m)) : RFVec m :=
  (d.sample f fO σ z x v).yO - (d.sample f fO σ z x v).fhat

/-- Signal residuals `g = f_O − K f`. -/
noncomputable def g (x v : RFVec (T + m)) : RFVec m :=
  (d.sample f fO σ z x v).fO - (d.sample f fO σ z x v).fs

/-- Label partial `∂^ζ_j 𝖭₁` (features held at `υ = v`). -/
noncomputable def ellN1 (x v : RFVec (T + m)) (j : Fin (T + m)) : ℝ :=
  Gauss.coordDeriv j (fun x' => d.N1 f fO σ z x' v) x

/-- Feature partial `∂^υ_j 𝖭₁` (labels held at `ζ = x`). -/
noncomputable def dN1 (x v : RFVec (T + m)) (j : Fin (T + m)) : ℝ :=
  Gauss.coordDeriv j (fun v' => d.N1 f fO σ z x v') v

/-- `𝖲^{(1)}_{𝖭₁} = ∑_j ∂^υ_j ∂^ζ_j 𝖭₁`: the feature partial of the label partial. -/
noncomputable def S1 (x v : RFVec (T + m)) : ℝ :=
  ∑ j, Gauss.coordDeriv j (fun v' => d.ellN1 f fO σ z x v' j) v

/-- `𝖲^{(2)}_{𝖭₁𝖭₁} = ∑_j ∂^ζ_j 𝖭₁ ∂^υ_j 𝖭₁`. -/
noncomputable def S2 (x v : RFVec (T + m)) : ℝ :=
  ∑ j, d.ellN1 f fO σ z x v j * d.dN1 f fO σ z x v j

/-- Feature response `∂^υ_j X` (entrywise). -/
noncomputable def dX (v : RFVec (T + m)) (j : Fin (T + m)) : RFMat T p :=
  Matrix.of fun i k => Gauss.coordDeriv j (fun v' => d.X v' i k) v

/-- Feature response `∂^υ_j X_O` (entrywise). -/
noncomputable def dO (v : RFVec (T + m)) (j : Fin (T + m)) : RFMat m p :=
  Matrix.of fun i k => Gauss.coordDeriv j (fun v' => d.O v' i k) v

/-- Weight response `∂^υ_j K` (entrywise). -/
noncomputable def dK (v : RFVec (T + m)) (j : Fin (T + m)) : RFMat m T :=
  Matrix.of fun i k => Gauss.coordDeriv j (fun v' => d.K z v' i k) v

/-- `ς_n = (1 + ‖K‖_op)(1 + (‖r‖ + ‖g‖ + ‖K‖_F)/√m + (‖y_IS‖ + ‖f‖)/√T)`. -/
noncomputable def varsigma (x v : RFVec (T + m)) : ℝ :=
  (1 + kNorm (d.K z v)) * (1 + (vnorm (d.r f fO σ z x v) + vnorm (d.g f fO σ z x v)
      + frob (d.K z v)) / Real.sqrt (m : ℝ)
    + (vnorm (d.y f fO σ z x v) + vnorm f) / Real.sqrt (T : ℝ))

/-- `β = ‖X_O‖_op/√m`. -/
noncomputable def beta (v : RFVec (T + m)) : ℝ := kNorm (d.O v) / Real.sqrt (m : ℝ)

/-- `ω = (T⁻¹ ∑_j (‖∂^υ_j X‖_F² + ‖∂^υ_j X_O‖_F²))^{1/2}`. -/
noncomputable def omega (v : RFVec (T + m)) : ℝ :=
  Real.sqrt ((1 / (T : ℝ)) * ∑ j, (frob (d.dX v j) ^ 2 + frob (d.dO v j) ^ 2))

end RFCausalDesign

/-- The explicit constant of Proposition G.4, depending only on `σ`, `z` and
`m/T`: `c_z = (1/(2√z) + √(m/T)/z) (2σ(1 + √(T/m)) + 4σ(1 + σ²))`. -/
noncomputable def rfCz (σ z : ℝ) (T m : ℕ) : ℝ :=
  (1 / (2 * Real.sqrt z) + Real.sqrt ((m : ℝ) / T) / z)
    * (2 * σ * (1 + Real.sqrt ((T : ℝ) / m)) + 4 * σ * (1 + σ ^ 2))

/-- The conclusions of Proposition G.4 at labels `ζ = x`, features `υ = v`, reporting penalty
`z`, with `K = K(υ)`, `Q`, `H` at `X(υ)`, `D_j = ∂^υ_j K`,
`U_j = ∂^υ_j X`, `V_j = ∂^υ_j X_O`:
* `label_train`, `label_eval`: `∂^ζ_s 𝖭₁ = −(2σ/√m)(K'r)_s`, `∂^ζ_{T+t} 𝖭₁ = (2σ/√m) r_t`;
* `dK_eq`: `D_j` is given by (G.11) with `∂X = U_j`, `∂X_O = V_j`;
* `feat`: `∂^υ_j 𝖭₁ = −(2/√m)(r' D_j y − g' D_j f + σ² tr(K' D_j))`;
* `feat_pi`: `∂^υ_j 𝖭₁ = √m π_j`;
* `mixed_diff`: the label partial `∂^ζ_j 𝖭₁` is differentiable in `υ_j`, so the mixed partial
  in `𝖲^{(1)}` exists;
* `S1_eq`, `S2_eq`: the two coupling sums (`S1_eq` is (G.13));
* `dKe`, (G.14): `D_s e_s = (V_s − K U_s) Q x_s/T − X_O Q ∑_{i>s} H_{is} U_s(i,:)'/T`;
* `frob_dK`: `‖D_j‖_F ≤ T^{−1/2}((‖V_j‖_F + ‖K‖_op‖U_j‖_F)/(2√z) + β√(m/T)‖U_j‖_F/z)`;
* `bound`: `|𝖲^{(1)}| + |𝖲^{(2)}| ≤ c_z ς_n⁴ (1 + β) √T ω`, with the explicit `c_z = rfCz`. -/
structure RFCouplingConclusion {T m p : ℕ} (d : RFCausalDesign T m p) (f : RFVec T)
    (fO : RFVec m) (σ z : ℝ) (x v : RFVec (T + m)) : Prop where
  label_train : ∀ s : Fin T, d.ellN1 f fO σ z x v (Fin.castAdd m s)
    = -(2 * σ / Real.sqrt (m : ℝ)) * ((d.K z v)ᵀ *ᵥ d.r f fO σ z x v) s
  label_eval : ∀ t : Fin m, d.ellN1 f fO σ z x v (Fin.natAdd T t)
    = 2 * σ / Real.sqrt (m : ℝ) * d.r f fO σ z x v t
  dK_eq : ∀ j, d.dK z v j = rfDK z (d.X v) (d.O v) (d.dX v j) (d.dO v j)
  feat : ∀ j, d.dN1 f fO σ z x v j
    = -(2 / Real.sqrt (m : ℝ)) * (d.r f fO σ z x v ⬝ᵥ (d.dK z v j *ᵥ d.y f fO σ z x v)
      - d.g f fO σ z x v ⬝ᵥ (d.dK z v j *ᵥ f) + σ ^ 2 * ((d.K z v)ᵀ * d.dK z v j).trace)
  feat_pi : ∀ j, d.dN1 f fO σ z x v j = Real.sqrt (m : ℝ) * d.piD f fO σ z x v j
  mixed_diff : ∀ j, LineDifferentiableAt ℝ (fun v' => d.ellN1 f fO σ z x v' j) v
    (Pi.single j 1)
  S1_eq : d.S1 f fO σ z x v = -(2 * σ / Real.sqrt (m : ℝ)) * ∑ s : Fin T,
    (d.r f fO σ z x v ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1)
      - (d.K z v *ᵥ Pi.single s 1) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ d.y f fO σ z x v))
  S2_eq : d.S2 f fO σ z x v
    = -(2 * σ) * ∑ s : Fin T, ((d.K z v)ᵀ *ᵥ d.r f fO σ z x v) s
        * d.piD f fO σ z x v (Fin.castAdd m s)
      + 2 * σ * ∑ t : Fin m, d.r f fO σ z x v t * d.piD f fO σ z x v (Fin.natAdd T t)
  dKe : ∀ s : Fin T, d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1
    = (1 / (T : ℝ)) • ((d.dO v (Fin.castAdd m s) - d.K z v * d.dX v (Fin.castAdd m s))
        *ᵥ (ridgeResolvent z (psiHat (d.X v)) *ᵥ d.X v s))
      - (1 / (T : ℝ)) • ((d.O v * ridgeResolvent z (psiHat (d.X v)))
        *ᵥ ∑ i ∈ Finset.univ.filter (fun i : Fin T => s < i),
          ridgeHatM z (d.X v) i s • d.dX v (Fin.castAdd m s) i)
  frob_dK : ∀ j, frob (d.dK z v j) ≤ 1 / Real.sqrt (T : ℝ)
    * ((frob (d.dO v j) + kNorm (d.K z v) * frob (d.dX v j)) / (2 * Real.sqrt z)
      + d.beta v * Real.sqrt ((m : ℝ) / T) * frob (d.dX v j) / z)
  bound : |d.S1 f fO σ z x v| + |d.S2 f fO σ z x v|
    ≤ rfCz σ z T m * d.varsigma f fO σ z x v ^ 4 * (1 + d.beta v)
      * Real.sqrt (T : ℝ) * d.omega v

/-! ### Proof helpers for Proposition G.4 -/

/-- `√m (2/m) = 2/√m` for every `m ≥ 0`. -/
lemma rfd_sqrt_mul_two_div (a : ℝ) (ha : 0 ≤ a) : Real.sqrt a * (2 / a) = 2 / Real.sqrt a := by
  rcases ha.lt_or_eq with h | h
  · have hs := Real.sqrt_pos.2 h
    have := Real.sq_sqrt ha
    field_simp
    nlinarith
  · subst h; simp

lemma rfd_coordDeriv_of_hasDerivAt {N : ℕ} {F : RFVec N → ℝ} {v : RFVec N} {j : Fin N} {c : ℝ}
    (h : HasDerivAt (fun s : ℝ => F (v + s • Pi.single j 1)) c 0) : Gauss.coordDeriv j F v = c := by
  rw [Gauss.coordDeriv_eq_lineDeriv]; exact h.deriv

namespace RFCausalDesign

variable {T m p : ℕ} (d : RFCausalDesign T m p)

/-- Moving coordinate `j ≥ t` leaves row `t` unchanged. -/
lemma h_line {t : ℕ} {j : Fin (T + m)} (hj : t ≤ j.val) (v : RFVec (T + m)) (s : ℝ) :
    d.h t (v + s • Pi.single j 1) = d.h t v :=
  d.past t _ _ fun i hi => by
    have : i ≠ j := fun h => by subst h; omega
    simp [this]

lemma dX_row_zero (v : RFVec (T + m)) {j : Fin (T + m)} {i : Fin T} (h : i.val ≤ j.val)
    (k : Fin p) : d.dX v j i k = 0 := by
  simp only [dX, Matrix.of_apply]
  apply rfd_coordDeriv_of_hasDerivAt
  have e : (fun s : ℝ => d.X (v + s • Pi.single j 1) i k) = fun _ => d.X v i k := by
    funext s; simp only [X, sigTrain, Matrix.of_apply, d.h_line h v s]
  rw [e]; exact hasDerivAt_const _ _

lemma dO_row_zero (v : RFVec (T + m)) {j : Fin (T + m)} {t : Fin m} (h : T + t.val ≤ j.val)
    (k : Fin p) : d.dO v j t k = 0 := by
  simp only [dO, Matrix.of_apply]
  apply rfd_coordDeriv_of_hasDerivAt
  have e : (fun s : ℝ => d.O (v + s • Pi.single j 1) t k) = fun _ => d.O v t k := by
    funext s; simp only [O, sigEval, Matrix.of_apply, d.h_line h v s]
  rw [e]; exact hasDerivAt_const _ _

variable {d} {v : RFVec (T + m)}

/-- The feature paths along `υ + s e_j`. -/
lemma mhas_X (hX : ∀ (j : Fin (T + m)) (i : Fin T) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.X v' i k) v (Pi.single j 1)) (j : Fin (T + m)) :
    MHasDerivAt (fun s => d.X (v + s • Pi.single j 1)) (d.dX v j) 0 := by
  intro i k
  have h := (hX j i k).hasLineDerivAt
  simp only [dX, Matrix.of_apply, Gauss.coordDeriv_eq_lineDeriv]
  exact h

lemma mhas_O (hO : ∀ (j : Fin (T + m)) (i : Fin m) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.O v' i k) v (Pi.single j 1)) (j : Fin (T + m)) :
    MHasDerivAt (fun s => d.O (v + s • Pi.single j 1)) (d.dO v j) 0 := by
  intro i k
  have h := (hO j i k).hasLineDerivAt
  simp only [dO, Matrix.of_apply, Gauss.coordDeriv_eq_lineDeriv]
  exact h

lemma mhas_K {z : ℝ} (hz : 0 < z)
    (hX : ∀ (j : Fin (T + m)) (i : Fin T) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.X v' i k) v (Pi.single j 1))
    (hO : ∀ (j : Fin (T + m)) (i : Fin m) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.O v' i k) v (Pi.single j 1)) (j : Fin (T + m)) :
    MHasDerivAt (fun s => d.K z (v + s • Pi.single j 1))
      (rfDK z (d.X v) (d.O v) (d.dX v j) (d.dO v j)) 0 := by
  have h := paper_eq_rf_dK hz (mhas_X hX j) (mhas_O hO j)
  simp only [zero_smul, add_zero] at h
  exact h

lemma dK_eq' {z : ℝ} (hz : 0 < z)
    (hX : ∀ (j : Fin (T + m)) (i : Fin T) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.X v' i k) v (Pi.single j 1))
    (hO : ∀ (j : Fin (T + m)) (i : Fin m) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.O v' i k) v (Pi.single j 1)) (j : Fin (T + m)) :
    d.dK z v j = rfDK z (d.X v) (d.O v) (d.dX v j) (d.dO v j) := by
  ext i k
  simp only [dK, Matrix.of_apply]
  exact rfd_coordDeriv_of_hasDerivAt (mhas_K hz hX hO j i k)

lemma VHasDerivAt.congr' {n : Type*} {a : ℝ → n → ℝ} {a' b' : n → ℝ} {t : ℝ}
    (h : VHasDerivAt a a' t) (e : a' = b') : VHasDerivAt a b' t := e ▸ h

section Formulas

variable (d : RFCausalDesign T m p) (f : RFVec T) (fO : RFVec m) (σ z : ℝ)

/-- `c_j(υ) = σ e_j|_{OOS} − K(υ) σ e_j|_{IS}`: the label direction of shock `j` in `r`. -/
noncomputable def cvec (v : RFVec (T + m)) (j : Fin (T + m)) : RFVec m :=
  σ • (fun t => (Pi.single j 1 : RFVec (T + m)) (Fin.natAdd T t))
    - d.K z v *ᵥ (σ • fun s => (Pi.single j 1 : RFVec (T + m)) (Fin.castAdd m s))

lemma mse_eq (x v : RFVec (T + m)) :
    (d.sample f fO σ z x v).mse = d.r f fO σ z x v ⬝ᵥ d.r f fO σ z x v / m := by
  simp [Sample.mse, avgO, r, dotProduct, sq]

lemma Bhat_eq (x v : RFVec (T + m)) :
    (d.sample f fO σ z x v).Bhat = d.g f fO σ z x v ⬝ᵥ d.g f fO σ z x v / m := by
  simp [Sample.Bhat, avgO, g, dotProduct, sq]

lemma r_eq (x v v' : RFVec (T + m)) :
    d.r f fO σ z x v' = (d.sample f fO σ z x v).yO - d.K z v' *ᵥ d.y f fO σ z x v := by
  unfold r; congr 1

lemma g_eq (x v' : RFVec (T + m)) : d.g f fO σ z x v' = fO - d.K z v' *ᵥ f := rfl

lemma r_line (x v w : RFVec (T + m)) (s : ℝ) :
    d.r f fO σ z (x + s • w) v = d.r f fO σ z x v
      + s • (σ • (fun t => w (Fin.natAdd T t)) - d.K z v *ᵥ (σ • fun s' => w (Fin.castAdd m s'))) := by
  have hy : (d.sample f fO σ z (x + s • w) v).yIS
      = (d.sample f fO σ z x v).yIS + s • (σ • fun s' => w (Fin.castAdd m s')) := by
    ext i; simp only [Sample.yIS, sample, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hyO : (d.sample f fO σ z (x + s • w) v).yO
      = (d.sample f fO σ z x v).yO + s • (σ • fun t => w (Fin.natAdd T t)) := by
    ext i; simp only [Sample.yO, sample, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [r, Sample.fhat]
  rw [hy, hyO]
  change (d.sample f fO σ z x v).yO + _ - d.K z v *ᵥ ((d.sample f fO σ z x v).yIS + _)
    = (d.sample f fO σ z x v).yO - d.K z v *ᵥ (d.sample f fO σ z x v).yIS + _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  ext t
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma N1_eq_piStat (x v : RFVec (T + m)) :
    d.N1 f fO σ z x v = Real.sqrt (m : ℝ) * (d.piStat f fO σ z x v - σ ^ 2) := by
  simp only [N1, piStat]; ring

end Formulas

/-- `√m · ∂^ζ_j(MSE) = (2/√m) r'c_j`, for all arguments. -/
lemma ellN1_eq (d : RFCausalDesign T m p) (f : RFVec T) (fO : RFVec m) (σ z : ℝ)
    (x v : RFVec (T + m)) (j : Fin (T + m)) :
    d.ellN1 f fO σ z x v j = 2 / Real.sqrt (m : ℝ) * (d.r f fO σ z x v ⬝ᵥ d.cvec σ z v j) := by
  unfold ellN1
  apply rfd_coordDeriv_of_hasDerivAt
  set r0 := d.r f fO σ z x v
  set c := d.cvec σ z v j
  have hfun : (fun s : ℝ => d.N1 f fO σ z (x + s • Pi.single j 1) v) = fun s =>
      Real.sqrt (m : ℝ) * ((r0 + s • c) ⬝ᵥ (r0 + s • c) / m - (d.sample f fO σ z x v).Bhat
        - σ ^ 2 * (1 + (d.sample f fO σ z x v).Lhat)) := by
    funext s
    simp only [N1, mse_eq, r_line]
    rfl
  rw [hfun]
  have hv : VHasDerivAt (fun s : ℝ => r0 + s • c) c 0 := fun i => by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (r0 i)
    simpa using this
  refine ((((hv.dot hv).div_const (m : ℝ)).sub_const _).sub_const _ |>.const_mul _).congr_deriv ?_
  simp only [zero_smul, add_zero, dotProduct_comm c r0]
  rw [← rfd_sqrt_mul_two_div _ (Nat.cast_nonneg m)]
  ring

section Feature

variable {d : RFCausalDesign T m p} {v : RFVec (T + m)} (f : RFVec T) (fO : RFVec m) (σ : ℝ)
  {z : ℝ} (hz : 0 < z)
  (hX : ∀ (j : Fin (T + m)) (i : Fin T) (k : Fin p),
    LineDifferentiableAt ℝ (fun v' => d.X v' i k) v (Pi.single j 1))
  (hO : ∀ (j : Fin (T + m)) (i : Fin m) (k : Fin p),
    LineDifferentiableAt ℝ (fun v' => d.O v' i k) v (Pi.single j 1))
include hz hX hO

lemma vhas_r (x : RFVec (T + m)) (j : Fin (T + m)) :
    VHasDerivAt (fun s => d.r f fO σ z x (v + s • Pi.single j 1))
      (-(d.dK z v j *ᵥ d.y f fO σ z x v)) 0 := by
  have h := (VHasDerivAt.const (t := 0) (d.sample f fO σ z x v).yO).sub
    (VHasDerivAt.mulVec (mhas_K hz hX hO j) (VHasDerivAt.const (t := 0) (d.y f fO σ z x v)))
  have e : (fun s : ℝ => d.r f fO σ z x (v + s • Pi.single j 1)) = fun s : ℝ =>
      (d.sample f fO σ z x v).yO - d.K z (v + s • Pi.single j 1) *ᵥ d.y f fO σ z x v :=
    funext fun s => r_eq d f fO σ z x v _
  rw [e, dK_eq' hz hX hO j]
  exact VHasDerivAt.congr' h (by simp)

lemma vhas_g (x : RFVec (T + m)) (j : Fin (T + m)) :
    VHasDerivAt (fun s => d.g f fO σ z x (v + s • Pi.single j 1)) (-(d.dK z v j *ᵥ f)) 0 := by
  have h := (VHasDerivAt.const (t := 0) fO).sub
    (VHasDerivAt.mulVec (mhas_K hz hX hO j) (VHasDerivAt.const (t := 0) f))
  have e : (fun s : ℝ => d.g f fO σ z x (v + s • Pi.single j 1)) = fun s : ℝ =>
      fO - d.K z (v + s • Pi.single j 1) *ᵥ f := funext fun s => g_eq d f fO σ z x _
  rw [e, dK_eq' hz hX hO j]
  exact VHasDerivAt.congr' h (by simp)

lemma vhas_cvec (j : Fin (T + m)) :
    VHasDerivAt (fun s => d.cvec σ z (v + s • Pi.single j 1) j)
      (-(d.dK z v j *ᵥ (σ • fun s => (Pi.single j 1 : RFVec (T + m)) (Fin.castAdd m s)))) 0 := by
  have h := (VHasDerivAt.const (t := 0) (σ • (fun t => (Pi.single j 1 : RFVec (T + m))
      (Fin.natAdd T t)))).sub (VHasDerivAt.mulVec (mhas_K hz hX hO j) (VHasDerivAt.const (t := 0)
      (σ • fun s => (Pi.single j 1 : RFVec (T + m)) (Fin.castAdd m s))))
  simp only [cvec]
  rw [dK_eq' hz hX hO j]
  exact VHasDerivAt.congr' h (by simp)

lemma has_piStat (x : RFVec (T + m)) (j : Fin (T + m)) :
    HasDerivAt (fun s : ℝ => d.piStat f fO σ z x (v + s • Pi.single j 1))
      (-(2 / m) * (d.r f fO σ z x v ⬝ᵥ (d.dK z v j *ᵥ d.y f fO σ z x v)
        - d.g f fO σ z x v ⬝ᵥ (d.dK z v j *ᵥ f)
        + σ ^ 2 * ((d.K z v)ᵀ * d.dK z v j).trace)) 0 := by
  have hr := vhas_r f fO σ hz hX hO x j
  have hg := vhas_g f fO σ hz hX hO x j
  have hK := mhas_K hz hX hO j
  rw [← dK_eq' hz hX hO j] at hK
  have hL := ((hK.transpose.mul hK).smul (1 / (m : ℝ))).trace
  have hfun : (fun s : ℝ => d.piStat f fO σ z x (v + s • Pi.single j 1)) = fun s : ℝ =>
      d.r f fO σ z x (v + s • Pi.single j 1) ⬝ᵥ d.r f fO σ z x (v + s • Pi.single j 1) / m
      - d.g f fO σ z x (v + s • Pi.single j 1) ⬝ᵥ d.g f fO σ z x (v + s • Pi.single j 1) / m
      - σ ^ 2 * ((1 / (m : ℝ)) • ((d.K z (v + s • Pi.single j 1))ᵀ
          * d.K z (v + s • Pi.single j 1))).trace := by
    funext s; simp only [piStat, mse_eq, Bhat_eq]; rfl
  rw [hfun]
  refine ((((hr.dot hr).div_const (m : ℝ)).sub ((hg.dot hg).div_const (m : ℝ))).sub
    (hL.const_mul (σ ^ 2))).congr_deriv ?_
  have htr : ((d.dK z v j)ᵀ * d.K z v).trace = ((d.K z v)ᵀ * d.dK z v j).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [zero_smul, add_zero, neg_dotProduct, dotProduct_neg, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul, htr, dotProduct_comm (d.dK z v j *ᵥ d.y f fO σ z x v),
    dotProduct_comm (d.dK z v j *ᵥ f)]
  ring

lemma has_ell (x : RFVec (T + m)) (j : Fin (T + m)) :
    HasDerivAt (fun s : ℝ => d.ellN1 f fO σ z x (v + s • Pi.single j 1) j)
      (2 / Real.sqrt (m : ℝ) * ((-(d.dK z v j *ᵥ d.y f fO σ z x v)) ⬝ᵥ d.cvec σ z v j
        + d.r f fO σ z x v ⬝ᵥ
          (-(d.dK z v j *ᵥ (σ • fun s => (Pi.single j 1 : RFVec (T + m)) (Fin.castAdd m s))))))
      0 := by
  have hr := vhas_r f fO σ hz hX hO x j
  have hc := vhas_cvec σ hz hX hO j
  have hfun : (fun s : ℝ => d.ellN1 f fO σ z x (v + s • Pi.single j 1) j) = fun s : ℝ =>
      2 / Real.sqrt (m : ℝ) * (d.r f fO σ z x (v + s • Pi.single j 1)
        ⬝ᵥ d.cvec σ z (v + s • Pi.single j 1) j) := by
    funext s; exact ellN1_eq d f fO σ z x _ j
  rw [hfun]
  exact ((hr.dot hc).const_mul _).congr_deriv (by simp)

end Feature

lemma dN1_eq_sqrt_piD (d : RFCausalDesign T m p) (f : RFVec T) (fO : RFVec m) (σ z : ℝ)
    (x v : RFVec (T + m)) (j : Fin (T + m)) :
    d.dN1 f fO σ z x v j = Real.sqrt (m : ℝ) * d.piD f fO σ z x v j := by
  simp only [dN1, piD, Gauss.coordDeriv, N1_eq_piStat]
  rw [deriv_const_mul_field, deriv_sub_const]

lemma single_castAdd_castAdd (s : Fin T) :
    (fun s' => (Pi.single (Fin.castAdd m s) (1 : ℝ) : RFVec (T + m)) (Fin.castAdd m s'))
      = Pi.single s 1 := by
  ext s'; simp [Pi.single_apply, Fin.castAdd_inj]

lemma single_castAdd_natAdd (s : Fin T) :
    (fun t => (Pi.single (Fin.castAdd m s) (1 : ℝ) : RFVec (T + m)) (Fin.natAdd T t)) = 0 := by
  ext t
  have : Fin.natAdd T t ≠ Fin.castAdd m s := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [this]

lemma single_natAdd_castAdd (t : Fin m) :
    (fun s => (Pi.single (Fin.natAdd T t) (1 : ℝ) : RFVec (T + m)) (Fin.castAdd m s)) = 0 := by
  ext s
  have : Fin.castAdd m s ≠ Fin.natAdd T t := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [this]

lemma single_natAdd_natAdd (t : Fin m) :
    (fun t' => (Pi.single (Fin.natAdd T t) (1 : ℝ) : RFVec (T + m)) (Fin.natAdd T t'))
      = Pi.single t 1 := by
  ext t'; simp [Pi.single_apply, Fin.natAdd_inj]

/-- Row `t` of `∂^υ_{T+t} K` vanishes (evaluation row `t` and all training rows do not depend on
shock `T + t`). -/
lemma rfDK_natAdd_row (d : RFCausalDesign T m p) (z : ℝ) (v : RFVec (T + m)) (t : Fin m)
    (w : RFVec T) :
    (rfDK z (d.X v) (d.O v) (d.dX v (Fin.natAdd T t)) (d.dO v (Fin.natAdd T t)) *ᵥ w) t = 0 := by
  have hU : d.dX v (Fin.natAdd T t) = 0 := by
    ext i k; exact d.dX_row_zero v (by simp; omega) k
  have hV : ∀ k, d.dO v (Fin.natAdd T t) t k = 0 := fun k => d.dO_row_zero v (by simp) k
  have hrow : ∀ k, (d.dO v (Fin.natAdd T t) * ridgeResolvent z (psiHat (d.X v)) * (d.X v)ᵀ) t k
      = 0 := by
    intro k; simp [Matrix.mul_apply, hV]
  simp only [rfDK, hU, Matrix.mul_zero, sub_zero, Matrix.transpose_zero, Matrix.zero_mul,
    smul_zero, add_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct, hrow]

end RFCausalDesign

/-- (G.14): the column `s` of (G.11) when training rows `i ≤ s` do not move. -/
lemma rfDK_castAdd_col {T m p : ℕ} (z : ℝ) (X : RFMat T p) (O : RFMat m p) (U : RFMat T p)
    (V : RFMat m p) (s : Fin T) (hU : ∀ i : Fin T, i ≤ s → ∀ k, U i k = 0) :
    rfDK z X O U V *ᵥ Pi.single s 1
      = (1 / (T : ℝ)) • ((V - rfK z X O * U) *ᵥ (ridgeResolvent z (psiHat X) *ᵥ X s))
        - (1 / (T : ℝ)) • ((O * ridgeResolvent z (psiHat X))
          *ᵥ ∑ i ∈ Finset.univ.filter (fun i : Fin T => s < i), ridgeHatM z X i s • U i) := by
  have key : Uᵀ *ᵥ ((1 - ridgeHatM z X) *ᵥ Pi.single s 1)
      = -∑ i ∈ Finset.univ.filter (fun i : Fin T => s < i), ridgeHatM z X i s • U i := by
    funext k
    rw [Pi.neg_apply, Finset.sum_apply]
    have e1 : ((1 - ridgeHatM z X) *ᵥ Pi.single s 1) = fun i => (1 - ridgeHatM z X) i s := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1]
    change ∑ i, U i k * (1 - ridgeHatM z X) i s
      = -∑ i ∈ Finset.univ.filter (fun i : Fin T => s < i), ridgeHatM z X i s * U i k
    simp only [Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hU s le_rfl,
      zero_sub, neg_inj]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · ring
    · rw [hU i (not_lt.mp h)]; ring
  have hXs : Xᵀ *ᵥ Pi.single s 1 = X s := by
    ext k; simp
  simp only [rfDK, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, key, hXs,
    Matrix.mulVec_neg, smul_neg, ← sub_eq_add_neg]

/-- The Frobenius bound of Proposition G.4 for (G.11). -/
lemma frob_rfDK_le {T m p : ℕ} (hT : 0 < T) (hm : 0 < m) {z : ℝ} (hz : 0 < z) (X : RFMat T p)
    (O : RFMat m p) (U : RFMat T p) (V : RFMat m p) :
    frob (rfDK z X O U V) ≤ 1 / Real.sqrt (T : ℝ)
      * ((frob V + kNorm (rfK z X O) * frob U) / (2 * Real.sqrt z)
        + kNorm O / Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) / T) * frob U / z) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Q := ridgeResolvent z (psiHat X)
  set K := rfK z X O
  have e1 : (1 / (T : ℝ)) • ((V - K * U) * Q * Xᵀ) = (V - K * U) * ((1 / (T : ℝ)) • (Q * Xᵀ)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  have h1 : frob ((1 / (T : ℝ)) • ((V - K * U) * Q * Xᵀ))
      ≤ (frob V + kNorm K * frob U) * (1 / (2 * Real.sqrt (z * T))) := by
    rw [e1]
    refine (frob_mul_le_right _ (opBound_rfQXt hz X)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (frob_sub_le _ _).trans (add_le_add le_rfl (frob_mul_le_left (opBound_kNorm K) U))
  have h2 : frob ((1 / (T : ℝ)) • (O * Q * Uᵀ * (1 - ridgeHatM z X)))
      ≤ 1 / T * (kNorm O * ((1 / z) * frob U)) := by
    rw [frob_smul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (frob_mul_le_right _ (opBound_one_sub_ridgeHatM X hz)).trans ?_
    rw [mul_one, Matrix.mul_assoc]
    refine (frob_mul_le_left (opBound_kNorm O) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (frob_mul_le_left (resolvent_opBound X hz) _).trans ?_
    rw [frob_transpose]
  refine (frob_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  have hsT := Real.sqrt_pos.2 hT'
  have hsm := Real.sqrt_pos.2 hm'
  have hsz := Real.sqrt_pos.2 hz
  have ha2 : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT'.le).symm
  rw [Real.sqrt_mul hz.le, Real.sqrt_div hm'.le]
  set a := Real.sqrt (T : ℝ) with ha
  set b := Real.sqrt (m : ℝ) with hb
  set c := Real.sqrt z with hc
  rw [ha2]
  field_simp

lemma rfd_div_split (a b k sT sm : ℝ) (hT : 0 < sT) (hm : 0 < sm) :
    (a + k * b) / sm = a / sm + k * (b / sT) * (sT / sm) := by
  field_simp

lemma rfd_sqrt_sum_sq_le {N : ℕ} {a b : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, |a j| ≤ c * b j) :
    Real.sqrt (∑ j, a j ^ 2) ≤ c * Real.sqrt (∑ j, b j ^ 2) := by
  have hb : ∀ j, 0 ≤ c * b j := fun j => (abs_nonneg _).trans (h j)
  have h2 : ∑ j, a j ^ 2 ≤ c ^ 2 * ∑ j, b j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    rw [sq_abs] at this
    nlinarith [this]
  calc Real.sqrt (∑ j, a j ^ 2) ≤ Real.sqrt (c ^ 2 * ∑ j, b j ^ 2) := Real.sqrt_le_sqrt h2
    _ = c * Real.sqrt (∑ j, b j ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma rfd_abs_sum_mul_le {N : ℕ} (a b : Fin N → ℝ) :
    |∑ j, a j * b j| ≤ Real.sqrt (∑ j, a j ^ 2) * Real.sqrt (∑ j, b j ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |a j|) (fun j => |b j|)
  simp only [sq_abs] at this
  simpa [abs_mul] using this

lemma rfd_sum_castAdd_le {T m : ℕ} (F : Fin (T + m) → ℝ) :
    ∑ s : Fin T, F (Fin.castAdd m s) ≤ Real.sqrt (T : ℝ) * Real.sqrt (∑ j, F j ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin T => (1 : ℝ))
    (fun s => F (Fin.castAdd m s))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => sq_nonneg _)


set_option maxHeartbeats 1000000 in
/-- Proposition G.4, pointwise form: for a causal design, `T, m > 0`, `σ > 0`, a fixed reporting
penalty `z > 0`, labels driven by `ζ = x` and features by `υ = v`, at every `v` where all entries
of `X` and `X_O` have partial derivatives in every feature-shock coordinate, all conclusions of
the proposition hold (`RFCouplingConclusion`). The statement is deterministic. -/
theorem paper_prop_rf_coupling {T m p : ℕ} (hT : 0 < T) (hm : 0 < m)
    (d : RFCausalDesign T m p) (f : RFVec T) (fO : RFVec m) {σ z : ℝ} (hσ : 0 < σ)
    (hz : 0 < z) (x v : RFVec (T + m))
    (hX : ∀ (j : Fin (T + m)) (i : Fin T) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.X v' i k) v (Pi.single j 1))
    (hO : ∀ (j : Fin (T + m)) (i : Fin m) (k : Fin p),
      LineDifferentiableAt ℝ (fun v' => d.O v' i k) v (Pi.single j 1)) :
    RFCouplingConclusion d f fO σ z x v := by
  classical
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsT := Real.sqrt_pos.2 hT'
  have hsm := Real.sqrt_pos.2 hm'
  have hsz := Real.sqrt_pos.2 hz
  have hdK : ∀ j, d.dK z v j = rfDK z (d.X v) (d.O v) (d.dX v j) (d.dO v j) :=
    fun j => RFCausalDesign.dK_eq' hz hX hO j
  -- label partials
  have hlt : ∀ s : Fin T, d.ellN1 f fO σ z x v (Fin.castAdd m s)
      = -(2 * σ / Real.sqrt (m : ℝ)) * ((d.K z v)ᵀ *ᵥ (d.r f fO σ z x v)) s := fun s => by
    rw [RFCausalDesign.ellN1_eq, RFCausalDesign.cvec, RFCausalDesign.single_castAdd_natAdd,
      RFCausalDesign.single_castAdd_castAdd]
    have e : (d.r f fO σ z x v) ⬝ᵥ ((d.K z v) *ᵥ Pi.single s 1) = ((d.K z v)ᵀ *ᵥ (d.r f fO σ z x v)) s := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    simp only [smul_zero, zero_sub, dotProduct_neg, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, e]
    ring
  have hle : ∀ t : Fin m, d.ellN1 f fO σ z x v (Fin.natAdd T t)
      = 2 * σ / Real.sqrt (m : ℝ) * (d.r f fO σ z x v) t := fun t => by
    rw [RFCausalDesign.ellN1_eq, RFCausalDesign.cvec, RFCausalDesign.single_natAdd_natAdd,
      RFCausalDesign.single_natAdd_castAdd]
    simp only [smul_zero, Matrix.mulVec_zero, sub_zero, dotProduct_smul, dotProduct_single,
      mul_one, smul_eq_mul]
    ring
  -- feature partials
  have hfeat : ∀ j, d.dN1 f fO σ z x v j
      = -(2 / Real.sqrt (m : ℝ)) * ((d.r f fO σ z x v) ⬝ᵥ (d.dK z v j *ᵥ (d.y f fO σ z x v)) - (d.g f fO σ z x v) ⬝ᵥ (d.dK z v j *ᵥ f)
        + σ ^ 2 * ((d.K z v)ᵀ * d.dK z v j).trace) := fun j => by
    rw [RFCausalDesign.dN1_eq_sqrt_piD, RFCausalDesign.piD,
      rfd_coordDeriv_of_hasDerivAt (RFCausalDesign.has_piStat f fO σ hz hX hO x j),
      ← rfd_sqrt_mul_two_div _ hm'.le]
    ring
  -- mixed partials
  have hmc : ∀ s : Fin T, Gauss.coordDeriv (Fin.castAdd m s)
      (fun v' => d.ellN1 f fO σ z x v' (Fin.castAdd m s)) v
      = -(2 * σ / Real.sqrt (m : ℝ)) * ((d.r f fO σ z x v) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1)
        - ((d.K z v) *ᵥ Pi.single s 1) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ (d.y f fO σ z x v))) := fun s => by
    rw [rfd_coordDeriv_of_hasDerivAt (RFCausalDesign.has_ell f fO σ hz hX hO x _),
      RFCausalDesign.cvec, RFCausalDesign.single_castAdd_natAdd,
      RFCausalDesign.single_castAdd_castAdd]
    simp only [smul_zero, zero_sub, Matrix.mulVec_smul, neg_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (d.dK z v (Fin.castAdd m s) *ᵥ (d.y f fO σ z x v))]
    ring
  have hmn : ∀ t : Fin m, Gauss.coordDeriv (Fin.natAdd T t)
      (fun v' => d.ellN1 f fO σ z x v' (Fin.natAdd T t)) v = 0 := fun t => by
    rw [rfd_coordDeriv_of_hasDerivAt (RFCausalDesign.has_ell f fO σ hz hX hO x _),
      RFCausalDesign.cvec, RFCausalDesign.single_natAdd_natAdd,
      RFCausalDesign.single_natAdd_castAdd]
    simp only [smul_zero, Matrix.mulVec_zero, sub_zero, neg_zero, dotProduct_zero, add_zero,
      dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    rw [hdK, Pi.neg_apply, RFCausalDesign.rfDK_natAdd_row]
    ring
  have hS1 : d.S1 f fO σ z x v = -(2 * σ / Real.sqrt (m : ℝ)) * ∑ s : Fin T,
      ((d.r f fO σ z x v) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1)
        - ((d.K z v) *ᵥ Pi.single s 1) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ (d.y f fO σ z x v))) := by
    simp only [RFCausalDesign.S1, Fin.sum_univ_add, hmc, hmn, Finset.sum_const_zero, add_zero,
      Finset.mul_sum]
  have hfrob : ∀ j, frob (d.dK z v j) ≤ 1 / Real.sqrt (T : ℝ)
      * ((frob (d.dO v j) + kNorm (d.K z v) * frob (d.dX v j)) / (2 * Real.sqrt z)
        + d.beta v * Real.sqrt ((m : ℝ) / T) * frob (d.dX v j) / z) := fun j => by
    rw [hdK]; exact frob_rfDK_le hT hm hz _ _ _ _
  set r := d.r f fO σ z x v with hr_def
  set g := d.g f fO σ z x v with hg_def
  set y := d.y f fO σ z x v with hy_def
  set K := d.K z v with hK_def
  refine
  { label_train := hlt
    label_eval := hle
    dK_eq := hdK
    feat := hfeat
    feat_pi := fun j => RFCausalDesign.dN1_eq_sqrt_piD d f fO σ z x v j
    mixed_diff := fun j => (RFCausalDesign.has_ell f fO σ hz hX hO x j).differentiableAt
    S1_eq := hS1
    S2_eq := ?_
    dKe := fun s => ?_
    frob_dK := hfrob
    bound := ?_ }
  · simp only [RFCausalDesign.S2, Fin.sum_univ_add, hlt, hle,
      RFCausalDesign.dN1_eq_sqrt_piD, Finset.mul_sum, ← hr_def, ← hK_def]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> field_simp
  · rw [hdK]
    exact rfDK_castAdd_col z _ _ _ _ s fun i hi k => d.dX_row_zero v (by exact hi) k
  · -- the aggregate bound
    set k := kNorm K with hk_def
    set β := d.beta v with hβ_def
    set F : Fin (T + m) → ℝ := fun j => frob (d.dK z v j) with hF_def
    set Sx : Fin (T + m) → ℝ := fun j =>
      Real.sqrt (frob (d.dX v j) ^ 2 + frob (d.dO v j) ^ 2) with hSx_def
    set C := 1 / (2 * Real.sqrt z) + Real.sqrt ((m : ℝ) / T) / z with hC_def
    set Dst := Real.sqrt (∑ j, F j ^ 2) with hDst_def
    set a := (vnorm r + vnorm g + frob K) / Real.sqrt (m : ℝ) with ha_def
    set b := (vnorm y + vnorm f) / Real.sqrt (T : ℝ) with hb_def
    set w := d.varsigma f fO σ z x v with hw_def
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have ha : 0 ≤ a := by
      have := vnorm_nonneg r; have := vnorm_nonneg g; have := frob_nonneg K; positivity
    have hb : 0 ≤ b := by
      have := vnorm_nonneg y; have := vnorm_nonneg f; positivity
    have hβ : 0 ≤ β := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hw : w = (1 + k) * (1 + a + b) := rfl
    clear_value w a b C
    clear_value r g y K
    have hw1 : 1 ≤ w := by rw [hw]; nlinarith
    have hwk : 1 + k ≤ w := by rw [hw]; nlinarith
    have haw : a ≤ w := by rw [hw]; nlinarith
    have hbw : b ≤ w := by rw [hw]; nlinarith
    have hkbw : k * b ≤ w := by rw [hw]; nlinarith
    have hC : 0 ≤ C := by rw [hC_def]; positivity
    have hw0 : 0 ≤ w := by linarith
    have hF0 : ∀ j, 0 ≤ F j := fun j => frob_nonneg _
    have hDst0 : 0 ≤ Dst := Real.sqrt_nonneg _
    have hsTm : Real.sqrt ((T : ℝ) / m) = Real.sqrt T / Real.sqrt m := Real.sqrt_div hT'.le _
    -- `‖D_j‖_F ≤ T^{-1/2} C ς (1 + β) S_j`
    have hFj : ∀ j, |F j| ≤ C * w * (1 + β) / Real.sqrt (T : ℝ) * Sx j := fun j => by
      rw [abs_of_nonneg (hF0 j)]
      have hU : frob (d.dX v j) ≤ Sx j :=
        (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (frob (d.dO v j))]))
      have hV : frob (d.dO v j) ≤ Sx j :=
        (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (frob (d.dX v j))]))
      have hS0 : 0 ≤ Sx j := Real.sqrt_nonneg _
      have hU0 := frob_nonneg (d.dX v j)
      have h1 : frob (d.dO v j) + k * frob (d.dX v j) ≤ w * (1 + β) * Sx j := by
        have : frob (d.dO v j) + k * frob (d.dX v j) ≤ (1 + k) * Sx j := by
          have := mul_le_mul_of_nonneg_left hU hk; linarith
        refine this.trans ?_
        have : (1 + k) * Sx j ≤ w * Sx j := mul_le_mul_of_nonneg_right hwk hS0
        have h0 : 0 ≤ w * β * Sx j := mul_nonneg (mul_nonneg (by linarith) hβ) hS0
        nlinarith
      have h2 : β * frob (d.dX v j) ≤ w * (1 + β) * Sx j := by
        have : β * frob (d.dX v j) ≤ β * Sx j := mul_le_mul_of_nonneg_left hU hβ
        have h0 : 0 ≤ (w - 1) * β * Sx j := mul_nonneg (mul_nonneg (by linarith) hβ) hS0
        have h0' : 0 ≤ w * Sx j := mul_nonneg (by linarith) hS0
        nlinarith
      refine (hfrob j).trans ?_
      have e : 1 / Real.sqrt (T : ℝ) * ((frob (d.dO v j) + k * frob (d.dX v j))
          / (2 * Real.sqrt z) + β * Real.sqrt ((m : ℝ) / T) * frob (d.dX v j) / z)
          = 1 / Real.sqrt (T : ℝ) * (1 / (2 * Real.sqrt z) * (frob (d.dO v j) + k * frob (d.dX v j))
            + Real.sqrt ((m : ℝ) / T) / z * (β * frob (d.dX v j))) := by ring
      rw [e]
      have h3 : 1 / (2 * Real.sqrt z) * (frob (d.dO v j) + k * frob (d.dX v j))
          + Real.sqrt ((m : ℝ) / T) / z * (β * frob (d.dX v j)) ≤ C * (w * (1 + β) * Sx j) := by
        rw [hC_def, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc 1 / Real.sqrt (T : ℝ) * _ ≤ 1 / Real.sqrt (T : ℝ) * (C * (w * (1 + β) * Sx j)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C * w * (1 + β) / Real.sqrt (T : ℝ) * Sx j := by ring
    have hDst : Dst ≤ C * w * (1 + β) * d.omega v := by
      refine (rfd_sqrt_sum_sq_le (div_nonneg (mul_nonneg (mul_nonneg hC hw0) (by linarith))
        (Real.sqrt_nonneg _)) hFj).trans (le_of_eq ?_)
      have hsq : ∀ j, Sx j ^ 2 = frob (d.dX v j) ^ 2 + frob (d.dO v j) ^ 2 := fun j =>
        Real.sq_sqrt (by positivity)
      simp only [hsq, RFCausalDesign.omega]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring
    -- `𝖲^{(1)}`
    have hterm : ∀ s : Fin T, |r ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1)
        - (K *ᵥ Pi.single s 1) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ y)|
        ≤ (vnorm r + k * vnorm y) * F (Fin.castAdd m s) := fun s => by
      have hD := opBound_frob (d.dK z v (Fin.castAdd m s))
      have hDe : vnorm (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1) ≤ F (Fin.castAdd m s) := by
        simpa [vnorm_single'] using hD.2 (Pi.single s 1)
      have hKe : vnorm (K *ᵥ Pi.single s 1) ≤ k := by
        simpa [vnorm_single'] using (opBound_kNorm K).2 (Pi.single s 1)
      have h1 := (abs_dot_le r (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1)).trans
        (mul_le_mul_of_nonneg_left hDe (vnorm_nonneg r))
      have h2 := (abs_dot_le (K *ᵥ Pi.single s 1) (d.dK z v (Fin.castAdd m s) *ᵥ y)).trans
        (mul_le_mul hKe (hD.2 y) (vnorm_nonneg _) hk)
      calc _ ≤ _ := abs_sub _ _
        _ ≤ vnorm r * F (Fin.castAdd m s) + k * (F (Fin.castAdd m s) * vnorm y) :=
          add_le_add h1 h2
        _ = _ := by ring
    have hry : (vnorm r + k * vnorm y) / Real.sqrt (m : ℝ)
        ≤ (1 + Real.sqrt ((T : ℝ) / m)) * w := by
      have h1 : vnorm r / Real.sqrt (m : ℝ) ≤ a := by
        rw [ha_def]; apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _); have := vnorm_nonneg g; have := frob_nonneg K; linarith
      have h2 : vnorm y / Real.sqrt (T : ℝ) ≤ b := by
        rw [hb_def]; apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _); have := vnorm_nonneg f; linarith
      have e : (vnorm r + k * vnorm y) / Real.sqrt (m : ℝ) = vnorm r / Real.sqrt (m : ℝ)
          + k * (vnorm y / Real.sqrt (T : ℝ)) * Real.sqrt ((T : ℝ) / m) := by
        rw [hsTm]; exact rfd_div_split _ _ _ _ _ hsT hsm
      rw [e]
      have h3 : k * (vnorm y / Real.sqrt (T : ℝ)) ≤ w := (mul_le_mul_of_nonneg_left h2 hk).trans hkbw
      have h4 := Real.sqrt_nonneg ((T : ℝ) / m)
      have h5 := mul_le_mul_of_nonneg_right h3 h4
      have h6 : (1 + Real.sqrt ((T : ℝ) / m)) * w = w + w * Real.sqrt ((T : ℝ) / m) := by ring
      rw [h6]
      linarith
    have hS1b : |d.S1 f fO σ z x v|
        ≤ 2 * σ * (1 + Real.sqrt ((T : ℝ) / m)) * w * (Real.sqrt (T : ℝ) * Dst) := by
      rw [hS1, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ / Real.sqrt m)]
      have hsum : |∑ s : Fin T, (r ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ Pi.single s 1)
          - (K *ᵥ Pi.single s 1) ⬝ᵥ (d.dK z v (Fin.castAdd m s) *ᵥ y))|
          ≤ (vnorm r + k * vnorm y) * (Real.sqrt (T : ℝ) * Dst) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hterm s).trans ?_)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (rfd_sum_castAdd_le F)
          (by have := vnorm_nonneg r; have := vnorm_nonneg y; positivity)
      calc 2 * σ / Real.sqrt m * |_| ≤ 2 * σ / Real.sqrt m
            * ((vnorm r + k * vnorm y) * (Real.sqrt (T : ℝ) * Dst)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * σ * ((vnorm r + k * vnorm y) / Real.sqrt m) * (Real.sqrt (T : ℝ) * Dst) := by
            ring
        _ ≤ 2 * σ * ((1 + Real.sqrt ((T : ℝ) / m)) * w) * (Real.sqrt (T : ℝ) * Dst) := by
            gcongr
        _ = _ := by ring
    -- `𝖲^{(2)}`
    have hell : Real.sqrt (∑ j, d.ellN1 f fO σ z x v j ^ 2) ≤ 2 * σ * w := by
      have hKr : vnorm (Kᵀ *ᵥ r) ≤ k * vnorm r := (opBound_kNorm K).transpose.2 r
      have e : ∑ j, d.ellN1 f fO σ z x v j ^ 2
          = (2 * σ / Real.sqrt m) ^ 2 * (vnorm (Kᵀ *ᵥ r) ^ 2 + vnorm r ^ 2) := by
        rw [Fin.sum_univ_add, vnorm_sq_eq_sum, vnorm_sq_eq_sum, mul_add, Finset.mul_sum,
          Finset.mul_sum]
        simp only [hlt, hle]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      have hr0 := vnorm_nonneg r
      have h1 : vnorm r / Real.sqrt m ≤ a := by
        rw [ha_def]; apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _); have := vnorm_nonneg g; have := frob_nonneg K; linarith
      have h2 : (1 + k) * (vnorm r / Real.sqrt m) ≤ w :=
        (mul_le_mul_of_nonneg_left h1 (by linarith)).trans
          (by rw [hw]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      have h3 : (2 * σ / Real.sqrt m) ^ 2 * (vnorm (Kᵀ *ᵥ r) ^ 2 + vnorm r ^ 2)
          ≤ (2 * σ * w) ^ 2 := by
        have hKr2 : vnorm (Kᵀ *ᵥ r) ^ 2 ≤ (k * vnorm r) ^ 2 :=
          pow_le_pow_left₀ (vnorm_nonneg _) hKr 2
        have h4 : (vnorm (Kᵀ *ᵥ r) ^ 2 + vnorm r ^ 2) ≤ ((1 + k) * vnorm r) ^ 2 := by
          have e : ((1 + k) * vnorm r) ^ 2 = (k * vnorm r) ^ 2 + vnorm r ^ 2
              + 2 * (k * vnorm r * vnorm r) := by ring
          rw [e]
          have := mul_nonneg (mul_nonneg hk hr0) hr0
          linarith
        have h5 : ((1 + k) * vnorm r) ^ 2 / (Real.sqrt m) ^ 2 ≤ w ^ 2 := by
          rw [← div_pow, mul_div_assoc]
          exact pow_le_pow_left₀ (mul_nonneg (by linarith) (div_nonneg hr0 (Real.sqrt_nonneg _))) h2 2
        calc (2 * σ / Real.sqrt m) ^ 2 * (vnorm (Kᵀ *ᵥ r) ^ 2 + vnorm r ^ 2)
            ≤ (2 * σ / Real.sqrt m) ^ 2 * ((1 + k) * vnorm r) ^ 2 :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (2 * σ) ^ 2 * (((1 + k) * vnorm r) ^ 2 / (Real.sqrt m) ^ 2) := by ring
          _ ≤ (2 * σ) ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (2 * σ * w) ^ 2 := by ring
      calc Real.sqrt _ ≤ Real.sqrt ((2 * σ * w) ^ 2) := Real.sqrt_le_sqrt h3
        _ = 2 * σ * w := Real.sqrt_sq (mul_nonneg (by positivity) hw0)
    have hdj : ∀ j, |d.dN1 f fO σ z x v j|
        ≤ 2 * (1 + σ ^ 2) * Real.sqrt (T : ℝ) * w ^ 2 * F j := fun j => by
      have hD := opBound_frob (d.dK z v j)
      have h1 := (abs_dot_le r (d.dK z v j *ᵥ y)).trans
        (mul_le_mul_of_nonneg_left (hD.2 y) (vnorm_nonneg r))
      have h2 := (abs_dot_le g (d.dK z v j *ᵥ f)).trans
        (mul_le_mul_of_nonneg_left (hD.2 f) (vnorm_nonneg g))
      have h3 := abs_trace_transpose_mul_le K (d.dK z v j)
      have hsum : |r ⬝ᵥ (d.dK z v j *ᵥ y) - g ⬝ᵥ (d.dK z v j *ᵥ f)
          + σ ^ 2 * (Kᵀ * d.dK z v j).trace|
          ≤ F j * (vnorm r * vnorm y + vnorm g * vnorm f + σ ^ 2 * frob K) := by
        calc _ ≤ |r ⬝ᵥ (d.dK z v j *ᵥ y) - g ⬝ᵥ (d.dK z v j *ᵥ f)|
              + |σ ^ 2 * (Kᵀ * d.dK z v j).trace| := abs_add_le _ _
          _ ≤ (|r ⬝ᵥ (d.dK z v j *ᵥ y)| + |g ⬝ᵥ (d.dK z v j *ᵥ f)|)
              + σ ^ 2 * |(Kᵀ * d.dK z v j).trace| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]; exact add_le_add (abs_sub _ _) le_rfl
          _ ≤ vnorm r * (frob (d.dK z v j) * vnorm y) + vnorm g * (frob (d.dK z v j) * vnorm f)
              + σ ^ 2 * (frob K * frob (d.dK z v j)) :=
            add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left h3 (sq_nonneg σ))
          _ = F j * (vnorm r * vnorm y + vnorm g * vnorm f + σ ^ 2 * frob K) := by
            rw [hF_def]; ring
      -- `(‖r‖‖y‖ + ‖g‖‖f‖ + σ²‖K‖_F)/√m ≤ (1 + σ²)√T ς²`
      have hP : (vnorm r * vnorm y + vnorm g * vnorm f + σ ^ 2 * frob K) / Real.sqrt m
          ≤ (1 + σ ^ 2) * Real.sqrt (T : ℝ) * w ^ 2 := by
        have hr0 := vnorm_nonneg r; have hg0 := vnorm_nonneg g; have hK0 := frob_nonneg K
        have hy0 := vnorm_nonneg y; have hf0 := vnorm_nonneg f
        have hT1 : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hT)
        have hA : vnorm r + vnorm g + frob K = a * Real.sqrt m := by
          rw [ha_def]; field_simp
        have hB : vnorm y + vnorm f = b * Real.sqrt T := by rw [hb_def]; field_simp
        have p1 : vnorm r * vnorm y + vnorm g * vnorm f
            ≤ (vnorm r + vnorm g + frob K) * (vnorm y + vnorm f) := by
          have e : (vnorm r + vnorm g + frob K) * (vnorm y + vnorm f) = vnorm r * vnorm y
              + vnorm g * vnorm f + (vnorm r * vnorm f + vnorm g * vnorm y + frob K * vnorm y
                + frob K * vnorm f) := by ring
          rw [e]
          linarith only [mul_nonneg hr0 hf0, mul_nonneg hg0 hy0, mul_nonneg hK0 hy0,
            mul_nonneg hK0 hf0]
        have hS0 : 0 ≤ vnorm r + vnorm g + frob K := add_nonneg (add_nonneg hr0 hg0) hK0
        have p2 : σ ^ 2 * frob K ≤ σ ^ 2 * (vnorm r + vnorm g + frob K) * Real.sqrt T := by
          have q1 : σ ^ 2 * frob K ≤ σ ^ 2 * (vnorm r + vnorm g + frob K) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hr0 hg0)) (sq_nonneg σ)
          have q2 : σ ^ 2 * (vnorm r + vnorm g + frob K) * 1
              ≤ σ ^ 2 * (vnorm r + vnorm g + frob K) * Real.sqrt T :=
            mul_le_mul_of_nonneg_left hT1 (mul_nonneg (sq_nonneg σ) hS0)
          rw [mul_one] at q2
          exact q1.trans q2
        have hab : a * b ≤ w ^ 2 := by
          rw [sq]; exact mul_le_mul haw hbw hb hw0
        have haw2 : a ≤ w ^ 2 := by
          have : w * 1 ≤ w * w := mul_le_mul_of_nonneg_left hw1 hw0
          rw [mul_one] at this
          rw [sq]; exact haw.trans this
        have h4 : a * b + σ ^ 2 * a ≤ (1 + σ ^ 2) * w ^ 2 := by
          have := mul_le_mul_of_nonneg_left haw2 (sq_nonneg σ)
          linarith only [this, hab]
        have h5 := mul_le_mul_of_nonneg_left h4
          (mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (Real.sqrt_nonneg (T : ℝ)))
        rw [div_le_iff₀ hsm]
        calc vnorm r * vnorm y + vnorm g * vnorm f + σ ^ 2 * frob K
            ≤ (vnorm r + vnorm g + frob K) * (vnorm y + vnorm f)
              + σ ^ 2 * (vnorm r + vnorm g + frob K) * Real.sqrt T := add_le_add p1 p2
          _ = Real.sqrt m * Real.sqrt T * (a * b + σ ^ 2 * a) := by rw [hA, hB]; ring
          _ ≤ Real.sqrt m * Real.sqrt T * ((1 + σ ^ 2) * w ^ 2) := h5
          _ = (1 + σ ^ 2) * Real.sqrt (T : ℝ) * w ^ 2 * Real.sqrt m := by ring
      rw [hfeat, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt m)]
      calc 2 / Real.sqrt m * |_| ≤ 2 / Real.sqrt m
            * (F j * (vnorm r * vnorm y + vnorm g * vnorm f + σ ^ 2 * frob K)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * F j * ((vnorm r * vnorm y + vnorm g * vnorm f + σ ^ 2 * frob K) / Real.sqrt m) := by
            ring
        _ ≤ 2 * F j * ((1 + σ ^ 2) * Real.sqrt (T : ℝ) * w ^ 2) :=
            mul_le_mul_of_nonneg_left hP (mul_nonneg zero_le_two (hF0 j))
        _ = _ := by ring
    have hS2b : |d.S2 f fO σ z x v|
        ≤ 2 * σ * w * (2 * (1 + σ ^ 2) * Real.sqrt (T : ℝ) * w ^ 2 * Dst) := by
      rw [RFCausalDesign.S2]
      refine (rfd_abs_sum_mul_le (fun j => d.ellN1 f fO σ z x v j)
        (fun j => d.dN1 f fO σ z x v j)).trans ?_
      exact mul_le_mul hell (rfd_sqrt_sum_sq_le (by positivity) hdj) (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) hw0)
    -- combine
    have hw3 : w ≤ w ^ 3 := by
      calc w = w * 1 := (mul_one w).symm
        _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hw1) hw0
        _ = w ^ 3 := by ring
    set E := 2 * σ * (1 + Real.sqrt ((T : ℝ) / m)) with hE
    set G := 4 * σ * (1 + σ ^ 2) with hG
    have hE0 : 0 ≤ E := by positivity
    have hG0 : 0 ≤ G := by positivity
    have hcomb : |d.S1 f fO σ z x v| + |d.S2 f fO σ z x v|
        ≤ (E + G) * w ^ 3 * (Real.sqrt (T : ℝ) * Dst) := by
      have h1 : E * w * (Real.sqrt (T : ℝ) * Dst) ≤ E * w ^ 3 * (Real.sqrt (T : ℝ) * Dst) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw3 hE0)
          (mul_nonneg (Real.sqrt_nonneg _) hDst0)
      have h2 : 2 * σ * w * (2 * (1 + σ ^ 2) * Real.sqrt (T : ℝ) * w ^ 2 * Dst)
          = G * w ^ 3 * (Real.sqrt (T : ℝ) * Dst) := by rw [hG]; ring
      linarith only [hS1b, hS2b, h1, h2]
    refine hcomb.trans ?_
    have : (E + G) * w ^ 3 * (Real.sqrt (T : ℝ) * Dst)
        ≤ (E + G) * w ^ 3 * (Real.sqrt (T : ℝ) * (C * w * (1 + β) * d.omega v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDst (Real.sqrt_nonneg _))
        (mul_nonneg (add_nonneg hE0 hG0) (pow_nonneg hw0 3))
    refine this.trans (le_of_eq ?_)
    simp only [rfCz, hE, hG, hC_def]
    ring

/-- Proposition G.4, almost-everywhere form: if every feature row used by the sample is globally
Lipschitz in the feature shocks (as in Assumption 10(ii)), the conclusions hold for every label
argument `x` and almost every feature argument `υ` under the standard Gaussian law (the law of
every `υ^ρ`). This covers ReLU features. -/
theorem paper_prop_rf_coupling_ae {T m p : ℕ} (hT : 0 < T) (hm : 0 < m)
    (d : RFCausalDesign T m p) (f : RFVec T) (fO : RFVec m) {σ z : ℝ} (hσ : 0 < σ)
    (hz : 0 < z)
    (hLip : ∀ t : ℕ, t < T + m → ∀ k : Fin p, ∃ C, LipschitzWith C (fun v => d.h t v k)) :
    ∀ᵐ v ∂Gauss.γ (T + m), ∀ x, RFCouplingConclusion d f fO σ z x v := by
  have hdiff : ∀ t : ℕ, t < T + m → ∀ k : Fin p, ∀ᵐ v ∂(volume : Measure (RFVec (T + m))),
      DifferentiableAt ℝ (fun v => d.h t v k) v := fun t ht k => by
    obtain ⟨C, hC⟩ := hLip t ht k
    exact hC.ae_differentiableAt
  have hX : ∀ᵐ v ∂(volume : Measure (RFVec (T + m))), ∀ (i : Fin T) (k : Fin p),
      DifferentiableAt ℝ (fun v => d.h i v k) v := by
    simp only [ae_all_iff]; exact fun i k => hdiff i (by omega) k
  have hO : ∀ᵐ v ∂(volume : Measure (RFVec (T + m))), ∀ (t : Fin m) (k : Fin p),
      DifferentiableAt ℝ (fun v => d.h (T + t) v k) v := by
    simp only [ae_all_iff]; exact fun t k => hdiff (T + t) (by omega) k
  have hboth := hX.and hO
  filter_upwards [Gauss.gaussian_absolutelyContinuous.ae_le hboth] with v hv x
  exact paper_prop_rf_coupling hT hm d f fO hσ hz x v (fun j i k => (hv.1 i k).lineDifferentiableAt)
    (fun j t k => (hv.2 t k).lineDifferentiableAt)

/-! ## Lemma G.4: the shock-dependent penalty -/

/-! ### Deterministic penalty perturbation -/

section PenaltyDet

variable {T m p : ℕ}

/-- `B_λ = λI_T + XX'/T`. -/
noncomputable def rfB (X : RFMat T p) (lam : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  lam • (1 : Matrix (Fin T) (Fin T) ℝ) + (1 / (T : ℝ)) • (X * Xᵀ)

lemma isUnit_det_rfB (X : RFMat T p) {lam : ℝ} (hl : 0 < lam) : IsUnit (rfB X lam).det := by
  have := isUnit_det_reg Xᵀ hl (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  simpa [rfB, Matrix.transpose_transpose] using this

/-- Push-through: `(λI_p + X'X/T)⁻¹ X' = X' (λI_T + XX'/T)⁻¹`. -/
lemma resolvent_pushThrough (X : RFMat T p) {lam : ℝ} (hl : 0 < lam) :
    ridgeResolvent lam (psiHat X) * Xᵀ = Xᵀ * (rfB X lam)⁻¹ := by
  set A := lam • (1 : Matrix (Fin p) (Fin p) ℝ) + (1 / (T : ℝ)) • (Xᵀ * X) with hA_def
  have hA : IsUnit A.det := isUnit_det_reg X hl (by positivity)
  have hB := isUnit_det_rfB X hl
  have hcomm : A * Xᵀ = Xᵀ * rfB X lam := by
    simp only [hA_def, rfB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  show A⁻¹ * Xᵀ = Xᵀ * (rfB X lam)⁻¹
  calc A⁻¹ * Xᵀ = A⁻¹ * Xᵀ * (rfB X lam * (rfB X lam)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
    _ = A⁻¹ * (Xᵀ * rfB X lam) * (rfB X lam)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * Xᵀ) * (rfB X lam)⁻¹ := by rw [hcomm]
    _ = Xᵀ * (rfB X lam)⁻¹ := by
        rw [← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]

lemma rfK_eq_push (X : RFMat T p) (O : RFMat m p) {lam : ℝ} (hl : 0 < lam) :
    rfK lam X O = (1 / (T : ℝ)) • (O * Xᵀ) * (rfB X lam)⁻¹ := by
  rw [rfK, Matrix.mul_assoc, resolvent_pushThrough X hl, ← Matrix.mul_assoc, Matrix.smul_mul]

/-- `B_μ⁻¹ = (1/μ)(I − H_μ)`, hence `‖B_μ⁻¹‖ ≤ 1/μ`. -/
lemma opBound_rfB_inv (X : RFMat T p) {mu : ℝ} (hmu : 0 < mu) :
    OpBound (rfB X mu)⁻¹ (1 / mu) := by
  have e : (rfB X mu)⁻¹ = (1 / mu) • (1 - ridgeHatM mu X) := by
    rw [one_sub_ridgeHatM X hmu, smul_smul, one_div, inv_mul_cancel₀ hmu.ne', one_smul]; rfl
  rw [e]
  simpa [abs_of_pos hmu] using (opBound_one_sub_ridgeHatM X hmu).smul (1 / mu)

/-- Resolvent identity `B_μ⁻¹ − B_λ⁻¹ = (λ − μ) B_λ⁻¹ B_μ⁻¹`. -/
lemma rfB_inv_sub (X : RFMat T p) {lam mu : ℝ} (hl : 0 < lam) (hmu : 0 < mu) :
    (rfB X mu)⁻¹ - (rfB X lam)⁻¹ = (lam - mu) • ((rfB X lam)⁻¹ * (rfB X mu)⁻¹) := by
  have hBl := isUnit_det_rfB X hl
  have hBm := isUnit_det_rfB X hmu
  have hd : rfB X lam - rfB X mu = (lam - mu) • (1 : Matrix (Fin T) (Fin T) ℝ) := by
    simp only [rfB, sub_smul]; abel
  calc (rfB X mu)⁻¹ - (rfB X lam)⁻¹
      = (rfB X lam)⁻¹ * (rfB X lam - rfB X mu) * (rfB X mu)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hBl, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBm, Matrix.mul_one]
    _ = _ := by rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- `K_μ − K_λ = (λ − μ) K_λ B_μ⁻¹`. -/
lemma rfK_sub_rfK (X : RFMat T p) (O : RFMat m p) {lam mu : ℝ} (hl : 0 < lam) (hmu : 0 < mu) :
    rfK mu X O - rfK lam X O = (lam - mu) • (rfK lam X O * (rfB X mu)⁻¹) := by
  rw [rfK_eq_push X O hl, rfK_eq_push X O hmu, ← Matrix.mul_sub, rfB_inv_sub X hl hmu,
    Matrix.mul_smul, Matrix.mul_assoc]

/-- `‖B_λ B_μ⁻¹‖ ≤ 1` for `μ ≥ λ > 0`. -/
lemma opBound_rfB_mul_inv (X : RFMat T p) {lam mu : ℝ} (hl : 0 < lam) (hlm : lam ≤ mu) :
    OpBound (rfB X lam * (rfB X mu)⁻¹) 1 := by
  have hmu : 0 < mu := hl.trans_le hlm
  have hBm := isUnit_det_rfB X hmu
  refine OpBound.of_sq zero_le_one fun y => ?_
  set x := (rfB X mu)⁻¹ *ᵥ y with hx
  have hy : y = rfB X mu *ᵥ x := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBm, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← hx, one_pow, one_mul, hy]
  have e1 : x ⬝ᵥ ((X * Xᵀ) *ᵥ x) = (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have key : ∀ c : ℝ, (rfB X c *ᵥ x) ⬝ᵥ (rfB X c *ᵥ x)
      = c ^ 2 * (x ⬝ᵥ x) + 2 * c * (1 / (T : ℝ)) * ((Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x))
        + (1 / (T : ℝ)) ^ 2 * (((X * Xᵀ) *ᵥ x) ⬝ᵥ ((X * Xᵀ) *ᵥ x)) := by
    intro c
    have hb : rfB X c *ᵥ x = c • x + (1 / (T : ℝ)) • ((X * Xᵀ) *ᵥ x) := by
      simp only [rfB, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hb]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ((X * Xᵀ) *ᵥ x) x, e1]
    ring
  rw [key, key]
  have h1 := dot_self_nonneg' x
  have h2 := dot_self_nonneg' (Xᵀ *ᵥ x)
  have h3 := dot_self_nonneg' ((X * Xᵀ) *ᵥ x)
  have hT : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hlm) hT) h2, mul_nonneg (sub_nonneg.2 hlm) h1,
    mul_nonneg (mul_nonneg hl.le (sub_nonneg.2 hlm)) h1]


/-- Second-order expansion: `K_μ − K_λ = (λ − μ) K_λ B_λ⁻¹ + (λ − μ)² K_λ B_λ⁻¹ B_μ⁻¹`. -/
lemma rfK_sub_rfK_second (X : RFMat T p) (O : RFMat m p) {lam mu : ℝ} (hl : 0 < lam)
    (hmu : 0 < mu) :
    rfK mu X O - rfK lam X O = (lam - mu) • (rfK lam X O * (rfB X lam)⁻¹)
      + (lam - mu) ^ 2 • (rfK lam X O * (rfB X lam)⁻¹ * (rfB X mu)⁻¹) := by
  rw [rfK_sub_rfK X O hl hmu]
  have h := rfB_inv_sub X hl hmu
  have e : (rfB X mu)⁻¹ = (rfB X lam)⁻¹ + (lam - mu) • ((rfB X lam)⁻¹ * (rfB X mu)⁻¹) := by
    rw [← h]; abel
  conv_lhs => rw [e]
  rw [Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul, ← Matrix.mul_assoc, sq]

/-- Contraction: `K_μ = K_λ B_λ B_μ⁻¹` for `λ, μ > 0`. -/
lemma rfK_eq_mul (X : RFMat T p) (O : RFMat m p) {lam mu : ℝ} (hl : 0 < lam) (hmu : 0 < mu) :
    rfK mu X O = rfK lam X O * (rfB X lam * (rfB X mu)⁻¹) := by
  rw [rfK_eq_push X O hl, rfK_eq_push X O hmu, Matrix.mul_assoc, ← Matrix.mul_assoc _ (rfB X lam),
    Matrix.nonsing_inv_mul _ (isUnit_det_rfB X hl), Matrix.one_mul]

/-- `‖K_μ‖ ≤ ‖K_λ‖` for `μ ≥ λ > 0`. -/
lemma opBound_rfK_mono (X : RFMat T p) (O : RFMat m p) {lam mu k : ℝ} (hl : 0 < lam)
    (hlm : lam ≤ mu) (hk : OpBound (rfK lam X O) k) : OpBound (rfK mu X O) k := by
  rw [rfK_eq_mul X O hl (hl.trans_le hlm)]
  simpa using hk.mul (opBound_rfB_mul_inv X hl hlm)

/-- `‖A‖_F ≤ √m c` for an `m`-row matrix with `‖A‖_op ≤ c`. -/
lemma rfd_frob_le_sqrt_rows {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℝ} {c : ℝ} (h : OpBound A c) :
    frob A ≤ Real.sqrt (a : ℝ) * c := by
  have hrow : ∀ i, ∑ j, A i j ^ 2 ≤ c ^ 2 := fun i => by
    have := pow_le_pow_left₀ (vnorm_nonneg _) (h.row_le i) 2
    rwa [vnorm_sq_eq_sum] at this
  have hs : ∑ i, ∑ j, A i j ^ 2 ≤ (a : ℝ) * c ^ 2 := by
    calc ∑ i, ∑ j, A i j ^ 2 ≤ ∑ _i : Fin a, c ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = (a : ℝ) * c ^ 2 := by simp
  rw [frob, ← Real.sqrt_sq h.1, ← Real.sqrt_mul (Nat.cast_nonneg a)]
  exact Real.sqrt_le_sqrt hs

/-- Quadratic loss: `F(K) = ‖c − K d‖²`; second-order remainder for `Δ = tJ + t²R`. -/
lemma rfd_loss_second_order {a b : ℕ} (c : Fin a → ℝ) (dv : Fin b → ℝ) (Ku Kv J R : Matrix (Fin a) (Fin b) ℝ)
    (t : ℝ) (hK : Kv - Ku = t • J + t ^ 2 • R) {r l : ℝ} (hR : OpBound R r) (hD : OpBound (Kv - Ku) l) :
    |vnorm (c - Kv *ᵥ dv) ^ 2 - vnorm (c - Ku *ᵥ dv) ^ 2
        - t * (-2 * ((c - Ku *ᵥ dv) ⬝ᵥ (J *ᵥ dv)))|
      ≤ 2 * t ^ 2 * (vnorm (c - Ku *ᵥ dv) * (r * vnorm dv)) + (l * vnorm dv) ^ 2 := by
  set e := c - Ku *ᵥ dv
  have hv : c - Kv *ᵥ dv = e - (Kv - Ku) *ᵥ dv := by
    simp only [e, Matrix.sub_mulVec]; abel
  have hΔ : (Kv - Ku) *ᵥ dv = t • (J *ᵥ dv) + t ^ 2 • (R *ᵥ dv) := by
    rw [hK, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hed : e ⬝ᵥ ((Kv - Ku) *ᵥ dv) = t * (e ⬝ᵥ (J *ᵥ dv)) + t ^ 2 * (e ⬝ᵥ (R *ᵥ dv)) := by
    rw [hΔ, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have expand : vnorm (c - Kv *ᵥ dv) ^ 2 - vnorm e ^ 2 - t * (-2 * (e ⬝ᵥ (J *ᵥ dv)))
      = -2 * t ^ 2 * (e ⬝ᵥ (R *ᵥ dv)) + vnorm ((Kv - Ku) *ᵥ dv) ^ 2 := by
    have : (e - (Kv - Ku) *ᵥ dv) ⬝ᵥ (e - (Kv - Ku) *ᵥ dv)
        = e ⬝ᵥ e - 2 * (e ⬝ᵥ ((Kv - Ku) *ᵥ dv)) + ((Kv - Ku) *ᵥ dv) ⬝ᵥ ((Kv - Ku) *ᵥ dv) := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm ((Kv - Ku) *ᵥ dv) e]; ring
    rw [hv, vnorm_sq, vnorm_sq, vnorm_sq, this, hed]
    ring
  rw [expand]
  have h1 : |e ⬝ᵥ (R *ᵥ dv)| ≤ vnorm e * (r * vnorm dv) :=
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hR.2 dv) (vnorm_nonneg _))
  have h2 : vnorm ((Kv - Ku) *ᵥ dv) ^ 2 ≤ (l * vnorm dv) ^ 2 :=
    pow_le_pow_left₀ (vnorm_nonneg _) (hD.2 dv) 2
  calc |-2 * t ^ 2 * (e ⬝ᵥ (R *ᵥ dv)) + vnorm ((Kv - Ku) *ᵥ dv) ^ 2|
      ≤ |-2 * t ^ 2 * (e ⬝ᵥ (R *ᵥ dv))| + |vnorm ((Kv - Ku) *ᵥ dv) ^ 2| := abs_add_le _ _
    _ = 2 * t ^ 2 * |e ⬝ᵥ (R *ᵥ dv)| + vnorm ((Kv - Ku) *ᵥ dv) ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg t),
          abs_of_nonneg (sq_nonneg (vnorm ((Kv - Ku) *ᵥ dv)))]
    _ ≤ _ := by gcongr

/-- Frobenius loss `‖K‖_F²`: second-order remainder for `Δ = tJ + t²R`. -/
lemma rfd_frobLoss_second_order {a b : ℕ} (Ku Kv J R : Matrix (Fin a) (Fin b) ℝ) (t : ℝ)
    (hK : Kv - Ku = t • J + t ^ 2 • R) :
    |(Kvᵀ * Kv).trace - (Kuᵀ * Ku).trace - t * (2 * (Kuᵀ * J).trace)|
      ≤ 2 * t ^ 2 * (frob Ku * frob R) + frob (Kv - Ku) ^ 2 := by
  set Δ := Kv - Ku with hΔ_def
  have hKv : Kv = Ku + Δ := by rw [hΔ_def]; abel
  have hsym : (Δᵀ * Ku).trace = (Kuᵀ * Δ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hfr : (Δᵀ * Δ).trace = frob Δ ^ 2 := by
    rw [frob_sq]; simp [Matrix.trace, Matrix.mul_apply, sq, Finset.sum_comm (γ := Fin a)]
  have expand : (Kvᵀ * Kv).trace - (Kuᵀ * Ku).trace - t * (2 * (Kuᵀ * J).trace)
      = 2 * t ^ 2 * (Kuᵀ * R).trace + frob Δ ^ 2 := by
    rw [hKv, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hsym, hfr, hK, Matrix.mul_add,
      Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [expand]
  have h1 := abs_trace_transpose_mul_le Ku R
  calc |2 * t ^ 2 * (Kuᵀ * R).trace + frob Δ ^ 2|
      ≤ |2 * t ^ 2 * (Kuᵀ * R).trace| + |frob Δ ^ 2| := abs_add_le _ _
    _ = 2 * t ^ 2 * |(Kuᵀ * R).trace| + frob Δ ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg t),
          abs_of_nonneg (sq_nonneg (frob Δ))]
    _ ≤ _ := by gcongr

end PenaltyDet


/-- A triangular array of random-feature experiments (setup of Theorem G.5 and Lemma G.4):
experiments `E n` (labels `f`, innovations `ε`, exogenous field `(E n).H = 𝓗_Z`;
the weights `(E n).K` are not used), feature dimension `p n`, the causal design `d n ω`
(given `𝓗_Z`), the standardized label shocks `ζ n ω`, and the deterministic scale `σ n`. The
actual forecast sets `υ = ζ`. -/
structure RFArray (Ω : Type) where
  E : ℕ → Experiment Ω
  p : ℕ → ℕ
  d : (n : ℕ) → Ω → RFCausalDesign (E n).T (E n).m (p n)
  ζ : (n : ℕ) → Ω → RFVec ((E n).T + (E n).m)
  σ : ℕ → ℝ

namespace RFArray

variable {Ω : Type} [MeasurableSpace Ω] (R : RFArray Ω)

/-- The average squared training feature as a function of the feature argument:
`τ(υ) = tr(X(υ)'X(υ))/(T p)`. -/
noncomputable def tauSec (n : ℕ) (ω : Ω) (v : RFVec ((R.E n).T + (R.E n).m)) : ℝ :=
  (((R.d n ω).X v)ᵀ * (R.d n ω).X v).trace / (((R.E n).T : ℝ) * R.p n)

/-- `τ̂ = tr(X'X)/(TP)` at the actual features `υ = ζ`. -/
noncomputable def tauHat (n : ℕ) (ω : Ω) : ℝ := R.tauSec n ω (R.ζ n ω)

/-- `τ̌ = E[τ̂ | 𝓗_Z]`, as the Gaussian fiber integral over the shocks for the realization of
`𝓗_Z`. -/
noncomputable def tauCheck (n : ℕ) (ω : Ω) : ℝ :=
  ∫ v, R.tauSec n ω v ∂Gauss.γ ((R.E n).T + (R.E n).m)

/-- Weights at the `𝓗_Z`-measurable penalty `u τ̌` (actual features): `K(u)` of Lemma G.4. -/
noncomputable def Kcheck (n : ℕ) (u : ℝ) (ω : Ω) : Matrix (Fin (R.E n).m) (Fin (R.E n).T) ℝ :=
  (R.d n ω).K (u * R.tauCheck n ω) (R.ζ n ω)

/-- Weights at the empirical penalty `u τ̂` of (53). -/
noncomputable def Khat (n : ℕ) (u : ℝ) (ω : Ω) : Matrix (Fin (R.E n).m) (Fin (R.E n).T) ℝ :=
  (R.d n ω).K (u * R.tauHat n ω) (R.ζ n ω)

/-- `σ_n²`. -/
def sig2 (n : ℕ) : ℝ := R.σ n ^ 2

/-- The checked-penalty experiment at multiplier `u`. -/
noncomputable def Echeck (n : ℕ) (u : ℝ) : Experiment Ω := (R.E n).withK (R.Kcheck n u)

/-- The empirical-penalty experiment at multiplier `u`. -/
noncomputable def Ehat (n : ℕ) (u : ℝ) : Experiment Ω := (R.E n).withK (R.Khat n u)

/-- `𝖭₁(u) = √m (MSE_OOS − \widehat{MSE})` at the checked penalty `u τ̌`. -/
noncomputable def N1check (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt ((R.E n).m : ℝ) * (((R.Echeck n u).sample ω).mse
    - (R.Echeck n u).mseHat (R.sig2 n) ω)

/-- `𝖭₂ = √m (E_OOS[y²] − MSE(0))` (penalty-free). -/
noncomputable def N2 (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt ((R.E n).m : ℝ) * (((R.E n).sample ω).D - (R.E n).mse0 (R.sig2 n) ω)

/-- The centered statistic `𝖳_n = (𝖭₁(z) − \widehat{MSE}(z) 𝖭₂/MSE(0))/(E_OOS[y²](1 + 𝓛̂(z)))`
at the checked reporting penalty `zref τ̌`. -/
noncomputable def Tcheck (n : ℕ) (zref : ℝ) (ω : Ω) : ℝ :=
  (R.N1check n zref ω - (R.Echeck n zref).mseHat (R.sig2 n) ω * R.N2 n ω
      / (R.E n).mse0 (R.sig2 n) ω)
    / (((R.E n).sample ω).D * (1 + ((R.Echeck n zref).sample ω).Lhat))

/-- `σ̂_{R²}` of (I.41) at the checked reporting penalty `zref τ̌` with the
checked grid `{v τ̌ : v ∈ V}`. -/
noncomputable def sigHatCheck (n : ℕ) (V : Finset ℝ) (zref : ℝ) (ω : Ω) : ℝ :=
  (R.Echeck n zref).sigHat (fun u : V => R.Kcheck n (u : ℝ)) ω

/-- `σ̂_{R²}` at the empirical reporting penalty `zref τ̂` with the empirical grid
`{u τ̂ : u ∈ U}`. -/
noncomputable def sigHatHat (n : ℕ) (U : Finset ℝ) (zref : ℝ) (ω : Ω) : ℝ :=
  (R.Ehat n zref).sigHat (fun u : U => R.Khat n (u : ℝ)) ω

/-- `√m (R̃²_* − R̂²_LB)` at the empirical reporting penalty `zref τ̂`, with
`R̃²_* = 1 − σ²/MSE(0)` (penalty-free) and `R̂²_LB` of (I.1). -/
noncomputable def statHat (n : ℕ) (zref : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt ((R.E n).m : ℝ) * ((R.E n).Rtilde2 (R.sig2 n) ω - ((R.Ehat n zref).sample ω).RLB)

end RFArray

/-- The multiplier set of (53) and Lemma G.4: `0 < u₀ ≤ u₁`, a finite set
`𝒰 ⊂ [u₀, u₁]` containing the reporting multiplier `z_ref`. -/
structure RFGrid where
  u0 : ℝ
  u1 : ℝ
  U : Finset ℝ
  zref : ℝ
  hzref : zref ∈ U
  hu0 : 0 < u0
  hu : u0 ≤ u1
  hU : ∀ u ∈ U, u0 ≤ u ∧ u ≤ u1

namespace RFGrid

/-- The fine checked multiplier grid `(𝓘 ∩ ϖℤ) ∪ 𝒰` of Lemma G.4, `𝓘 = [u₀/2, 2u₁]`,
`ϖ = h > 0`. -/
noncomputable def fine (g : RFGrid) (h : ℝ) : Finset ℝ :=
  g.U ∪ (Finset.Icc ⌈g.u0 / 2 / h⌉ ⌊2 * g.u1 / h⌋).image (fun j : ℤ => h * j)

end RFGrid

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The parts of Assumption 10 used directly by the proof of Lemma G.4 (they do not
depend on the grid):
* (i) `ε_{j+1} = σ_n ζ_j` for the sample coordinates; `ζ_n` has law `N(0, I_{T+m})` and is
  independent of `𝓗_Z`; `σ_n` is deterministic and bounded away from zero and infinity; `f`
  is `𝓗_Z`-measurable; `T_OOS/T` is bounded away from zero and infinity; `T_OOS → ∞`;
* the design is `𝓗_Z`-measurable (jointly with the feature argument);
* (ii) given `𝓗_Z`, each feature row used by the sample is globally Lipschitz. -/
structure RFArrayConditions (P : Measure Ω) (R : RFArray Ω) : Prop where
  H_le : ∀ n, (R.E n).H ≤ mΩ
  f_meas : ∀ n t, Measurable[(R.E n).H] ((R.E n).f t)
  eps : ∀ n ω (j : Fin ((R.E n).T + (R.E n).m)), (R.E n).eps ((j : ℕ) + 1) ω = R.σ n * R.ζ n ω j
  ζ_meas : ∀ n, Measurable (R.ζ n)
  ζ_law : ∀ n, P.map (R.ζ n) = Gauss.γ ((R.E n).T + (R.E n).m)
  ζ_indep : ∀ n, Indep (MeasurableSpace.comap (R.ζ n) inferInstance) (R.E n).H P
  design_meas : ∀ n (t : ℕ) (k : Fin (R.p n)),
    Measurable[MeasurableSpace.prod (R.E n).H inferInstance]
      (fun q : Ω × RFVec ((R.E n).T + (R.E n).m) => (R.d n q.1).h t q.2 k)
  lip : ∀ n ω (t : ℕ), t < (R.E n).T + (R.E n).m → ∀ k : Fin (R.p n),
    ∃ C, LipschitzWith C (fun v => (R.d n ω).h t v k)
  σ_bounds : ∃ c C : ℝ, 0 < c ∧ ∀ n, c ≤ R.σ n ∧ R.σ n ≤ C
  ratio : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c ≤ ((R.E n).m : ℝ) / (R.E n).T ∧ ((R.E n).m : ℝ) / (R.E n).T ≤ C
  hm : Tendsto (fun n => (R.E n).m) atTop atTop

/-- The facts that the proof of Theorem G.5 (Steps 2–4) establishes from Assumption 10 on the
fixed checked grid `{v τ̌ : v ∈ V}` with reporting penalty `zref τ̌`, and that Lemma G.4 uses
(the implication from Assumption 10 is proved in `RFFeedbackClt`):
* `awayD`: `D = E_OOS[y²]` is bounded away from zero in probability (Appendix I.4);
* `N2`: `𝖭₂ = O_p(1)`, and `N1`: `𝖭₁(v) = O_p(1)` for every `v ∈ V` (tightness of `W_n` on the
  actual design, Step 2);
* `shifted`: there is `c₀ > 0` (Assumption 11 for the decoupled design) such that for every
  `α ≤ 0` and `s > 0`, `limsup P(𝖳_n < α σ̂_{R²} + s) ≤ Φ(α + s/c₀)` (Steps 3–4 with the ramp
  shifted by `s`). -/
structure RFGridFacts (P : Measure Ω) (R : RFArray Ω) (V : Finset ℝ) (zref : ℝ) : Prop where
  awayD : AwayFromZeroInProb P (fun n ω => ((R.E n).sample ω).D)
  N2 : BigOP P R.N2
  N1 : ∀ v ∈ V, BigOP P (fun n ω => R.N1check n v ω)
  shifted : ∃ c0 : ℝ, 0 < c0 ∧ ∀ α s : ℝ, α ≤ 0 → 0 < s →
    limsup (fun n => P {ω | R.Tcheck n zref ω < α * R.sigHatCheck n V zref ω + s}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + s / c0))

/-- The hypotheses of Lemma G.4:
* `array`: the grid-free parts of Assumption 10 (`RFArrayConditions`);
* `away`: `τ̌` is bounded away from zero in probability;
* `energy`: `E[∑_{t ≤ T} (∂^υ_t τ̂)² | 𝓗_Z] ≤ L_Z/T` (Gaussian fiber form, a.s.), with `L_Z`
  `𝓗_Z`-measurable and `O_p(1)`; the training rows depend on the coordinates `j < T` only;
* `kSmall`, `y2`, `yO2`, `f2`, `fO2`: `‖K(u₀/2)‖_op`, `‖y_IS‖²/T`, `‖y_OOS‖²/T_OOS`, `‖f‖²/T`,
  `‖f_O‖²/T_OOS` are `O_p(1)`;
* `fine`: for every sufficiently small `ϖ > 0`, the facts `RFGridFacts` that the proof of
  Theorem G.5 derives from Assumption 10 hold on the fine checked grid
  `{v τ̌ : v ∈ (𝓘 ∩ ϖℤ) ∪ 𝒰}` with reporting penalty `z_ref τ̌` (the paper assumes
  Assumption 10 on these grids). -/
structure PenaltyRFHyp (P : Measure Ω) (R : RFArray Ω) (g : RFGrid) : Prop where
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
  fine : ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h < h0 → RFGridFacts P R (g.fine h) g.zref

/-- The conclusion of Theorem G.5 at the empirical grid `{u τ̂ : u ∈ 𝒰}` and
reporting penalty `z_ref τ̂`: for every `α ≤ 0`,
`limsup P(√T_OOS (R̃²_* − R̂²_LB) < α σ̂_{R²}) ≤ Φ(α)`, and for `0 < γ ≤ 1/2`
(I.3) is an asymptotic `(1 − γ)` lower confidence bound:
`liminf P(R̂²_LB − z_{1−γ} σ̂_{R²}/√T_OOS ≤ R̃²_*) ≥ 1 − γ`. -/
def RFConfidenceBound (P : Measure Ω) (R : RFArray Ω) (g : RFGrid) : Prop :=
  (∀ α : ℝ, α ≤ 0 →
    limsup (fun n => P {ω | R.statHat n g.zref ω < α * R.sigHatHat n g.U g.zref ω}) atTop
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α)) ∧
  (∀ γ zq : ℝ, 0 < γ → γ ≤ 1 / 2 → cdf (gaussianReal 0 1) zq = 1 - γ →
    ENNReal.ofReal (1 - γ) ≤ liminf (fun n => P {ω |
        ((R.Ehat n g.zref).sample ω).RLB
          - zq * R.sigHatHat n g.U g.zref ω / Real.sqrt ((R.E n).m : ℝ)
          ≤ (R.E n).Rtilde2 (R.sig2 n) ω}) atTop)

/-! ### Proof of Lemma G.4 -/

section Fiber

variable {E : Type*} [SeminormedAddCommGroup E]

lemma lipschitz_sq_locallyLipschitz {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    LocallyLipschitz (fun v => f v ^ 2) := by
  intro x
  refine ⟨C * Real.toNNReal (2 * (|f x| + C)), Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  have hda : dist a x < 1 := ha
  have hdb : dist b x < 1 := hb
  have hfa : |f a| ≤ |f x| + C := by
    have := hf.dist_le_mul a x
    have h1 : |f a - f x| ≤ C * dist a x := by rwa [Real.dist_eq] at this
    have h2 : C * dist a x ≤ C := by
      have := C.2; nlinarith [dist_nonneg (x := a) (y := x)]
    have := abs_sub_abs_le_abs_sub (f a) (f x)
    linarith
  have hfb : |f b| ≤ |f x| + C := by
    have := hf.dist_le_mul b x
    have h1 : |f b - f x| ≤ C * dist b x := by rwa [Real.dist_eq] at this
    have h2 : C * dist b x ≤ C := by
      have := C.2; nlinarith [dist_nonneg (x := b) (y := x)]
    have := abs_sub_abs_le_abs_sub (f b) (f x)
    linarith
  have hab : |f a - f b| ≤ C * dist a b := by
    have := hf.dist_le_mul a b; rwa [Real.dist_eq] at this
  rw [Real.dist_eq, show f a ^ 2 - f b ^ 2 = (f a - f b) * (f a + f b) by ring, abs_mul]
  have hs : |f a + f b| ≤ 2 * (|f x| + C) := (abs_add_le _ _).trans (by linarith)
  have h0 : (0 : ℝ) ≤ 2 * (|f x| + C) := by positivity
  rw [NNReal.coe_mul, Real.coe_toNNReal _ h0]
  calc |f a - f b| * |f a + f b| ≤ (C * dist a b) * (2 * (|f x| + C)) :=
        mul_le_mul hab hs (abs_nonneg _) (by positivity)
    _ = C * (2 * (|f x| + C)) * dist a b := by ring

lemma locallyLipschitz_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) : LocallyLipschitz (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : ℝ) : LipschitzWith 0 fun _ : E => (0 : ℝ)).locallyLipschitz
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma locallyLipschitz_const_mul {f : E → ℝ} (hf : LocallyLipschitz f) (c : ℝ) :
    LocallyLipschitz (fun v => c * f v) :=
  (lipschitzWith_smul (c : ℝ)).locallyLipschitz.comp hf

end Fiber


lemma lipschitz_abs_le {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (v : E) : |f v| ≤ max |f 0| C * (1 + ‖v‖) := by
  have h1 := hf.dist_le_mul v 0
  rw [Real.dist_eq, dist_zero_right] at h1
  have h2 := abs_sub_abs_le_abs_sub (f v) (f 0)
  have h3 : (C : ℝ) * ‖v‖ ≤ max |f 0| C * ‖v‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
  have h4 : |f 0| ≤ max |f 0| C := le_max_left _ _
  nlinarith [norm_nonneg v]

namespace RFArray

variable {Ω : Type} (R : RFArray Ω)

lemma tauSec_eq (n : ℕ) (ω : Ω) (v : RFVec ((R.E n).T + (R.E n).m)) :
    R.tauSec n ω v = (∑ s : Fin (R.E n).T, ∑ k : Fin (R.p n), (R.d n ω).h s v k ^ 2)
      / (((R.E n).T : ℝ) * R.p n) := by
  simp only [tauSec, RFCausalDesign.X, sigTrain, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, sq]
  rw [Finset.sum_comm]

lemma tauSec_locLip (n : ℕ) (ω : Ω)
    (hlip : ∀ (t : ℕ), t < (R.E n).T + (R.E n).m → ∀ k : Fin (R.p n),
      ∃ C, LipschitzWith C (fun v => (R.d n ω).h t v k)) :
    LocallyLipschitz (R.tauSec n ω) := by
  have e : R.tauSec n ω = fun v => (((R.E n).T : ℝ) * R.p n)⁻¹
      * ∑ s : Fin (R.E n).T, ∑ k : Fin (R.p n), (R.d n ω).h s v k ^ 2 := by
    funext v; rw [tauSec_eq, div_eq_inv_mul]
  rw [e]
  refine locallyLipschitz_const_mul (locallyLipschitz_finset_sum _ fun s _ =>
    locallyLipschitz_finset_sum _ fun k _ => ?_) _
  obtain ⟨C, hC⟩ := hlip s (by omega) k
  exact lipschitz_sq_locallyLipschitz hC

end RFArray


namespace RFArray

variable {Ω : Type} (R : RFArray Ω)

/-- Quadratic growth of `τ(υ)` for globally Lipschitz rows. -/
lemma tauSec_growth (n : ℕ) (ω : Ω)
    (hlip : ∀ (t : ℕ), t < (R.E n).T + (R.E n).m → ∀ k : Fin (R.p n),
      ∃ C, LipschitzWith C (fun v => (R.d n ω).h t v k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, |R.tauSec n ω v| ≤ B * (1 + ‖v‖) ^ 2 := by
  classical
  choose C hC using fun (s : Fin (R.E n).T) (k : Fin (R.p n)) => hlip s (by omega) k
  set c : Fin (R.E n).T → Fin (R.p n) → ℝ :=
    fun s k => max |(R.d n ω).h s 0 k| (C s k) with hc
  refine ⟨|(((R.E n).T : ℝ) * R.p n)⁻¹| * ∑ s, ∑ k, c s k ^ 2, by positivity, fun v => ?_⟩
  rw [tauSec_eq, div_eq_inv_mul, abs_mul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun k _ => sq_nonneg _),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := lipschitz_abs_le (hC s k) v
  have h0 : 0 ≤ c s k * (1 + ‖v‖) := by positivity
  calc (R.d n ω).h s v k ^ 2 = |(R.d n ω).h s v k| ^ 2 := (sq_abs _).symm
    _ ≤ (c s k * (1 + ‖v‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = c s k ^ 2 * (1 + ‖v‖) ^ 2 := by ring

/-- Training features do not move with evaluation-period shocks: `∂_{T+t} τ = 0`. -/
lemma coordDeriv_tauSec_natAdd (n : ℕ) (ω : Ω) (t : Fin (R.E n).m)
    (v : RFVec ((R.E n).T + (R.E n).m)) :
    Gauss.coordDeriv (Fin.natAdd (R.E n).T t) (R.tauSec n ω) v = 0 := by
  have hconst : (fun u : ℝ => R.tauSec n ω (Function.update v (Fin.natAdd (R.E n).T t) u))
      = fun _ => R.tauSec n ω v := by
    funext u
    simp only [tauSec_eq]
    congr 1
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(R.d n ω).past s _ v fun j hj => ?_]
    have : j ≠ Fin.natAdd (R.E n).T t := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [Function.update_of_ne this]
  simp only [Gauss.coordDeriv, hconst, deriv_const]

end RFArray


namespace RFArray

variable {Ω : Type} (R : RFArray Ω)

/-- Fiber tail bound (Step 1 of the proof of Lemma G.4): Gaussian Poincaré plus Chebyshev for one
realization of `𝓗_Z`. -/
lemma fiber_tail (n : ℕ) (ω : Ω) (hT : 0 < (R.E n).T)
    (hlip : ∀ (t : ℕ), t < (R.E n).T + (R.E n).m → ∀ k : Fin (R.p n),
      ∃ C, LipschitzWith C (fun v => (R.d n ω).h t v k))
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 < M)
    (henergy : ∫⁻ v, ENNReal.ofReal (∑ t : Fin (R.E n).T,
        Gauss.coordDeriv (Fin.castAdd (R.E n).m t) (R.tauSec n ω) v ^ 2)
        ∂Gauss.γ ((R.E n).T + (R.E n).m) ≤ ENNReal.ofReal (L / (R.E n).T)) :
    Gauss.γ ((R.E n).T + (R.E n).m)
        {v | M ≤ Real.sqrt ((R.E n).T : ℝ) * |R.tauSec n ω v - R.tauCheck n ω|}
      ≤ ENNReal.ofReal (L / M ^ 2) := by
  classical
  set N := (R.E n).T + (R.E n).m
  set F := R.tauSec n ω with hF_def
  have hT' : (0 : ℝ) < (R.E n).T := by exact_mod_cast hT
  have hloc := R.tauSec_locLip n ω hlip
  have hcont : Continuous F := hloc.continuous
  obtain ⟨B, hB0, hB⟩ := R.tauSec_growth n ω hlip
  have h2 : MemLp F 2 (Gauss.γ N) := by
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 ?_
    refine Gauss.integrable_of_polyGrowth (hcont.pow 2).aestronglyMeasurable
      ⟨B ^ 2, 4, sq_nonneg B, fun v => ?_⟩
    rw [abs_pow]
    calc |F v| ^ 2 ≤ (B * (1 + ‖v‖) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB v) 2
      _ = B ^ 2 * (1 + ‖v‖) ^ 4 := by ring
  have hmeasD : ∀ i, Measurable (Gauss.coordDeriv i F) := fun i => by
    have : Gauss.coordDeriv i F = fun x => lineDeriv ℝ F x (Pi.single i 1) :=
      funext (Gauss.coordDeriv_eq_lineDeriv i F)
    rw [this]; exact measurable_lineDeriv hcont
  have hfin : ∫⁻ v, ENNReal.ofReal (∑ t : Fin (R.E n).T,
      Gauss.coordDeriv (Fin.castAdd (R.E n).m t) F v ^ 2) ∂Gauss.γ N < ⊤ :=
    henergy.trans_lt ENNReal.ofReal_lt_top
  have hint : ∀ t : Fin (R.E n).T,
      Integrable (fun v => Gauss.coordDeriv (Fin.castAdd (R.E n).m t) F v ^ 2) (Gauss.γ N) := by
    intro t
    refine ⟨((hmeasD _).pow_const 2).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_) hfin
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun t =>
      Gauss.coordDeriv (Fin.castAdd (R.E n).m t) F v ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ t))
  have hd : ∀ i, MemLp (Gauss.coordDeriv i F) 2 (Gauss.γ N) := by
    intro i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · exact (memLp_two_iff_integrable_sq (hmeasD _).aestronglyMeasurable).2 (hint t)
    · have : Gauss.coordDeriv (Fin.natAdd (R.E n).T t) F = fun _ => 0 :=
        funext fun v => R.coordDeriv_tauSec_natAdd n ω t v
      rw [this]; exact memLp_const 0
  have hP := Gauss.gaussian_poincare F hloc h2 hd
  have hsum : ∑ i, ∫ x, Gauss.coordDeriv i F x ^ 2 ∂Gauss.γ N ≤ L / (R.E n).T := by
    rw [Fin.sum_univ_add]
    have h0 : ∑ t : Fin (R.E n).m, ∫ x, Gauss.coordDeriv (Fin.natAdd (R.E n).T t) F x ^ 2
        ∂Gauss.γ N = 0 := Finset.sum_eq_zero fun t _ => by
      have h0 : ∀ x, Gauss.coordDeriv (Fin.natAdd (R.E n).T t) F x = 0 := fun x =>
        R.coordDeriv_tauSec_natAdd n ω t x
      simp [h0]
    rw [h0, add_zero, ← integral_finsetSum _ fun t _ => hint t,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v =>
        Finset.sum_nonneg fun t _ => sq_nonneg _)
        (Finset.measurable_sum _ fun t _ => (hmeasD _).pow_const 2).aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg hL hT'.le)]
  have hvar : variance F (Gauss.γ N) ≤ L / (R.E n).T := hP.trans hsum
  have hc : 0 < M / Real.sqrt ((R.E n).T : ℝ) := div_pos hM (Real.sqrt_pos.2 hT')
  have hcheb := meas_ge_le_variance_div_sq h2 hc
  have hsub : {v | M ≤ Real.sqrt ((R.E n).T : ℝ) * |F v - R.tauCheck n ω|}
      ⊆ {v | M / Real.sqrt ((R.E n).T : ℝ) ≤ |F v - (Gauss.γ N)[F]|} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [div_le_iff₀ (Real.sqrt_pos.2 hT'), mul_comm]
    exact hv
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_pow, Real.sq_sqrt hT'.le]
  have hM2 : 0 < M ^ 2 := by positivity
  rw [div_div_eq_mul_div, div_le_div_iff₀ hM2 hM2]
  have := mul_le_mul_of_nonneg_right hvar hT'.le
  rw [div_mul_cancel₀ _ hT'.ne'] at this
  nlinarith

end RFArray

/-- Freezing an independent argument: if `Z` is independent of `H` with law `γ`, and `φ` is
`H ⊗ 𝓑`-measurable, then `E[φ(·, Z)] = E[∫ φ(·, z) dγ(z)]`. -/
theorem lintegral_freeze {Ω E : Type*} {H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P] (hH : H ≤ mΩ)
    {Z : Ω → E} (hZ : Measurable Z) {γ : Measure E} [SigmaFinite γ] (hlaw : P.map Z = γ)
    (hind : Indep (MeasurableSpace.comap Z mE) H P)
    {φ : Ω × E → ℝ≥0∞} (hφ : Measurable[MeasurableSpace.prod H mE] φ) :
    ∫⁻ ω, φ (ω, Z ω) ∂P = ∫⁻ ω, ∫⁻ z, φ (ω, z) ∂γ ∂P := by
  let mp : MeasurableSpace (Ω × E) := MeasurableSpace.prod H mE
  have hψ : @Measurable Ω (Ω × E) mΩ mp (fun ω => (ω, Z ω)) :=
    (measurable_id'' hH).prodMk hZ
  have : IsFiniteMeasure (P.trim hH) := isFiniteMeasure_trim hH
  have hmap : @Measure.map Ω (Ω × E) mΩ mp (fun ω => (ω, Z ω)) P
      = @Measure.prod Ω E H mE (P.trim hH) γ := by
    symm
    refine @Measure.prod_eq Ω E H mE (P.trim hH) _ γ _ _ fun s t hs ht => ?_
    rw [@Measure.map_apply Ω (Ω × E) mΩ mp _ _ hψ _ (hs.prod ht)]
    have e : (fun ω => (ω, Z ω)) ⁻¹' (s ×ˢ t) = Z ⁻¹' t ∩ s := by
      ext ω; simp [and_comm]
    rw [e, (Indep_iff _ _ _).1 hind _ _ ⟨t, ht, rfl⟩ hs, trim_measurableSet_eq hH hs,
      ← Measure.map_apply hZ ht, hlaw, mul_comm]
  have h1 : ∫⁻ ω, φ (ω, Z ω) ∂P
      = @lintegral (Ω × E) mp (@Measure.map Ω (Ω × E) mΩ mp (fun ω => (ω, Z ω)) P) φ :=
    (@lintegral_map Ω (Ω × E) mΩ mp P φ (fun ω => (ω, Z ω)) hφ hψ).symm
  rw [h1, hmap, @lintegral_prod Ω E H mE (P.trim hH) γ _ φ hφ.aemeasurable]
  exact @lintegral_trim Ω H mΩ P hH (fun ω => ∫⁻ z, φ (ω, z) ∂γ)
    (@Measurable.lintegral_prod_right' Ω E H mE γ _ φ hφ)



namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω}

omit mΩ in
lemma tauSec_meas_aux {mH : MeasurableSpace Ω} (R : RFArray Ω) (n : ℕ)
    (hd : ∀ (t : ℕ) (k : Fin (R.p n)),
      Measurable (fun q : Ω × RFVec ((R.E n).T + (R.E n).m) => (R.d n q.1).h t q.2 k)) :
    Measurable (fun q : Ω × RFVec ((R.E n).T + (R.E n).m) => R.tauSec n q.1 q.2) := by
  simp_rw [tauSec_eq]
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin (R.E n).T)) fun s _ =>
    Finset.measurable_sum (Finset.univ : Finset (Fin (R.p n))) fun k _ =>
      (hd (s : ℕ) k).pow_const 2).div_const _

omit mΩ in
lemma tauCheck_meas_aux {mH : MeasurableSpace Ω} (R : RFArray Ω) (n : ℕ)
    (hd : ∀ (t : ℕ) (k : Fin (R.p n)),
      Measurable (fun q : Ω × RFVec ((R.E n).T + (R.E n).m) => (R.d n q.1).h t q.2 k)) :
    Measurable (R.tauCheck n) :=
  (tauSec_meas_aux R n hd).stronglyMeasurable.integral_prod_right'.measurable

lemma tauSec_meas (hc : RFArrayConditions P R) (n : ℕ) :
    Measurable[MeasurableSpace.prod (R.E n).H inferInstance]
      (fun q : Ω × RFVec ((R.E n).T + (R.E n).m) => R.tauSec n q.1 q.2) :=
  @tauSec_meas_aux Ω (R.E n).H R n (hc.design_meas n)

lemma tauCheck_meas (hc : RFArrayConditions P R) (n : ℕ) :
    Measurable[(R.E n).H] (R.tauCheck n) :=
  @tauCheck_meas_aux Ω (R.E n).H R n (hc.design_meas n)

end RFArray


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω}

/-- One `n`: `P(M ≤ √T|τ̂ − τ̌|, |L| ≤ K) ≤ K/M²` (freezing the shocks and the fiber bound). -/
lemma tail_tauHat [IsProbabilityMeasure P] (hc : RFArrayConditions P R) (n : ℕ)
    (hT : 0 < (R.E n).T) {L : Ω → ℝ} (hLm : Measurable[(R.E n).H] L)
    (hen : ∀ᵐ ω ∂P, ∫⁻ v, ENNReal.ofReal (∑ t : Fin (R.E n).T,
        Gauss.coordDeriv (Fin.castAdd (R.E n).m t) (R.tauSec n ω) v ^ 2)
        ∂Gauss.γ ((R.E n).T + (R.E n).m) ≤ ENNReal.ofReal (L ω / (R.E n).T))
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 < M) :
    P {ω | M ≤ Real.sqrt ((R.E n).T : ℝ) * |R.tauHat n ω - R.tauCheck n ω| ∧ |L ω| ≤ K}
      ≤ ENNReal.ofReal (K / M ^ 2) := by
  classical
  set N := (R.E n).T + (R.E n).m
  have hH := hc.H_le n
  -- the event with the shocks held fixed
  let S : Set (Ω × RFVec N) := {q | M ≤ Real.sqrt ((R.E n).T : ℝ)
    * |R.tauSec n q.1 q.2 - R.tauCheck n q.1| ∧ |L q.1| ≤ K}
  have hS : MeasurableSet[MeasurableSpace.prod (R.E n).H inferInstance] S := by
    let mp : MeasurableSpace (Ω × RFVec N) := MeasurableSpace.prod (R.E n).H inferInstance
    have h1 : Measurable (fun q : Ω × RFVec N => Real.sqrt ((R.E n).T : ℝ)
        * |R.tauSec n q.1 q.2 - R.tauCheck n q.1|) :=
      ((tauSec_meas hc n).sub ((tauCheck_meas hc n).comp
        (@measurable_fst Ω (RFVec N) (R.E n).H _))).abs.const_mul _
    have h2 : Measurable (fun q : Ω × RFVec N => |L q.1|) :=
      (hLm.comp (@measurable_fst Ω (RFVec N) (R.E n).H _)).abs
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h2 measurable_const)
  have hφ : Measurable[MeasurableSpace.prod (R.E n).H inferInstance] (S.indicator 1 :
      Ω × RFVec N → ℝ≥0∞) := by
    let mp : MeasurableSpace (Ω × RFVec N) := MeasurableSpace.prod (R.E n).H inferInstance
    exact measurable_one.indicator hS
  have hfreeze := lintegral_freeze hH (hc.ζ_meas n) (hc.ζ_law n) (hc.ζ_indep n) hφ
  have hev : {ω | M ≤ Real.sqrt ((R.E n).T : ℝ) * |R.tauHat n ω - R.tauCheck n ω| ∧ |L ω| ≤ K}
      = (fun ω => (ω, R.ζ n ω)) ⁻¹' S := rfl
  have hψ : @Measurable Ω (Ω × RFVec N) mΩ (MeasurableSpace.prod (R.E n).H inferInstance)
      (fun ω => (ω, R.ζ n ω)) := (measurable_id'' hH).prodMk (hc.ζ_meas n)
  rw [hev, ← lintegral_indicator_one₀ (hψ hS).nullMeasurableSet]
  have hcomp : ∀ ω, ((fun ω => (ω, R.ζ n ω)) ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) ω
      = S.indicator 1 (ω, R.ζ n ω) := fun ω => by
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
  simp_rw [hcomp]
  rw [hfreeze]
  have hslice : ∀ ω, ∫⁻ v, S.indicator (1 : Ω × RFVec N → ℝ≥0∞) (ω, v) ∂Gauss.γ N
      = Gauss.γ N (Prod.mk ω ⁻¹' S) := fun ω => by
    rw [← lintegral_indicator_one ((@measurable_prodMk_left Ω (RFVec N) (R.E n).H _ ω) hS)]
    rfl
  calc ∫⁻ ω, ∫⁻ v, S.indicator 1 (ω, v) ∂Gauss.γ N ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (K / M ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hen] with ω hω
        rw [hslice]
        by_cases hLK : |L ω| ≤ K
        · have hset : Prod.mk ω ⁻¹' S = {v | M ≤ Real.sqrt ((R.E n).T : ℝ)
              * |R.tauSec n ω v - R.tauCheck n ω|} := by
            ext v; exact ⟨fun h => h.1, fun h => ⟨h, hLK⟩⟩
          rw [hset]
          have hL' : 0 ≤ max (L ω) 0 := le_max_right _ _
          refine (R.fiber_tail n ω hT (hc.lip n ω) hL' hM (hω.trans
            (ENNReal.ofReal_le_ofReal ?_))).trans (ENNReal.ofReal_le_ofReal ?_)
          · exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
          · refine div_le_div_of_nonneg_right ?_ (sq_nonneg M)
            exact max_le ((le_abs_self _).trans hLK) hK
        · have hset : Prod.mk ω ⁻¹' S = ∅ := by
            ext v; simp [S, hLK]
          rw [hset, measure_empty]; exact zero_le
    _ = ENNReal.ofReal (K / M ^ 2) := by
        rw [lintegral_const, measure_univ, mul_one]

end RFArray


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

lemma eventually_T_pos (h : RFArrayConditions P R) : ∀ᶠ n in atTop, 0 < (R.E n).T := by
  obtain ⟨c, C, hc, hr⟩ := h.ratio
  filter_upwards [hr] with n hn
  rcases Nat.eq_zero_or_pos (R.E n).T with h0 | h0
  · have := hn.1; rw [h0, Nat.cast_zero, div_zero] at this; linarith
  · exact h0

/-- Step 1 of the proof of Lemma G.4: `√T (τ̂ − τ̌) = O_p(1)`. -/
theorem bigOP_sqrtT_tau [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    BigOP P (fun n ω => Real.sqrt ((R.E n).T : ℝ) * (R.tauHat n ω - R.tauCheck n ω)) := by
  obtain ⟨L, hLm, hLb, hen⟩ := h.energy
  intro ε hε
  obtain ⟨K1, hK1⟩ := hLb (ε / 2) (half_pos hε)
  set K := |K1| with hK_def
  have hK : 0 ≤ K := abs_nonneg _
  set M := Real.sqrt (2 * K / ε) + 1 with hM_def
  have hM : 0 < M := by positivity
  have hKM : K / M ^ 2 ≤ ε / 2 := by
    have h1 : Real.sqrt (2 * K / ε) ≤ M := by linarith
    have h2 : 2 * K / ε ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h2
    linarith
  refine ⟨M, ?_⟩
  filter_upwards [hK1, eventually_T_pos h.array] with n hn hTn
  have hsub : {ω | M < |Real.sqrt ((R.E n).T : ℝ) * (R.tauHat n ω - R.tauCheck n ω)|}
      ⊆ {ω | K1 < |L n ω|} ∪ {ω | M ≤ Real.sqrt ((R.E n).T : ℝ)
          * |R.tauHat n ω - R.tauCheck n ω| ∧ |L n ω| ≤ K} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    by_cases hL : |L n ω| ≤ K
    · exact Or.inr ⟨hω.le, hL⟩
    · exact Or.inl ((le_abs_self K1).trans_lt (not_le.mp hL))
  calc P {ω | M < |Real.sqrt ((R.E n).T : ℝ) * (R.tauHat n ω - R.tauCheck n ω)|}
      ≤ P {ω | K1 < |L n ω|} + P {ω | M ≤ Real.sqrt ((R.E n).T : ℝ)
          * |R.tauHat n ω - R.tauCheck n ω| ∧ |L n ω| ≤ K} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (K / M ^ 2) :=
        add_le_add hn (tail_tauHat h.array n hTn (hLm n) (hen n) hK hM)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hKM)
    _ = ENNReal.ofReal ε := ofReal_half_add_half hε

end RFArray


section GExpansion

variable {T m p : ℕ}

/-- `G(λ) = ‖y_O − K_λ y‖²/m − ‖f_O − K_λ f‖²/m − σ²(1 + ‖K_λ‖_F²/m)`. -/
noncomputable def rfG (X : RFMat T p) (O : RFMat m p) (yO fO : RFVec m) (y f : RFVec T)
    (σ2 lam : ℝ) : ℝ :=
  vnorm (yO - rfK lam X O *ᵥ y) ^ 2 / m - vnorm (fO - rfK lam X O *ᵥ f) ^ 2 / m
    - σ2 * (1 + 1 / (m : ℝ) * ((rfK lam X O)ᵀ * rfK lam X O).trace)

/-- The multiplier derivative of the weights at `u τ`: `J_u = −τ K_u B_u⁻¹`. -/
noncomputable def rfJ (X : RFMat T p) (O : RFMat m p) (τ u : ℝ) : RFMat m T :=
  -τ • (rfK (u * τ) X O * (rfB X (u * τ))⁻¹)

/-- The multiplier slope of `G` at `u τ`. -/
noncomputable def rfg (X : RFMat T p) (O : RFMat m p) (yO fO : RFVec m) (y f : RFVec T)
    (σ2 τ u : ℝ) : ℝ :=
  (-2 * ((yO - rfK (u * τ) X O *ᵥ y) ⬝ᵥ (rfJ X O τ u *ᵥ y))
    + 2 * ((fO - rfK (u * τ) X O *ᵥ f) ⬝ᵥ (rfJ X O τ u *ᵥ f))
    - σ2 * (2 * ((rfK (u * τ) X O)ᵀ * rfJ X O τ u).trace)) / m

/-- The second-order remainder constant. -/
noncomputable def rfBstar (k a ny nyO nf nfO σ2 : ℝ) : ℝ :=
  (2 * (nyO + k * ny) * (k / a ^ 2) * ny + (k / a) ^ 2 * ny ^ 2)
    + (2 * (nfO + k * nf) * (k / a ^ 2) * nf + (k / a) ^ 2 * nf ^ 2)
    + σ2 * (2 * k * (k / a ^ 2) + (k / a) ^ 2)

lemma rfK_mul_expansion (X : RFMat T p) (O : RFMat m p) {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u)
    (hv : 0 < v) :
    rfK (v * τ) X O - rfK (u * τ) X O = (v - u) • rfJ X O τ u
      + (v - u) ^ 2 • (τ ^ 2 • (rfK (u * τ) X O * (rfB X (u * τ))⁻¹ * (rfB X (v * τ))⁻¹)) := by
  rw [rfK_sub_rfK_second X O (by positivity) (by positivity), rfJ, smul_smul, smul_smul]
  congr 1
  · rw [show (u * τ - v * τ) = (v - u) * -τ by ring, mul_smul]
  · congr 1; ring

lemma rfd_aux_loss (t yO y k a s : ℝ) (hs : 0 < s) (ha : 0 < a) :
    t ^ 2 * (2 * (yO / s + k * (y / s)) * (k / a ^ 2) * (y / s) + (k / a) ^ 2 * (y / s) ^ 2)
      = (2 * t ^ 2 * ((yO + k * y) * (k / a ^ 2 * y)) + (|t| * k / a * y) ^ 2) / s ^ 2 := by
  have e : (|t| * k / a * y) ^ 2 = t ^ 2 * (k / a * y) ^ 2 := by rw [← sq_abs t]; ring
  rw [e]; field_simp

lemma rfd_aux_frob (t k a s : ℝ) (hs : 0 < s) (ha : 0 < a) :
    t ^ 2 * (2 * k * (k / a ^ 2) + (k / a) ^ 2)
      = (2 * t ^ 2 * ((s * k) * (s * (k / a ^ 2))) + (s * (|t| * k / a)) ^ 2) / s ^ 2 := by
  have e : (s * (|t| * k / a)) ^ 2 = s ^ 2 * (t ^ 2 * (k / a) ^ 2) := by rw [← sq_abs t]; ring
  rw [e]; field_simp

/-- Second-order expansion of `G` in the multiplier. -/
lemma rfG_second_order (X : RFMat T p) (O : RFMat m p) (yO fO : RFVec m) (y f : RFVec T)
    {σ2 τ a k u v : ℝ} (hσ2 : 0 ≤ σ2) (hτ : 0 < τ) (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v)
    (hk : OpBound (rfK (a * τ) X O) k) (hm : 0 < m) :
    |rfG X O yO fO y f σ2 (v * τ) - rfG X O yO fO y f σ2 (u * τ)
        - (v - u) * rfg X O yO fO y f σ2 τ u|
      ≤ (v - u) ^ 2 * rfBstar k a (vnorm y / Real.sqrt m) (vnorm yO / Real.sqrt m)
          (vnorm f / Real.sqrt m) (vnorm fO / Real.sqrt m) σ2 := by
  have hu0 : 0 < u := ha.trans_le hu
  have hv0 : 0 < v := ha.trans_le hv
  have hk0 : 0 ≤ k := hk.1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Ku := rfK (u * τ) X O
  set Kv := rfK (v * τ) X O
  set J := rfJ X O τ u
  set Rm := τ ^ 2 • (Ku * (rfB X (u * τ))⁻¹ * (rfB X (v * τ))⁻¹)
  have hK := rfK_mul_expansion X O hτ hu0 hv0
  have hKu : OpBound Ku k := opBound_rfK_mono X O (by positivity)
    (mul_le_mul_of_nonneg_right hu hτ.le) hk
  have hRm : OpBound Rm (k / a ^ 2) := by
    have h1 := ((hKu.mul (opBound_rfB_inv X (by positivity : 0 < u * τ))).mul
      (opBound_rfB_inv X (by positivity : 0 < v * τ))).smul (τ ^ 2)
    refine h1.mono ?_
    rw [abs_of_nonneg (sq_nonneg τ)]
    have : τ ^ 2 * (k * (1 / (u * τ)) * (1 / (v * τ))) = k / (u * v) := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_left hk0 (by positivity)
      (by nlinarith [mul_le_mul hu hv ha.le hu0.le])
  have hD : OpBound (Kv - Ku) (|v - u| * k / a) := by
    have h1 : Kv - Ku = (u * τ - v * τ) • (Ku * (rfB X (v * τ))⁻¹) :=
      rfK_sub_rfK X O (by positivity) (by positivity)
    rw [h1]
    refine ((hKu.mul (opBound_rfB_inv X (by positivity : 0 < v * τ))).smul _).mono ?_
    rw [show u * τ - v * τ = -((v - u) * τ) by ring, abs_neg, abs_mul, abs_of_pos hτ]
    have : |v - u| * τ * (k * (1 / (v * τ))) = |v - u| * k / v := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) ha hv
  set t := v - u
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm'
  have hsm2 : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm'.le
  -- the three remainders
  have h1 := rfd_loss_second_order yO y Ku Kv J Rm t hK hRm hD
  have h2 := rfd_loss_second_order fO f Ku Kv J Rm t hK hRm hD
  have h3 := rfd_frobLoss_second_order Ku Kv J Rm t hK
  have hfKu := rfd_frob_le_sqrt_rows hKu
  have hfRm := rfd_frob_le_sqrt_rows hRm
  have hfD := rfd_frob_le_sqrt_rows hD
  -- the residual norms
  have hey : vnorm (yO - Ku *ᵥ y) ≤ vnorm yO + k * vnorm y :=
    (vnorm_sub_le' _ _).trans (add_le_add le_rfl (hKu.2 y))
  have hef : vnorm (fO - Ku *ᵥ f) ≤ vnorm fO + k * vnorm f :=
    (vnorm_sub_le' _ _).trans (add_le_add le_rfl (hKu.2 f))
  -- the decomposition
  set Ay := vnorm (yO - Kv *ᵥ y) ^ 2 - vnorm (yO - Ku *ᵥ y) ^ 2
    - t * (-2 * ((yO - Ku *ᵥ y) ⬝ᵥ (J *ᵥ y)))
  set Af := vnorm (fO - Kv *ᵥ f) ^ 2 - vnorm (fO - Ku *ᵥ f) ^ 2
    - t * (-2 * ((fO - Ku *ᵥ f) ⬝ᵥ (J *ᵥ f)))
  set AL := (Kvᵀ * Kv).trace - (Kuᵀ * Ku).trace - t * (2 * (Kuᵀ * J).trace)
  have hdec : rfG X O yO fO y f σ2 (v * τ) - rfG X O yO fO y f σ2 (u * τ) - t * rfg X O yO fO y f σ2 τ u
      = Ay / m - Af / m - σ2 * (AL / m) := by
    simp only [rfG, rfg, Ay, Af, AL, Ku, Kv, J, t]
    field_simp
    ring
  rw [hdec]
  have hy0 := vnorm_nonneg y; have hf0 := vnorm_nonneg f
  have hyO0 := vnorm_nonneg yO; have hfO0 := vnorm_nonneg fO
  have hr0 : 0 ≤ k / a ^ 2 := by positivity
  -- bound on `|Ay|/m`
  have bY : |Ay| / m ≤ t ^ 2 * (2 * (vnorm yO / Real.sqrt m + k * (vnorm y / Real.sqrt m))
      * (k / a ^ 2) * (vnorm y / Real.sqrt m) + (k / a) ^ 2 * (vnorm y / Real.sqrt m) ^ 2) := by
    have e : t ^ 2 * (2 * (vnorm yO / Real.sqrt m + k * (vnorm y / Real.sqrt m))
        * (k / a ^ 2) * (vnorm y / Real.sqrt m) + (k / a) ^ 2 * (vnorm y / Real.sqrt m) ^ 2)
        = (2 * t ^ 2 * ((vnorm yO + k * vnorm y) * (k / a ^ 2 * vnorm y))
          + (|t| * k / a * vnorm y) ^ 2) / m := by
      rw [rfd_aux_loss _ _ _ _ _ _ hsm ha, hsm2]
    rw [e]
    refine div_le_div_of_nonneg_right (h1.trans ?_) hm'.le
    gcongr
  have bF : |Af| / m ≤ t ^ 2 * (2 * (vnorm fO / Real.sqrt m + k * (vnorm f / Real.sqrt m))
      * (k / a ^ 2) * (vnorm f / Real.sqrt m) + (k / a) ^ 2 * (vnorm f / Real.sqrt m) ^ 2) := by
    have e : t ^ 2 * (2 * (vnorm fO / Real.sqrt m + k * (vnorm f / Real.sqrt m))
        * (k / a ^ 2) * (vnorm f / Real.sqrt m) + (k / a) ^ 2 * (vnorm f / Real.sqrt m) ^ 2)
        = (2 * t ^ 2 * ((vnorm fO + k * vnorm f) * (k / a ^ 2 * vnorm f))
          + (|t| * k / a * vnorm f) ^ 2) / m := by
      rw [rfd_aux_loss _ _ _ _ _ _ hsm ha, hsm2]
    rw [e]
    refine div_le_div_of_nonneg_right (h2.trans ?_) hm'.le
    gcongr
  have bL : |AL| / m ≤ t ^ 2 * (2 * k * (k / a ^ 2) + (k / a) ^ 2) := by
    have e : t ^ 2 * (2 * k * (k / a ^ 2) + (k / a) ^ 2)
        = (2 * t ^ 2 * ((Real.sqrt m * k) * (Real.sqrt m * (k / a ^ 2)))
          + (Real.sqrt m * (|t| * k / a)) ^ 2) / m := by
      rw [rfd_aux_frob _ _ _ _ hsm ha, hsm2]
    rw [e]
    refine div_le_div_of_nonneg_right (h3.trans ?_) hm'.le
    have hfD0 := frob_nonneg (Kv - Ku)
    have := frob_nonneg Rm; have := frob_nonneg Ku
    gcongr
  have habs : |Ay / m - Af / m - σ2 * (AL / m)| ≤ |Ay| / m + |Af| / m + σ2 * (|AL| / m) := by
    calc |Ay / m - Af / m - σ2 * (AL / m)| ≤ |Ay / m - Af / m| + |σ2 * (AL / m)| := abs_sub _ _
      _ ≤ |Ay / m| + |Af / m| + |σ2 * (AL / m)| := add_le_add (abs_sub _ _) le_rfl
      _ = |Ay| / m + |Af| / m + σ2 * (|AL| / m) := by
        rw [abs_div, abs_div, abs_mul, abs_div, abs_of_pos hm', abs_of_nonneg hσ2]
  refine habs.trans ?_
  calc |Ay| / m + |Af| / m + σ2 * (|AL| / m)
      ≤ t ^ 2 * (2 * (vnorm yO / Real.sqrt m + k * (vnorm y / Real.sqrt m))
          * (k / a ^ 2) * (vnorm y / Real.sqrt m) + (k / a) ^ 2 * (vnorm y / Real.sqrt m) ^ 2)
        + t ^ 2 * (2 * (vnorm fO / Real.sqrt m + k * (vnorm f / Real.sqrt m))
          * (k / a ^ 2) * (vnorm f / Real.sqrt m) + (k / a) ^ 2 * (vnorm f / Real.sqrt m) ^ 2)
        + σ2 * (t ^ 2 * (2 * k * (k / a ^ 2) + (k / a) ^ 2)) :=
        add_le_add (add_le_add bY bF) (mul_le_mul_of_nonneg_left bL hσ2)
    _ = _ := by simp only [rfBstar]; ring

end GExpansion


lemma rfd_Bhat_eq_vnorm {T m : ℕ} (x : Sample T m) :
    x.Bhat = vnorm (x.fO - x.K *ᵥ x.fIS) ^ 2 / m := by
  rw [Sample.Bhat, avgO, vnorm_sq]
  simp only [dotProduct, Sample.fs, Pi.sub_apply, sq]

lemma rfd_Lhat_eq_trace {T m : ℕ} (x : Sample T m) :
    x.Lhat = 1 / (m : ℝ) * (x.Kᵀ * x.K).trace := by
  rw [Sample.Lhat, Sample.A, Matrix.trace_smul, smul_eq_mul]

/-- `G` as a function of the weights. -/
noncomputable def rfGK {T m : ℕ} (K : RFMat m T) (yO fO : RFVec m) (y f : RFVec T) (σ2 : ℝ) : ℝ :=
  vnorm (yO - K *ᵥ y) ^ 2 / m - vnorm (fO - K *ᵥ f) ^ 2 / m
    - σ2 * (1 + 1 / (m : ℝ) * (Kᵀ * K).trace)

lemma rfd_sample_G {T m : ℕ} (x : Sample T m) (σ2 : ℝ) :
    x.mse - (x.Bhat + σ2 * (1 + x.Lhat)) = rfGK x.K x.yO x.fO x.yIS x.fIS σ2 := by
  rw [Sample.mse_eq_vnorm, rfd_Bhat_eq_vnorm, rfd_Lhat_eq_trace, rfGK]; ring

namespace RFArray

variable {Ω : Type} (R : RFArray Ω)

/-- `𝖭₁(u) = √m G(u τ̌)` at the checked penalty. -/
lemma N1check_eq (n : ℕ) (u : ℝ) (ω : Ω) :
    R.N1check n u ω = Real.sqrt ((R.E n).m : ℝ) * rfG ((R.d n ω).X (R.ζ n ω))
      ((R.d n ω).O (R.ζ n ω)) ((R.E n).sample ω).yO ((R.E n).sample ω).fO
      ((R.E n).sample ω).yIS ((R.E n).sample ω).fIS (R.sig2 n) (u * R.tauCheck n ω) := by
  simp only [N1check, Experiment.mseHat]
  rw [rfd_sample_G]
  rfl

/-- The same at the empirical penalty `u τ̂`. -/
lemma N1hat_eq (n : ℕ) (u : ℝ) (ω : Ω) :
    Real.sqrt ((R.E n).m : ℝ) * (((R.Ehat n u).sample ω).mse - (R.Ehat n u).mseHat (R.sig2 n) ω)
      = Real.sqrt ((R.E n).m : ℝ) * rfG ((R.d n ω).X (R.ζ n ω))
      ((R.d n ω).O (R.ζ n ω)) ((R.E n).sample ω).yO ((R.E n).sample ω).fO
      ((R.E n).sample ω).yIS ((R.E n).sample ω).fIS (R.sig2 n) (u * R.tauHat n ω) := by
  simp only [Experiment.mseHat]
  rw [rfd_sample_G]
  rfl

end RFArray


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

/-- Shorthands for one realization. -/
noncomputable def Xa (R : RFArray Ω) (n : ℕ) (ω : Ω) : RFMat (R.E n).T (R.p n) :=
  (R.d n ω).X (R.ζ n ω)
noncomputable def Oa (R : RFArray Ω) (n : ℕ) (ω : Ω) : RFMat (R.E n).m (R.p n) :=
  (R.d n ω).O (R.ζ n ω)
/-- `G(v τ̌)` and its multiplier slope. -/
noncomputable def Gc (R : RFArray Ω) (n : ℕ) (v : ℝ) (ω : Ω) : ℝ :=
  rfG (R.Xa n ω) (R.Oa n ω) ((R.E n).sample ω).yO ((R.E n).sample ω).fO
    ((R.E n).sample ω).yIS ((R.E n).sample ω).fIS (R.sig2 n) (v * R.tauCheck n ω)
noncomputable def gc (R : RFArray Ω) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  rfg (R.Xa n ω) (R.Oa n ω) ((R.E n).sample ω).yO ((R.E n).sample ω).fO
    ((R.E n).sample ω).yIS ((R.E n).sample ω).fIS (R.sig2 n) (R.tauCheck n ω) u
/-- The remainder constant with `a = u₀/2`, `k = ‖K(u₀/2)‖`. -/
noncomputable def Bst (R : RFArray Ω) (g : RFGrid) (n : ℕ) (ω : Ω) : ℝ :=
  rfBstar (kNorm (R.Kcheck n (g.u0 / 2) ω)) (g.u0 / 2)
    (vnorm ((R.E n).sample ω).yIS / Real.sqrt ((R.E n).m : ℝ))
    (vnorm ((R.E n).sample ω).yO / Real.sqrt ((R.E n).m : ℝ))
    (vnorm ((R.E n).sample ω).fIS / Real.sqrt ((R.E n).m : ℝ))
    (vnorm ((R.E n).sample ω).fO / Real.sqrt ((R.E n).m : ℝ)) (R.sig2 n)

omit mΩ in
lemma Gc_expansion (n : ℕ) (ω : Ω) {u v : ℝ} (hg0 : 0 < g.u0) (hu : g.u0 / 2 ≤ u)
    (hv : g.u0 / 2 ≤ v) (hτ : 0 < R.tauCheck n ω) (hm : 0 < (R.E n).m) :
    |R.Gc n v ω - R.Gc n u ω - (v - u) * R.gc n u ω| ≤ (v - u) ^ 2 * R.Bst g n ω :=
  rfG_second_order _ _ _ _ _ _ (sq_nonneg _) hτ (by positivity) hu hv
    (opBound_kNorm (R.Kcheck n (g.u0 / 2) ω)) hm

/-- Eventually `T, m > 0` and the ratio bounds. -/
lemma ev_dims (h : RFArrayConditions P R) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    0 < (R.E n).T ∧ 0 < (R.E n).m ∧ c ≤ ((R.E n).m : ℝ) / (R.E n).T
      ∧ ((R.E n).m : ℝ) / (R.E n).T ≤ C := by
  obtain ⟨c, C, hc, hr⟩ := h.ratio
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hr] with n hn
  have hT : 0 < (R.E n).T := by
    rcases Nat.eq_zero_or_pos (R.E n).T with h0 | h0
    · have := hn.1; rw [h0, Nat.cast_zero, div_zero] at this; linarith
    · exact h0
  have hT' : (0 : ℝ) < (R.E n).T := by exact_mod_cast hT
  have hm : (0 : ℝ) < (R.E n).m := by
    have := hc.trans_le hn.1; rwa [div_pos_iff_of_pos_right hT'] at this
  exact ⟨hT, by exact_mod_cast hm, hn.1, hn.2⟩

lemma bigOP_Bst [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) : BigOP P (R.Bst g) := by
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  have hny : BigOP P (fun n ω => vnorm ((R.E n).sample ω).yIS / Real.sqrt ((R.E n).m : ℝ)) :=
    bigOP_nrm_T hc (hev.mono fun n hn => hn.2.2.1) h.y2
  have hnf : BigOP P (fun n ω => vnorm ((R.E n).sample ω).fIS / Real.sqrt ((R.E n).m : ℝ)) :=
    bigOP_nrm_T hc (hev.mono fun n hn => hn.2.2.1) h.f2
  have hnyO : BigOP P (fun n ω => vnorm ((R.E n).sample ω).yO / Real.sqrt ((R.E n).m : ℝ)) :=
    bigOP_nrm_m h.yO2
  have hnfO : BigOP P (fun n ω => vnorm ((R.E n).sample ω).fO / Real.sqrt ((R.E n).m : ℝ)) :=
    bigOP_nrm_m h.fO2
  obtain ⟨cs, Cs, hcs, hσ⟩ := h.array.σ_bounds
  have hσ2 : BigOP P (fun n (_ : Ω) => R.sig2 n) := by
    refine BigOP.of_abs_le' (BigOP.const' (Cs ^ 2)) fun n ω => ?_
    have h1 := hσ n
    rw [sig2, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hcs.le.trans h1.1) h1.2 2
  have hk := h.kSmall
  set a := g.u0 / 2
  have hka : BigOP P (fun n ω => kNorm (R.Kcheck n a ω) / a ^ 2) :=
    hk.mul' (BigOP.const' (1 / a ^ 2)) |>.congr' fun n ω => by ring
  have hka' : BigOP P (fun n ω => kNorm (R.Kcheck n a ω) / a) :=
    hk.mul' (BigOP.const' (1 / a)) |>.congr' fun n ω => by ring
  refine (((((BigOP.const' 2).mul' (hnyO.add' (hk.mul' hny))).mul' hka).mul' hny).add'
    ((hka'.mul' hka').mul' (hny.mul' hny)) |>.add'
    (((((BigOP.const' 2).mul' (hnfO.add' (hk.mul' hnf))).mul' hka).mul' hnf).add'
      ((hka'.mul' hka').mul' (hnf.mul' hnf))) |>.add'
    (hσ2.mul' ((((BigOP.const' 2).mul' hk).mul' hka).add' (hka'.mul' hka')))).congr' fun n ω => ?_
  simp only [Bst, rfBstar, a]
  ring

end RFArray


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

/-- `X = O_p(1)` and `m → ∞` give `X/√m = o_p(1)`. -/
lemma littleOP_div_sqrt_m [IsProbabilityMeasure P] (h : RFArrayConditions P R)
    {X : ℕ → Ω → ℝ} (hX : BigOP P X) :
    LittleOP P (fun n ω => X n ω / Real.sqrt ((R.E n).m : ℝ)) := by
  have hs : Tendsto (fun n => 1 / Real.sqrt ((R.E n).m : ℝ) * 1) atTop (𝓝 0) := by
    simp only [mul_one, one_div]
    exact (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h.hm)).inv_tendsto_atTop
  have := littleOP_of_bigOPScale (s := fun n => 1 / Real.sqrt ((R.E n).m : ℝ))
    (r := fun _ => 1) (X := X) (fun ε hε => by
      obtain ⟨M, hM⟩ := hX ε hε; exact ⟨M, by simpa using hM⟩)
    (fun n => by positivity) (fun _ => zero_le_one) hs
  exact this.congr' fun n ω => by ring

/-- The fine grid contains every point of `𝓘 ∩ hℤ`. -/
lemma RFGrid_mem_fine (g : RFGrid) {h : ℝ} (hh : 0 < h) (N : ℤ) (h1 : g.u0 / 2 ≤ h * N)
    (h2 : h * N ≤ 2 * g.u1) : h * N ∈ g.fine h := by
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨N, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩)
  · rw [Int.ceil_le, div_le_iff₀ hh]; linarith [mul_comm h N]
  · rw [Int.le_floor, le_div_iff₀ hh]; linarith [mul_comm h N]

/-- At each grid multiplier the slope of `G` is `o_p(1)`. -/
theorem slope_littleOP [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) {u : ℝ}
    (hu : u ∈ g.U) : LittleOP P (R.gc · u) := by
  intro ε hε
  refine tendsto_zero_of_forall_eventually_le_ofReal fun η hη => ?_
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  have hg0 := g.hu0
  have huU := g.hU u hu
  obtain ⟨MB, hMB⟩ := bigOP_Bst h (η / 3) (by positivity)
  obtain ⟨cτ, hcτ, hτaway⟩ := h.away
  set b := min (g.u0 / 4) (ε / (2 * (|MB| + 1))) with hb_def
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hb1 : b ≤ g.u0 / 4 := min_le_left _ _
  have hb2 : b ≤ ε / (2 * (|MB| + 1)) := min_le_right _ _
  set u' := u + b with hu'_def
  obtain ⟨h0, hh0, hfine⟩ := h.fine
  set N : ℕ := ⌈u' / h0⌉₊ + 1 with hN_def
  have hu'0 : 0 < u' := by linarith
  have hNpos : (0 : ℝ) < N := by positivity
  set hg := u' / N with hhg_def
  have hhg0 : 0 < hg := by positivity
  have hhg1 : hg < h0 := by
    rw [hhg_def, div_lt_iff₀ hNpos]
    have := Nat.le_ceil (u' / h0)
    rw [div_le_iff₀ hh0] at this
    have : (N : ℝ) = (⌈u' / h0⌉₊ : ℝ) + 1 := by rw [hN_def]; push_cast; ring
    nlinarith
  have GF := hfine hg hhg0 hhg1
  have hu_mem : u ∈ g.fine hg := Finset.mem_union_left _ hu
  have hu'_mem : u' ∈ g.fine hg := by
    have e : u' = hg * ((N : ℤ) : ℝ) := by
      rw [hhg_def, Int.cast_natCast]; field_simp
    rw [e]
    refine RFGrid_mem_fine g hhg0 N ?_ ?_ <;> rw [← e]
    · linarith
    · linarith [g.hu]
  have hGv : ∀ v ∈ g.fine hg, LittleOP P (R.Gc · v) := fun v hv =>
    LittleOP.of_abs_le_off_ev (Bad := fun _ => ∅) (littleOP_div_sqrt_m h.array (GF.N1 v hv))
      (by simp) (hev.mono fun n hn ω _ => le_of_eq (congrArg abs (by
        have hm : (0 : ℝ) < Real.sqrt ((R.E n).m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn.2.1)
        rw [N1check_eq]; field_simp; rfl)))
  have hGu := hGv u hu_mem
  have hGu' := hGv u' hu'_mem
  have hsum := (hGu.abs'.add' hGu'.abs') (b * ε / 2) (by positivity)
  filter_upwards [hMB, eventually_le_ofReal_of_tendsto_zero hτaway (by positivity : 0 < η / 3),
    eventually_le_ofReal_of_tendsto_zero hsum (by positivity : 0 < η / 3), hev] with n h1 h2 h3 h4
  have hsub : {ω | ε ≤ |R.gc n u ω|} ⊆ ({ω | R.tauCheck n ω < cτ} ∪ {ω | MB < |R.Bst g n ω|})
      ∪ {ω | b * ε / 2 ≤ |(fun n ω => |R.Gc n u ω|) n ω + (fun n ω => |R.Gc n u' ω|) n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hτω, hBω⟩, hGω⟩ := hcon
    have hexp := Gc_expansion (R := R) (g := g) n ω (u := u) (v := u') hg0 (by linarith [huU.1])
      (by linarith [huU.1]) (hcτ.trans_le hτω) h4.2.1
    have hbu : u' - u = b := by rw [hu'_def]; ring
    rw [hbu] at hexp
    have hB' : b ^ 2 * R.Bst g n ω ≤ b ^ 2 * MB := by
      have := (le_abs_self (R.Bst g n ω)).trans hBω
      exact mul_le_mul_of_nonneg_left this (sq_nonneg b)
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hGω
    have key : b * |R.gc n u ω| ≤ |R.Gc n u' ω| + |R.Gc n u ω| + b ^ 2 * MB := by
      have := abs_sub_abs_le_abs_sub (b * R.gc n u ω) (R.Gc n u' ω - R.Gc n u ω)
      rw [abs_mul, abs_of_pos hb] at this
      have h5 := abs_sub (R.Gc n u' ω) (R.Gc n u ω)
      have h6 : |b * R.gc n u ω - (R.Gc n u' ω - R.Gc n u ω)|
          = |R.Gc n u' ω - R.Gc n u ω - b * R.gc n u ω| := by
        rw [abs_sub_comm]
      linarith
    have hMB' : b * MB ≤ ε / 2 := by
      have hMBa : MB ≤ |MB| + 1 := by linarith [le_abs_self MB]
      calc b * MB ≤ ε / (2 * (|MB| + 1)) * (|MB| + 1) := by
            rcases le_or_gt MB 0 with hneg | hpos
            · nlinarith [hb]
            · exact mul_le_mul hb2 hMBa hpos.le (by positivity)
        _ = ε / 2 := by field_simp
    have : b * |R.gc n u ω| < b * ε := by nlinarith
    linarith [lt_of_mul_lt_mul_left this hb.le]
  calc P {ω | ε ≤ |R.gc n u ω|} ≤ P {ω | R.tauCheck n ω < cτ} + P {ω | MB < |R.Bst g n ω|}
        + P {ω | b * ε / 2 ≤ |(fun n ω => |R.Gc n u ω|) n ω + (fun n ω => |R.Gc n u' ω|) n ω|} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add h2 h1) h3
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end RFArray


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

/-- Relative penalty error `δ = (τ̂ − τ̌)/τ̌`. -/
noncomputable def delta (R : RFArray Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (R.tauHat n ω - R.tauCheck n ω) / R.tauCheck n ω

/-- `√m δ = O_p(1)`. -/
lemma bigOP_sqrt_m_delta [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    BigOP P (fun n ω => Real.sqrt ((R.E n).m : ℝ) * R.delta n ω) := by
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  have h1 : BigOP P (fun n ω => Real.sqrt ((R.E n).T : ℝ) * (R.tauHat n ω - R.tauCheck n ω)
      / R.tauCheck n ω) := (bigOP_sqrtT_tau h).div_away h.away
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hev.exists
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hn.2.2.2
  refine BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) ((BigOP.const' (Real.sqrt C)).mul' h1)
    (by simp) (hev.mono fun n hn ω _ => ?_)
  have hT : (0 : ℝ) < (R.E n).T := by exact_mod_cast hn.1
  have e : Real.sqrt ((R.E n).m : ℝ) * R.delta n ω = Real.sqrt (((R.E n).m : ℝ) / (R.E n).T)
      * (Real.sqrt ((R.E n).T : ℝ) * (R.tauHat n ω - R.tauCheck n ω) / R.tauCheck n ω) := by
    rw [delta, Real.sqrt_div' _ hT.le]
    have := Real.sqrt_pos.2 hT
    field_simp
  rw [e, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg C)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn.2.2.2) (abs_nonneg _)

lemma littleOP_delta [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    LittleOP P R.delta := by
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  refine LittleOP.of_abs_le_off_ev (Bad := fun _ => ∅)
    (littleOP_div_sqrt_m h.array (bigOP_sqrt_m_delta h)) (by simp)
    (hev.mono fun n hn ω _ => le_of_eq (congrArg abs ?_))
  have hm : (0 : ℝ) < Real.sqrt ((R.E n).m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn.2.1)
  field_simp

/-- The centered `𝖭₁` at the reporting multiplier transfers to the empirical penalty,
`𝖭̂₁ − 𝖭̌₁ = o_p(1)`. -/
theorem N1_transfer [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    LittleOP P (fun n ω => Real.sqrt ((R.E n).m : ℝ) * (((R.Ehat n g.zref).sample ω).mse
      - (R.Ehat n g.zref).mseHat (R.sig2 n) ω) - R.N1check n g.zref ω) := by
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  obtain ⟨cτ, hcτ, hτaway⟩ := h.away
  have hz := g.hU g.zref g.hzref
  have hg0 := g.hu0
  have hδ := littleOP_delta h
  have hδm := bigOP_sqrt_m_delta h
  have hgs := slope_littleOP h g.hzref
  have hB := bigOP_Bst h
  set Bad : ℕ → Set Ω := fun n => {ω | R.tauCheck n ω < cτ} ∪ {ω | 1 / 4 ≤ |R.delta n ω|}
  have hBad : Tendsto (fun n => P (Bad n)) atTop (𝓝 0) :=
    tendsto_measure_union_zero hτaway (hδ (1 / 4) (by norm_num))
  -- the dominating `o_p(1)`
  have hY : LittleOP P (fun n ω => (Real.sqrt ((R.E n).m : ℝ) * R.delta n ω * g.zref)
      * (|R.gc n g.zref ω| + |R.delta n ω * g.zref| * |R.Bst g n ω|)) := by
    refine LittleOP.Bmul (hδm.mul' (BigOP.const' g.zref)) ?_
    exact hgs.abs'.add' ((hδ.mulB (BigOP.const' g.zref)).abs'.mulB hB.abs)
  refine LittleOP.of_abs_le_off_ev hY hBad (hev.mono fun n hn ω hω => ?_)
  simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hω
  obtain ⟨hτω, hδω⟩ := hω
  have hτ0 : 0 < R.tauCheck n ω := hcτ.trans_le hτω
  set δ := R.delta n ω with hδ_def
  set vh := g.zref * (1 + δ) with hvh
  have hpen : g.zref * R.tauHat n ω = vh * R.tauCheck n ω := by
    rw [hvh, hδ_def, delta]; field_simp; ring
  have hvh0 : g.u0 / 2 ≤ vh := by
    have h1 : -(1 / 4) ≤ δ := by linarith [neg_abs_le δ]
    have h2 : (3 / 4) * g.zref ≤ vh := by rw [hvh]; nlinarith [hz.1]
    linarith [hz.1]
  have hexp := Gc_expansion (R := R) (g := g) n ω (u := g.zref) (v := vh) hg0 (by linarith [hz.1])
    hvh0 hτ0 hn.2.1
  have hdiff : vh - g.zref = δ * g.zref := by rw [hvh]; ring
  rw [hdiff] at hexp
  have hL : Real.sqrt ((R.E n).m : ℝ) * (((R.Ehat n g.zref).sample ω).mse
      - (R.Ehat n g.zref).mseHat (R.sig2 n) ω) - R.N1check n g.zref ω
      = Real.sqrt ((R.E n).m : ℝ) * (R.Gc n vh ω - R.Gc n g.zref ω) := by
    rw [N1hat_eq, N1check_eq, hpen]; simp only [Gc, Xa, Oa]; ring
  rw [hL]
  have hsm := Real.sqrt_nonneg ((R.E n).m : ℝ)
  have key : |R.Gc n vh ω - R.Gc n g.zref ω|
      ≤ |δ * g.zref| * (|R.gc n g.zref ω| + |δ * g.zref| * |R.Bst g n ω|) := by
    have h1 := abs_sub_abs_le_abs_sub (R.Gc n vh ω - R.Gc n g.zref ω) (δ * g.zref * R.gc n g.zref ω)
    have h2 : (δ * g.zref) ^ 2 * R.Bst g n ω ≤ |δ * g.zref| * (|δ * g.zref| * |R.Bst g n ω|) := by
      rw [← mul_assoc, ← sq, sq_abs]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    rw [abs_mul (δ * g.zref) (R.gc n g.zref ω)] at h1
    nlinarith [abs_nonneg (δ * g.zref)]
  rw [abs_mul, abs_of_nonneg hsm, abs_mul (Real.sqrt ((R.E n).m : ℝ) * δ * g.zref),
    abs_of_nonneg (add_nonneg (abs_nonneg (R.gc n g.zref ω))
      (mul_nonneg (abs_nonneg (δ * g.zref)) (abs_nonneg (R.Bst g n ω))))]
  calc Real.sqrt ((R.E n).m : ℝ) * |R.Gc n vh ω - R.Gc n g.zref ω|
      ≤ Real.sqrt ((R.E n).m : ℝ) * (|δ * g.zref| * (|R.gc n g.zref ω|
          + |δ * g.zref| * |R.Bst g n ω|)) := mul_le_mul_of_nonneg_left key hsm
    _ = |Real.sqrt ((R.E n).m : ℝ) * δ * g.zref| * (|R.gc n g.zref ω|
          + |δ * g.zref| * |R.Bst g n ω|) := by
        rw [mul_assoc (Real.sqrt _) δ, abs_mul (Real.sqrt _), abs_of_nonneg hsm]; ring

end RFArray


section RFStep3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
lemma withK_mse (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).mse = vnorm ((E.sample ω).yO - K ω *ᵥ (E.sample ω).yIS) ^ 2 / E.m :=
  Sample.mse_eq_vnorm _
omit mΩ in
lemma withK_Bhat (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).Bhat = vnorm ((E.sample ω).fO - K ω *ᵥ (E.sample ω).fIS) ^ 2 / E.m :=
  rfd_Bhat_eq_vnorm _
omit mΩ in
lemma withK_Lhat (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    ((E.withK K).sample ω).Lhat = (1 / (E.m : ℝ)) * ∑ i, vnorm (K ω i) ^ 2 :=
  Sample.Lhat_eq_rows _
omit mΩ in
lemma withK_yf (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    avgO (fun t => ((E.withK K).sample ω).yO t * ((E.withK K).sample ω).fhat t)
      = (E.sample ω).yO ⬝ᵥ (K ω *ᵥ (E.sample ω).yIS) / E.m := rfl
omit mΩ in
lemma withK_sigV2 (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).sigV2 ω = 2 * (E.T : ℝ) / (E.m : ℝ) ^ 2 * ∑ i, vnorm (K ω *ᵥ K ω i) ^ 2 := by
  rw [Experiment.sigV2, ← trace_sq_transpose_mul_self_eq]; rfl
omit mΩ in
lemma withK_Qhat (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).Qhat ω = (E.T : ℝ) / (E.m : ℝ) ^ 2
      * vnorm ((K ω)ᵀ *ᵥ (K ω *ᵥ (E.sample ω).yIS - (E.sample ω).yO)) ^ 2 := by
  rw [Experiment.Qhat, Experiment.eucSq_eq_dot, ← vnorm_sq]; rfl

/-- The Lipschitz transfer between two weight sequences (Step 3 of the proof of Lemma G.3, for
general weights). -/
structure RFStep3 (P : Measure Ω) (E : ℕ → Experiment Ω)
    (Kh Kc : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ) (δ : ℕ → Ω → ℝ) : Prop where
  dL : LipOP P (fun n ω => (((E n).withK (Kh n)).sample ω).Lhat
    - (((E n).withK (Kc n)).sample ω).Lhat) δ
  dmse : LipOP P (fun n ω => (((E n).withK (Kh n)).sample ω).mse
    - (((E n).withK (Kc n)).sample ω).mse) δ
  dB : LipOP P (fun n ω => (((E n).withK (Kh n)).sample ω).Bhat
    - (((E n).withK (Kc n)).sample ω).Bhat) δ
  dyf : LipOP P (fun n ω =>
    avgO (fun t => (((E n).withK (Kh n)).sample ω).yO t * (((E n).withK (Kh n)).sample ω).fhat t)
    - avgO (fun t => (((E n).withK (Kc n)).sample ω).yO t
      * (((E n).withK (Kc n)).sample ω).fhat t)) δ
  dV : LipOP P (fun n ω => ((E n).withK (Kh n)).sigV2 ω - ((E n).withK (Kc n)).sigV2 ω) δ
  dQ : LipOP P (fun n ω => ((E n).withK (Kh n)).Qhat ω - ((E n).withK (Kc n)).Qhat ω) δ
  bL : BigOP P (fun n ω => (((E n).withK (Kc n)).sample ω).Lhat)
  bmse : BigOP P (fun n ω => (((E n).withK (Kc n)).sample ω).mse)
  bB : BigOP P (fun n ω => (((E n).withK (Kc n)).sample ω).Bhat)
  byf : BigOP P (fun n ω => avgO (fun t => (((E n).withK (Kc n)).sample ω).yO t
    * (((E n).withK (Kc n)).sample ω).fhat t))
  bV : BigOP P (fun n ω => ((E n).withK (Kc n)).sigV2 ω)
  bQ : BigOP P (fun n ω => ((E n).withK (Kc n)).Qhat ω)

theorem rfStep3_of [IsProbabilityMeasure P] {E : ℕ → Experiment Ω}
    {Kh Kc : (n : ℕ) → Ω → Matrix (Fin (E n).m) (Fin (E n).T) ℝ} {δ k df : ℕ → Ω → ℝ}
    {Bad : ℕ → Set Ω} {c C : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ n in atTop, (0 : ℝ) < (E n).T ∧ (0 : ℝ) < (E n).m ∧
      c ≤ ((E n).m : ℝ) / (E n).T ∧ ((E n).m : ℝ) / (E n).T ≤ C)
    (hy2 : BigOP P (fun n ω => ((E n).sample ω).yIS ⬝ᵥ ((E n).sample ω).yIS / (E n).T))
    (hyO2 : BigOP P (fun n ω => ((E n).sample ω).yO ⬝ᵥ ((E n).sample ω).yO / (E n).m))
    (hf2 : BigOP P (fun n ω => ((E n).sample ω).fIS ⬝ᵥ ((E n).sample ω).fIS / (E n).T))
    (hfO2 : BigOP P (fun n ω => ((E n).sample ω).fO ⬝ᵥ ((E n).sample ω).fO / (E n).m))
    (hk0 : ∀ n ω, 0 ≤ k n ω) (hkB : BigOP P k) (hdf0 : ∀ n ω, 0 ≤ df n ω) (hdfB : BigOP P df)
    (hBad : Tendsto (fun n => P (Bad n)) atTop (𝓝 0))
    (hops : ∀ n ω, ω ∉ Bad n → OpBound (Kh n ω) (k n ω) ∧ OpBound (Kc n ω) (k n ω) ∧
      OpBound (Kh n ω - Kc n ω) (δ n ω * df n ω)) :
    RFStep3 P E Kh Kc δ := by
  have hny : BigOP P (fun n ω => vnorm ((E n).sample ω).yIS / Real.sqrt (E n).m) :=
    bigOP_nrm_T hc (hev.mono fun n hn => hn.2.2.1) hy2
  have hnf : BigOP P (fun n ω => vnorm ((E n).sample ω).fIS / Real.sqrt (E n).m) :=
    bigOP_nrm_T hc (hev.mono fun n hn => hn.2.2.1) hf2
  have hnyO : BigOP P (fun n ω => vnorm ((E n).sample ω).yO / Real.sqrt (E n).m) :=
    bigOP_nrm_m hyO2
  have hnfO : BigOP P (fun n ω => vnorm ((E n).sample ω).fO / Real.sqrt (E n).m) :=
    bigOP_nrm_m hfO2
  have hTmB : BigOP P (fun n (_ : Ω) => ((E n).T : ℝ) / (E n).m) :=
    BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) (BigOP.const' (1 / c)) (by simp) (by
      filter_upwards [hev] with n hn ω _
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        abs_of_pos (by positivity)]
      have h1 := hn.2.2.1
      rw [le_div_iff₀ hn.1] at h1
      rw [div_le_div_iff₀ hn.2.1 hc, one_mul]; linarith)
  set ny : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).yIS / Real.sqrt (E n).m
  set nf : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).fIS / Real.sqrt (E n).m
  set nyO : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).yO / Real.sqrt (E n).m
  set nfO : ℕ → Ω → ℝ := fun n ω => vnorm ((E n).sample ω).fO / Real.sqrt (E n).m
  have hny0 : ∀ n ω, 0 ≤ ny n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  have hnf0 : ∀ n ω, 0 ≤ nf n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  have hnyO0 : ∀ n ω, 0 ≤ nyO n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  have hnfO0 : ∀ n ω, 0 ≤ nfO n ω := fun n ω => div_nonneg (vnorm_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?dL, ?dmse, ?dB, ?dyf, ?dV, ?dQ, ?bL, ?bmse, ?bB, ?byf, ?bV, ?bQ⟩
  case dL =>
    refine ⟨fun n ω => 2 * k n ω * df n ω, Bad, (BigOP.const' 2).mul' hkB |>.mul' hdfB, hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_Lhat, withK_Lhat]
    refine le_mul_abs_of ((det_L hK hK' hd hn.2.1).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; positivity)
  case dmse =>
    refine ⟨fun n ω => 2 * df n ω * ny n ω * (nyO n ω + k n ω * ny n ω), Bad,
      (((BigOP.const' 2).mul' hdfB).mul' hny).mul' (hnyO.add' (hkB.mul' hny)), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_mse, withK_mse]
    refine le_mul_abs_of ((det_mse hK hK' hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; have := hny0 n ω; have := hnyO0 n ω; positivity)
  case dB =>
    refine ⟨fun n ω => 2 * df n ω * nf n ω * (nfO n ω + k n ω * nf n ω), Bad,
      (((BigOP.const' 2).mul' hdfB).mul' hnf).mul' (hnfO.add' (hkB.mul' hnf)), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_Bhat, withK_Bhat]
    refine le_mul_abs_of ((det_mse hK hK' hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; have := hnf0 n ω; have := hnfO0 n ω; positivity)
  case dyf =>
    refine ⟨fun n ω => df n ω * ny n ω * nyO n ω, Bad, (hdfB.mul' hny).mul' hnyO, hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_yf, withK_yf]
    refine le_mul_abs_of ((det_yf hK hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).1.trans (le_of_eq (by ring)))
      (by have := hdf0 n ω; have := hny0 n ω; have := hnyO0 n ω; positivity)
  case dV =>
    refine ⟨fun n ω => ((E n).T : ℝ) / (E n).m * (8 * k n ω ^ 3 * df n ω), Bad,
      hTmB.mul' (((BigOP.const' 8).mul' ((hkB.mul' hkB).mul' hkB)).mul' hdfB |>.of_abs_le'
        fun n ω => le_of_eq (by ring_nf)), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_sigV2, withK_sigV2]
    refine le_mul_abs_of ((det_V hK hK' hd hn.2.1).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; positivity)
  case dQ =>
    refine ⟨fun n ω => ((E n).T : ℝ) / (E n).m * ((df n ω * (k n ω * ny n ω + nyO n ω)
        + k n ω * (df n ω * ny n ω)) * (2 * (k n ω * (k n ω * ny n ω + nyO n ω)))), Bad,
      hTmB.mul' (((hdfB.mul' ((hkB.mul' hny).add' hnyO)).add' (hkB.mul' (hdfB.mul' hny))).mul'
        ((BigOP.const' 2).mul' (hkB.mul' ((hkB.mul' hny).add' hnyO)))), hBad, ?_⟩
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_Qhat, withK_Qhat]
    refine le_mul_abs_of ((det_Q hK hK' hd hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1) (hny0 n ω) (hnyO0 n ω)).1.trans (le_of_eq (by ring)))
      (by have := hk0 n ω; have := hdf0 n ω; have := hny0 n ω; have := hnyO0 n ω; positivity)
  case bL =>
    refine BigOP.of_abs_le_off_ev (hkB.mul' hkB) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_Lhat, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact (det_L hK' hK' (OpBound.sub_self' _) hn.2.1).2.trans
      (le_trans (le_of_eq (sq _)) (le_abs_self _))
  case bmse =>
    refine BigOP.of_abs_le_off_ev ((hnyO.add' (hkB.mul' hny)).mul'
      (hnyO.add' (hkB.mul' hny))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_mse, abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    exact (det_mse hK' hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).2.trans (le_trans (le_of_eq (sq _)) (le_abs_self _))
  case bB =>
    refine BigOP.of_abs_le_off_ev ((hnfO.add' (hkB.mul' hnf)).mul'
      (hnfO.add' (hkB.mul' hnf))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_Bhat, abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    exact (det_mse hK' hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).2.trans (le_trans (le_of_eq (sq _)) (le_abs_self _))
  case byf =>
    refine BigOP.of_abs_le_off_ev ((hkB.mul' hny).mul' hnyO) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_yf]
    exact (det_yf hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1)).2.trans (le_abs_self _)
  case bV =>
    refine BigOP.of_abs_le_off_ev (hTmB.mul' ((BigOP.const' 2).mul'
      ((hkB.mul' hkB).mul' (hkB.mul' hkB)))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_sigV2, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact (det_V hK' hK' (OpBound.sub_self' _) hn.2.1).2.trans
      (le_trans (le_of_eq (by ring)) (le_abs_self _))
  case bQ =>
    refine BigOP.of_abs_le_off_ev (hTmB.mul' ((hkB.mul' ((hkB.mul' hny).add' hnyO)).mul'
      (hkB.mul' ((hkB.mul' hny).add' hnyO)))) hBad ?_
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hK, hK', hd⟩ := hops n ω hω
    rw [withK_Qhat, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact (det_Q hK' hK' (OpBound.sub_self' _) hn.2.1 _ _ (vnorm_eq_nrm _ hn.2.1)
      (vnorm_eq_nrm _ hn.2.1) (hny0 n ω) (hnyO0 n ω)).2.trans
      (le_trans (le_of_eq (by ring)) (le_abs_self _))

end RFStep3


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

omit mΩ in
/-- On the good event, the empirical penalty is `u τ̂ = u(1 + δ) τ̌`. -/
lemma tauHat_eq (n : ℕ) (ω : Ω) (hτ : 0 < R.tauCheck n ω) :
    R.tauHat n ω = (1 + R.delta n ω) * R.tauCheck n ω := by
  rw [delta]; field_simp; ring

/-- The Lipschitz transfer `RFStep3` for one multiplier `u ∈ 𝒰`. -/
theorem step3_U [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) {u : ℝ} (hu : u ∈ g.U) :
    RFStep3 P R.E (fun n => R.Khat n u) (fun n => R.Kcheck n u) (fun n ω => |R.delta n ω|) := by
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  obtain ⟨cτ, hcτ, hτaway⟩ := h.away
  have hδ := littleOP_delta h
  have huU := g.hU u hu
  have hg0 := g.hu0
  set a := g.u0 / 2 with ha_def
  have ha : 0 < a := by positivity
  refine rfStep3_of (Bad := fun n => {ω | R.tauCheck n ω < cτ} ∪ {ω | 1 / 4 ≤ |R.delta n ω|})
    (k := fun n ω => kNorm (R.Kcheck n a ω)) (df := fun n ω => 4 / 3 * kNorm (R.Kcheck n a ω))
    hc (hev.mono fun n hn => ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2.1, hn.2.2.1,
      hn.2.2.2⟩) h.y2 h.yO2 h.f2 h.fO2 (fun n ω => Real.sqrt_nonneg _) h.kSmall
    (fun n ω => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    ((BigOP.const' (4 / 3)).mul' h.kSmall)
    (tendsto_measure_union_zero hτaway (hδ (1 / 4) (by norm_num))) ?_
  intro n ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hω
  obtain ⟨hτω, hδω⟩ := hω
  have hτ0 : 0 < R.tauCheck n ω := hcτ.trans_le hτω
  have hδl : -(1 / 4) < R.delta n ω := by linarith [neg_abs_le (R.delta n ω)]
  have hth := tauHat_eq n ω hτ0
  have hτh : 0 < R.tauHat n ω := by rw [hth]; nlinarith
  have hk := opBound_kNorm (R.Kcheck n a ω)
  have hu0 : 0 < u := by linarith [huU.1]
  have hKc : OpBound (R.Kcheck n u ω) (kNorm (R.Kcheck n a ω)) :=
    opBound_rfK_mono _ _ (by positivity) (mul_le_mul_of_nonneg_right (by linarith [huU.1]) hτ0.le) hk
  have hKh : OpBound (R.Khat n u ω) (kNorm (R.Kcheck n a ω)) := by
    refine opBound_rfK_mono _ _ (by positivity) ?_ hk
    rw [hth]
    have h1 : a ≤ u * (1 + R.delta n ω) := by
      have := huU.1; nlinarith [mul_le_mul_of_nonneg_left hδl.le hu0.le]
    calc a * R.tauCheck n ω ≤ u * (1 + R.delta n ω) * R.tauCheck n ω :=
          mul_le_mul_of_nonneg_right h1 hτ0.le
      _ = u * ((1 + R.delta n ω) * R.tauCheck n ω) := by ring
  refine ⟨hKh, hKc, ?_⟩
  have e : R.Khat n u ω - R.Kcheck n u ω = (u * R.tauCheck n ω - u * R.tauHat n ω)
      • (R.Kcheck n u ω * (rfB (R.Xa n ω) (u * R.tauHat n ω))⁻¹) :=
    rfK_sub_rfK _ _ (by positivity) (by positivity)
  rw [e]
  refine ((hKc.mul (opBound_rfB_inv _ (by positivity : 0 < u * R.tauHat n ω))).smul _).mono ?_
  have hd : |u * R.tauCheck n ω - u * R.tauHat n ω| * (kNorm (R.Kcheck n a ω)
      * (1 / (u * R.tauHat n ω))) = |R.delta n ω| * kNorm (R.Kcheck n a ω)
        * (R.tauCheck n ω / R.tauHat n ω) := by
    rw [hth, delta, show u * R.tauCheck n ω - u * ((1 + (R.tauHat n ω - R.tauCheck n ω)
      / R.tauCheck n ω) * R.tauCheck n ω) = -(u * (R.tauHat n ω - R.tauCheck n ω)) by
        field_simp; ring]
    rw [abs_neg, abs_mul, abs_of_pos hu0, abs_div, abs_of_pos hτ0]
    field_simp
  rw [hd]
  have hratio : R.tauCheck n ω / R.tauHat n ω ≤ 4 / 3 := by
    rw [div_le_iff₀ hτh, hth]; nlinarith
  have hk0 : 0 ≤ kNorm (R.Kcheck n a ω) := hk.1
  calc |R.delta n ω| * kNorm (R.Kcheck n a ω) * (R.tauCheck n ω / R.tauHat n ω)
      ≤ |R.delta n ω| * kNorm (R.Kcheck n a ω) * (4 / 3) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg (abs_nonneg _) hk0)
    _ = |R.delta n ω| * (4 / 3 * kNorm (R.Kcheck n a ω)) := by ring

end RFArray


section WithKForms

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

omit mΩ in
lemma withK_pivA2 (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).pivA2 ω = (E.sample ω).D ^ 2 * (2 - (E.m : ℝ) / E.T * (E.withK K).sigV2 ω
        - 4 * (1 + ((E.withK K).sample ω).Lhat))
      - 2 * ((E.withK K).sample ω).mse ^ 2 + 4 * (E.sample ω).D * ((E.withK K).sample ω).mse := rfl

omit mΩ in
lemma withK_pivA1 (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).pivA1 ω = (E.sample ω).D ^ 2 * (4 * ((E.m : ℝ) / E.T) * (E.withK K).Qhat ω
        + 4 * ((E.withK K).sample ω).mse)
      + 4 * ((E.withK K).sample ω).mse ^ 2 * (E.sample ω).D
      - 8 * (E.sample ω).D * ((E.withK K).sample ω).mse * ((E.sample ω).D
        - avgO (fun t => ((E.withK K).sample ω).yO t * ((E.withK K).sample ω).fhat t)) := rfl

omit mΩ in
lemma withK_xbar {ι : Type} (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
    (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).xbar Kg ω
      = ⨅ u, ((E.withK (Kg u)).sample ω).mse / (1 + ((E.withK (Kg u)).sample ω).Lhat) := rfl

omit mΩ in
lemma withK_sigHat2 {ι : Type} (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
    (Kg : ι → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) (ω : Ω) :
    (E.withK K).sigHat2 Kg ω
      = (⨆ x : Set.Icc (0 : ℝ) ((E.withK K).xbar Kg ω),
          max 0 ((E.withK K).pivA2 ω * (x : ℝ) ^ 2 + (E.withK K).pivA1 ω * x))
        / ((1 + ((E.withK K).sample ω).Lhat) ^ 2 * (E.sample ω).D ^ 4) := rfl

end WithKForms

namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

lemma awayD_of [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    AwayFromZeroInProb P (fun n ω => ((R.E n).sample ω).D) := by
  obtain ⟨h0, hh0, hfine⟩ := h.fine
  exact (hfine (h0 / 2) (by positivity) (by linarith)).awayD

lemma bigOP_N2_of [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) : BigOP P R.N2 := by
  obtain ⟨h0, hh0, hfine⟩ := h.fine
  exact (hfine (h0 / 2) (by positivity) (by linarith)).N2

/-- `σ̂_{R²}` at the empirical grid and at the checked grid `{u τ̌ : u ∈ 𝒰}` differ by
`o_p(1)`. -/
theorem sigHat_transfer [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    LittleOP P (fun n ω => R.sigHatHat n g.U g.zref ω - R.sigHatCheck n g.U g.zref ω) := by
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hev.exists
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hn.2.2.2
  have : Nonempty g.U := ⟨⟨g.zref, g.hzref⟩⟩
  have hδ : LittleOP P (fun n ω => |R.delta n ω|) := (littleOP_delta h).abs'
  have S3 : ∀ u : g.U, RFStep3 P R.E (fun n => R.Khat n u) (fun n => R.Kcheck n u)
      (fun n ω => |R.delta n ω|) := fun u => step3_U h u.2
  have Sz := step3_U h g.hzref
  obtain ⟨cD, hcD, hDc⟩ := awayD_of h
  have hDB : BigOP P (fun n ω => ((R.E n).sample ω).D) :=
    h.yO2.congr' fun n ω => sample_D_eq _ _
  have hmT : BigOP P (fun n (_ : Ω) => ((R.E n).m : ℝ) / (R.E n).T) :=
    BigOP.of_abs_le_off_ev (Bad := fun _ => ∅) (BigOP.const' C) (by simp) (by
      filter_upwards [hev] with n hn ω _
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), abs_of_nonneg hC]
      exact hn.2.2.2)
  have bmseh := bigOP_of_lip Sz.bmse Sz.dmse hδ
  have bLh := bigOP_of_lip Sz.bL Sz.dL hδ
  have bVh := bigOP_of_lip Sz.bV Sz.dV hδ
  have bQh := bigOP_of_lip Sz.bQ Sz.dQ hδ
  have byfh := bigOP_of_lip Sz.byf Sz.dyf hδ
  have dA2 : LipOP P (fun n ω => (R.Ehat n g.zref).pivA2 ω - (R.Echeck n g.zref).pivA2 ω)
      (fun n ω => |R.delta n ω|) :=
    (((Sz.dV.mul_bigOP (((hDB.mul' hDB).mul' hmT).mul' (BigOP.const' (-1)))).add
      (Sz.dL.mul_bigOP ((BigOP.const' (-4)).mul' (hDB.mul' hDB)))).add
      (Sz.dmse.mul_bigOP (((BigOP.const' (-2)).mul' (bmseh.add' Sz.bmse)).add'
        ((BigOP.const' 4).mul' hDB)))).of_eq fun n ω => by
      simp only [Ehat, Echeck]; rw [withK_pivA2, withK_pivA2]; ring
  have dA1 : LipOP P (fun n ω => (R.Ehat n g.zref).pivA1 ω - (R.Echeck n g.zref).pivA1 ω)
      (fun n ω => |R.delta n ω|) :=
    (((Sz.dQ.mul_bigOP (((BigOP.const' 4).mul' (hDB.mul' hDB)).mul' hmT)).add
      (Sz.dmse.mul_bigOP ((((BigOP.const' 4).mul' (hDB.mul' hDB)).add'
        (((BigOP.const' 4).mul' hDB).mul' (bmseh.add' Sz.bmse))).add'
        (((BigOP.const' (-8)).mul' hDB).mul' (hDB.add' (byfh.mul' (BigOP.const' (-1)))))))).add
      (Sz.dyf.mul_bigOP (((BigOP.const' 8).mul' hDB).mul' Sz.bmse))).of_eq fun n ω => by
      simp only [Ehat, Echeck]; rw [withK_pivA1, withK_pivA1]; ring
  have bA2c : BigOP P (fun n ω => (R.Echeck n g.zref).pivA2 ω) :=
    (bigOP_pivA2_form hDB hmT Sz.bV Sz.bL Sz.bmse).congr' fun n ω => withK_pivA2 _ _ _
  have bA2h : BigOP P (fun n ω => (R.Ehat n g.zref).pivA2 ω) :=
    (bigOP_pivA2_form hDB hmT bVh bLh bmseh).congr' fun n ω => withK_pivA2 _ _ _
  have bA1c : BigOP P (fun n ω => (R.Echeck n g.zref).pivA1 ω) :=
    (bigOP_pivA1_form hDB hmT Sz.bQ Sz.bmse Sz.byf).congr' fun n ω => withK_pivA1 _ _ _
  have bA1h : BigOP P (fun n ω => (R.Ehat n g.zref).pivA1 ω) :=
    (bigOP_pivA1_form hDB hmT bQh bmseh byfh).congr' fun n ω => withK_pivA1 _ _ _
  have dx : LipOP P (fun n ω =>
      (R.Ehat n g.zref).xbar (fun u : g.U => R.Khat n u) ω
        - (R.Echeck n g.zref).xbar (fun u : g.U => R.Kcheck n u) ω)
      (fun n ω => |R.delta n ω|) := by
    refine (LipOP.finset_sum Finset.univ fun u _ => (S3 u).dmse.abs'.add
      ((S3 u).dL.abs'.bigOP_mul (S3 u).bmse.abs)).of_le (Bad' := fun _ => ∅) (by simp)
      (Eventually.of_forall fun n ω _ => ?_)
    simp only [Ehat, Echeck]
    rw [withK_xbar, withK_xbar]
    refine (abs_ciInf_sub_ciInf_le _ _).trans (le_trans (Finset.sum_le_sum fun u _ =>
      abs_div_one_add_sub_le (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)) (le_abs_self _))
  have bxc : BigOP P (fun n ω => (R.Echeck n g.zref).xbar (fun u : g.U => R.Kcheck n u) ω) := by
    refine Sz.bmse.of_abs_le' fun n ω => ?_
    have h0 := (R.Echeck n g.zref).xbar_nonneg (fun u : g.U => R.Kcheck n u) ω
    rw [abs_of_nonneg h0]
    simp only [Echeck]
    rw [withK_xbar]
    refine (ciInf_le (Finite.bddBelow_range _) ⟨g.zref, g.hzref⟩).trans ?_
    have hm0 : 0 ≤ (((R.E n).withK (R.Kcheck n g.zref)).sample ω).mse :=
      ((R.E n).withK (R.Kcheck n g.zref)).mse_nonneg ω
    have hL0 := (((R.E n).withK (R.Kcheck n g.zref)).sample ω).Lhat_nonneg
    rw [abs_of_nonneg hm0]
    exact div_le_self hm0 (by linarith)
  have bxh := bigOP_of_lip bxc dx hδ
  have bSc : BigOP P (fun n ω =>
      ⨆ y : Set.Icc (0 : ℝ) ((R.Echeck n g.zref).xbar (fun u : g.U => R.Kcheck n u) ω),
        max 0 ((R.Echeck n g.zref).pivA2 ω * (y : ℝ) ^ 2 + (R.Echeck n g.zref).pivA1 ω * y)) := by
    refine ((bA2c.abs.mul' (bxc.mul' bxc)).add' (bA1c.abs.mul' bxc)).of_abs_le' fun n ω => ?_
    have h0 := (R.Echeck n g.zref).xbar_nonneg (fun u : g.U => R.Kcheck n u) ω
    rw [abs_of_nonneg (Real.iSup_nonneg fun _ => le_max_left _ _)]
    refine (iSup_poly_le_bound h0).trans (le_trans (le_of_eq (by ring)) (le_abs_self _))
  have dS2 : LipOP P (fun n ω =>
      (R.Ehat n g.zref).sigHat2 (fun u : g.U => R.Khat n u) ω
        - (R.Echeck n g.zref).sigHat2 (fun u : g.U => R.Kcheck n u) ω)
      (fun n ω => |R.delta n ω|) := by
    refine ((((dA2.abs'.mul_bigOP ((bxh.mul' bxh).add' (bxc.mul' bxc))).add
      (dA1.abs'.mul_bigOP (bxh.add' bxc))).add
      (dx.abs'.mul_bigOP (((((BigOP.const' 2).mul' bxh).mul' bA2c.abs).add' bA1c.abs).add'
        ((((BigOP.const' 2).mul' bxc).mul' bA2h.abs).add' bA1h.abs)))).const_mul
        (1 / cD ^ 4) |>.add (((Sz.dL.abs'.mul_bigOP (((BigOP.const' 2).add' bLh).add' Sz.bL)).bigOP_mul
          bSc).const_mul (1 / cD ^ 4))).of_le
      (Bad' := fun n => {ω | ((R.E n).sample ω).D < cD}) hDc
      (Eventually.of_forall fun n ω hω => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hω
    simp only [Ehat, Echeck]
    rw [withK_sigHat2, withK_sigHat2]
    refine (abs_sigHat2_sub_le (((R.E n).withK (R.Khat n g.zref)).xbar_nonneg _ ω)
      (((R.E n).withK (R.Kcheck n g.zref)).xbar_nonneg _ ω)
      (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _) hcD hω).trans
      (le_trans (le_of_eq ?_) (le_abs_self _))
    ring
  exact LittleOP.sqrt_sub (dS2.littleOP_one hδ)

end RFArray


lemma rfd_T_diff_bound {N1h N1c mHh mHc N2 b D Lh Lc cD cs2 : ℝ} (hcD : 0 < cD) (hD : cD ≤ D)
    (hcs : 0 < cs2) (hb : cs2 ≤ b) (hLh : 0 ≤ Lh) (hLc : 0 ≤ Lc) :
    |(N1h - mHh * N2 / b) / (D * (1 + Lh)) - (N1c - mHc * N2 / b) / (D * (1 + Lc))|
      ≤ 1 / cD * (|N1h - N1c| + |mHh - mHc| * |N2| / cs2
        + (|N1c| + |mHc| * |N2| / cs2) * |Lh - Lc|) := by
  have hD0 : 0 < D := hcD.trans_le hD
  have hb0 : 0 < b := hcs.trans_le hb
  set Uh := N1h - mHh * N2 / b
  set Uc := N1c - mHc * N2 / b
  have e : Uh / (D * (1 + Lh)) - Uc / (D * (1 + Lc))
      = ((Uh - Uc) / (1 + Lh) + Uc * ((Lc - Lh) / ((1 + Lh) * (1 + Lc)))) / D := by
    field_simp; ring
  have hUhc : |Uh - Uc| ≤ |N1h - N1c| + |mHh - mHc| * |N2| / cs2 := by
    have e2 : Uh - Uc = (N1h - N1c) - (mHh - mHc) * N2 / b := by simp only [Uh, Uc]; ring
    rw [e2]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_mul, abs_of_pos hb0]
    exact div_le_div_of_nonneg_left (by positivity) hcs hb
  have hUc : |Uc| ≤ |N1c| + |mHc| * |N2| / cs2 := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_mul, abs_of_pos hb0]
    exact div_le_div_of_nonneg_left (by positivity) hcs hb
  have h1L : 1 ≤ 1 + Lh := by linarith
  have h1L' : 1 ≤ (1 + Lh) * (1 + Lc) := by nlinarith
  rw [e, abs_div, abs_of_pos hD0]
  have hnum : |(Uh - Uc) / (1 + Lh) + Uc * ((Lc - Lh) / ((1 + Lh) * (1 + Lc)))|
      ≤ |N1h - N1c| + |mHh - mHc| * |N2| / cs2 + (|N1c| + |mHc| * |N2| / cs2) * |Lh - Lc| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + Lh)]
      exact (div_le_self (abs_nonneg _) h1L).trans hUhc
    · rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (1 + Lh) * (1 + Lc)),
        abs_sub_comm Lc Lh]
      exact mul_le_mul hUc (div_le_self (abs_nonneg _) h1L') (by positivity)
        ((abs_nonneg _).trans hUc)
  calc |(Uh - Uc) / (1 + Lh) + Uc * ((Lc - Lh) / ((1 + Lh) * (1 + Lc)))| / D
      ≤ (|N1h - N1c| + |mHh - mHc| * |N2| / cs2 + (|N1c| + |mHc| * |N2| / cs2) * |Lh - Lc|)
        / cD := div_le_div₀ (by positivity) hnum hcD hD
    _ = _ := by ring

/-- `√m(R̃² − R̂²_LB) = 𝖳 + √m 𝓑̂/(MSE(0)(1 + 𝓛̂)) ≥ 𝖳` (Step 4 of the proof of Theorem G.5),
for `D > 0` and `σ² > 0`. -/
lemma rfd_stat_ge_T {mse B L Dv a s2 sm : ℝ} (hD : 0 < Dv) (ha : 0 ≤ a) (hs : 0 < s2)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hsm : 0 ≤ sm) :
    (sm * (mse - (B + s2 * (1 + L))) - (B + s2 * (1 + L)) * (sm * (Dv - (a + s2))) / (a + s2))
        / (Dv * (1 + L))
      ≤ sm * (1 - s2 / (a + s2) - (1 - mse / Dv + L) / (1 + L)) := by
  have hb : 0 < a + s2 := by linarith
  have h1 : 0 < 1 + L := by linarith
  have e : sm * (1 - s2 / (a + s2) - (1 - mse / Dv + L) / (1 + L))
      - (sm * (mse - (B + s2 * (1 + L))) - (B + s2 * (1 + L)) * (sm * (Dv - (a + s2))) / (a + s2))
        / (Dv * (1 + L)) = sm * B / ((a + s2) * (1 + L)) := by
    field_simp; ring
  have : 0 ≤ sm * B / ((a + s2) * (1 + L)) := by positivity
  linarith

/-- `σ̂_{R²}` decreases when the grid grows (`x̄` over more points is smaller). -/
lemma rfd_sigHat_mono {Ω : Type} (E : Experiment Ω) (K : Ω → Matrix (Fin E.m) (Fin E.T) ℝ)
    (Kg : ℝ → Ω → Matrix (Fin E.m) (Fin E.T) ℝ) {U V : Finset ℝ} (hU : U.Nonempty)
    (hUV : U ⊆ V) (ω : Ω) :
    (E.withK K).sigHat (fun u : V => Kg u) ω ≤ (E.withK K).sigHat (fun u : U => Kg u) ω := by
  have : Nonempty U := hU.to_subtype
  have : Nonempty V := (hU.mono hUV).to_subtype
  have hxle : (E.withK K).xbar (fun u : V => Kg u) ω ≤ (E.withK K).xbar (fun u : U => Kg u) ω := by
    rw [withK_xbar, withK_xbar]
    exact le_ciInf fun u => ciInf_le (Finite.bddBelow_range _) (⟨u.1, hUV u.2⟩ : V)
  have h0 := (E.withK K).xbar_nonneg (fun u : V => Kg u) ω
  unfold Experiment.sigHat
  refine Real.sqrt_le_sqrt ?_
  rw [withK_sigHat2, withK_sigHat2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  set A2 := (E.withK K).pivA2 ω
  set A1 := (E.withK K).pivA1 ω
  set xU := (E.withK K).xbar (fun u : U => Kg u) ω
  have hb : BddAbove (Set.range fun y : Set.Icc (0 : ℝ) xU => max 0 (A2 * (y : ℝ) ^ 2 + A1 * y)) := by
    refine ⟨|A2| * xU ^ 2 + |A1| * xU, ?_⟩
    rintro _ ⟨⟨y, hy0, hy1⟩, rfl⟩
    have hxU0 : 0 ≤ xU := (E.withK K).xbar_nonneg (fun u : U => Kg u) ω
    refine max_le (add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) hxU0)) ?_
    have h1 : A2 * y ^ 2 ≤ |A2| * xU ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self A2) (sq_nonneg y)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy1 2) (abs_nonneg _))
    have h2 : A1 * y ≤ |A1| * xU :=
      (mul_le_mul_of_nonneg_right (le_abs_self A1) hy0).trans
        (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
    linarith
  refine Real.iSup_le (fun y => ?_) (Real.iSup_nonneg fun _ => le_max_left _ _)
  exact le_ciSup hb ⟨y.1, y.2.1, y.2.2.trans hxle⟩


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

/-- The centered statistic `𝖳` at the empirical reporting penalty `z_ref τ̂`. -/
noncomputable def That (R : RFArray Ω) (n : ℕ) (zref : ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt ((R.E n).m : ℝ) * (((R.Ehat n zref).sample ω).mse
      - (R.Ehat n zref).mseHat (R.sig2 n) ω)
    - (R.Ehat n zref).mseHat (R.sig2 n) ω * R.N2 n ω / (R.E n).mse0 (R.sig2 n) ω)
    / (((R.E n).sample ω).D * (1 + ((R.Ehat n zref).sample ω).Lhat))

lemma bigOP_sig2 (h : RFArrayConditions P R) [IsProbabilityMeasure P] :
    BigOP P (fun n (_ : Ω) => R.sig2 n) := by
  obtain ⟨cs, Cs, hcs, hσ⟩ := h.σ_bounds
  refine BigOP.of_abs_le' (BigOP.const' (Cs ^ 2)) fun n ω => ?_
  have h1 := hσ n
  rw [sig2, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hcs.le.trans h1.1) h1.2 2

/-- `𝖳̂ − 𝖳̌ = o_p(1)`. -/
theorem T_transfer [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    LittleOP P (fun n ω => R.That n g.zref ω - R.Tcheck n g.zref ω) := by
  obtain ⟨cs, Cs, hcs, hσ⟩ := h.array.σ_bounds
  obtain ⟨cD, hcD, hDc⟩ := awayD_of h
  have hδ : LittleOP P (fun n ω => |R.delta n ω|) := (littleOP_delta h).abs'
  have Sz := step3_U h g.hzref
  have hσ2 := bigOP_sig2 h.array
  have hN2 := bigOP_N2_of h
  obtain ⟨h0, hh0, hfine⟩ := h.fine
  have hN1c : BigOP P (fun n ω => R.N1check n g.zref ω) :=
    (hfine (h0 / 2) (by positivity) (by linarith)).N1 g.zref (Finset.mem_union_left _ g.hzref)
  have hdN1 := N1_transfer h
  have hdL := Sz.dL.littleOP_one hδ
  have hdmH : LittleOP P (fun n ω => (R.Ehat n g.zref).mseHat (R.sig2 n) ω
      - (R.Echeck n g.zref).mseHat (R.sig2 n) ω) :=
    ((Sz.dB.littleOP_one hδ).add' (hdL.Bmul hσ2)).congr' fun n ω => by
      simp only [Experiment.mseHat, Ehat, Echeck]; ring
  have hmHc : BigOP P (fun n ω => (R.Echeck n g.zref).mseHat (R.sig2 n) ω) :=
    (Sz.bB.add' (hσ2.mul' ((BigOP.const' 1).add' Sz.bL))).congr' fun n ω => by
      simp only [Experiment.mseHat, Echeck]
  have hcs2 : 0 < cs ^ 2 := by positivity
  refine LittleOP.of_abs_le_off_ev (Bad := fun n => {ω | ((R.E n).sample ω).D < cD})
    (((hdN1.abs'.add' (hdmH.abs'.mulB (hN2.abs.mul' (BigOP.const' (1 / cs ^ 2))))).add'
      (hdL.abs'.Bmul ((hN1c.abs.add' (hmHc.abs.mul' (hN2.abs.mul'
        (BigOP.const' (1 / cs ^ 2)))))))).const_mul (1 / cD)) hDc
    (Eventually.of_forall fun n ω hω => ?_)
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  have hb : cs ^ 2 ≤ (R.E n).mse0 (R.sig2 n) ω := by
    have ha : 0 ≤ ((R.E n).sample ω).a := Experiment.avgO_sq_nonneg _
    have h1 := hσ n
    have : cs ^ 2 ≤ R.sig2 n := pow_le_pow_left₀ hcs.le h1.1 2
    simp only [Experiment.mse0]; linarith
  have hbound := rfd_T_diff_bound (N1h := Real.sqrt ((R.E n).m : ℝ)
      * (((R.Ehat n g.zref).sample ω).mse - (R.Ehat n g.zref).mseHat (R.sig2 n) ω))
    (N1c := R.N1check n g.zref ω) (mHh := (R.Ehat n g.zref).mseHat (R.sig2 n) ω)
    (mHc := (R.Echeck n g.zref).mseHat (R.sig2 n) ω) (N2 := R.N2 n ω)
    (Lh := ((R.Ehat n g.zref).sample ω).Lhat) (Lc := ((R.Echeck n g.zref).sample ω).Lhat)
    hcD hω hcs2 hb (Sample.Lhat_nonneg _) (Sample.Lhat_nonneg _)
  refine hbound.trans (le_trans (le_of_eq ?_) (le_abs_self _))
  have e1 : ((R.Echeck n g.zref).sample ω).Lhat = (((R.E n).withK (R.Kcheck n g.zref)).sample ω).Lhat := rfl
  have e2 : ((R.Ehat n g.zref).sample ω).Lhat = (((R.E n).withK (R.Khat n g.zref)).sample ω).Lhat := rfl
  rw [e1, e2]
  ring

end RFArray


namespace RFArray

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {R : RFArray Ω} {g : RFGrid}

theorem lem_penalty_rf_proof [IsProbabilityMeasure P] (h : PenaltyRFHyp P R g) :
    RFConfidenceBound P R g := by
  obtain ⟨cs, Cs, hcs, hσ⟩ := h.array.σ_bounds
  obtain ⟨c, C, hc, hev⟩ := ev_dims h.array
  obtain ⟨cD, hcD, hDc⟩ := awayD_of h
  obtain ⟨h0, hh0, hfine⟩ := h.fine
  set V := g.fine (h0 / 2) with hV
  have GF := hfine (h0 / 2) (by positivity) (by linarith)
  obtain ⟨c0, hc0, hshift⟩ := GF.shifted
  have hT := T_transfer h
  have hS := sigHat_transfer h
  have hUne : g.U.Nonempty := ⟨g.zref, g.hzref⟩
  have hUV : g.U ⊆ V := Finset.subset_union_left
  have hlim : ∀ α : ℝ, α ≤ 0 → limsup (fun n => P {ω |
      R.statHat n g.zref ω < α * R.sigHatHat n g.U g.zref ω}) atTop
        ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) α) := by
    intro α hα
    have key : ∀ η : ℝ, 0 < η → limsup (fun n => P {ω |
        R.statHat n g.zref ω < α * R.sigHatHat n g.U g.zref ω}) atTop
          ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + (1 + |α|) * η / c0)) := by
      intro η hη
      have hsub : ∀ n, P {ω | R.statHat n g.zref ω < α * R.sigHatHat n g.U g.zref ω}
          ≤ P {ω | R.Tcheck n g.zref ω < α * R.sigHatCheck n V g.zref ω + (1 + |α|) * η}
            + (P {ω | ((R.E n).sample ω).D < cD}
              + (P {ω | η ≤ |R.That n g.zref ω - R.Tcheck n g.zref ω|}
                + P {ω | η ≤ |R.sigHatHat n g.U g.zref ω - R.sigHatCheck n g.U g.zref ω|})) := by
        intro n
        refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))))
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2, h3, h4⟩ := hcon
        have hD0 : 0 < ((R.E n).sample ω).D := hcD.trans_le h2
        have hs2 : 0 < R.sig2 n := by
          have := (hσ n).1; simp only [sig2]; nlinarith
        have hge : R.That n g.zref ω ≤ R.statHat n g.zref ω := by
          have := rfd_stat_ge_T (mse := ((R.Ehat n g.zref).sample ω).mse)
            (B := ((R.Ehat n g.zref).sample ω).Bhat) (L := ((R.Ehat n g.zref).sample ω).Lhat)
            (a := ((R.E n).sample ω).a) (sm := Real.sqrt ((R.E n).m : ℝ)) hD0
            (Experiment.avgO_sq_nonneg _) hs2 (Sample.Lhat_nonneg _)
            (Experiment.avgO_sq_nonneg _) (Real.sqrt_nonneg _)
          have eD : ((R.Ehat n g.zref).sample ω).D = ((R.E n).sample ω).D := rfl
          simpa [That, statHat, N2, Experiment.mseHat, Experiment.mse0, Experiment.Rtilde2,
            Sample.RLB, Sample.R2, eD] using this
        have hmono : R.sigHatCheck n V g.zref ω ≤ R.sigHatCheck n g.U g.zref ω :=
          rfd_sigHat_mono _ _ _ hUne hUV ω
        have a1 : R.Tcheck n g.zref ω < R.That n g.zref ω + η := by
          have := (abs_lt.1 h3).1; linarith
        have a2 : α * R.sigHatHat n g.U g.zref ω ≤ α * R.sigHatCheck n g.U g.zref ω + |α| * η := by
          have h5 : R.sigHatCheck n g.U g.zref ω - η < R.sigHatHat n g.U g.zref ω := by
            have := (abs_lt.1 h4).1; linarith
          have h6 := mul_le_mul_of_nonpos_left h5.le hα
          rw [abs_of_nonpos hα]; linarith
        have a3 : α * R.sigHatCheck n g.U g.zref ω ≤ α * R.sigHatCheck n V g.zref ω :=
          mul_le_mul_of_nonpos_left hmono hα
        have : (1 + |α|) * η = η + |α| * η := by ring
        linarith
      have hz : Tendsto (fun n => P {ω | ((R.E n).sample ω).D < cD}
          + (P {ω | η ≤ |R.That n g.zref ω - R.Tcheck n g.zref ω|}
            + P {ω | η ≤ |R.sigHatHat n g.U g.zref ω - R.sigHatCheck n g.U g.zref ω|}))
          atTop (𝓝 0) := by
        simpa using hDc.add ((hT η hη).add (hS η hη))
      calc limsup (fun n => P {ω | R.statHat n g.zref ω < α * R.sigHatHat n g.U g.zref ω}) atTop
          ≤ limsup (fun n => P {ω | R.Tcheck n g.zref ω
              < α * R.sigHatCheck n V g.zref ω + (1 + |α|) * η}
            + (P {ω | ((R.E n).sample ω).D < cD}
              + (P {ω | η ≤ |R.That n g.zref ω - R.Tcheck n g.zref ω|}
                + P {ω | η ≤ |R.sigHatHat n g.U g.zref ω - R.sigHatCheck n g.U g.zref ω|})))
              atTop := limsup_le_limsup (Eventually.of_forall hsub)
        _ ≤ limsup (fun n => P {ω | R.Tcheck n g.zref ω
              < α * R.sigHatCheck n V g.zref ω + (1 + |α|) * η}) atTop
            + limsup (fun n => P {ω | ((R.E n).sample ω).D < cD}
              + (P {ω | η ≤ |R.That n g.zref ω - R.Tcheck n g.zref ω|}
                + P {ω | η ≤ |R.sigHatHat n g.U g.zref ω - R.sigHatCheck n g.U g.zref ω|}))
              atTop := ENNReal.limsup_add_le _ _
        _ = limsup (fun n => P {ω | R.Tcheck n g.zref ω
              < α * R.sigHatCheck n V g.zref ω + (1 + |α|) * η}) atTop := by
            rw [hz.limsup_eq, add_zero]
        _ ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (α + (1 + |α|) * η / c0)) :=
            hshift α ((1 + |α|) * η) hα (by positivity)
    have hg : Tendsto (fun η : ℝ => α + (1 + |α|) * η / c0) (𝓝[>] 0) (𝓝[Set.Ici α] α) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous (fun η : ℝ => α + (1 + |α|) * η / c0) := by fun_prop
        have h1 : Tendsto (fun η : ℝ => α + (1 + |α|) * η / c0) (𝓝[>] (0 : ℝ))
            (𝓝 (α + (1 + |α|) * 0 / c0)) := (this.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with η hη
        simp only [Set.mem_Ici]
        have : 0 ≤ (1 + |α|) * η / c0 := by
          have := le_of_lt (Set.mem_Ioi.1 hη); positivity
        linarith
    have hcdf := ((cdf (gaussianReal 0 1)).right_continuous α).tendsto.comp hg
    have hlim' := ENNReal.tendsto_ofReal hcdf
    refine ge_of_tendsto hlim' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact key η hη
  refine ⟨hlim, ?_⟩
  intro γ zq hγ hγ2 hzq
  have hz0 : 0 ≤ zq := by
    by_contra hneg
    have := gaussian_cdf_lt_half (not_le.1 hneg)
    linarith
  have hneg : cdf (gaussianReal 0 1) (-zq) = γ := by rw [gaussian_cdf_neg, hzq]; ring
  have hbad := hlim (-zq) (by linarith)
  rw [hneg] at hbad
  have hle : ∀ᶠ n in atTop, 1 - P {ω | R.statHat n g.zref ω < -zq * R.sigHatHat n g.U g.zref ω}
      ≤ P {ω | ((R.Ehat n g.zref).sample ω).RLB
          - zq * R.sigHatHat n g.U g.zref ω / Real.sqrt ((R.E n).m : ℝ)
          ≤ (R.E n).Rtilde2 (R.sig2 n) ω} := by
    filter_upwards [hev] with n hn
    rw [tsub_le_iff_right]
    set G := {ω | ((R.Ehat n g.zref).sample ω).RLB
        - zq * R.sigHatHat n g.U g.zref ω / Real.sqrt ((R.E n).m : ℝ)
        ≤ (R.E n).Rtilde2 (R.sig2 n) ω}
    calc (1 : ENNReal) = P (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P G + P Gᶜ := measure_union_le _ _
      _ ≤ _ := by
        refine add_le_add le_rfl (measure_mono fun ω hω => ?_)
        simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hsq : 0 < Real.sqrt ((R.E n).m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn.2.1)
        have h1 : (R.E n).Rtilde2 (R.sig2 n) ω - ((R.Ehat n g.zref).sample ω).RLB
            < -(zq * R.sigHatHat n g.U g.zref ω / Real.sqrt ((R.E n).m : ℝ)) := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 hsq
        have h3 : Real.sqrt ((R.E n).m : ℝ) * -(zq * R.sigHatHat n g.U g.zref ω
            / Real.sqrt ((R.E n).m : ℝ)) = -zq * R.sigHatHat n g.U g.zref ω := by field_simp
        rw [h3] at h2
        exact h2
  calc ENNReal.ofReal (1 - γ) = 1 - ENNReal.ofReal γ := by
        rw [ENNReal.ofReal_sub _ hγ.le, ENNReal.ofReal_one]
    _ ≤ 1 - limsup (fun n => P {ω |
        R.statHat n g.zref ω < -zq * R.sigHatHat n g.U g.zref ω}) atTop := tsub_le_tsub_left hbad 1
    _ = liminf (fun n => 1 - P {ω |
        R.statHat n g.zref ω < -zq * R.sigHatHat n g.U g.zref ω}) atTop :=
        (ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top).symm
    _ ≤ _ := liminf_le_liminf hle

end RFArray


/-- Lemma G.4 with the facts `RFGridFacts` as a hypothesis; used by `paper_lem_penalty_rf`
(`RFFeedbackClt`). Under the hypotheses `PenaltyRFHyp` (with Assumption 10 on the fine checked
grids entering through the facts `RFGridFacts` of the proof of Theorem G.5), the conclusion of
Theorem G.5 holds with the empirical grid `{u τ̂ : u ∈ 𝒰}` and the reporting penalty `z_ref τ̂`
(`RFConfidenceBound`). Step 1 (conditional concentration of `τ̂`) uses the Gaussian Poincaré
inequality `Gauss.gaussian_poincare`. -/
theorem lem_penalty_rf_of_gridFacts {P : Measure Ω} [IsProbabilityMeasure P] {R : RFArray Ω}
    {g : RFGrid} (h : PenaltyRFHyp P R g) : RFConfidenceBound P R g :=
  RFArray.lem_penalty_rf_proof h

end LimitsToLearning
