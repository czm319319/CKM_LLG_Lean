import LimitsToLearning.Assumed
import LimitsToLearning.Setup
import LimitsToLearning.ConditionalLaw

/-!
# Proposition L.1: the bound as a statement about the predictor history

Proves Proposition L.1 (Appendix L): part (i) for `tanh` features
(`paper_prop_history_i_tanh`) and for ReLU features (`paper_prop_history_i_relu`), parts (ii)
and (iii) (`paper_prop_history_ii`, `paper_prop_history_iii`), and parts (iv) and (v)
(`paper_prop_history_iv`, `paper_prop_history_v`), which take the named input
`Assumed.Hornik1991Thm1L2` (Hornik (1991), Theorem 1).

Two probability levels are kept apart: the data `(X_t, y_{t+1})` live on `(Ω, μ)`; the random
feature weights live on `(Ξ, ν)` and are held fixed when histories and population risks are
evaluated; in (v) the sample statistics live on `(Λ, Q)`.

Conventions: `Y t` is `y_{t+1}`; the window `win D t l` is `x_t^{(ℓ)}` flattened by
`finProdFinEquiv` (a fixed permutation of the paper's coordinates, harmless because the standard
Gaussian law is permutation invariant); `Fin q → ℝ` carries the sup norm.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace LimitsToLearning.History

/-- `ℝ^q` as a product space. -/
abbrev V (q : ℕ) := Fin q → ℝ

/-- `q_ℓ = d(ℓ+1)`, the dimension of the window with `ℓ` lags. -/
def q (d l : ℕ) : ℕ := d * (l + 1)

/-- The data `(X_t, y_{t+1})_{t ∈ ℤ}`: `X t = X_t ∈ ℝ^d`, `Y t = y_{t+1}`. -/
structure Data (Ω : Type) (d : ℕ) where
  X : ℤ → Ω → V d
  Y : ℤ → Ω → ℝ

variable {Ω Ξ Λ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
  {d : ℕ}

/-- The path of the data seen from time `t`: `s ↦ (X_{t+s}, y_{t+s+1})`. -/
def path (D : Data Ω d) (t : ℤ) (ω : Ω) (s : ℤ) : V d × ℝ :=
  (D.X (t + s) ω, D.Y (t + s) ω)

/-- The setup of Appendix L: measurable data, `E‖X_t‖² < ∞` (coordinatewise, equivalent in
finite dimension), `E[y_{t+1}²] < ∞`, and strict stationarity of `(X_t, y_{t+1})_{t ∈ ℤ}`
(equal laws of all shifted paths). The condition `E[y_{t+1}²] > 0` of the setup is a separate
hypothesis of the results that use it. -/
structure Hyp (μ : Measure Ω) (D : Data Ω d) : Prop where
  Xm : ∀ t, Measurable (D.X t)
  Ym : ∀ t, Measurable (D.Y t)
  X2 : ∀ t i, MemLp (fun ω => D.X t ω i) 2 μ
  Y2 : ∀ t, MemLp (D.Y t) 2 μ
  stat : ∀ s t, IdentDistrib (path D s) (path D t) μ μ

/-- The window `x_t^{(ℓ)} = (X_t', …, X_{t-ℓ}')'`, coordinate `(i, k) ↦ X_{t-k, i}`. -/
def win (D : Data Ω d) (t : ℤ) (l : ℕ) (ω : Ω) : V (q d l) :=
  fun i =>
    let p : Fin d × Fin (l + 1) := finProdFinEquiv.symm i
    D.X (t - (p.2.val : ℤ)) ω p.1

/-- The history `σ(Z_s : s ≤ t)` of a process `Z`. -/
abbrev hist {A : Type} [MeasurableSpace A] (Z : ℤ → Ω → A) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ (s : ℤ) (_ : s ≤ t), MeasurableSpace.comap (Z s) inferInstance

/-- `𝓕_t = σ(X_τ : τ ≤ t)`, the history from the infinite past. -/
abbrev F (D : Data Ω d) (t : ℤ) : MeasurableSpace Ω := hist D.X t

/-- `σ(x_t^{(ℓ)})`. -/
abbrev G (D : Data Ω d) (t : ℤ) (l : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (win D t l) inferInstance

/-- `f_t = E[y_{t+1} | 𝓕_t]`. -/
def f (μ : Measure Ω) (D : Data Ω d) (t : ℤ) : Ω → ℝ := μ[D.Y t | F D t]

/-- `f_t^{(ℓ)} = E[y_{t+1} | x_t^{(ℓ)}]`. -/
def fl (μ : Measure Ω) (D : Data Ω d) (t : ℤ) (l : ℕ) : Ω → ℝ := μ[D.Y t | G D t l]

/-- Population squared loss `E[(u − v)²]`. -/
def loss (μ : Measure Ω) (u v : Ω → ℝ) : ℝ := ∫ ω, (u ω - v ω) ^ 2 ∂μ

/-- The denominator `E[y_{t+1}²]`. -/
def den (μ : Measure Ω) (D : Data Ω d) (t : ℤ) : ℝ := ∫ ω, D.Y t ω ^ 2 ∂μ

/-- `R_*² = E[f_t²] / E[y_{t+1}²]`. -/
def starR (μ : Measure Ω) (D : Data Ω d) (t : ℤ) : ℝ := (∫ ω, f μ D t ω ^ 2 ∂μ) / den μ D t

/-- `R²(h) = 1 − E[(y_{t+1} − h_t)²] / E[y_{t+1}²]` at time `t`. -/
def score (μ : Measure Ω) (D : Data Ω d) (t : ℤ) (h : Ω → ℝ) : ℝ :=
  1 - loss μ (D.Y t) h / den μ D t

/-- `e_ℓ = E[(f_t − f_t^{(ℓ)})²]` at time `t`. -/
def err (μ : Measure Ω) (D : Data Ω d) (t : ℤ) (l : ℕ) : ℝ := loss μ (f μ D t) (fl μ D t l)

/-- The standard Gaussian law `N(0, I_k)` on `ℝ^k` (product of standard normals). -/
def N (k : ℕ) : Measure (V k) := Measure.pi (fun _ => gaussianReal 0 1)

/-- `Z_j`, `j ∈ κ`, are i.i.d. `N(0, I_k)` under `ν`. -/
def IID (ν : Measure Ξ) {κ : Type} {k : ℕ} (Z : κ → Ξ → V k) : Prop :=
  (∀ j, Measurable (Z j)) ∧ iIndepFun Z ν ∧ ∀ j, ν.map (Z j) = N k

/-- Part (i) weights: for each lag order `ℓ`, the `P` columns of `W_ℓ ∈ ℝ^{q_ℓ × P}`
(no intercept, eq. (52)). -/
abbrev Wts (Ξ : Type) (d P : ℕ) := (l : ℕ) → Fin P → Ξ → V (q d l)

/-- Parts (iv)–(v) weights: for each lag order `ℓ`, the sequence `w_1^{(ℓ)}, w_2^{(ℓ)}, …` in
`ℝ^{q_ℓ+1}` (coordinate `0` multiplies the intercept `1`). Index `k` here is `k+1` in the paper. -/
abbrev Bank (Ξ : Type) (d : ℕ) := (l : ℕ) → ℕ → Ξ → V (q d l + 1)

/-- `ReLU(z) = max(z, 0)`. -/
def relu (z : ℝ) : ℝ := max z 0

/-- `g ∈ {tanh, ReLU}`. -/
def Valid (g : ℝ → ℝ) : Prop := g = Real.tanh ∨ g = relu

/-- The random features `S_τ^{(ℓ)} = g(W_ℓ' x_τ^{(ℓ)})` (columns `w`) recover the history:
`σ(S_τ^{(ℓ)} : τ ≤ t) = 𝓕_t` for every `t`. -/
def recovers (D : Data Ω d) (g : ℝ → ℝ) {P l : ℕ} (w : Fin P → V (q d l)) : Prop :=
  ∀ t, hist (fun s ω i => g (dotProduct (w i) (win D s l ω))) t = F D t

/-- The rule of (iv): `h_t = ∑_{k<P} β_k g(w_k^{(ℓ)'}(1, x_t^{(ℓ)'})')` with the weights fixed
at the draw `ξ`. -/
def rule (D : Data Ω d) (g : ℝ → ℝ) (B : Bank Ξ d) (ξ : Ξ) (l P : ℕ) (β : V P) (t : ℤ)
    (ω : Ω) : ℝ :=
  ∑ j : Fin P, β j * g (B l j.val ξ 0 + dotProduct (Fin.tail (B l j.val ξ)) (win D t l ω))

/-- The conclusion of (iv) at a fixed draw `ξ`: for every `ℓ` and `η > 0` there are `P`, `β`
with `E[(f_t^{(ℓ)} − h_t)²] < η` for every `t` (the same `P`, `β` for all `t`). -/
def Approx (μ : Measure Ω) (D : Data Ω d) (g : ℝ → ℝ) (B : Bank Ξ d) (ξ : Ξ) : Prop :=
  ∀ (l : ℕ) (η : ℝ), 0 < η →
    ∃ (P : ℕ) (β : V P), ∀ t, loss μ (fl μ D t l) (rule D g B ξ l P β t) < η

/-! ## Window and history σ-fields -/

section H1
variable (D : Data Ω d)

lemma measurable_pi_of {m : MeasurableSpace Ω} {n : ℕ} {Z : Ω → Fin n → ℝ}
    (h : ∀ i, Measurable[m] (fun ω => Z ω i)) : Measurable[m] Z :=
  @Measurable.of_eval Ω (Fin n) (fun _ => ℝ) m _ Z h

lemma win_apply (t : ℤ) (l : ℕ) (ω : Ω) (j : Fin d) (k : Fin (l + 1)) :
    win D t l ω (finProdFinEquiv (j, k)) = D.X (t - (k.val : ℤ)) ω j := by
  simp [win]

lemma comap_X_le_F {s t : ℤ} (h : s ≤ t) :
    MeasurableSpace.comap (D.X s) inferInstance ≤ F D t :=
  le_iSup₂ (f := fun s (_ : s ≤ t) => MeasurableSpace.comap (D.X s) inferInstance) s h

lemma F_le (hX : ∀ t, Measurable (D.X t)) (t : ℤ) : F D t ≤ mΩ :=
  iSup₂_le fun s _ => (hX s).comap_le

lemma F_mono : Monotone (F D) := fun _ _ hst =>
  iSup₂_le fun _ hr => comap_X_le_F D (hr.trans hst)

lemma measurable_win (hX : ∀ t, Measurable (D.X t)) (t : ℤ) (l : ℕ) :
    Measurable (win D t l) :=
  measurable_pi_of fun _ => (measurable_pi_apply _).comp (hX _)

lemma measurable_win_F (t : ℤ) (l : ℕ) : Measurable[F D t] (win D t l) := by
  refine measurable_pi_of fun i => ?_
  have hs : t - ((finProdFinEquiv.symm i).2.val : ℤ) ≤ t := by omega
  exact (measurable_pi_apply _).comp (Measurable.of_comap_le (comap_X_le_F D hs))

lemma G_le_F (t : ℤ) (l : ℕ) : G D t l ≤ F D t := (measurable_win_F D t l).comap_le

lemma G_mono (t : ℤ) : Monotone (G D t) := by
  intro l m hlm
  refine Measurable.comap_le (measurable_pi_of fun i => ?_)
  set p := finProdFinEquiv.symm i
  have e : (fun ω => win D t l ω i) =
      (fun x : V (q d m) => x (finProdFinEquiv (p.1, Fin.castLE (by omega) p.2))) ∘
        win D t m := by
    funext ω
    rw [Function.comp_apply, win_apply]
    simp [win, p]
  rw [e]
  exact (measurable_pi_apply _).comp (comap_measurable (win D t m))

lemma comap_X_le_G {s t : ℤ} (l : ℕ) (h : s ≤ t) (hl : (t - s).toNat ≤ l) :
    MeasurableSpace.comap (D.X s) inferInstance ≤ G D t l := by
  refine Measurable.comap_le (measurable_pi_of fun j => ?_)
  have e : (fun ω => D.X s ω j) =
      (fun x : V (q d l) => x (finProdFinEquiv (j, ⟨(t - s).toNat, by omega⟩))) ∘
        win D t l := by
    funext ω
    rw [Function.comp_apply, win_apply]
    have : t - (((t - s).toNat : ℕ) : ℤ) = s := by omega
    simp only [this]
  rw [e]
  exact (measurable_pi_apply _).comp (comap_measurable (win D t l))

lemma iSup_G (t : ℤ) : ⨆ l, G D t l = F D t :=
  le_antisymm (iSup_le fun l => G_le_F D t l)
    (iSup₂_le fun _ hs => (comap_X_le_G D _ hs le_rfl).trans (le_iSup (G D t) _))

lemma hist_win (l : ℕ) (t : ℤ) : hist (fun s => win D s l) t = F D t :=
  le_antisymm (iSup₂_le fun s hs => (G_le_F D s l).trans (F_mono D hs))
    (iSup₂_le fun s hs => (comap_X_le_G D l le_rfl (by simp)).trans
      (le_iSup₂ (f := fun s (_ : s ≤ t) =>
        MeasurableSpace.comap (win D s l) inferInstance) s hs))

lemma recovers_of_embedding (g : ℝ → ℝ) {P l : ℕ} (w : Fin P → V (q d l))
    (hΦ : MeasurableEmbedding (fun x : V (q d l) => fun i => g (dotProduct (w i) x))) :
    recovers D g w := by
  intro t
  have e : ∀ s, MeasurableSpace.comap (fun ω i => g (dotProduct (w i) (win D s l ω)))
      inferInstance = G D s l := by
    intro s
    change MeasurableSpace.comap ((fun x i => g (dotProduct (w i) x)) ∘ win D s l) _ = _
    rw [← MeasurableSpace.comap_comp, hΦ.comap_eq]
  simp only [hist, e]
  exact hist_win D l t

end H1

/-! ## Conditional projections, nesting, mean-square convergence -/

section H2
variable {α : Type}

lemma integrable_mul_L2 {m₀ : MeasurableSpace α} {μ : Measure α} {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω => u ω * v ω) μ :=
  hu.integrable_mul hv

lemma proj_cross {m m₀ : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {Y h : α → ℝ} (hY : MemLp Y 2 μ)
    (hh : MemLp h 2 μ) (hhm : StronglyMeasurable[m] h) :
    ∫ ω, (μ[Y|m] ω - h ω) * (Y ω - μ[Y|m] ω) ∂μ = 0 := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hp : MemLp (μ[Y|m]) 2 μ := hY.condExp one_le_two
  have hYi : Integrable Y μ := hY.integrable one_le_two
  have hpi : Integrable (μ[Y|m]) μ := hp.integrable one_le_two
  refine integral_mul_eq_zero_of_setIntegral_eq_zero (g := fun ω => μ[Y|m] ω - h ω)
    (Z := fun ω => Y ω - μ[Y|m] ω) hm (hYi.sub hpi) ?_ ?_ ?_
  · intro s hs
    rw [integral_sub hYi.integrableOn hpi.integrableOn, setIntegral_condExp hm hYi hs, sub_self]
  · exact stronglyMeasurable_condExp.sub hhm
  · exact integrable_mul_L2 (hp.sub hh) (hY.sub hp)

/-- `E[(Y−h)²] = E[(Y−p)²] + E[(p−h)²]` for `p = E[Y | m]`, `h` `m`-measurable. -/
lemma proj_loss {m m₀ : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {Y h : α → ℝ} (hY : MemLp Y 2 μ)
    (hh : MemLp h 2 μ) (hhm : StronglyMeasurable[m] h) :
    loss μ Y h = loss μ Y (μ[Y|m]) + loss μ (μ[Y|m]) h := by
  have hp : MemLp (μ[Y|m]) 2 μ := hY.condExp one_le_two
  have hc := proj_cross hm hY hh hhm
  unfold loss
  have e : ∀ ω, (Y ω - h ω) ^ 2 = ((Y ω - μ[Y|m] ω) ^ 2 + (μ[Y|m] ω - h ω) ^ 2) +
      2 * ((μ[Y|m] ω - h ω) * (Y ω - μ[Y|m] ω)) := fun ω => by ring
  simp_rw [e]
  rw [integral_add, integral_add, integral_const_mul, hc, mul_zero, add_zero]
  · exact (hY.sub hp).integrable_sq
  · exact (hp.sub hh).integrable_sq
  · exact ((hY.sub hp).integrable_sq).add (hp.sub hh).integrable_sq
  · exact (integrable_mul_L2 (hp.sub hh) (hY.sub hp)).const_mul 2

lemma loss_zero {m₀ : MeasurableSpace α} {μ : Measure α} (u : α → ℝ) : loss μ u 0 = ∫ ω, u ω ^ 2 ∂μ := by
  simp [loss]

/-- `E[(p₂ − p₁)²] = E[p₂²] − E[p₁²]` for nested σ-fields. -/
lemma nested_loss {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {Y : α → ℝ}
    (hY : MemLp Y 2 μ) :
    loss μ (μ[Y|m₂]) (μ[Y|m₁]) = ∫ ω, μ[Y|m₂] ω ^ 2 ∂μ - ∫ ω, μ[Y|m₁] ω ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.trim hm₂) := isFiniteMeasure_trim hm₂
  have hp2 : MemLp (μ[Y|m₂]) 2 μ := hY.condExp one_le_two
  have h0 := proj_loss (h12.trans hm₂) hp2 (MemLp.zero) stronglyMeasurable_zero
  have hae : μ[μ[Y|m₂]|m₁] =ᵐ[μ] μ[Y|m₁] := condExp_condExp_of_le h12 hm₂
  have e1 : loss μ (μ[Y|m₂]) (μ[μ[Y|m₂]|m₁]) = loss μ (μ[Y|m₂]) (μ[Y|m₁]) :=
    integral_congr_ae (hae.mono fun ω hω => by simp [hω])
  have e2 : loss μ (μ[μ[Y|m₂]|m₁]) 0 = ∫ ω, μ[Y|m₁] ω ^ 2 ∂μ := by
    rw [loss_zero]; exact integral_congr_ae (hae.mono fun ω hω => by simp [hω])
  rw [loss_zero, e1, e2] at h0
  linarith

/-- Monotone second moments, a.e. convergence and domination give convergence. -/
lemma sq_tendsto {m₀ : MeasurableSpace α} {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ} (hu : ∀ n, MemLp (u n) 2 μ)
    (hum : ∀ n, Measurable (u n)) (hf : MemLp f 2 μ)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hm : Monotone fun n => ∫ x, u n x ^ 2 ∂μ)
    (hle : ∀ n, ∫ x, u n x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ) :
    Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
  set a := fun n => ∫ x, u n x ^ 2 ∂μ
  have hb : BddAbove (Set.range a) := ⟨_, Set.forall_mem_range.2 hle⟩
  have hA := tendsto_atTop_ciSup hm hb
  set A := ⨆ n, a n
  have hAle : A ≤ ∫ x, f x ^ 2 ∂μ := ciSup_le hle
  have hA0 : 0 ≤ A := (integral_nonneg fun x => sq_nonneg (u 0 x)).trans (le_ciSup hb 0)
  suffices h : ∫ x, f x ^ 2 ∂μ ≤ A by rwa [le_antisymm hAle h] at hA
  have hfat := lintegral_liminf_le (μ := μ) (u := atTop)
    (f := fun n x => ENNReal.ofReal (u n x ^ 2))
    (fun n => ((hum n).pow_const 2).ennreal_ofReal)
  have hl : ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x ^ 2)) atTop ∂μ =
      ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (ae_of_all _ fun x => sq_nonneg _)]
    refine lintegral_congr_ae (ha.mono fun x hx => ?_)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)).liminf_eq
  have hr : liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x ^ 2) ∂μ) atTop = ENNReal.ofReal A := by
    have : (fun n => ∫⁻ x, ENNReal.ofReal (u n x ^ 2) ∂μ) = fun n => ENNReal.ofReal (a n) := by
      funext n
      rw [ofReal_integral_eq_lintegral_ofReal (hu n).integrable_sq
        (ae_of_all _ fun x => sq_nonneg _)]
    rw [this]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hA).liminf_eq
  rw [hl, hr] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff hA0).1 hfat

end H2

/-! ## Features are continuous, measurable and square integrable -/

section H11

/-- A network `x ↦ ∑_j c_j g(w_j0 + w_j,tail · x)` on `ℝ^{q_ℓ}`. -/
def net (g : ℝ → ℝ) {k n : ℕ} (c : Fin n → ℝ) (w : Fin n → V (k + 1)) (x : V k) : ℝ :=
  ∑ j, c j * g (w j 0 + dotProduct (Fin.tail (w j)) x)

lemma rule_eq (D : Data Ω d) (g : ℝ → ℝ) (B : Bank Ξ d) (ξ : Ξ) (l P : ℕ) (β : V P) (t : ℤ) :
    rule D g B ξ l P β t = net g β (fun j => B l j.val ξ) ∘ win D t l := rfl

lemma continuous_tanh : Continuous Real.tanh := by
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

lemma valid_cont {g : ℝ → ℝ} (hg : Valid g) : Continuous g := by
  rcases hg with rfl | rfl
  · exact continuous_tanh
  · exact continuous_id.max continuous_const

lemma valid_bound {g : ℝ → ℝ} (hg : Valid g) (z : ℝ) : |g z| ≤ 1 + |z| := by
  rcases hg with rfl | rfl
  · have := Real.abs_tanh_lt_one z
    linarith [abs_nonneg z]
  · simp only [relu]
    rcases le_total z 0 with h | h
    · rw [max_eq_right h]; simp; linarith [abs_nonneg z]
    · rw [max_eq_left h, abs_of_nonneg h]; linarith

lemma net_cont {g : ℝ → ℝ} (hg : Valid g) {k n : ℕ} (c : Fin n → ℝ) (w : Fin n → V (k + 1)) :
    Continuous (net g c w) := by
  unfold net
  have hgc := valid_cont hg
  fun_prop

variable {μ : Measure Ω}

lemma memLp_valid [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Valid g) {A : Ω → ℝ}
    (hA : MemLp A 2 μ) : MemLp (fun ω => g (A ω)) 2 μ := by
  refine ((memLp_const (1 : ℝ)).add hA.norm).of_le
    ((valid_cont hg).comp_aestronglyMeasurable hA.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |A ω|)]
  exact valid_bound hg _

lemma memLp_win_coord (D : Data Ω d) (hD : Hyp μ D) (t : ℤ) (l : ℕ) (i : Fin (q d l)) :
    MemLp (fun ω => win D t l ω i) 2 μ :=
  hD.X2 _ _

lemma memLp_net [IsFiniteMeasure μ] (D : Data Ω d) (hD : Hyp μ D) {g : ℝ → ℝ} (hg : Valid g)
    (t : ℤ) (l : ℕ) {n : ℕ} (c : Fin n → ℝ) (w : Fin n → V (q d l + 1)) :
    MemLp (net g c w ∘ win D t l) 2 μ := by
  have hA : ∀ j, MemLp (fun ω => w j 0 + dotProduct (Fin.tail (w j)) (win D t l ω)) 2 μ := by
    intro j
    have hdot : MemLp (fun ω => dotProduct (Fin.tail (w j)) (win D t l ω)) 2 μ := by
      unfold dotProduct
      exact memLp_finsetSum _ fun i _ => (memLp_win_coord D hD t l i).const_mul _
    exact (memLp_const (w j 0)).add hdot
  simp only [net, Function.comp_def]
  exact memLp_finsetSum _ fun j _ => (memLp_valid hg (hA j)).const_mul _

end H11

/-! ## Stationary population losses -/

section H5
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (D : Data Ω d)

/-- `(y_{t+1}, x_t^{(ℓ)})` as a function of the path seen from `t`. -/
def pairOf (l : ℕ) (z : ℤ → V d × ℝ) : ℝ × V (q d l) :=
  ((z 0).2, fun i => (z (-((finProdFinEquiv.symm i).2.val : ℤ))).1 (finProdFinEquiv.symm i).1)

lemma measurable_pairOf (l : ℕ) : Measurable (pairOf (d := d) l) :=
  (measurable_snd.comp (measurable_pi_apply 0)).prodMk
    (measurable_pi_of fun _ => (measurable_pi_apply _).comp
      (measurable_fst.comp (measurable_pi_apply _)))

lemma pair_eq (t : ℤ) (l : ℕ) :
    (fun ω => (D.Y t ω, win D t l ω)) = pairOf l ∘ path D t := by
  funext ω
  simp only [Function.comp_apply, pairOf, path, add_zero]
  rfl

lemma pair_ident (hD : Hyp μ D) (l : ℕ) (s t : ℤ) :
    IdentDistrib (fun ω => (D.Y s ω, win D s l ω)) (fun ω => (D.Y t ω, win D t l ω)) μ μ := by
  rw [pair_eq, pair_eq]
  exact (hD.stat s t).comp (measurable_pairOf l)

lemma loss_comp_eq (hD : Hyp μ D) (l : ℕ) {φ : V (q d l) → ℝ} (hφ : Measurable φ) (s t : ℤ) :
    loss μ (D.Y s) (φ ∘ win D s l) = loss μ (D.Y t) (φ ∘ win D t l) := by
  have hu : Measurable (fun p : ℝ × V (q d l) => (p.1 - φ p.2) ^ 2) :=
    ((measurable_fst.sub (hφ.comp measurable_snd)).pow_const 2)
  exact ((pair_ident D hD l s t).comp hu).integral_eq

lemma memLp_comp_transport (hD : Hyp μ D) (l : ℕ) {φ : V (q d l) → ℝ} (hφ : Measurable φ)
    {s : ℤ} (hs : MemLp (φ ∘ win D s l) 2 μ) (t : ℤ) : MemLp (φ ∘ win D t l) 2 μ :=
  ((pair_ident D hD l s t).comp (hφ.comp measurable_snd)).memLp_snd hs

lemma G_le (hD : Hyp μ D) (t : ℤ) (l : ℕ) : G D t l ≤ mΩ :=
  (G_le_F D t l).trans (F_le D hD.Xm t)

lemma optloss_le (hD : Hyp μ D) (l : ℕ) (s t : ℤ) :
    loss μ (D.Y t) (fl μ D t l) ≤ loss μ (D.Y s) (fl μ D s l) := by
  have hmeas : Measurable[G D s l] (fl μ D s l) := stronglyMeasurable_condExp.measurable
  obtain ⟨ψ, hψ, hψeq⟩ := Measurable.exists_eq_measurable_comp hmeas
  have hs2 : MemLp (ψ ∘ win D s l) 2 μ := hψeq ▸ (hD.Y2 s).condExp one_le_two
  have ht2 := memLp_comp_transport D hD l hψ hs2 t
  have hsm : StronglyMeasurable[G D t l] (ψ ∘ win D t l) :=
    (hψ.comp (comap_measurable (win D t l))).stronglyMeasurable
  have h1 := proj_loss (G_le D hD t l) (hD.Y2 t) ht2 hsm
  have h2 : 0 ≤ loss μ (μ[D.Y t|G D t l]) (ψ ∘ win D t l) :=
    integral_nonneg fun _ => sq_nonneg _
  have h3 := loss_comp_eq D hD l hψ t s
  rw [← hψeq] at h3
  change loss μ (D.Y t) (μ[D.Y t|G D t l]) ≤ _
  linarith

lemma loss_fl_comp_eq (hD : Hyp μ D) (l : ℕ) {φ : V (q d l) → ℝ} (hφ : Measurable φ)
    (h2 : ∀ t, MemLp (φ ∘ win D t l) 2 μ) (s t : ℤ) :
    loss μ (fl μ D s l) (φ ∘ win D s l) = loss μ (fl μ D t l) (φ ∘ win D t l) := by
  have key : ∀ t, loss μ (fl μ D t l) (φ ∘ win D t l) =
      loss μ (D.Y t) (φ ∘ win D t l) - loss μ (D.Y t) (fl μ D t l) := fun t => by
    have := proj_loss (G_le D hD t l) (hD.Y2 t) (h2 t)
      (hφ.comp (comap_measurable (win D t l))).stronglyMeasurable
    change _ = _ - loss μ (D.Y t) (μ[D.Y t|G D t l])
    change loss μ (μ[D.Y t|G D t l]) _ = _
    linarith
  rw [key, key, loss_comp_eq D hD l hφ s t,
    le_antisymm (optloss_le D hD l t s) (optloss_le D hD l s t)]

end H5

/-! ## Gaussian draws hit open sets; dense sequences -/

section H9

instance : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

instance (k : ℕ) : IsProbabilityMeasure (N k) := by unfold N; infer_instance

instance (k : ℕ) : (N k).IsOpenPosMeasure := by unfold N; infer_instance

variable {ν : Measure Ξ}

lemma miss_prob {κ : Type} {k : ℕ} {Z : κ → Ξ → V k} (hZ : IID ν Z) (S : Finset κ)
    {U : Set (V k)} (hU : MeasurableSet U) :
    ν (⋂ j ∈ S, Z j ⁻¹' Uᶜ) = (N k Uᶜ) ^ S.card := by
  rw [hZ.2.1.measure_inter_preimage_eq_mul S (fun _ _ => hU.compl)]
  have e : ∀ j, ν (Z j ⁻¹' Uᶜ) = N k Uᶜ := fun j => by
    rw [← Measure.map_apply (hZ.1 j) hU.compl, hZ.2.2 j]
  rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_const]

lemma compl_lt_one {k : ℕ} {U : Set (V k)} (hU : IsOpen U) (hne : U.Nonempty) :
    N k Uᶜ < 1 := by
  rw [prob_compl_eq_one_sub hU.measurableSet]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hU.measure_pos (N k) hne).ne'

lemma dense_ae [IsProbabilityMeasure ν] {k : ℕ} {Z : ℕ → Ξ → V k} (hZ : IID ν Z) :
    ∀ᵐ ξ ∂ν, DenseRange (fun j => Z j ξ) := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (V k)
  have key : ∀ U ∈ b, U.Nonempty → ∀ᵐ ξ ∂ν, ∃ j, Z j ξ ∈ U := by
    intro U hU hne
    have hUo := hb.isOpen hU
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (compl_lt_one hUo hne)) fun n => ?_) (zero_le)
    rw [← Finset.card_range n, ← miss_prob hZ (Finset.range n) hUo.measurableSet]
    refine measure_mono fun ξ hξ => ?_
    simp only [not_exists, Set.mem_ofPred_eq] at hξ
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    exact fun j _ => hξ j
  have hall : ∀ᵐ ξ ∂ν, ∀ U ∈ b, U.Nonempty → ∃ j, Z j ξ ∈ U := by
    refine (ae_ball_iff hbc).2 fun U hU => ?_
    by_cases hne : U.Nonempty
    · filter_upwards [key U hU hne] with ξ h _ using h
    · exact ae_of_all _ fun ξ h => absurd h hne
  filter_upwards [hall] with ξ hξ
  refine hb.dense_iff.2 fun o ho hne => ?_
  obtain ⟨j, hj⟩ := hξ o ho hne
  exact ⟨Z j ξ, hj, j, rfl⟩

end H9

/-! ## Approximation by networks with sampled weights -/

section H12
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (D : Data Ω d)

/-- The clipped ReLU `ρ(s) = ReLU(s) − ReLU(s − 1)`. -/
def clip (s : ℝ) : ℝ := relu s - relu (s - 1)

lemma clip_cont : Continuous clip :=
  (continuous_id.max continuous_const).sub ((continuous_id.sub continuous_const).max
    continuous_const)

lemma clip_bound (s : ℝ) : |clip s| ≤ 1 := by
  simp only [clip, relu]
  rw [abs_le]
  constructor
  · rcases le_total s 0 with h | h <;> rcases le_total (s - 1) 0 with h' | h' <;>
      simp only [max_eq_left, max_eq_right, h, h'] <;> linarith
  · rcases le_total s 0 with h | h <;> rcases le_total (s - 1) 0 with h' | h' <;>
      simp only [max_eq_left, max_eq_right, h, h'] <;> linarith

lemma clip_zero : clip 0 = 0 := by norm_num [clip, relu]

lemma clip_one : clip 1 = 1 := by norm_num [clip, relu]

/-- Hornik's theorem, transported to the window, gives a `g`-network approximating
`f_t^{(ℓ)}` in mean square. -/
lemma hornik_net (hHornik : Assumed.Hornik1991Thm1L2) (hD : Hyp μ D) {g : ℝ → ℝ}
    (hg : Valid g) (t : ℤ) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (w : Fin n → V (q d l + 1)),
      loss μ (fl μ D t l) (net g c w ∘ win D t l) < ε := by
  set X := win D t l with hXdef
  have hX : Measurable X := measurable_win D hD.Xm t l
  have hmeas : Measurable[MeasurableSpace.comap X inferInstance] (fl μ D t l) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨Fn, hFm, hFeq⟩ := Measurable.exists_eq_measurable_comp hmeas
  have hF2 : MemLp Fn 2 (μ.map X) := by
    rw [memLp_map_measure_iff hFm.aestronglyMeasurable hX.aemeasurable, ← hFeq]
    exact (hD.Y2 t).condExp one_le_two
  -- the generic step: a bounded continuous nonconstant activation `σ`
  have step : ∀ σ : ℝ → ℝ, Continuous σ → (∃ C : ℝ, ∀ u, |σ u| ≤ C) → (∃ u v, σ u ≠ σ v) →
      ∃ (m : ℕ) (a : Fin m → V (q d l)) (b c : Fin m → ℝ),
        ∫ ω, (fl μ D t l ω - ∑ j, c j * σ (b j + dotProduct (a j) (X ω))) ^ 2 ∂μ < ε := by
    intro σ hσc hσb hσn
    obtain ⟨m, a, b, c, hlt⟩ := hHornik (q d l) (μ.map X) σ hσc hσb hσn Fn hFm hF2 ε hε
    refine ⟨m, a, b, c, ?_⟩
    have hmeasG : Measurable (fun x : V (q d l) =>
        (Fn x - ∑ j, c j * σ (b j + dotProduct (a j) x)) ^ 2) := by
      have : Continuous (fun x : V (q d l) => ∑ j, c j * σ (b j + dotProduct (a j) x)) := by
        fun_prop
      exact (hFm.sub this.measurable).pow_const 2
    rw [integral_map hX.aemeasurable hmeasG.aestronglyMeasurable] at hlt
    rw [hFeq]
    exact hlt
  rcases hg with rfl | rfl
  · obtain ⟨m, a, b, c, hlt⟩ := step Real.tanh continuous_tanh
      ⟨1, fun u => (Real.abs_tanh_lt_one u).le⟩
      ⟨0, 1, fun h => zero_ne_one (Real.tanh_injective h)⟩
    refine ⟨m, c, fun j => Fin.cons (b j) (a j), ?_⟩
    simpa [net, loss, Function.comp_def] using hlt
  · obtain ⟨m, a, b, c, hlt⟩ := step clip clip_cont ⟨1, clip_bound⟩
      ⟨0, 1, by rw [clip_zero, clip_one]; norm_num⟩
    refine ⟨m + m, Fin.append c (fun j => -c j),
      Fin.append (fun j => Fin.cons (b j) (a j)) (fun j => Fin.cons (b j - 1) (a j)), ?_⟩
    have e : net relu (Fin.append c (fun j => -c j))
        (Fin.append (fun j => Fin.cons (b j) (a j)) (fun j => Fin.cons (b j - 1) (a j))) ∘ X =
        fun ω => ∑ j, c j * clip (b j + dotProduct (a j) (X ω)) := by
      funext ω
      simp only [Function.comp_apply, net, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        Fin.cons_zero, Fin.tail_cons, clip]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show b j - 1 + dotProduct (a j) (X ω) = b j + dotProduct (a j) (X ω) - 1 by ring]
      ring
    unfold loss
    rw [e]
    exact hlt

end H12

section H13
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (D : Data Ω d)

lemma affine_bound {k : ℕ} (w : V (k + 1)) (x : V k) {C : ℝ} (hC : ‖w‖ ≤ C) :
    |w 0 + dotProduct (Fin.tail w) x| ≤ C * (1 + ∑ i, |x i|) := by
  have hw : ∀ i, |w i| ≤ C := fun i => by
    have := (norm_le_pi_norm w i).trans hC
    rwa [Real.norm_eq_abs] at this
  calc |w 0 + dotProduct (Fin.tail w) x|
      ≤ |w 0| + ∑ i, |Fin.tail w i * x i| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ C + ∑ i, C * |x i| := add_le_add (hw 0) (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _))
    _ = C * (1 + ∑ i, |x i|) := by rw [mul_add, mul_one, Finset.mul_sum]

lemma net_bound {g : ℝ → ℝ} (hg : Valid g) {k n : ℕ} (c : Fin n → ℝ) (w : Fin n → V (k + 1))
    (x : V k) {C : ℝ} (hC : ‖w‖ ≤ C) :
    |net g c w x| ≤ (∑ j, |c j|) * (1 + C * (1 + ∑ i, |x i|)) := by
  unfold net
  calc |∑ j, c j * g (w j 0 + dotProduct (Fin.tail (w j)) x)|
      ≤ ∑ j, |c j * g (w j 0 + dotProduct (Fin.tail (w j)) x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c j| * (1 + C * (1 + ∑ i, |x i|)) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((valid_bound hg _).trans ?_) (abs_nonneg _)
        linarith [affine_bound (w j) x ((norm_le_pi_norm w j).trans hC)]
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The risk of a network is continuous in its weights. -/
lemma risk_contAt (hD : Hyp μ D) {g : ℝ → ℝ} (hg : Valid g) (t : ℤ) (l : ℕ) {n : ℕ}
    (c : Fin n → ℝ) {Fl : Ω → ℝ} (hFl : MemLp Fl 2 μ) (w₀ : Fin n → V (q d l + 1)) :
    ContinuousAt (fun w => loss μ Fl (net g c w ∘ win D t l)) w₀ := by
  set C := ‖w₀‖ + 1
  set Cc := ∑ j, |c j|
  set S : Ω → ℝ := fun ω => 1 + ∑ i, |win D t l ω i|
  have hsum : MemLp (fun ω => ∑ i, |win D t l ω i|) 2 μ :=
    memLp_finsetSum _ fun i _ => by
      simpa only [Real.norm_eq_abs] using (memLp_win_coord D hD t l i).norm
  have hS : MemLp S 2 μ := (memLp_const 1).add hsum
  have hFa : MemLp (fun ω => |Fl ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hFl.norm
  have hB : MemLp (fun ω => |Fl ω| + Cc * (1 + C * S ω)) 2 μ :=
    hFa.add (((memLp_const 1).add (hS.const_mul C)).const_mul Cc)
  have hgc := valid_cont hg
  refine continuousAt_of_dominated (bound := fun ω => (|Fl ω| + Cc * (1 + C * S ω)) ^ 2)
    (Eventually.of_forall fun w =>
      ((hFl.sub (memLp_net D hD hg t l c w)).integrable_sq).aestronglyMeasurable) ?_
    hB.integrable_sq (ae_of_all _ fun ω => ?_)
  · filter_upwards [Metric.ball_mem_nhds w₀ one_pos] with w hw
    refine ae_of_all _ fun ω => ?_
    have hwC : ‖w‖ ≤ C := by
      have := norm_le_norm_add_norm_sub' w w₀
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    have hnb := net_bound hg c w (win D t l ω) hwC
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |Fl ω - (net g c w ∘ win D t l) ω| ≤ |Fl ω| + Cc * (1 + C * S ω) :=
      (abs_sub _ _).trans (add_le_add le_rfl hnb)
    calc (Fl ω - (net g c w ∘ win D t l) ω) ^ 2
        = |Fl ω - (net g c w ∘ win D t l) ω| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2
  · have : Continuous (fun w : Fin n → V (q d l + 1) => (Fl ω - net g c w (win D t l ω)) ^ 2) := by
      unfold net
      fun_prop
    exact this.continuousAt

/-- Prefix representation of a network with sampled weights `Z (k j)`. -/
lemma prefix_net (g : ℝ → ℝ) {k n : ℕ} (Z : ℕ → V (k + 1)) (c : Fin n → ℝ) (kk : Fin n → ℕ) :
    net g (fun i : Fin (Finset.univ.sup kk + 1) => ∑ j, if kk j = i.val then c j else 0)
      (fun i => Z i.val) = net g c (fun j => Z (kk j)) := by
  funext x
  simp only [net, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : kk j < Finset.univ.sup kk + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := kk) (Finset.mem_univ j))
  rw [Finset.sum_eq_single ⟨kk j, hj⟩]
  · simp
  · intro i _ hi
    have : kk j ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [this]
  · simp

end H13

/-! ## Gaussian full rank; `tanh` features recover the history -/

section H6

lemma piAC (ρ τ : Measure ℝ) [SigmaFinite ρ] [SigmaFinite τ] (h : ρ ≪ τ) (k : ℕ) :
    (Measure.pi fun _ : Fin k => ρ) ≪ (Measure.pi fun _ : Fin k => τ) := by
  induction k with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hr := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0).symm.map_eq
    have ht := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => τ) 0).symm.map_eq
    rw [← hr, ← ht]
    exact e.symm.measurableEmbedding.absolutelyContinuous_map (h.prod ih)

lemma N_ac (k : ℕ) : N k ≪ volume := by
  unfold N
  rw [volume_pi]
  exact piAC _ _ (gaussianReal_absolutelyContinuous 0 one_ne_zero) k

/-- I.i.d. columns with an absolutely continuous law are a.s. linearly independent. -/
theorem rankAux {k : ℕ} (ρ : Measure (V k)) [IsProbabilityMeasure ρ] (h : ρ ≪ volume) :
    ∀ m, m ≤ k → ∀ᵐ v ∂(Measure.pi fun _ : Fin m => ρ), LinearIndependent ℝ v
  | 0, _ => ae_of_all _ fun _ => linearIndependent_empty_type
  | n + 1, hm => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V k) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0
    have hopen : IsOpen {v : Fin (n + 1) → V k | LinearIndependent ℝ v} :=
      isOpen_setOfPred_linearIndependent
    have hmset : MeasurableSet {z : V k × (Fin n → V k) | LinearIndependent ℝ (e.symm z)} :=
      e.symm.measurable hopen.measurableSet
    rw [← hmp.symm.map_eq, ae_map_iff e.symm.measurable.aemeasurable hopen.measurableSet,
      Measure.ae_prod_iff_ae_ae hmset, Measure.ae_ae_comm hmset]
    filter_upwards [rankAux ρ h n (Nat.le_of_succ_le hm)] with v hv
    have hn : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
      intro ht
      have hc := finrank_span_eq_card hv
      rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hc
      omega
    have hnul := h (Measure.addHaar_submodule volume _ hn)
    have hall : ∀ᵐ x ∂ρ, x ∉ Submodule.span ℝ (Set.range v) := by
      rw [ae_iff]
      simpa using hnul
    filter_upwards [hall] with x hx
    change LinearIndependent ℝ (@Fin.insertNth n (fun _ => V k) 0 x v)
    rw [Fin.insertNth_zero', linearIndependent_finCons]
    exact ⟨hv, hx⟩

variable {ν : Measure Ξ}

lemma cols_li_ae [IsProbabilityMeasure ν] {k P : ℕ} {W : Fin P → Ξ → V k} (hW : IID ν W)
    (h : k ≤ P) : ∀ᵐ ξ ∂ν, LinearIndependent ℝ (fun j : Fin k => W (Fin.castLE h j) ξ) := by
  have hind : iIndepFun (fun j : Fin k => W (Fin.castLE h j)) ν :=
    hW.2.1.precomp (Fin.castLE_injective h)
  have hmap : ν.map (fun ξ (j : Fin k) => W (Fin.castLE h j) ξ) =
      Measure.pi fun _ : Fin k => N k := by
    rw [hind.map_fun_eq_pi_map (fun j => (hW.1 _).aemeasurable)]
    simp only [hW.2.2]
  have hm : Measurable (fun ξ (j : Fin k) => W (Fin.castLE h j) ξ) :=
    Measurable.of_eval fun j => hW.1 _
  refine ae_of_ae_map (p := fun v : Fin k → V k => LinearIndependent ℝ v) hm.aemeasurable ?_
  rw [hmap]
  exact rankAux (N k) (N_ac k) k le_rfl

/-- `x ↦ tanh(W'x)` is a measurable embedding when the first `k` columns are independent. -/
lemma tanh_embedding {k P : ℕ} (w : Fin P → V k) (h : k ≤ P)
    (hli : LinearIndependent ℝ (fun j : Fin k => w (Fin.castLE h j))) :
    MeasurableEmbedding (fun x : V k => fun i => Real.tanh (dotProduct (w i) x)) := by
  refine Continuous.measurableEmbedding (by unfold dotProduct; have := continuous_tanh; fun_prop)
    fun x y hxy => ?_
  set M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j => w (Fin.castLE h j)
  have hM : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.1 hli
  refine Matrix.mulVec_injective_iff_isUnit.2 hM (funext fun j => ?_)
  have := congrFun hxy (Fin.castLE h j)
  exact Real.tanh_injective this

end H6

/-! ## ReLU features recover the history with probability tending to one -/

section H10

lemma dot_self_pos {k : ℕ} {u : V k} (hu : u ≠ 0) : 0 < dotProduct u u := by
  have h0 : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  exact lt_of_le_of_ne h0 (Ne.symm (dotProduct_self_eq_zero.not.2 hu))

lemma continuous_dot {k : ℕ} {α : Type} [TopologicalSpace α] {a b : α → V k}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun z => dotProduct (a z) (b z) := by
  unfold dotProduct
  fun_prop

/-- The finite cover: open nonempty weight sets `U p` such that every pair of unit vectors
`(u, v)` has some `p` with `w·u > 0` and `w·v ≠ 0` for all `w ∈ U p`. -/
lemma relu_cover (k : ℕ) :
    ∃ (t : Finset (V k × V k)) (U : V k × V k → Set (V k)),
      (∀ p ∈ t, IsOpen (U p) ∧ (U p).Nonempty) ∧
      ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ∃ p ∈ t, ∀ w ∈ U p,
        0 < dotProduct w u ∧ dotProduct w v ≠ 0 := by
  set K := Metric.sphere (0 : V k) 1
  set O : Set (V k × (V k × V k)) :=
    {z | 0 < dotProduct z.1 z.2.1 ∧ dotProduct z.1 z.2.2 ≠ 0}
  have h1 : Continuous fun z : V k × (V k × V k) => dotProduct z.1 z.2.1 :=
    continuous_dot continuous_fst continuous_snd.fst
  have h2 : Continuous fun z : V k × (V k × V k) => dotProduct z.1 z.2.2 :=
    continuous_dot continuous_fst continuous_snd.snd
  have hO : IsOpen O := by
    rw [show O = {z | (0 : ℝ) < dotProduct z.1 z.2.1} ∩ {z | dotProduct z.1 z.2.2 ≠ 0} from rfl]
    exact (isOpen_lt continuous_const h1).inter (isOpen_ne_fun h2 continuous_const)
  let wit : V k × V k → V k := fun p => if dotProduct p.1 p.2 ≠ 0 then p.1 else p.1 + p.2
  have hwit : ∀ p ∈ K ×ˢ K, (wit p, p) ∈ O := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu0 : u ≠ 0 := by
      rintro rfl; simp [K] at hu
    have hv0 : v ≠ 0 := by
      rintro rfl; simp [K] at hv
    by_cases huv : dotProduct u v ≠ 0
    · have hw : wit (u, v) = u := by simp [wit, huv]
      show 0 < dotProduct (wit (u, v)) u ∧ dotProduct (wit (u, v)) v ≠ 0
      rw [hw]
      exact ⟨dot_self_pos hu0, huv⟩
    · have huv : dotProduct u v = 0 := not_not.1 huv
      have hw : wit (u, v) = u + v := by simp [wit, huv]
      show 0 < dotProduct (wit (u, v)) u ∧ dotProduct (wit (u, v)) v ≠ 0
      rw [hw]
      rw [add_dotProduct, add_dotProduct, dotProduct_comm v u, huv]
      exact ⟨by simpa using dot_self_pos hu0, by simpa using (dot_self_pos hv0).ne'⟩
  have hloc : ∀ p ∈ K ×ˢ K, ∃ A ∈ 𝓝 (wit p), ∃ B ∈ 𝓝 p, A ×ˢ B ⊆ O := fun p hp =>
    mem_nhds_prod_iff.1 (hO.mem_nhds (hwit p hp))
  choose! A hA B hB hAB using hloc
  obtain ⟨t, htK, hcov⟩ := ((isCompact_sphere (0 : V k) 1).prod
    (isCompact_sphere (0 : V k) 1)).elim_nhds_subcover B hB
  refine ⟨t, fun p => interior (A p), fun p hp => ⟨isOpen_interior,
    ⟨wit p, mem_interior_iff_mem_nhds.2 (hA p (htK p hp))⟩⟩, fun u v hu hv => ?_⟩
  have huv : (u, v) ∈ K ×ˢ K := ⟨by simpa [K] using hu, by simpa [K] using hv⟩
  obtain ⟨p, hp, hpB⟩ := Set.mem_iUnion₂.1 (hcov huv)
  refine ⟨p, hp, fun w hw => ?_⟩
  have hmem := hAB p (htK p hp) (Set.mk_mem_prod (interior_subset hw) hpB)
  exact hmem

/-- Deterministic step: if some column falls in every `U p`, the ReLU map is injective. -/
lemma relu_injective {k P : ℕ} (t : Finset (V k × V k)) (U : V k × V k → Set (V k))
    (hcov : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ∃ p ∈ t, ∀ w ∈ U p,
        0 < dotProduct w u ∧ dotProduct w v ≠ 0)
    (w : Fin P → V k) (hw : ∀ p ∈ t, ∃ j, w j ∈ U p) :
    Function.Injective (fun x : V k => fun j => relu (dotProduct (w j) x)) := by
  have core : ∀ x y : V k, x ≠ 0 → x ≠ y →
      (fun j => relu (dotProduct (w j) x)) ≠ (fun j => relu (dotProduct (w j) y)) := by
    intro x y hx hxy heq
    have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
    obtain ⟨p, hp, hU⟩ := hcov (‖x‖⁻¹ • x) (‖x - y‖⁻¹ • (x - y))
      (norm_smul_inv_norm hx) (norm_smul_inv_norm hxy')
    obtain ⟨j, hj⟩ := hw p hp
    obtain ⟨h1, h2⟩ := hU _ hj
    rw [dotProduct_smul, smul_eq_mul] at h1 h2
    have hxpos : 0 < dotProduct (w j) x :=
      pos_of_mul_pos_right h1 (inv_nonneg.2 (norm_nonneg x))
    have hne : dotProduct (w j) (x - y) ≠ 0 := right_ne_zero_of_mul h2
    have hj' := congrFun heq j
    simp only [relu] at hj'
    rw [max_eq_left hxpos.le] at hj'
    have hypos : 0 < dotProduct (w j) y := by
      by_contra hneg
      have hneg := not_lt.1 hneg
      rw [max_eq_right hneg] at hj'
      linarith
    rw [max_eq_left hypos.le] at hj'
    exact hne (by rw [dotProduct_sub, hj', sub_self])
  intro x y hxy
  by_contra hne
  by_cases hx : x = 0
  · exact core y x (fun hy => hne (hx.trans hy.symm)) (Ne.symm hne) hxy.symm
  · exact core x y hx hne hxy

lemma relu_embedding {k P : ℕ} (w : Fin P → V k)
    (hinj : Function.Injective (fun x : V k => fun j => relu (dotProduct (w j) x))) :
    MeasurableEmbedding (fun x : V k => fun j => relu (dotProduct (w j) x)) :=
  Continuous.measurableEmbedding (by unfold relu dotProduct; fun_prop) hinj

end H10

/-! ## Confidence transfer -/

lemma transfer {Λ : Type} [MeasurableSpace Λ] {Q : Measure Λ} {ι : Type} {L : Filter ι}
    {h r : ι → Λ → ℝ} {a c η : ℝ} (hη : 0 < η) {b : ENNReal}
    (cov : b ≤ liminf (fun i => Q {x | h i x ≤ r i x}) L)
    (conv : TendstoInMeasure Q r L (fun _ => a))
    (hc : a - η / 2 < c) {E : ι → Set Λ}
    (sub : ∀ i x, h i x - η ≤ c → x ∈ E i) :
    b ≤ liminf (fun i => Q (E i)) L := by
  have ht := (tendstoInMeasure_iff_norm.mp conv) (η / 2) (half_pos hη)
  refine cov.trans ?_
  rw [← ENNReal.liminf_add_of_right_tendsto_zero ht (fun i => Q (E i))]
  refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
  refine (measure_mono ?_).trans (measure_union_le (E i) {x | η / 2 ≤ ‖r i x - a‖})
  intro x hx
  by_cases hb : η / 2 ≤ ‖r i x - a‖
  · exact Or.inr hb
  · left
    refine sub i x ?_
    rw [not_le, Real.norm_eq_abs, abs_lt] at hb
    have : h i x ≤ r i x := hx
    linarith [hb.2]

/-! ## Proposition L.1 -/

/-- Proposition L.1(i), `tanh` case. If the columns of each `W_ℓ` are i.i.d. `N(0, I_{q_ℓ})`,
then almost surely, for every `ℓ` with `q_ℓ ≤ P` and every `t`, `σ(S_τ^{(ℓ)} : τ ≤ t) = 𝓕_t`.
No independence across lag orders and no moment or stationarity assumption is needed. -/
theorem _root_.LimitsToLearning.paper_prop_history_i_tanh
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (D : Data Ω d)
    (P : ℕ) (W : Wts Ξ d P) (hW : ∀ l, IID ν (W l)) :
    ∀ᵐ ξ ∂ν, ∀ l, q d l ≤ P → recovers D Real.tanh (l := l) (fun j => W l j ξ) := by
  have hl : ∀ l, ∀ᵐ ξ ∂ν, q d l ≤ P → recovers D Real.tanh (l := l) (fun j => W l j ξ) := by
    intro l
    by_cases h : q d l ≤ P
    · filter_upwards [cols_li_ae (hW l) h] with ξ hξ _
      exact recovers_of_embedding D _ _ (tanh_embedding _ h hξ)
    · exact ae_of_all _ fun _ h' => absurd h' h
  exact ae_all_iff.2 hl

/-- Proposition L.1(i), ReLU case. For each fixed `ℓ`, if for every width `P` the columns of
`W_ℓ ∈ ℝ^{q_ℓ × P}` are i.i.d. `N(0, I_{q_ℓ})`, then `σ(S_τ^{(ℓ)} : τ ≤ t) = 𝓕_t` for every `t`
on measurable events whose probability tends to one as `P → ∞` (draws for different widths may
be unrelated). -/
theorem _root_.LimitsToLearning.paper_prop_history_i_relu
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (D : Data Ω d)
    (l : ℕ) (W : (P : ℕ) → Fin P → Ξ → V (q d l)) (hW : ∀ P, IID ν (W P)) :
    ∃ A : ℕ → Set Ξ, (∀ P, MeasurableSet (A P)) ∧
      Tendsto (fun P => ν (A P)) atTop (𝓝 1) ∧
      ∀ P, ∀ ξ ∈ A P, recovers D relu (l := l) (fun j => W P j ξ) := by
  obtain ⟨t, U, hU, hcov⟩ := relu_cover (q d l)
  set A : ℕ → Set Ξ := fun P => ⋂ p ∈ t, ⋃ j : Fin P, W P j ⁻¹' U p with hA
  have hmeas : ∀ P, MeasurableSet (A P) := fun P =>
    MeasurableSet.biInter t.countable_toSet fun p hp =>
      MeasurableSet.iUnion fun j => (hW P).1 j (hU p hp).1.measurableSet
  refine ⟨A, hmeas, ?_, fun P ξ hξ => ?_⟩
  · have hbound : ∀ P, ν (A P)ᶜ ≤ ∑ p ∈ t, (N (q d l) (U p)ᶜ) ^ P := by
      intro P
      simp only [hA, Set.compl_iInter, Set.compl_iUnion, ← Set.preimage_compl]
      refine (measure_biUnion_finset_le t _).trans (Finset.sum_le_sum fun p hp => ?_)
      have := miss_prob (hW P) Finset.univ (hU p hp).1.measurableSet
      simp only [Finset.mem_univ, Set.iInter_true, Finset.card_univ, Fintype.card_fin] at this
      rw [this]
    have hsum : Tendsto (fun P => ∑ p ∈ t, (N (q d l) (U p)ᶜ) ^ P) atTop (𝓝 0) := by
      have := tendsto_finsetSum t fun p hp =>
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (compl_lt_one (hU p hp).1 (hU p hp).2)
      simpa using this
    have hc : Tendsto (fun P => ν (A P)ᶜ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) hbound
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) hc
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    refine h1.congr fun P => ?_
    rw [prob_compl_eq_one_sub (hmeas P)]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
  · have hw : ∀ p ∈ t, ∃ j, W P j ξ ∈ U p := fun p hp => by
      have := Set.mem_iInter₂.1 hξ p hp
      simpa using this
    exact recovers_of_embedding D _ _ (relu_embedding _ (relu_injective t U hcov _ hw))

/-- Proposition L.1(ii). For `𝓕_t`-measurable `h_t` with `E[h_t²] < ∞`,
`R²(h) = R_*² − E[(f_t − h_t)²]/E[y_{t+1}²]`, at each `t`, given `E[y_{t+1}²] > 0` (part of the
setup of Appendix L). -/
theorem _root_.LimitsToLearning.paper_prop_history_ii
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Data Ω d)
    (hD : Hyp μ D) (t : ℤ) (hd : 0 < den μ D t)
    (h : Ω → ℝ) (hm : Measurable[F D t] h) (h2 : MemLp h 2 μ) :
    score μ D t h = starR μ D t - loss μ (f μ D t) h / den μ D t := by
  have hF := F_le D hD.Xm t
  have hY := hD.Y2 t
  have h1 := proj_loss hF hY h2 hm.stronglyMeasurable
  have h0 := proj_loss hF hY MemLp.zero stronglyMeasurable_zero
  rw [loss_zero, loss_zero] at h0
  change den μ D t = loss μ (D.Y t) (f μ D t) + ∫ ω, f μ D t ω ^ 2 ∂μ at h0
  change loss μ (D.Y t) h = loss μ (D.Y t) (f μ D t) + loss μ (f μ D t) h at h1
  have e1 : (1 : ℝ) = (loss μ (D.Y t) (f μ D t) + ∫ ω, f μ D t ω ^ 2 ∂μ) / den μ D t := by
    rw [← h0, div_self hd.ne']
  rw [score, starR, h1, e1]
  ring

/-- Proposition L.1(iii). `e_ℓ` decreases to zero as `ℓ → ∞`, and
`R²(f^{(ℓ)}) = R_*² − e_ℓ/E[y_{t+1}²]` increases to `R_*²`, given `E[y_{t+1}²] > 0` (part of
the setup of Appendix L). -/
theorem _root_.LimitsToLearning.paper_prop_history_iii
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Data Ω d)
    (hD : Hyp μ D) (t : ℤ) (hd : 0 < den μ D t) :
    Antitone (err μ D t) ∧
    Tendsto (err μ D t) atTop (𝓝 0) ∧
    (∀ l, score μ D t (fl μ D t l) = starR μ D t - err μ D t l / den μ D t) ∧
    Monotone (fun l => score μ D t (fl μ D t l)) ∧
    Tendsto (fun l => score μ D t (fl μ D t l)) atTop (𝓝 (starR μ D t)) := by
  have hF := F_le D hD.Xm t
  have hY := hD.Y2 t
  have hGF := G_le_F D t
  have herr : ∀ l, err μ D t l =
      ∫ ω, f μ D t ω ^ 2 ∂μ - ∫ ω, fl μ D t l ω ^ 2 ∂μ := fun l =>
    nested_loss (hGF l) hF hY
  have herr0 : ∀ l, 0 ≤ err μ D t l := fun l => integral_nonneg fun _ => sq_nonneg _
  have hmono2 : Monotone (fun l => ∫ ω, fl μ D t l ω ^ 2 ∂μ) := by
    intro l m hlm
    have h1 := nested_loss (μ := μ) (G_mono D t hlm) ((hGF m).trans hF) hY
    have h2 : 0 ≤ loss μ (fl μ D t m) (fl μ D t l) := integral_nonneg fun _ => sq_nonneg _
    change 0 ≤ loss μ (μ[D.Y t|G D t m]) (μ[D.Y t|G D t l]) at h2
    simp only [fl]
    linarith
  have hanti : Antitone (err μ D t) := by
    intro l m hlm
    rw [herr, herr]
    linarith [hmono2 hlm]
  have hscore : ∀ l, score μ D t (fl μ D t l) = starR μ D t - err μ D t l / den μ D t :=
    fun l => paper_prop_history_ii μ D hD t hd _
      ((stronglyMeasurable_condExp.mono (hGF l)).measurable) (hY.condExp one_le_two)
  let ℱ : Filtration ℕ mΩ := ⟨G D t, G_mono D t, fun l => (hGF l).trans hF⟩
  have ha := tendsto_ae_condExp (μ := μ) (ℱ := ℱ) (D.Y t)
  have hsup : (⨆ n, (ℱ n : MeasurableSpace Ω)) = F D t := iSup_G D t
  rw [hsup] at ha
  have hconv : Tendsto (fun l => ∫ ω, fl μ D t l ω ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, f μ D t ω ^ 2 ∂μ)) :=
    sq_tendsto (fun l => hY.condExp one_le_two)
      (fun l => (stronglyMeasurable_condExp.measurable).mono ((hGF l).trans hF) le_rfl)
      (hY.condExp one_le_two) ha hmono2 (fun l => by linarith [herr l, herr0 l])
  have herrT : Tendsto (err μ D t) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := ∫ ω, f μ D t ω ^ 2 ∂μ)).sub hconv
    rw [sub_self] at this
    exact this.congr fun l => (herr l).symm
  refine ⟨hanti, herrT, hscore, ?_, ?_⟩
  · intro l m hlm
    simp only [hscore]
    have := div_le_div_of_nonneg_right (hanti hlm) hd.le
    linarith
  · simp only [hscore]
    have := (tendsto_const_nhds (x := starR μ D t)).sub (herrT.div_const (den μ D t))
    simpa using this

/-- Proposition L.1(iv), given the named input `Assumed.Hornik1991Thm1L2` (Hornik (1991),
Theorem 1). Let `g ∈ {tanh, ReLU}` and, for each `ℓ`, `w_1^{(ℓ)}, w_2^{(ℓ)}, …`
i.i.d. `N(0, I_{q_ℓ+1})`. Almost surely, for every `ℓ` and `η > 0` there are `P` and `β ∈ ℝ^P`
such that `h_t = ∑_{k ≤ P} β_k g(w_k^{(ℓ)'}(1, x_t^{(ℓ)'})')` satisfies
`E[(f_t^{(ℓ)} − h_t)²] < η` for every `t` (the same `P` and `β` for all `t`). -/
theorem _root_.LimitsToLearning.paper_prop_history_iv
    (hHornik : Assumed.Hornik1991Thm1L2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (D : Data Ω d) (hD : Hyp μ D) (g : ℝ → ℝ) (hg : Valid g)
    (B : Bank Ξ d) (hB : ∀ l, IID ν (B l)) :
    ∀ᵐ ξ ∂ν, Approx μ D g B ξ := by
  have hdense : ∀ᵐ ξ ∂ν, ∀ l, DenseRange (fun k => B l k ξ) :=
    ae_all_iff.2 fun l => dense_ae (hB l)
  filter_upwards [hdense] with ξ hξ
  intro l η hη
  obtain ⟨n, c, w, hlt⟩ := hornik_net D hHornik hD hg 0 l hη
  have hcont := risk_contAt D hD hg 0 l c (Fl := fl μ D 0 l) ((hD.Y2 0).condExp one_le_two) w
  have hev : ∀ᶠ w' in 𝓝 w, loss μ (fl μ D 0 l) (net g c w' ∘ win D 0 l) < η :=
    hcont.eventually (Iio_mem_nhds hlt)
  have hd2 : DenseRange (Pi.map fun (_ : Fin n) (k : ℕ) => B l k ξ) :=
    DenseRange.piMap fun _ => hξ l
  obtain ⟨kk, hkk⟩ := hd2.mem_nhds hev
  refine ⟨Finset.univ.sup kk + 1, fun i => ∑ j, if kk j = i.val then c j else 0, fun t => ?_⟩
  have hrule : rule D g B ξ l (Finset.univ.sup kk + 1)
      (fun i => ∑ j, if kk j = i.val then c j else 0) t =
      net g c (fun j => B l (kk j) ξ) ∘ win D t l := by
    rw [rule_eq]
    exact congrArg (· ∘ win D t l) (prefix_net g (fun k => B l k ξ) c kk)
  rw [hrule, ← loss_fl_comp_eq D hD l (net_cont hg c _).measurable
    (fun t => memLp_net D hD hg t l c _) 0 t]
  exact hkk

/-- **Proposition L.1(v)** on the approximation event of part (iv). Suppose that the
conclusion of (iv) holds for `ν`-almost every draw `ξ` of the weights (`hA`) and
`E[y_{t+1}²] > 0`. Then for `ν`-almost every draw `ξ` the following holds for every confidence
procedure, which may depend on `ξ`: for every probability measure `Q` on the sample space (the
law of the data given the draw), every `γ`, and all `rhat i`, `target i` (`R̂_γ` and `R̃²_*`
along a nontrivial filter `L`, e.g. `T, T_OOS → ∞`) such that `rhat i` is an asymptotic
`(1 − γ)` lower confidence bound for `target i` under `Q` and `target i → R_*²` in
`Q`-probability, and for every `η > 0`,
`liminf_L Q(R²(h) ≥ R̂_γ − η for some ℓ, P, β, with h as in (iv)) ≥ 1 − γ`.
The exceptional set of draws is that of (iv) and does not depend on the procedure. Used by
`paper_prop_history_v`, which supplies the approximation event through part (iv). -/
theorem _root_.LimitsToLearning.prop_history_v_of_approx
    {ι : Type} (L : Filter ι) [L.NeBot]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ)
    (D : Data Ω d) (hD : Hyp μ D) (t : ℤ) (hd : 0 < den μ D t)
    (g : ℝ → ℝ) (hg : Valid g) (B : Bank Ξ d) (hA : ∀ᵐ ξ ∂ν, Approx μ D g B ξ) :
    ∀ᵐ ξ ∂ν, ∀ (Q : Measure Λ) [IsProbabilityMeasure Q] (γ : ℝ) (rhat target : ι → Λ → ℝ),
      ENNReal.ofReal (1 - γ) ≤ liminf (fun i => Q {s | rhat i s ≤ target i s}) L →
      TendstoInMeasure Q target L (fun _ => starR μ D t) →
      ∀ η : ℝ, 0 < η →
        ENNReal.ofReal (1 - γ) ≤
          liminf (fun i => Q {s | ∃ (l P : ℕ) (β : V P),
            rhat i s - η ≤ score μ D t (rule D g B ξ l P β t)}) L := by
  obtain ⟨hanti, herrT, -, -, -⟩ := paper_prop_history_iii μ D hD t hd
  have hF := F_le D hD.Xm t
  have hY := hD.Y2 t
  have hf2 : MemLp (f μ D t) 2 μ := hY.condExp one_le_two
  filter_upwards [hA] with ξ hξ
  intro Q _ γ rhat target hcov hconv η hη
  have hDη : 0 < den μ D t * η / 8 := by positivity
  obtain ⟨l, hl⟩ := (herrT.eventually_lt_const hDη).exists
  obtain ⟨P, β, hPβ⟩ := hξ l _ hDη
  set h := rule D g B ξ l P β t with hh_def
  have hh2 : MemLp h 2 μ := memLp_net D hD hg t l β _
  have hhm : Measurable[F D t] h :=
    (net_cont hg β _).measurable.comp (measurable_win_F D t l)
  have hfl2 : MemLp (fl μ D t l) 2 μ := hY.condExp one_le_two
  have hle : loss μ (f μ D t) h ≤ 2 * err μ D t l + 2 * loss μ (fl μ D t l) h := by
    unfold err loss
    have i1 : Integrable (fun ω => 2 * (f μ D t ω - fl μ D t l ω) ^ 2) μ :=
      ((hf2.sub hfl2).integrable_sq).const_mul 2
    have i2 : Integrable (fun ω => 2 * (fl μ D t l ω - h ω) ^ 2) μ :=
      ((hfl2.sub hh2).integrable_sq).const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (hf2.sub hh2).integrable_sq (i1.add i2) fun ω => ?_
    nlinarith [sq_nonneg (f μ D t ω + h ω - 2 * fl μ D t l ω)]
  have hloss : loss μ (f μ D t) h < den μ D t * (η / 2) := by
    have := hPβ t
    linarith
  have hscore := paper_prop_history_ii μ D hD t hd h hhm hh2
  have hc : starR μ D t - η / 2 < score μ D t h := by
    rw [hscore]
    have : loss μ (f μ D t) h / den μ D t < η / 2 := by
      rw [div_lt_iff₀ hd]; linarith
    linarith
  exact transfer hη hcov hconv hc fun i s hs => ⟨l, P, β, hs⟩

/-- **Proposition L.1(v)**, given the named input `Assumed.Hornik1991Thm1L2` (through part
(iv)). Let `g ∈ {tanh, ReLU}`, let the weights `w_k^{(ℓ)}` be i.i.d. `N(0, I_{q_ℓ+1})` as in
(iv), and let `E[y_{t+1}²] > 0`. Then for `ν`-almost every draw `ξ` of the weights the
following holds for every confidence procedure, which may use the draw: for every
probability measure `Q` on the sample space (probabilities computed given the draw), every
`γ`, and all `rhat i`, `target i` (`R̂_γ` and `R̃²_*` along a nontrivial filter `L`, e.g.
`T, T_OOS → ∞`) such that `rhat i` is an asymptotic `(1 − γ)` lower confidence bound for
`target i` under `Q` and `target i → R_*²` in `Q`-probability, and for every `η > 0`,
`liminf_L Q(R²(h) ≥ R̂_γ − η for some ℓ, P, β, with h as in (iv)) ≥ 1 − γ`.
A procedure that does not use the draws is the special case of a constant family (see the
`example` below). -/
theorem _root_.LimitsToLearning.paper_prop_history_v
    (hHornik : Assumed.Hornik1991Thm1L2)
    {ι : Type} (L : Filter ι) [L.NeBot]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (D : Data Ω d) (hD : Hyp μ D) (t : ℤ) (hd : 0 < den μ D t)
    (g : ℝ → ℝ) (hg : Valid g) (B : Bank Ξ d) (hB : ∀ l, IID ν (B l)) :
    ∀ᵐ ξ ∂ν, ∀ (Q : Measure Λ) [IsProbabilityMeasure Q] (γ : ℝ) (rhat target : ι → Λ → ℝ),
      ENNReal.ofReal (1 - γ) ≤ liminf (fun i => Q {s | rhat i s ≤ target i s}) L →
      TendstoInMeasure Q target L (fun _ => starR μ D t) →
      ∀ η : ℝ, 0 < η →
        ENNReal.ofReal (1 - γ) ≤
          liminf (fun i => Q {s | ∃ (l P : ℕ) (β : V P),
            rhat i s - η ≤ score μ D t (rule D g B ξ l P β t)}) L :=
  LimitsToLearning.prop_history_v_of_approx L μ ν D hD t hd g hg B
    (LimitsToLearning.paper_prop_history_iv hHornik μ ν D hD g hg B hB)

/-- The fixed-procedure case: a procedure `rhat`, `target` and a law `Q` chosen before the
draw, with coverage and convergence under `Q`, is the special case of
`paper_prop_history_v` in which the procedure does not depend on the draw. -/
example (hHornik : Assumed.Hornik1991Thm1L2)
    {ι : Type} (L : Filter ι) [L.NeBot]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (D : Data Ω d) (hD : Hyp μ D) (t : ℤ) (hd : 0 < den μ D t)
    (g : ℝ → ℝ) (hg : Valid g) (B : Bank Ξ d) (hB : ∀ l, IID ν (B l))
    (γ : ℝ) (rhat target : ι → Λ → ℝ)
    (hcov : ENNReal.ofReal (1 - γ) ≤ liminf (fun i => Q {s | rhat i s ≤ target i s}) L)
    (hconv : TendstoInMeasure Q target L (fun _ => starR μ D t)) :
    ∀ᵐ ξ ∂ν, ∀ η : ℝ, 0 < η →
      ENNReal.ofReal (1 - γ) ≤
        liminf (fun i => Q {s | ∃ (l P : ℕ) (β : V P),
          rhat i s - η ≤ score μ D t (rule D g B ξ l P β t)}) L :=
  (LimitsToLearning.paper_prop_history_v hHornik L μ ν D hD t hd g hg B hB).mono
    fun _ hξ => hξ Q γ rhat target hcov hconv

end LimitsToLearning.History
