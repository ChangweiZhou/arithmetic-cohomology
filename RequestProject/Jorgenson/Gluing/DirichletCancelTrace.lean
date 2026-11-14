module

public import RequestProject.Jorgenson.Gluing.KreinHeat

/-!
# Dirichlet cancellation, part 1: spectral sums are basis independent and add over splittings

Target T5 of `docs/Jorgenson/ROADMAP.md` ("Path to `hdd` (B6)"): the hypothesis

  `hδ : ∀ t, 0 < t → δ₁ t - δ₀ t - δ₁' t + δ₀' t = 0`

of `KreinHeat.laplace_doubleDifference_eq_sum_trace`, where `δ` are the Dirichlet heat traces
`spectralTrace m` of the four cut surfaces (fibres `fibᵢ = X°ᵢ ∪_Σ Ann`, capped bases
`capᵢ = X°ᵢ ∪_Σ (Cap ⊔ Cap)`), with `m` the Dirichlet eigenvalues read off a Hilbert eigenbasis
of the Dirichlet resolvent (`hGD` in `ClosedForm.trace_dtnInv_deriv_eq_laplace`).

This file is the spectral half; everything is abstract (real Hilbert spaces).

* `EigenFamily A ι`: unit vectors `dᵢ` with `A dᵢ = aᵢ dᵢ` satisfying Parseval
  `Σ ⟪dᵢ, x⟫² = ‖x‖²` (e.g. a Hilbert eigenbasis, `EigenFamily.ofHilbertBasis`).
* `EigenFamily.ev_eq_of_inner_ne_zero`: for symmetric `A`, eigenvectors of two families that are
  not orthogonal have the same eigenvalue.
* `EigenFamily.tsum_ennreal_eq` (**basis independence**): for symmetric `A`, two eigenfamilies
  and any `φ : ℝ → ℝ≥0∞`, `Σᵢ φ(aᵢ) = Σₖ φ(a'ₖ)`. Real versions `tsum_eq` and `summable_iff`
  for `φ ≥ 0` (no summability hypothesis needed for `tsum_eq`).
* `OrthoSplit H₁ H₂ H`: an orthogonal direct-sum decomposition `H = J₁ H₁ ⊕ J₂ H₂` by
  isometries. `EigenFamily.sum`: if `A Jₖ = Jₖ Aₖ`, eigenfamilies of `A₁, A₂` give an
  eigenfamily of `A` indexed by `ι₁ ⊕ ι₂`; hence (`tsum_ennreal_eq_add`, `tsum_eq_add`)
  spectral sums **add over the splitting**.
* `EigenFamily.transport`: a unitary `U : H ≃ₗᵢ H'` with `A' U = U A` carries eigenfamilies,
  so spectral sums are **equal for unitarily equivalent operators** (`tsum_eq_of_transport`).
* Heat traces of resolvent eigenvalues: `resolventHeat s t g = exp(-t(g⁻¹ - s))`, so that an
  eigenvalue `(s + m)⁻¹` of `(s + Δ)⁻¹` gives `exp(-t m)` (`resolventHeat_inv`), and
  `spectralTrace_eq_tsum_resolventHeat`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal
open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.DirichletCancel

open ArithCoh.Archimedean.HeatZetaBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A Parseval family of unit eigenvectors of `A` (e.g. a Hilbert eigenbasis). -/
structure EigenFamily (A : H →L[ℝ] H) (ι : Type*) where
  /-- The eigenvectors. -/
  vec : ι → H
  /-- The eigenvalues. -/
  ev : ι → ℝ
  norm_vec : ∀ i, ‖vec i‖ = 1
  parseval : ∀ x, HasSum (fun i => ⟪vec i, x⟫_ℝ ^ 2) (‖x‖ ^ 2)
  apply_vec : ∀ i, A (vec i) = ev i • vec i

namespace EigenFamily

variable {A : H →L[ℝ] H} {ι κ : Type*}

/-- A Hilbert eigenbasis is an eigenfamily. -/
def ofHilbertBasis (b : HilbertBasis ι ℝ H) (a : ι → ℝ) (hb : ∀ i, A (b i) = a i • b i) :
    EigenFamily A ι where
  vec := b
  ev := a
  norm_vec := b.orthonormal.1
  parseval := KreinHeat.SortedEigenbasis.hasSum_sq_inner b
  apply_vec := hb

theorem ofReal_tsum_parseval (e : EigenFamily A ι) (x : H) :
    ∑' i, ENNReal.ofReal (⟪e.vec i, x⟫_ℝ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (e.parseval x).summable,
    (e.parseval x).tsum_eq]

/-- Non-orthogonal eigenvectors of a symmetric operator have the same eigenvalue. -/
theorem ev_eq_of_inner_ne_zero (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (e : EigenFamily A ι)
    (f : EigenFamily A κ) {i : ι} {k : κ} (h : ⟪f.vec k, e.vec i⟫_ℝ ≠ 0) : e.ev i = f.ev k := by
  have h1 : ⟪f.vec k, A (e.vec i)⟫_ℝ = e.ev i * ⟪f.vec k, e.vec i⟫_ℝ := by
    rw [e.apply_vec, inner_smul_right]
  have h2 : ⟪A (f.vec k), e.vec i⟫_ℝ = f.ev k * ⟪f.vec k, e.vec i⟫_ℝ := by
    rw [f.apply_vec, inner_smul_left]; simp
  have h3 : ⟪A (f.vec k), e.vec i⟫_ℝ = ⟪f.vec k, A (e.vec i)⟫_ℝ := hA _ _
  rw [h1, h2] at h3
  exact (mul_right_cancel₀ h h3).symm

/-- **Basis independence of spectral sums** (`[0, ∞]`-valued). -/
theorem tsum_ennreal_eq (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (e : EigenFamily A ι)
    (f : EigenFamily A κ) (φ : ℝ → ℝ≥0∞) :
    ∑' i, φ (e.ev i) = ∑' k, φ (f.ev k) := by
  have hpt : ∀ i k, φ (e.ev i) * ENNReal.ofReal (⟪f.vec k, e.vec i⟫_ℝ ^ 2) =
      φ (f.ev k) * ENNReal.ofReal (⟪e.vec i, f.vec k⟫_ℝ ^ 2) := by
    intro i k
    rw [real_inner_comm (f.vec k) (e.vec i)]
    by_cases h : ⟪f.vec k, e.vec i⟫_ℝ = 0
    · simp [h]
    · rw [ev_eq_of_inner_ne_zero hA e f h]
  calc ∑' i, φ (e.ev i)
      = ∑' i, ∑' k, φ (e.ev i) * ENNReal.ofReal (⟪f.vec k, e.vec i⟫_ℝ ^ 2) := by
        refine tsum_congr fun i => ?_
        rw [ENNReal.tsum_mul_left, f.ofReal_tsum_parseval, e.norm_vec]; simp
    _ = ∑' i, ∑' k, φ (f.ev k) * ENNReal.ofReal (⟪e.vec i, f.vec k⟫_ℝ ^ 2) := by
        simp only [hpt]
    _ = ∑' k, ∑' i, φ (f.ev k) * ENNReal.ofReal (⟪e.vec i, f.vec k⟫_ℝ ^ 2) := ENNReal.tsum_comm
    _ = ∑' k, φ (f.ev k) := by
        refine tsum_congr fun k => ?_
        rw [ENNReal.tsum_mul_left, e.ofReal_tsum_parseval, f.norm_vec]; simp

/-- Real-valued spectral sums of a nonnegative function: the `[0,∞]` sum is `ofReal` of it. -/
theorem tsum_toReal_ofReal {α : Type*} {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑' a, g a = (∑' a, ENNReal.ofReal (g a)).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun a => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun a => (ENNReal.toReal_ofReal (hg a)).symm

theorem summable_iff_ofReal {α : Type*} {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    Summable g ↔ ∑' a, ENNReal.ofReal (g a) ≠ ∞ := by
  constructor
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hg hs]; exact ENNReal.ofReal_ne_top
  · intro h
    have := ENNReal.summable_toReal h
    simpa [ENNReal.toReal_ofReal (hg _)] using this

/-- **Basis independence**, real form (no summability hypothesis). -/
theorem tsum_eq (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (e : EigenFamily A ι) (f : EigenFamily A κ)
    {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) : ∑' i, φ (e.ev i) = ∑' k, φ (f.ev k) := by
  rw [tsum_toReal_ofReal (fun i => hφ _), tsum_toReal_ofReal (fun k => hφ _),
    tsum_ennreal_eq hA e f (fun x => ENNReal.ofReal (φ x))]

theorem summable_iff (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (e : EigenFamily A ι)
    (f : EigenFamily A κ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    Summable (fun i => φ (e.ev i)) ↔ Summable (fun k => φ (f.ev k)) := by
  rw [summable_iff_ofReal (fun i => hφ _), summable_iff_ofReal (fun k => hφ _),
    tsum_ennreal_eq hA e f (fun x => ENNReal.ofReal (φ x))]

/-! ### Transport by a unitary -/

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- A unitary intertwiner `A' U = U A` carries eigenfamilies. -/
def transport {A' : H' →L[ℝ] H'} (e : EigenFamily A ι) (U : H ≃ₗᵢ[ℝ] H')
    (hU : ∀ x, A' (U x) = U (A x)) : EigenFamily A' ι where
  vec i := U (e.vec i)
  ev := e.ev
  norm_vec i := by rw [LinearIsometryEquiv.norm_map, e.norm_vec]
  parseval x := by
    have h := e.parseval (U.symm x)
    rw [LinearIsometryEquiv.norm_map] at h
    refine h.congr_fun fun i => ?_
    rw [← LinearIsometryEquiv.inner_map_map U, LinearIsometryEquiv.apply_symm_apply]
  apply_vec i := by rw [hU, e.apply_vec, map_smul]

/-- **Unitarily equivalent symmetric operators have equal spectral sums.** -/
theorem tsum_eq_of_transport {A' : H' →L[ℝ] H'} (hA' : (A' : H' →ₗ[ℝ] H').IsSymmetric)
    (e : EigenFamily A ι) (f : EigenFamily A' κ) (U : H ≃ₗᵢ[ℝ] H')
    (hU : ∀ x, A' (U x) = U (A x)) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑' i, φ (e.ev i) = ∑' k, φ (f.ev k) :=
  tsum_eq hA' (e.transport U hU) f hφ

end EigenFamily

/-! ### Orthogonal splittings -/

/-- An orthogonal direct-sum decomposition `H = J₁ H₁ ⊕ J₂ H₂` by isometries. -/
structure OrthoSplit (H₁ H₂ H : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The first inclusion. -/
  J₁ : H₁ →L[ℝ] H
  /-- The second inclusion. -/
  J₂ : H₂ →L[ℝ] H
  inner₁ : ∀ x y, ⟪J₁ x, J₁ y⟫_ℝ = ⟪x, y⟫_ℝ
  inner₂ : ∀ x y, ⟪J₂ x, J₂ y⟫_ℝ = ⟪x, y⟫_ℝ
  orth : ∀ x y, ⟪J₁ x, J₂ y⟫_ℝ = 0
  complete : ∀ x, J₁ (adjoint J₁ x) + J₂ (adjoint J₂ x) = x

namespace OrthoSplit

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (O : OrthoSplit H₁ H₂ H)

theorem norm_sq (x : H) : ‖x‖ ^ 2 = ‖adjoint O.J₁ x‖ ^ 2 + ‖adjoint O.J₂ x‖ ^ 2 := by
  have h : ⟪O.J₁ (adjoint O.J₁ x) + O.J₂ (adjoint O.J₂ x), x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [O.complete x]
  rw [inner_add_left, ← adjoint_inner_right O.J₁ (adjoint O.J₁ x) x,
    ← adjoint_inner_right O.J₂ (adjoint O.J₂ x) x] at h
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← h]

theorem norm_J₁ (x : H₁) : ‖O.J₁ x‖ = ‖x‖ := by
  have := O.inner₁ x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem norm_J₂ (x : H₂) : ‖O.J₂ x‖ = ‖x‖ := by
  have := O.inner₂ x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem orth' (x : H₂) (y : H₁) : ⟪O.J₂ x, O.J₁ y⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact O.orth y x

end OrthoSplit

namespace EigenFamily

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {A : H →L[ℝ] H} {A₁ : H₁ →L[ℝ] H₁} {A₂ : H₂ →L[ℝ] H₂} {ι₁ ι₂ κ : Type*}

/-- **Decoupling.** If `A Jₖ = Jₖ Aₖ` for an orthogonal splitting, eigenfamilies of the two
pieces give an eigenfamily of `A` indexed by the disjoint union. -/
def sum (O : OrthoSplit H₁ H₂ H) (h₁ : ∀ x, A (O.J₁ x) = O.J₁ (A₁ x))
    (h₂ : ∀ x, A (O.J₂ x) = O.J₂ (A₂ x)) (e₁ : EigenFamily A₁ ι₁) (e₂ : EigenFamily A₂ ι₂) :
    EigenFamily A (ι₁ ⊕ ι₂) where
  vec := Sum.elim (fun i => O.J₁ (e₁.vec i)) (fun i => O.J₂ (e₂.vec i))
  ev := Sum.elim e₁.ev e₂.ev
  norm_vec := by
    rintro (i | i)
    · simp [O.norm_J₁, e₁.norm_vec]
    · simp [O.norm_J₂, e₂.norm_vec]
  parseval x := by
    rw [O.norm_sq x]
    refine HasSum.sum ?_ ?_
    · refine (e₁.parseval (adjoint O.J₁ x)).congr_fun fun i => ?_
      simp [adjoint_inner_right]
    · refine (e₂.parseval (adjoint O.J₂ x)).congr_fun fun i => ?_
      simp [adjoint_inner_right]
  apply_vec := by
    rintro (i | i)
    · simp [h₁, e₁.apply_vec]
    · simp [h₂, e₂.apply_vec]

/-- **Spectral sums add over an orthogonal splitting** (`[0, ∞]`-valued). -/
theorem tsum_ennreal_eq_add (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (c : EigenFamily A κ)
    (O : OrthoSplit H₁ H₂ H) (h₁ : ∀ x, A (O.J₁ x) = O.J₁ (A₁ x))
    (h₂ : ∀ x, A (O.J₂ x) = O.J₂ (A₂ x)) (e₁ : EigenFamily A₁ ι₁) (e₂ : EigenFamily A₂ ι₂)
    (φ : ℝ → ℝ≥0∞) :
    ∑' k, φ (c.ev k) = ∑' i, φ (e₁.ev i) + ∑' i, φ (e₂.ev i) := by
  rw [← tsum_ennreal_eq hA (sum O h₁ h₂ e₁ e₂) c φ]
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

/-- **Spectral sums add over an orthogonal splitting**, real form: if the total sum converges,
so do the two pieces, and it is their sum. -/
theorem tsum_eq_add (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (c : EigenFamily A κ)
    (O : OrthoSplit H₁ H₂ H) (h₁ : ∀ x, A (O.J₁ x) = O.J₁ (A₁ x))
    (h₂ : ∀ x, A (O.J₂ x) = O.J₂ (A₂ x)) (e₁ : EigenFamily A₁ ι₁) (e₂ : EigenFamily A₂ ι₂)
    {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hs : Summable fun k => φ (c.ev k)) :
    Summable (fun i => φ (e₁.ev i)) ∧ Summable (fun i => φ (e₂.ev i)) ∧
      ∑' k, φ (c.ev k) = ∑' i, φ (e₁.ev i) + ∑' i, φ (e₂.ev i) := by
  have hE := tsum_ennreal_eq_add hA c O h₁ h₂ e₁ e₂ (fun x => ENNReal.ofReal (φ x))
  have hfin := (summable_iff_ofReal (fun k => hφ (c.ev k))).1 hs
  rw [hE] at hfin
  have hf₁ : ∑' i, ENNReal.ofReal (φ (e₁.ev i)) ≠ ∞ := fun h => hfin (by simp [h])
  have hf₂ : ∑' i, ENNReal.ofReal (φ (e₂.ev i)) ≠ ∞ := fun h => hfin (by simp [h])
  refine ⟨(summable_iff_ofReal (fun i => hφ _)).2 hf₁, (summable_iff_ofReal (fun i => hφ _)).2 hf₂,
    ?_⟩
  rw [tsum_toReal_ofReal (fun k => hφ _), tsum_toReal_ofReal (fun i => hφ _),
    tsum_toReal_ofReal (fun i => hφ _), hE, ENNReal.toReal_add hf₁ hf₂]

end EigenFamily

/-! ### Heat traces from resolvent eigenvalues -/

/-- The heat weight of a resolvent eigenvalue: `g = (s + m)⁻¹ ↦ e^{-t m}`. -/
def resolventHeat (s t g : ℝ) : ℝ := Real.exp (-t * (g⁻¹ - s))

theorem resolventHeat_nonneg (s t g : ℝ) : 0 ≤ resolventHeat s t g := (Real.exp_pos _).le

theorem resolventHeat_inv {s t m : ℝ} :
    resolventHeat s t (s + m)⁻¹ = Real.exp (-t * m) := by
  rw [resolventHeat, inv_inv, add_sub_cancel_left]

/-- `spectralTrace m t = Σ resolventHeat s t ((s + mⱼ)⁻¹)`. -/
theorem spectralTrace_eq_tsum_resolventHeat {ι : Type*} (m : ι → ℝ) (s t : ℝ) :
    spectralTrace m t = ∑' j, resolventHeat s t (s + m j)⁻¹ := by
  rw [spectralTrace]
  exact tsum_congr fun j => resolventHeat_inv.symm

end ArithCoh.Jorgenson.Gluing.DirichletCancel
