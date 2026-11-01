module

public import RequestProject.Jorgenson.Gluing.DirichletCancelForm

/-!
# Concrete Dirichlet splittings, part 2: eigenfamilies of the pieces (T5)

The pieces of a cut surface need eigenfamilies (`hδ_of_formData`: `eX`, `eA`, `eC`). They are
**compressions** of an eigenfamily of the whole cut surface: if `G J = J G₁` for an isometry
`J : H₁ → H` and symmetric `G`, then `J* G = G₁ J*`, so `J*` maps eigenvectors of `G` to
eigenvectors of `G₁`; the eigenspaces of `G₁` (each with a Hilbert basis, `exists_hilbertBasis`)
are mutually orthogonal (symmetry), and they span `H₁` densely because the eigenvectors `c_k` of
`G` satisfy Parseval (`y ⊥ all eigenspaces ⇒ ⟪c_k, J y⟫ = ⟪J* c_k, y⟫ = 0 ⇒ J y = 0`).
No compactness is needed beyond the existence of the total eigenfamily.

* `EigenFamily.compress`: the eigenfamily of `G₁`, indexed by `Σ μ, (basis of ker (G₁ − μ))`,
  with eigenvalue `μ`.
* `CoerciveForm.Split.eigenFamily₁/₂`: for a split Dirichlet form, eigenfamilies of the two
  component resolvents from one of the total resolvent; `pieceEigenvalue`: the
  `Δ`-eigenvalues `m = μ⁻¹ − s`, so that `ev = (s + m)⁻¹` (`compress_ev_eq`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.DirichletCancel

variable {H H₁ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

namespace EigenFamily

/-- The eigenspace `ker (A₁ − μ)` as a closed submodule. -/
def eigSub (A₁ : H₁ →L[ℝ] H₁) (μ : ℝ) : Submodule ℝ H₁ :=
  LinearMap.ker ((A₁ - μ • ContinuousLinearMap.id ℝ H₁ : H₁ →L[ℝ] H₁) : H₁ →ₗ[ℝ] H₁)

instance (A₁ : H₁ →L[ℝ] H₁) (μ : ℝ) : CompleteSpace (eigSub A₁ μ) := by
  unfold eigSub; infer_instance

theorem apply_of_mem_eigSub {A₁ : H₁ →L[ℝ] H₁} {μ : ℝ} {x : H₁} (hx : x ∈ eigSub A₁ μ) :
    A₁ x = μ • x := by
  have : (A₁ - μ • ContinuousLinearMap.id ℝ H₁) x = 0 := hx
  simpa [sub_eq_zero] using this

theorem mem_eigSub {A₁ : H₁ →L[ℝ] H₁} {μ : ℝ} {x : H₁} (hx : A₁ x = μ • x) :
    x ∈ eigSub A₁ μ := by
  change (A₁ - μ • ContinuousLinearMap.id ℝ H₁) x = 0
  simp [hx]

/-- The index set of a Hilbert basis of `ker (A₁ − μ)`. -/
def eigIdx (A₁ : H₁ →L[ℝ] H₁) (μ : ℝ) : Set (eigSub A₁ μ) :=
  Classical.choose (exists_hilbertBasis ℝ (eigSub A₁ μ))

/-- A Hilbert basis of `ker (A₁ − μ)`. -/
def eigBasis (A₁ : H₁ →L[ℝ] H₁) (μ : ℝ) : HilbertBasis (eigIdx A₁ μ) ℝ (eigSub A₁ μ) :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℝ (eigSub A₁ μ)))

/-- The index type of the compressed eigenfamily. -/
abbrev CompressIdx (A₁ : H₁ →L[ℝ] H₁) : Type _ := Σ μ : ℝ, eigIdx A₁ μ

/-- The compressed eigenvectors. -/
def compressVec (A₁ : H₁ →L[ℝ] H₁) (p : CompressIdx A₁) : H₁ := (eigBasis A₁ p.1 p.2 : H₁)

theorem compressVec_mem (A₁ : H₁ →L[ℝ] H₁) (p : CompressIdx A₁) :
    compressVec A₁ p ∈ eigSub A₁ p.1 := (eigBasis A₁ p.1 p.2).2

theorem inner_eq_zero_of_eig {A₁ : H₁ →L[ℝ] H₁} (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric)
    {μ μ' : ℝ} (h : μ ≠ μ') {x y : H₁} (hx : x ∈ eigSub A₁ μ) (hy : y ∈ eigSub A₁ μ') :
    ⟪x, y⟫_ℝ = 0 := by
  have e := hA₁ x y
  change ⟪A₁ x, y⟫_ℝ = ⟪x, A₁ y⟫_ℝ at e
  rw [apply_of_mem_eigSub hx, apply_of_mem_eigSub hy, real_inner_smul_left,
    real_inner_smul_right] at e
  have : (μ - μ') * ⟪x, y⟫_ℝ = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (sub_eq_zero.1 h') h
  · exact h'

theorem compressVec_orthonormal {A₁ : H₁ →L[ℝ] H₁} (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric) :
    Orthonormal ℝ (compressVec A₁) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨μ, a⟩ ⟨μ', b⟩
  by_cases hμ : μ = μ'
  · subst hμ
    have h := orthonormal_iff_ite.1 (eigBasis A₁ μ).orthonormal a b
    change ⟪((eigBasis A₁ μ a : eigSub A₁ μ) : H₁), ((eigBasis A₁ μ b : eigSub A₁ μ) : H₁)⟫_ℝ = _
    rw [← Submodule.coe_inner, h]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg]
      intro h'
      exact hab (eq_of_heq (Sigma.mk.inj h').2)
  · rw [if_neg (fun h' => hμ (Sigma.mk.inj h').1)]
    exact inner_eq_zero_of_eig hA₁ hμ (compressVec_mem A₁ ⟨μ, a⟩) (compressVec_mem A₁ ⟨μ', b⟩)

variable {A : H →L[ℝ] H} {A₁ : H₁ →L[ℝ] H₁} {κ : Type*}

/-- `J* A = A₁ J*` from `A J = J A₁` (symmetric `A`, `A₁`, isometric `J`). -/
theorem adjoint_comm (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric)
    (J : H₁ →L[ℝ] H) (hAJ : ∀ x, A (J x) = J (A₁ x)) (x : H) :
    adjoint J (A x) = A₁ (adjoint J x) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [adjoint_inner_left]
  have e1 := hA x (J z)
  change ⟪A x, J z⟫_ℝ = ⟪x, A (J z)⟫_ℝ at e1
  have e2 := hA₁ (adjoint J x) z
  change ⟪A₁ (adjoint J x), z⟫_ℝ = ⟪adjoint J x, A₁ z⟫_ℝ at e2
  rw [e1, hAJ, e2, adjoint_inner_left]

theorem compress_total (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric) (J : H₁ →L[ℝ] H)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ) (hAJ : ∀ x, A (J x) = J (A₁ x))
    (c : EigenFamily A κ) :
    (Submodule.span ℝ (Set.range (compressVec A₁)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  -- `y` is orthogonal to every eigenspace of `A₁`
  have hperp : ∀ (μ : ℝ) (w : eigSub A₁ μ), ⟪(w : H₁), y⟫_ℝ = 0 := by
    intro μ w
    let f : eigSub A₁ μ →L[ℝ] ℝ := (innerSL ℝ y).comp (eigSub A₁ μ).subtypeL
    have hf : f = 0 := by
      have hd : Dense ((Submodule.span ℝ (Set.range (eigBasis A₁ μ)) : Submodule ℝ _) :
          Set (eigSub A₁ μ)) :=
        Submodule.dense_iff_topologicalClosure_eq_top.2 (eigBasis A₁ μ).dense_span
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨i, rfl⟩
      change ⟪y, ((eigBasis A₁ μ i : eigSub A₁ μ) : H₁)⟫_ℝ = 0
      rw [real_inner_comm]
      exact hy _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
    have := congrArg (fun g : eigSub A₁ μ →L[ℝ] ℝ => g w) hf
    change ⟪y, (w : H₁)⟫_ℝ = 0 at this
    rw [real_inner_comm]; exact this
  -- hence `J y ⊥ c_k` for all `k`
  have hck : ∀ k, ⟪c.vec k, J y⟫_ℝ = 0 := by
    intro k
    rw [← adjoint_inner_left]
    have hmem : adjoint J (c.vec k) ∈ eigSub A₁ (c.ev k) := by
      apply mem_eigSub
      rw [← adjoint_comm hA hA₁ J hAJ, c.apply_vec, map_smul]
    exact hperp _ ⟨_, hmem⟩
  have hs := c.parseval (J y)
  simp only [hck, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hs
  have h0 : ‖J y‖ ^ 2 = 0 := hs.unique hasSum_zero
  have hJy : ‖J y‖ = ‖y‖ := by
    have := hJ y y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rw [hJy] at h0
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)

/-- The Hilbert eigenbasis of `A₁` obtained by compression. -/
def compressBasis (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric) (J : H₁ →L[ℝ] H)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ) (hAJ : ∀ x, A (J x) = J (A₁ x))
    (c : EigenFamily A κ) : HilbertBasis (CompressIdx A₁) ℝ H₁ :=
  HilbertBasis.mkOfOrthogonalEqBot (compressVec_orthonormal hA₁)
    (compress_total hA hA₁ J hJ hAJ c)

/-- **The compressed eigenfamily**: `G₁` has an eigenfamily as soon as `G` does. -/
def compress (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric) (J : H₁ →L[ℝ] H)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ) (hAJ : ∀ x, A (J x) = J (A₁ x))
    (c : EigenFamily A κ) : EigenFamily A₁ (CompressIdx A₁) :=
  EigenFamily.ofHilbertBasis (compressBasis hA hA₁ J hJ hAJ c) (fun p => p.1) fun p => by
    rw [compressBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact apply_of_mem_eigSub (compressVec_mem A₁ p)

theorem compress_ev (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA₁ : (A₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric) (J : H₁ →L[ℝ] H)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ) (hAJ : ∀ x, A (J x) = J (A₁ x))
    (c : EigenFamily A κ) (p : CompressIdx A₁) :
    (compress hA hA₁ J hJ hAJ c).ev p = p.1 := rfl

end EigenFamily

/-! ### Eigenfamilies of the components of a split Dirichlet form -/

namespace CoerciveForm

variable {W W₁ W₂ H₂ : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {F : CoerciveForm W H} {F₁ : CoerciveForm W₁ H₁} {F₂ : CoerciveForm W₂ H₂} {κ : Type*}

/-- The `Δ`-eigenvalue `m = μ⁻¹ − s` of a resolvent eigenvalue `μ` of `(s + Δ)⁻¹`. -/
def pieceEigenvalue (s : ℝ) {A₁ : H₁ →L[ℝ] H₁} (p : EigenFamily.CompressIdx A₁) : ℝ :=
  p.1⁻¹ - s

theorem compress_ev_eq (s : ℝ) {A₁ : H₁ →L[ℝ] H₁} (p : EigenFamily.CompressIdx A₁) :
    p.1 = (s + pieceEigenvalue s p)⁻¹ := by
  rw [pieceEigenvalue, add_sub_cancel, inv_inv]

/-- **Eigenfamily of the first component** of a split Dirichlet form. -/
def Split.eigenFamily₁ (S : Split F F₁ F₂) (c : EigenFamily F.resolvent κ) :
    EigenFamily F₁.resolvent (EigenFamily.CompressIdx F₁.resolvent) :=
  EigenFamily.compress F.resolvent_isSymmetric F₁.resolvent_isSymmetric S.O.J₁ S.O.inner₁
    S.resolvent_J₁ c

/-- **Eigenfamily of the second component** of a split Dirichlet form. -/
def Split.eigenFamily₂ (S : Split F F₁ F₂) (c : EigenFamily F.resolvent κ) :
    EigenFamily F₂.resolvent (EigenFamily.CompressIdx F₂.resolvent) :=
  EigenFamily.compress F.resolvent_isSymmetric F₂.resolvent_isSymmetric S.O.J₂ S.O.inner₂
    S.resolvent_J₂ c

theorem Split.eigenFamily₁_ev (S : Split F F₁ F₂) (c : EigenFamily F.resolvent κ) (s : ℝ)
    (p : EigenFamily.CompressIdx F₁.resolvent) :
    (S.eigenFamily₁ c).ev p = (s + pieceEigenvalue s p)⁻¹ := compress_ev_eq s p

theorem Split.eigenFamily₂_ev (S : Split F F₁ F₂) (c : EigenFamily F.resolvent κ) (s : ℝ)
    (p : EigenFamily.CompressIdx F₂.resolvent) :
    (S.eigenFamily₂ c).ev p = (s + pieceEigenvalue s p)⁻¹ := compress_ev_eq s p

end CoerciveForm

end ArithCoh.Jorgenson.Gluing.DirichletCancel
