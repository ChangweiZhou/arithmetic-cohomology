module

public import RequestProject.Jorgenson.Gluing.KreinAtlasForm
public import RequestProject.Jorgenson.Gluing.DirichletCancelForm
public import RequestProject.Archimedean.Imported.EllipticPDE.CompactSelfAdjointSpectrum
public import RequestProject.Archimedean.OrthogonalFamilyHilbertBasis

/-!
# Spectral inputs (T4), part 2: realified eigenbases and the complex Dirichlet resolvent

The Krein/heat theorems of `Gluing/KreinHeat.lean` live on *real* Hilbert spaces (the
realification `Realify E` of the AtlasPort `L²`), while the spectral theorem available in the
repository (`ContinuousLinearMap.topologicalClosure_iSup_eigenspaces_eq_top`, imported from
EllipticPDE) is for *complex* compact self-adjoint operators. This file bridges the two.

* `realifyVec b` / `realifyBasis b`: a complex Hilbert basis `bᵢ` of `E` gives the real Hilbert
  basis `{bᵢ, I bᵢ}` of `Realify E`, indexed by `ι × Bool`; `realify_map_apply`: real
  eigenvectors of `T` go to eigenvectors of `Realify.map T` (each eigenvalue twice);
  `hasSum_doubled`: heat traces double.
* `compactEigenBasis`: a compact symmetric injective complex operator has a Hilbert eigenbasis
  (indexed by `Σ μ, Fin (finrank (eigenspace μ))`) with real nonzero eigenvalues `μ.re`.
* `complexify A hA`: a real operator on `Realify E` commuting with `I` as a complex operator.
* For a graph form (`KreinAtlas.GraphData`) with a trace map whose kernel is `I`-stable
  (`IStable`, e.g. any `Realify.map` of a complex map: `iStable_map`):
  `dirichletResolvent_I` (`G_D` commutes with `I`), `dirichletComplex` (the complex Dirichlet
  resolvent), its compactness (`dirichletComplex_compact`, from compactness of the graph input
  `J`), symmetry, and injectivity under the density hypothesis `DirichletDense`
  (`ι(V₀)` is dense, i.e. `f ⊥ ι(ker γ) ⇒ f = 0`).
* `ClosedForm.dirichlet_eigen_bounds`: an eigenvalue `μ` of `G_D(s)` with `μ ≠ 0` has
  `0 < μ ≤ s⁻¹`, so `μ = (s + m)⁻¹`, `m = μ⁻¹ - s ≥ 0`.
* `dirichlet_realBasis`: **the Dirichlet Hilbert eigenbasis** `G_D cₖ = (s + mₖ)⁻¹ cₖ`, `mₖ ≥ 0`
  (the `hGD`-shape of `KreinHeat`, not yet sorted).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology Set Module.End

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein Realify

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### Realified Hilbert bases -/

/-- The realified family `{bᵢ, I bᵢ}`. -/
def realifyVec {ι : Type*} (b : ι → E) : ι × Bool → Realify E
  | (i, false) => up (b i)
  | (i, true) => up (Complex.I • b i)

theorem inner_up_I_left (x y : E) : ⟪up (Complex.I • x), up y⟫_ℝ = (⟪x, y⟫_ℂ).im := by
  rw [inner_up, inner_smul_left, Complex.conj_I]; simp

theorem inner_up_I_right (x y : E) : ⟪up x, up (Complex.I • y)⟫_ℝ = -(⟪x, y⟫_ℂ).im := by
  rw [inner_up, inner_smul_right]; simp

theorem inner_up_I_I (x y : E) :
    ⟪up (Complex.I • x), up (Complex.I • y)⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [inner_up, inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc]; simp

theorem realify_orthonormal {ι : Type*} (b : HilbertBasis ι ℂ E) :
    Orthonormal ℝ (realifyVec b) := by
  classical
  rw [orthonormal_iff_ite]
  have hb := orthonormal_iff_ite.1 b.orthonormal
  rintro ⟨i, β⟩ ⟨j, β'⟩
  cases β <;> cases β' <;> simp only [realifyVec]
  · rw [inner_up, hb]; by_cases h : i = j <;> simp [h]
  · rw [inner_up_I_right, hb]; by_cases h : i = j <;> simp [h]
  · rw [inner_up_I_left, hb]; by_cases h : i = j <;> simp [h]
  · rw [inner_up_I_I, hb]; by_cases h : i = j <;> simp [h]

theorem realify_span_orthogonal {ι : Type*} (b : HilbertBasis ι ℂ E) :
    (Submodule.span ℝ (Set.range (realifyVec b)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h0 : ∀ p, ⟪realifyVec b p, x⟫_ℝ = 0 := fun p =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self p)) hx
  have hc : ∀ i, ⟪b i, down x⟫_ℂ = 0 := by
    intro i
    have h1 := h0 (i, false)
    have h2 := h0 (i, true)
    simp only [realifyVec] at h1 h2
    rw [show x = up (down x) from rfl, inner_up] at h1
    rw [show x = up (down x) from rfl, inner_up_I_left] at h2
    exact Complex.ext h1 h2
  have : b.repr (down x) = 0 := by
    ext i
    rw [HilbertBasis.repr_apply_apply, hc i]; rfl
  have h := b.repr.injective (this.trans (map_zero b.repr).symm)
  exact h

/-- **The realified Hilbert basis** `{bᵢ, I bᵢ}` of `Realify E`. -/
def realifyBasis {ι : Type*} (b : HilbertBasis ι ℂ E) : HilbertBasis (ι × Bool) ℝ (Realify E) :=
  HilbertBasis.mkOfOrthogonalEqBot (realify_orthonormal b) (realify_span_orthogonal b)

@[simp] theorem realifyBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ E) (p : ι × Bool) :
    realifyBasis b p = realifyVec b p := by
  simp [realifyBasis]

/-- Real eigenvectors of `T` give eigenvectors of `Realify.map T`, each eigenvalue twice. -/
theorem realify_map_apply {ι : Type*} (T : E →L[ℂ] E) (b : ι → E) (μ : ι → ℝ)
    (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (p : ι × Bool) :
    Realify.map T (realifyVec b p) = μ p.1 • realifyVec b p := by
  obtain ⟨i, β⟩ := p
  cases β
  · simp only [realifyVec, Realify.map_apply, down_up, hb, up_smul]
  · simp only [realifyVec, Realify.map_apply, down_up, map_smul, hb, smul_comm Complex.I, up_smul]

/-- Doubling of spectral sums over `ι × Bool`. -/
theorem hasSum_doubled {ι : Type*} {g : ι → ℝ} {a : ℝ} (h : HasSum g a) :
    HasSum (fun p : ι × Bool => g p.1) (2 * a) := by
  have h2 : HasSum (Sum.elim g g) (a + a) := HasSum.sum (f := Sum.elim g g) h h
  let e : ι × Bool ≃ ι ⊕ ι := (Equiv.prodComm ι Bool).trans (Equiv.boolProdEquivSum ι)
  have h3 : HasSum (Sum.elim g g ∘ e) (a + a) := e.hasSum_iff.2 h2
  rw [two_mul]
  refine h3.congr_fun fun p => ?_
  obtain ⟨i, β⟩ := p
  cases β <;> rfl

theorem summable_doubled_iff {ι : Type*} {g : ι → ℝ} :
    Summable (fun p : ι × Bool => g p.1) ↔ Summable g := by
  constructor
  · intro h
    have := h.comp_injective (i := fun i : ι => (i, false)) (fun i j hij => by
      simpa using hij)
    exact this
  · intro h; exact (hasSum_doubled h.hasSum).summable

theorem tsum_doubled {ι : Type*} {g : ι → ℝ} (h : Summable g) :
    ∑' p : ι × Bool, g p.1 = 2 * ∑' i, g i :=
  (hasSum_doubled h.hasSum).tsum_eq

/-! ### The complex compact spectral theorem as a Hilbert basis -/

section Compact

variable (T : E →L[ℂ] E) (hT : IsCompactOperator T) (hsym : (T : E →ₗ[ℂ] E).IsSymmetric)
  (hinj : eigenspace (T : E →ₗ[ℂ] E) 0 = ⊥)

include hT hsym hinj

/-- The index type of the eigenbasis: an orthonormal basis of each eigenspace. -/
abbrev CompactEigenIndex : Type _ :=
  Σ μ : ℂ, Fin (Module.finrank ℂ (eigenspace (T : E →ₗ[ℂ] E) μ))

theorem compact_eigenspace_finiteDimensional (μ : ℂ) :
    FiniteDimensional ℂ (eigenspace (T : E →ₗ[ℂ] E) μ) := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [hinj]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ

/-- **Hilbert eigenbasis** of a compact symmetric injective complex operator. -/
def compactEigenBasis : HilbertBasis (CompactEigenIndex T) ℂ E :=
  haveI := compact_eigenspace_finiteDimensional T hT hsym hinj
  ArithCoh.Archimedean.orthogonalFamilyHilbertBasis (fun μ => eigenspace (T : E →ₗ[ℂ] E) μ)
    (fun μ => stdOrthonormalBasis ℂ (eigenspace (T : E →ₗ[ℂ] E) μ))
    hsym.orthogonalFamily_eigenspaces
    (ContinuousLinearMap.topologicalClosure_iSup_eigenspaces_eq_top hT hsym)

theorem compactEigenBasis_mem (i : CompactEigenIndex T) :
    compactEigenBasis T hT hsym hinj i ∈ eigenspace (T : E →ₗ[ℂ] E) i.1 := by
  haveI := compact_eigenspace_finiteDimensional T hT hsym hinj
  exact ArithCoh.Archimedean.orthogonalFamilyHilbertBasis_mem _ _ _ _ i

theorem compactEigenBasis_hasEigenvector (i : CompactEigenIndex T) :
    HasEigenvector (T : E →ₗ[ℂ] E) i.1 (compactEigenBasis T hT hsym hinj i) := by
  refine ⟨compactEigenBasis_mem T hT hsym hinj i, fun hz => ?_⟩
  have hn := (compactEigenBasis T hT hsym hinj).orthonormal.1 i
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem compactEigenBasis_eigenvalue_real (i : CompactEigenIndex T) : i.1 = (i.1.re : ℂ) := by
  have h := hsym.conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector (compactEigenBasis_hasEigenvector T hT hsym hinj i))
  exact (Complex.conj_eq_iff_re.1 h).symm

theorem compactEigenBasis_eigenvalue_ne_zero (i : CompactEigenIndex T) : i.1.re ≠ 0 := by
  intro h0
  have hv := compactEigenBasis_hasEigenvector T hT hsym hinj i
  have hi : i.1 = 0 := by rw [compactEigenBasis_eigenvalue_real T hT hsym hinj i, h0]; simp
  have := compactEigenBasis_mem T hT hsym hinj i
  rw [hi, hinj] at this
  exact hv.2 ((Submodule.mem_bot ℂ).1 this)

theorem compactEigenBasis_apply (i : CompactEigenIndex T) :
    T (compactEigenBasis T hT hsym hinj i) =
      ((i.1.re : ℝ) : ℂ) • compactEigenBasis T hT hsym hinj i := by
  have h1 : T (compactEigenBasis T hT hsym hinj i) = i.1 • compactEigenBasis T hT hsym hinj i :=
    mem_eigenspace_iff.1 (compactEigenBasis_mem T hT hsym hinj i)
  rw [h1]; congr 1
  exact compactEigenBasis_eigenvalue_real T hT hsym hinj i

end Compact

/-! ### Complexifying a real operator commuting with `I` -/

/-- A real operator on `Realify E` commuting with `I`, as a complex operator on `E`. -/
def complexify (A : Realify E →L[ℝ] Realify E)
    (hA : ∀ f, A (up (Complex.I • down f)) = up (Complex.I • down (A f))) : E →L[ℂ] E where
  toFun x := down (A (up x))
  map_add' x y := A.map_add (up x) (up y)
  map_smul' c x := by
    have hc : c • x = ((c.re : ℝ) : ℂ) • x + ((c.im : ℝ) : ℂ) • (Complex.I • x) := by
      rw [smul_smul, ← add_smul]; congr 1; exact (Complex.re_add_im c).symm
    have h1 : A (up (c • x)) = c.re • A (up x) + c.im • A (up (Complex.I • x)) := by
      rw [hc, show up (((c.re : ℝ) : ℂ) • x + ((c.im : ℝ) : ℂ) • (Complex.I • x)) =
        c.re • up x + c.im • up (Complex.I • x) from rfl, map_add, map_smul, map_smul]
    have h2 := hA (up x)
    rw [down_up] at h2
    simp only [RingHom.id_apply]
    rw [h1, h2]
    change ((c.re : ℝ) : ℂ) • down (A (up x)) + ((c.im : ℝ) : ℂ) • (Complex.I • down (A (up x))) = _
    rw [smul_smul, ← add_smul]; congr 1; exact Complex.re_add_im c
  cont := A.continuous

@[simp] theorem complexify_apply (A : Realify E →L[ℝ] Realify E) (hA) (x : E) :
    complexify A hA x = down (A (up x)) := rfl

theorem map_complexify (A : Realify E →L[ℝ] Realify E) (hA) :
    Realify.map (complexify A hA) = A := by
  ext x; rfl

theorem isCompactOperator_complexify (A : Realify E →L[ℝ] Realify E) (hA)
    (h : IsCompactOperator A) : IsCompactOperator (complexify A hA) := h

theorem isCompactOperator_map {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (T : X →L[ℂ] Y) (h : IsCompactOperator T) :
    IsCompactOperator (Realify.map T) := h

/-- `complexify A` is symmetric if `A` is. -/
theorem complexify_isSymmetric (A : Realify E →L[ℝ] Realify E) (hA)
    (hsym : (A : Realify E →ₗ[ℝ] Realify E).IsSymmetric) :
    ((complexify A hA : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
  intro x y
  change ⟪down (A (up x)), y⟫_ℂ = ⟪x, down (A (up y))⟫_ℂ
  apply Complex.ext
  · have := hsym (up x) (up y)
    exact this
  · have h1 := hsym (up x) (up (Complex.I • y))
    change ⟪A (up x), up (Complex.I • y)⟫_ℝ = ⟪up x, A (up (Complex.I • down (up y)))⟫_ℝ at h1
    rw [hA (up y)] at h1
    rw [show A (up x) = up (down (A (up x))) from rfl, inner_up_I_right, inner_up_I_right] at h1
    linarith

/-! ### Graph forms with an `I`-stable trace kernel -/

variable {G F B : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- The kernel of the trace map is stable under multiplication by `I`. -/
def IStable (γ : Realify G →L[ℝ] B) : Prop :=
  ∀ u, γ u = 0 → γ (up (Complex.I • down u)) = 0

/-- The realification of a complex-linear trace map has `I`-stable kernel. -/
theorem iStable_map {B' : Type*} [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
    [CompleteSpace B'] (γ : G →L[ℂ] B') : IStable (Realify.map γ) := by
  intro u hu
  change up (γ (Complex.I • down u)) = 0
  rw [map_smul]
  change up (γ (down u)) = 0 at hu
  change up (Complex.I • down (up (γ (down u)))) = 0
  rw [hu]; change up (Complex.I • (0 : B')) = 0; rw [smul_zero]; rfl

/-- `ι(ker γ)` is dense: `f ⊥ ι(V₀)` forces `f = 0`. -/
def DirichletDense {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : FormData V B H) : Prop :=
  ∀ f : H, (∀ v ∈ S.V₀, ⟪f, S.ι v⟫_ℝ = 0) → f = 0

section Graph

variable (Γ : GraphData G E F) (γ : Realify G →L[ℝ] B) (hγ : Function.Surjective γ)
  (hI : IStable γ) {s : ℝ} (hs : 0 < s)


theorem a_I_left (u v : Realify G) :
    ((Γ.closedForm γ hγ).toFormData s hs).a (up (Complex.I • down u)) v =
      ((Γ.closedForm γ hγ).toFormData s hs).a u (up (-Complex.I • down v)) := by
  change (Γ.closedForm γ hγ).qt s _ _ = (Γ.closedForm γ hγ).qt s _ _
  rw [Γ.closedForm_qt_apply, Γ.closedForm_qt_apply]
  simp only [down_up, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]

theorem inner_I_left (f : Realify E) (v : Realify G) :
    ⟪up (Complex.I • down f), ((Γ.closedForm γ hγ).toFormData s hs).ι v⟫_ℝ =
      ⟪f, ((Γ.closedForm γ hγ).toFormData s hs).ι (up (-Complex.I • down v))⟫_ℝ := by
  change ⟪up (Complex.I • down f), up (Γ.J (down v))⟫_ℝ =
    ⟪up (down f), up (Γ.J (-Complex.I • down v))⟫_ℝ
  rw [inner_up, inner_up, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]

include hI

theorem iStable_V₀ {u : Realify G} (hu : u ∈ ((Γ.closedForm γ hγ).toFormData s hs).V₀) :
    up (Complex.I • down u) ∈ ((Γ.closedForm γ hγ).toFormData s hs).V₀ :=
  hI u hu

theorem iStable_V₀_neg {u : Realify G} (hu : u ∈ ((Γ.closedForm γ hγ).toFormData s hs).V₀) :
    up (-Complex.I • down u) ∈ ((Γ.closedForm γ hγ).toFormData s hs).V₀ := by
  have h1 := iStable_V₀ Γ γ hγ hI hs hu
  have h2 := iStable_V₀ Γ γ hγ hI hs h1
  have h3 := iStable_V₀ Γ γ hγ hI hs h2
  simp only [down_up, smul_smul, Complex.I_mul_I] at h3
  convert h3 using 2
  rw [show -Complex.I = Complex.I * -1 by ring]

/-- **`G_D` commutes with `I`.** -/
theorem dirichletResolvent_I (f : Realify E) :
    ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent (up (Complex.I • down f)) =
      up (Complex.I • down (((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent f)) := by
  set S := (Γ.closedForm γ hγ).toFormData s hs
  set u := S.solD f
  let u' : S.V₀ := ⟨up (Complex.I • down (u : Realify G)), iStable_V₀ Γ γ hγ hI hs u.2⟩
  have hsol := S.dirichletResolvent_spec (up (Complex.I • down f)) (u := u') (fun v => by
    change S.a (up (Complex.I • down (u : Realify G))) v = _
    rw [a_I_left, inner_I_left]
    exact S.a_solD f ⟨_, iStable_V₀_neg Γ γ hγ hI hs v.2⟩)
  rw [hsol]
  change up (Γ.J (Complex.I • down (u : Realify G))) =
    up (Complex.I • Γ.J (down (u : Realify G)))
  rw [map_smul]

/-- **The complex Dirichlet resolvent** `G_D(s)` on `E`. -/
def dirichletComplex : E →L[ℂ] E :=
  complexify ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent
    (dirichletResolvent_I Γ γ hγ hI hs)

theorem map_dirichletComplex :
    Realify.map (dirichletComplex Γ γ hγ hI hs) =
      ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent :=
  map_complexify _ _

theorem dirichletComplex_isSymmetric :
    ((dirichletComplex Γ γ hγ hI hs : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric :=
  complexify_isSymmetric _ _
    ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent_isSymmetric

/-- **Compactness of the Dirichlet resolvent**, from compactness of the graph input `J`
(Rellich on the closed surface): `G_D = ι J₀ Q₀⁻¹ J₀* ι*` with `ι = J` compact. -/
theorem dirichletComplex_compact (hJ : IsCompactOperator Γ.J) :
    IsCompactOperator (dirichletComplex Γ γ hγ hI hs) := by
  set S := (Γ.closedForm γ hγ).toFormData s hs
  have h1 := (isCompactOperator_map Γ.J hJ).comp_clm (S.J₀.comp
    ((S.Q₀.symm : S.V₀ →L[ℝ] S.V₀).comp
      ((ContinuousLinearMap.adjoint S.J₀).comp (ContinuousLinearMap.adjoint S.ι))))
  rw [← ContinuousLinearMap.coe_comp'] at h1
  have h2 : IsCompactOperator S.dirichletResolvent := h1
  exact isCompactOperator_complexify _ _ h2

/-- **Injectivity of `G_D`** under the density hypothesis. -/
theorem dirichletResolvent_injective (hd : DirichletDense ((Γ.closedForm γ hγ).toFormData s hs))
    {f : Realify E} (hf : ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent f = 0) :
    f = 0 := by
  set S := (Γ.closedForm γ hγ).toFormData s hs
  have h1 : S.a (S.solD f) (S.solD f) = 0 := by
    rw [S.a_solD]
    change ⟪f, S.dirichletResolvent f⟫_ℝ = 0
    rw [hf, inner_zero_right]
  have h2 : (S.solD f : Realify G) = 0 := S.eq_zero_of_a_self h1
  refine hd f fun v hv => ?_
  have := S.a_solD f ⟨v, hv⟩
  rw [← this]
  change S.a (S.solD f : Realify G) v = 0
  rw [h2, map_zero, ContinuousLinearMap.zero_apply]

theorem dirichletComplex_eigenspace_zero
    (hd : DirichletDense ((Γ.closedForm γ hγ).toFormData s hs)) :
    eigenspace ((dirichletComplex Γ γ hγ hI hs : E →L[ℂ] E) : E →ₗ[ℂ] E) 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [mem_eigenspace_iff, zero_smul] at hx
  have : ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent (up x) = 0 := by
    change up (down (((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent (up x))) = up 0
    exact congrArg up hx
  exact dirichletResolvent_injective Γ γ hγ hI hs hd this

end Graph

/-! ### Eigenvalue bounds for `G_D(s)` of a closed form -/

theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.dirichlet_eigen_bounds
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Fm : ClosedForm V B H) {s : ℝ} (hs : 0 < s) {x : H} {μ : ℝ} (hx : x ≠ 0) (hμ : μ ≠ 0)
    (he : (Fm.toFormData s hs).dirichletResolvent x = μ • x) : 0 < μ ∧ μ ≤ s⁻¹ := by
  set S := Fm.toFormData s hs
  set u : V := (S.solD x : V)
  have hιu : S.ι u = μ • x := he
  have haeq : S.a u u = μ * ‖x‖ ^ 2 := by
    have := S.a_solD x (S.solD x)
    change S.a u u = ⟪x, S.ι u⟫_ℝ at this
    rw [this, hιu, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hage : s * (μ ^ 2 * ‖x‖ ^ 2) ≤ S.a u u := by
    change s * _ ≤ Fm.qt s u u
    rw [Fm.qt_apply]
    have h1 := Fm.nonneg u
    change s * (μ ^ 2 * ‖x‖ ^ 2) ≤ Fm.q u u + s * ⟪S.ι u, S.ι u⟫_ℝ
    rw [hιu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  rw [haeq] at hage
  have h3 : s * μ ^ 2 ≤ μ := by nlinarith
  have hμpos : 0 < μ := by
    have : 0 < μ ^ 2 := by positivity
    nlinarith
  refine ⟨hμpos, ?_⟩
  have h4 : s * μ ≤ 1 := by nlinarith
  calc μ = s⁻¹ * (s * μ) := by field_simp
    _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hs.le)
    _ = s⁻¹ := mul_one _

/-! ### The Dirichlet Hilbert eigenbasis (unsorted) -/

section DirichletBasis

variable (Γ : GraphData G E F) (γ : Realify G →L[ℝ] B) (hγ : Function.Surjective γ)
  (hI : IStable γ) {s : ℝ} (hs : 0 < s)

include hI

/-- The index type of the Dirichlet eigenbasis. -/
abbrev DirichletIndex : Type _ := CompactEigenIndex (dirichletComplex Γ γ hγ hI hs) × Bool

/-- The Dirichlet Laplace eigenvalues `m = μ⁻¹ - s`. -/
def dirichletEigenvalue (p : DirichletIndex Γ γ hγ hI hs) : ℝ := (p.1.1.re)⁻¹ - s

variable (hJ : IsCompactOperator Γ.J) (hd : DirichletDense ((Γ.closedForm γ hγ).toFormData s hs))

include hJ hd

/-- **The real Dirichlet Hilbert eigenbasis** of `G_D(s)` on `Realify E`. -/
def dirichletRealBasis : HilbertBasis (DirichletIndex Γ γ hγ hI hs) ℝ (Realify E) :=
  realifyBasis (compactEigenBasis _ (dirichletComplex_compact Γ γ hγ hI hs hJ)
    (dirichletComplex_isSymmetric Γ γ hγ hI hs) (dirichletComplex_eigenspace_zero Γ γ hγ hI hs hd))


theorem dirichletRealBasis_apply_mu (p : DirichletIndex Γ γ hγ hI hs) :
    ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent
        (dirichletRealBasis Γ γ hγ hI hs hJ hd p) =
      p.1.1.re • dirichletRealBasis Γ γ hγ hI hs hJ hd p := by
  rw [dirichletRealBasis, realifyBasis_apply, ← map_dirichletComplex Γ γ hγ hI hs]
  exact realify_map_apply _ _ (fun i => i.1.re)
    (compactEigenBasis_apply _ (dirichletComplex_compact Γ γ hγ hI hs hJ)
      (dirichletComplex_isSymmetric Γ γ hγ hI hs)
      (dirichletComplex_eigenspace_zero Γ γ hγ hI hs hd)) p

theorem dirichlet_mu_bounds (p : DirichletIndex Γ γ hγ hI hs) : 0 < p.1.1.re ∧ p.1.1.re ≤ s⁻¹ := by
  refine (Γ.closedForm γ hγ).dirichlet_eigen_bounds hs ?_ ?_
    (dirichletRealBasis_apply_mu Γ γ hγ hI hs hJ hd p)
  · intro h0
    have := (dirichletRealBasis Γ γ hγ hI hs hJ hd).orthonormal.1 p
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · exact compactEigenBasis_eigenvalue_ne_zero _ (dirichletComplex_compact Γ γ hγ hI hs hJ)
      (dirichletComplex_isSymmetric Γ γ hγ hI hs)
      (dirichletComplex_eigenspace_zero Γ γ hγ hI hs hd) p.1

theorem dirichletEigenvalue_nonneg (p : DirichletIndex Γ γ hγ hI hs) :
    0 ≤ dirichletEigenvalue Γ γ hγ hI hs p := by
  obtain ⟨h0, h1⟩ := dirichlet_mu_bounds Γ γ hγ hI hs hJ hd p
  unfold dirichletEigenvalue
  have := (le_inv_comm₀ h0 hs).1 h1
  linarith

/-- **`hGD`, unsorted**: `G_D(s) cₖ = (s + mₖ)⁻¹ cₖ`. -/
theorem dirichletRealBasis_apply (p : DirichletIndex Γ γ hγ hI hs) :
    ((Γ.closedForm γ hγ).toFormData s hs).dirichletResolvent
        (dirichletRealBasis Γ γ hγ hI hs hJ hd p) =
      (s + dirichletEigenvalue Γ γ hγ hI hs p)⁻¹ • dirichletRealBasis Γ γ hγ hI hs hJ hd p := by
  rw [dirichletRealBasis_apply_mu Γ γ hγ hI hs hJ hd p]
  congr 1
  unfold dirichletEigenvalue
  rw [add_sub_cancel, inv_inv]

end DirichletBasis

end ArithCoh.Jorgenson.Gluing.SpectralInputs
