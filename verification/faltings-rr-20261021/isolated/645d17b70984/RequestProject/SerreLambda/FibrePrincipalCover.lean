import RequestProject.SerreLambda.TwoAffineCurveCover
import RequestProject.BaseLinear.SchemeActionCore

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# A principal open of the base over which the total space has a two-affine cover

For the actual projective flat relative curve `C`, every point `s` of the base
has an affine pair `U, V` of opens of the *total space* containing the whole
fibre over `s`; properness then spreads this to a principal open `D(a) ∋ s`:
`π⁻¹ D(a) ⊆ U ∪ V`. This is the geometric input of the Zariski-local
amplitude argument. Nothing about cohomology is used here.
-/

section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda

section AffinePair

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {Fb X : Scheme.{u}}
  (e : X ⟶ Proj 𝒜) [hē : IsAffineHom e] (g : Fb ⟶ X)

include e hē in
/-- The image of a one-dimensional noetherian scheme in a scheme affine over
`Proj` lies in the union of two affine opens of the target. -/
theorem exists_affine_pair_covering_range [NoetherianSpace Fb]
    (hdim : topologicalKrullDim Fb ≤ 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧
      Set.range g ⊆ (U : Set X) ∪ (V : Set X) := by
  have hgen : (genericPoints Fb).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  obtain ⟨U, hU, hgenU⟩ :=
    finite_subset_affineOpen_of_affine_to_Proj 𝒜 e (g '' genericPoints Fb) (hgen.image g)
  have hcomp := finite_compl_of_contains_generics hdim (g ⁻¹ᵁ U)
    (fun x hx => hgenU ⟨x, hx, rfl⟩)
  obtain ⟨V, hV, hcompV⟩ :=
    finite_subset_affineOpen_of_affine_to_Proj 𝒜 e (g '' (((g ⁻¹ᵁ U : Fb.Opens) : Set Fb)ᶜ))
      (hcomp.image g)
  refine ⟨U, V, hU, hV, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ g ⁻¹ᵁ U
  · exact Or.inl hy
  · exact Or.inr (hcompV ⟨y, hy, rfl⟩)

end AffinePair

open NumberField ArithCoh.Curves

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The whole fibre of the actual arithmetic curve over any base point lies in
the union of two affine opens of the total space. -/
theorem projectiveCurve_fibre_affine_pair (s : Spec (CommRingCat.of (𝓞 K))) :
    ∃ U V : C.X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧
      C.f ⁻¹' {s} ⊆ (U : Set C.X) ∪ (V : Set C.X) := by
  haveI : IsProper C.f := C.proper
  haveI : IsNoetherian (C.f.fiber s) := fiber_isNoetherian_of_proper C.f s
  haveI : IsClosedImmersion C.embedding := C.closed
  obtain ⟨U, V, hU, hV, hrange⟩ :=
    exists_affine_pair_covering_range (ArithCoh.Projective.grading (𝓞 K) C.dimension)
      C.embedding (C.f.fiberι s) (C.relDimOne s).le
  refine ⟨U, V, hU, hV, ?_⟩
  rw [← C.f.range_fiberι s]
  exact hrange

/-- **A principal open of the base over which the total space is a union of two
affine opens.** The conclusion is on the principal open of the structure
section `π^*a`, and `a` avoids the chosen point of the base. -/
theorem exists_principal_basicOpen_le_affine_pair
    (s : PrimeSpectrum (𝓞 K)) :
    ∃ (U V : C.X.Opens) (a : 𝓞 K), IsAffineOpen U ∧ IsAffineOpen V ∧ a ∉ s.asIdeal ∧
      C.X.basicOpen (baseHom C.f a) ≤ U ⊔ V := by
  haveI : IsProper C.f := C.proper
  obtain ⟨U, V, hU, hV, hfib⟩ := projectiveCurve_fibre_affine_pair C s
  have hZ : IsClosed ((((U ⊔ V : C.X.Opens)) : Set C.X)ᶜ) := (U ⊔ V).isOpen.isClosed_compl
  have hfZ : IsClosed (C.f '' ((((U ⊔ V : C.X.Opens)) : Set C.X)ᶜ)) := C.f.isClosedMap _ hZ
  have hs : s ∉ C.f '' ((((U ⊔ V : C.X.Opens)) : Set C.X)ᶜ) := by
    rintro ⟨x, hx, hxs⟩
    apply hx
    have := hfib (show x ∈ C.f ⁻¹' {s} from hxs)
    exact this
  obtain ⟨_, ⟨a, rfl⟩, hsa, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hs hfZ.isOpen_compl
  refine ⟨U, V, a, hU, hV, hsa, ?_⟩
  have hpre : C.X.basicOpen (baseHom C.f a) =
      C.f ⁻¹ᵁ (Spec (CommRingCat.of (𝓞 K))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv a) := by
    rw [Scheme.preimage_basicOpen_top]
    rfl
  rw [hpre, basicOpen_eq_of_affine]
  intro x hx
  by_contra hxUV
  exact hsub (show C.f x ∈ PrimeSpectrum.basicOpen a from hx) ⟨x, hxUV, rfl⟩

end ArithCoh.SerreLambda
