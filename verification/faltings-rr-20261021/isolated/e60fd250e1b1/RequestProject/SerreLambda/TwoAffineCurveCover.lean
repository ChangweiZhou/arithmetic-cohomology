import RequestProject.SerreLambda.HomogeneousAvoidance
import RequestProject.SerreLambda.CurveClosedComplement
import RequestProject.Round4E.ProjectiveCurve
import Mathlib.AlgebraicGeometry.Noetherian

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Two affine opens on actual projective curve fibres

Homogeneous avoidance and the actual dimension-one finite-complement theorem
produce two affine opens. The fibre inclusion over an affine base is affine,
and proper fibres are Noetherian. The conclusion is instantiated on the
actual fibres of a projective relative curve. No cohomological vanishing or
model is an input.
-/

section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda

/-- The scheme-theoretic fibre inclusion over an affine base is affine,
even when the base point is not closed. -/
theorem fiberι_isAffineHom_of_affine_base {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) (s : Y) : IsAffineHom (f.fiberι s) :=
  MorphismProperty.pullback_fst _ _ inferInstance

/-- Proper fibres are actual Noetherian schemes: they are compact and locally
of finite type over the residue field. -/
theorem fiber_isNoetherian_of_proper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (s : Y) : IsNoetherian (f.fiber s) := by
  haveI : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  exact {
    toIsLocallyNoetherian :=
      LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)
    toCompactSpace := inferInstance }

section AffineToProj

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}}
  (φ : X ⟶ Proj 𝒜) [hφ : IsAffineHom φ]

include φ hφ

/-- Pulling back the proven homogeneous basic open gives an affine
neighborhood of every finite subset of a scheme affine over canonical Proj. -/
theorem finite_subset_affineOpen_of_affine_to_Proj (s : Set X) (hs : s.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U := by
  obtain ⟨n, f, hn, hf, haff, hmem⟩ :=
    finite_set_subset_Proj_basicAffine 𝒜 (φ '' s) (hs.image φ)
  refine ⟨φ ⁻¹ᵁ Proj.basicOpen 𝒜 f, haff.preimage φ, ?_⟩
  intro x hx
  exact hmem ⟨x, hx, rfl⟩

/-- The actual two-affine cover of a Noetherian curve affine over Proj.
First cover the finitely many generic points; the dimension theorem makes
the complement finite, so a second affine open covers it. -/
theorem exists_twoAffineCover_of_affine_to_Proj [NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  have hgen : (genericPoints X).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  obtain ⟨U, hU, hgenU⟩ :=
    finite_subset_affineOpen_of_affine_to_Proj 𝒜 φ (genericPoints X) hgen
  have hcomp := finite_compl_of_contains_generics hdim U hgenU
  obtain ⟨V, hV, hcompV⟩ :=
    finite_subset_affineOpen_of_affine_to_Proj 𝒜 φ ((U : Set X)ᶜ) hcomp
  refine ⟨U, V, hU, hV, top_le_iff.mp ?_⟩
  intro x hx
  by_cases hxU : x ∈ U
  · exact Or.inl hxU
  · exact Or.inr (hcompV hxU)

end AffineToProj

open NumberField

/-- Every actual fibre of the given projective relative curve has a cover
by two actual affine opens. The morphism used to canonical Proj is the
composite of the affine fibre inclusion and the given closed immersion. -/
theorem projectiveCurve_fiber_twoAffineCover
    {K : Type} [Field K] [NumberField K]
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K)
    (s : Spec (CommRingCat.of (𝓞 K))) :
    ∃ U V : (C.f.fiber s).Opens,
      IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  haveI : IsProper C.f := C.proper
  haveI : IsNoetherian (C.f.fiber s) := fiber_isNoetherian_of_proper C.f s
  haveI : IsAffineHom (C.f.fiberι s) := fiberι_isAffineHom_of_affine_base C.f s
  haveI : IsClosedImmersion C.embedding := C.closed
  exact exists_twoAffineCover_of_affine_to_Proj
    (ArithCoh.Projective.grading (𝓞 K) C.dimension)
    (C.f.fiberι s ≫ C.embedding) (C.relDimOne s).le

end ArithCoh.SerreLambda
