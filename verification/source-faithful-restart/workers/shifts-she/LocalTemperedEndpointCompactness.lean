import LocalTemperedEndpointClass

/-!
# Finite consistency and the exact compactness input for original endpoints

Every finite diagram of source-pointed W objects admits compatible target
points: take a cone in the ORIGINAL source PtGal and map one actual target
point of its tip down every cone arrow. Target fibres may be infinite, so
finite consistency by itself does not supply a global compatible family.

The last theorem is the precise finite-subset form of Koenig for the OTHER
endpointFunctor on that same PtGal. The finite, nonempty, refinement-stable
subsets remain explicit geometric inputs. No endpoint family, tempered path,
NatIso, replacement category or replacement topology is assumed.
-/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.GaloisLimit

namespace Iut.SourceFaithful.LocalTemperedEndpointCompactness
open LocalTemperedLevelRigidity LocalTemperedCompatibleExtension

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)
  {x : R}

local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁
local notation "W₀" => galClassW O R A Ω₀ (Level.IsW x)
local notation "F" => endpointFunctor V₀ hV₀ V₁ hV₁ (x := x)

section FiniteConsistency
variable [IsSepClosed Ω₀] [IsSepClosed Ω₁]
  [ConnectedSpace (Spec (.of R))]

/-- Every ORIGINAL source-pointed class object has an actual target point. -/
theorem target_fibre_nonempty (p : PtGal Φ₀ W₀) :
    Nonempty ((Φ₁).obj p.G) := by
  apply LocalTemperedEndpointClass.galClassW_fibre_nonempty V₁ hV₁ (Level.IsW x)
  simpa only [LocalTemperedEndpointClass.galClassW_eq
    (Ω₀ := Ω₀) (Ω₁ := Ω₁) (Level.IsW x)] using p.mem

/-- Finite diagrams already have compatible actual endpoint choices. The
single choice is made at a cone tip; compatibility is functoriality on the
same original arrows, with no global boundedness conclusion. -/
theorem finite_sections_nonempty (hdom : IsDominating Φ₀ W₀)
    {J : Type v} [SmallCategory J] [FinCategory J] (D : J ⥤ PtGal Φ₀ W₀) :
    (D ⋙ F).sections.Nonempty := by
  haveI := isCofiltered hdom (isRigid_galClassW V₀ hV₀ (Level.IsW x))
  obtain ⟨c⟩ := IsCofiltered.cone_nonempty D
  obtain ⟨t⟩ := target_fibre_nonempty V₀ hV₀ V₁ hV₁ c.pt
  refine ⟨fun j => (F).map (c.π.app j) t, ?_⟩
  intro j j' f
  change (F).map (D.map f) ((F).map (c.π.app j) t) = (F).map (c.π.app j') t
  exact (Functor.map_comp_apply F (c.π.app j) (D.map f) t).symm.trans
    (congrArg (fun m : c.pt ⟶ D.obj j' => (F).map m t) (c.w f))

end FiniteConsistency

section FiniteSubsets
variable (S : ∀ p : PtGal (tempFibre O R A V₀ hV₀)
    (galClassW O R A Ω₀ (Level.IsW x)), Set ((tempFibre O R A V₁ hV₁).obj p.G))
  (hS : ∀ {p q : PtGal (tempFibre O R A V₀ hV₀)
    (galClassW O R A Ω₀ (Level.IsW x))} (f : p ⟶ q),
      (endpointFunctor V₀ hV₀ V₁ hV₁ (x := x)).map f '' S p ⊆ S q)

/-- The actual finite-subset system, still on the ORIGINAL source PtGal. -/
def endpointSubsetSystem : PtGal Φ₀ W₀ ⥤ Type u where
  obj p := S p
  map f := TypeCat.ofHom fun t => ⟨(F).map f t.1,hS f ⟨t.1,t.2,rfl⟩⟩
  map_id p := by
    ext t
    exact Functor.map_id_apply F p t.1
  map_comp f g := by
    ext t
    exact Functor.map_comp_apply F f g t.1

include hS in
/-- Finite nonempty refinement-stable subsets of the actual target fibres
suffice for a global endpoint family. These geometric subset conditions are
not derived from finite consistency or arbitrary pointwise finite distances. -/
theorem exists_compatible_of_finite_subsets (hdom : IsDominating Φ₀ W₀)
    (hfin : ∀ p, (S p).Finite) (hne : ∀ p, (S p).Nonempty) :
    ∃ gamma : ∀ p : PtGal Φ₀ W₀, (Φ₁).obj p.G,
      CompatibleEndpointFamily V₀ hV₀ V₁ hV₁ gamma ∧ ∀ p, gamma p ∈ S p := by
  haveI := isCofiltered hdom (isRigid_galClassW V₀ hV₀ (Level.IsW x))
  haveI : ∀ p, Finite ((endpointSubsetSystem V₀ hV₀ V₁ hV₁ S hS).obj p) :=
    fun p => (hfin p).to_subtype
  haveI : ∀ p, Nonempty ((endpointSubsetSystem V₀ hV₀ V₁ hV₁ S hS).obj p) :=
    fun p => (hne p).to_subtype
  obtain ⟨u,hu⟩ := nonempty_sections_of_finite_cofiltered_system
    (endpointSubsetSystem V₀ hV₀ V₁ hV₁ S hS)
  exact ⟨fun p => (u p).1,fun f => congrArg Subtype.val (hu f),fun p => (u p).2⟩

end FiniteSubsets
end Iut.SourceFaithful.LocalTemperedEndpointCompactness

#print axioms Iut.SourceFaithful.LocalTemperedEndpointCompactness.target_fibre_nonempty
#print axioms Iut.SourceFaithful.LocalTemperedEndpointCompactness.finite_sections_nonempty
#print axioms Iut.SourceFaithful.LocalTemperedEndpointCompactness.endpointSubsetSystem
#print axioms Iut.SourceFaithful.LocalTemperedEndpointCompactness.exists_compatible_of_finite_subsets
