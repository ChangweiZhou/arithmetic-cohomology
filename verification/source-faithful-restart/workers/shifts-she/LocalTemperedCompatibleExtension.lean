import LocalTemperedLevelRigidity

/-!
# A compatible actual endpoint family extends to every original tempered cover

The family is indexed by the ORIGINAL source-pointed W-Galois objects and
uses LocalTemperedLevelRigidity.endpointFunctor. Source domination and the
proved cross-endpoint rigidity extend it to a natural transformation between
the two actual tempFibre functors. Reversing the same actual rigidity proves
injectivity on every fibre.

Compatibility alone does not supply a family, nor is it called a path.
Surjectivity is proved only under separately displayed TARGET domination by
source-pointed W objects and target Galois transitivity. Neither extra fact is
inferred from source domination, and no nonempty finite path system is asserted.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.GaloisObject TemperedFundamentalGroups.GaloisLimit

namespace Iut.SourceFaithful.LocalTemperedCompatibleExtension
open LocalTemperedLevelRigidity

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

/-- An actual compatible family in the proved other-endpoint functor.
This is input data, not an existence assertion. -/
def CompatibleEndpointFamily (gamma : ∀ p : PtGal Φ₀ W₀, (Φ₁).obj p.G) : Prop :=
  ∀ {p q : PtGal Φ₀ W₀} (f : p ⟶ q),
    (endpointFunctor (R := R) (A := A) (x := x) V₀ hV₀ V₁ hV₁).map f (gamma p) = gamma q

variable (hdom : IsDominating Φ₀ W₀)
variable (gamma : ∀ p : PtGal Φ₀ W₀, (Φ₁).obj p.G)
variable (hgamma : CompatibleEndpointFamily (R := R) (A := A) (x := x)
  V₀ hV₀ V₁ hV₁ gamma)

include hgamma in
/-- Compatibility on every pointed ACTUAL morphism, without an independently
chosen map on the second fibre. -/
theorem compatible_actual {p q : PtGal Φ₀ W₀} (m : p.G ⟶ q.G)
    (hm : (Φ₀).map m p.g = q.g) : (Φ₁).map m (gamma p) = gamma q := by
  have h := hgamma (ptHom m hm)
  rw [endpointFunctor_map_ptHom] at h
  exact h

/-- Extension by the existing GaloisLimit source-domination choices. -/
def extend (X : TempObj O R A) (z : (Φ₀).obj X) : (Φ₁).obj X :=
  (Φ₁).map (chooseHom hdom X z) (gamma (choosePt hdom X z))

include hdom hgamma in
/-- Different ACTUAL dominating arrows give the same target value, by the
same original model rigidity at the two endpoints. -/
theorem map_eq_map {X : TempObj O R A} {p q : PtGal Φ₀ W₀}
    (f : p.G ⟶ X) (f' : q.G ⟶ X)
    (h : (Φ₀).map f p.g = (Φ₀).map f' q.g) :
    (Φ₁).map f (gamma p) = (Φ₁).map f' (gamma q) := by
  obtain ⟨r,b,b',hb,hb'⟩ := dom₂ hdom p.G p.g q.G q.g
  have he : (Φ₁).map (b ≫ f) = (Φ₁).map (b' ≫ f') :=
    cross_rigidity V₀ hV₀ V₁ hV₁ (Pres.nonempty r.mem).some
      (b ≫ f) (b' ≫ f') r.g (by
        rw [Functor.map_comp_apply,Functor.map_comp_apply,hb,hb',h])
  rw [← compatible_actual V₀ hV₀ V₁ hV₁ gamma hgamma b hb,
    ← compatible_actual V₀ hV₀ V₁ hV₁ gamma hgamma b' hb']
  change (Φ₁).map f ((Φ₁).map b (gamma r)) = (Φ₁).map f' ((Φ₁).map b' (gamma r))
  rw [← Functor.map_comp_apply,← Functor.map_comp_apply,he]

include hgamma in
/-- The extension is independent of the particular source-domination choice. -/
theorem extend_eq {X : TempObj O R A} {z : (Φ₀).obj X}
    (p : PtGal Φ₀ W₀) (f : p.G ⟶ X) (hf : (Φ₀).map f p.g = z) :
    extend V₀ hV₀ V₁ hV₁ hdom gamma X z = (Φ₁).map f (gamma p) :=
  map_eq_map V₀ hV₀ V₁ hV₁ hdom gamma hgamma _ _
    ((map_chooseHom hdom X z).trans hf.symm)

include hgamma in
/-- Naturality on EVERY actual original tempered-cover arrow. -/
theorem extend_naturality {X Y : TempObj O R A} (m : X ⟶ Y) (z : (Φ₀).obj X) :
    extend V₀ hV₀ V₁ hV₁ hdom gamma Y ((Φ₀).map m z) =
      (Φ₁).map m (extend V₀ hV₀ V₁ hV₁ hdom gamma X z) := by
  rw [extend_eq V₀ hV₀ V₁ hV₁ hdom gamma hgamma
    (choosePt hdom X z) (chooseHom hdom X z ≫ m)
      (by rw [Functor.map_comp_apply,map_chooseHom]),Functor.map_comp_apply]
  rfl

/-- The actual compatible family, extended to the original whole category. -/
def transformation : Φ₀ ⟶ Φ₁ where
  app X := TypeCat.ofHom (extend V₀ hV₀ V₁ hV₁ hdom gamma X)
  naturality m := by
    ext z
    exact extend_naturality V₀ hV₀ V₁ hV₁ hdom gamma hgamma m z

/-- The extension really has the supplied values on source-pointed W objects. -/
theorem transformation_point (p : PtGal Φ₀ W₀) :
    (transformation V₀ hV₀ V₁ hV₁ hdom gamma hgamma).app p.G p.g = gamma p := by
  rw [show (transformation V₀ hV₀ V₁ hV₁ hdom gamma hgamma).app p.G p.g =
      extend V₀ hV₀ V₁ hV₁ hdom gamma p.G p.g from rfl,
    extend_eq V₀ hV₀ V₁ hV₁ hdom gamma hgamma p (𝟙 _) (Functor.map_id_apply Φ₀ _ _),
    Functor.map_id_apply]

include hgamma in
/-- Reverse rigidity on the SAME actual Pres object gives injectivity.
No target nonemptiness, target domination or path assumption is used. -/
theorem extend_injective (X : TempObj O R A) :
    Function.Injective (extend V₀ hV₀ V₁ hV₁ hdom gamma X) := by
  intro z z' hz
  obtain ⟨r,f,f',hf,hf'⟩ := dom₂ hdom X z X z'
  rw [extend_eq V₀ hV₀ V₁ hV₁ hdom gamma hgamma r f hf,
    extend_eq V₀ hV₀ V₁ hV₁ hdom gamma hgamma r f' hf'] at hz
  have he : (Φ₀).map f = (Φ₀).map f' :=
    cross_rigidity V₁ hV₁ V₀ hV₀ (Pres.nonempty r.mem).some f f' (gamma r) hz
  rw [← hf,← hf',he]

/-- Honest additional condition needed for the surjectivity argument: each
target point is reached from an ORIGINAL source-pointed W object, with its
actual target endpoint point. It is not inferred from source domination. -/
def TargetDominating : Prop :=
  ∀ (X : TempObj O R A) (z : (Φ₁).obj X),
    ∃ p : PtGal Φ₀ W₀, ∃ f : p.G ⟶ X, ∃ t : (Φ₁).obj p.G, (Φ₁).map f t = z

include hgamma in
/-- Target Galois transitivity and actual two-endpoint domination suffice
for surjectivity. Neither displayed geometric premise is constructed here. -/
theorem extend_surjective_of_target_domination
    (hgal : IsGaloisClass Φ₁ W₀)
    (htarget : TargetDominating (R := R) (A := A) (x := x) V₀ hV₀ V₁ hV₁)
    (X : TempObj O R A) :
    Function.Surjective (extend V₀ hV₀ V₁ hV₁ hdom gamma X) := by
  intro z
  obtain ⟨p,f,t,ht⟩ := htarget X z
  obtain ⟨sigma,hsigma⟩ := hgal p.G p.mem (gamma p) t
  refine ⟨(Φ₀).map (sigma.hom ≫ f) p.g,?_⟩
  rw [extend_eq V₀ hV₀ V₁ hV₁ hdom gamma hgamma p (sigma.hom ≫ f) rfl,
    Functor.map_comp_apply,hsigma,ht]

end Iut.SourceFaithful.LocalTemperedCompatibleExtension

#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.CompatibleEndpointFamily
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.compatible_actual
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.extend
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.map_eq_map
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.extend_eq
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.extend_naturality
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.transformation
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.transformation_point
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.extend_injective
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.TargetDominating
#print axioms Iut.SourceFaithful.LocalTemperedCompatibleExtension.extend_surjective_of_target_domination
