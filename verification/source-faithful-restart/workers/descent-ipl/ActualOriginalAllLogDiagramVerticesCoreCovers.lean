import SourceThetaDataCarrier
import ActualOriginalAllLogDiagramVerticesCore
import Pi1.Orbicurve.Morphisms
import Pi1.Orbifold.GaloisAction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Actual pointed cover-category endpoint for the descended GLOBAL core

IUT I Example5.1(i) uses pi1(C_Fmod), not the constant-field Galois group.
Objects here are ALL connected finite-etale ROOT-STACK covers of the actual
AffOrbicurve core (the genuine ramification/stabilizer equation is in Hom).
Fibers are actual generic geometric points, and their natural automorphisms
carry the native fiber-stabilizer topology. No arbitrary group is substituted.

Source descent is an exact earlier input. The rational Galois action is derived
from the actual function-field closure. Its source comparison/surjectivity,
coric pseudo-monoids, localizations and all-integer/Lambda diagram are separate;
no comparison/upper bound/approximating q output is assumed here.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesCoreCovers
open CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (S : CoreDescent h27 D)

/-- ALL genuine connected finite-etale covers, retaining root-stack multiplicities. -/
structure Cover where
  curve : AffOrbicurve (WholeField D)
  toCore : AffOrbicurve.Hom curve S.core

@[ext] structure CoverHom (X Y : Cover h27 D S) where
  arrow : AffOrbicurve.Hom X.curve Y.curve
  commutes : arrow.f.comp Y.toCore.f = X.toCore.f

instance coversCategory : Category (Cover h27 D S) where
  Hom := CoverHom h27 D S
  id X := ⟨AffOrbicurve.Hom.id X.curve,rfl⟩
  comp {X Y Z} f g := ⟨f.arrow.comp g.arrow,by
    change (f.arrow.f.comp g.arrow.f).comp Z.toCore.f = X.toCore.f
    rw [AlgHom.comp_assoc,g.commutes,f.commutes]⟩
  id_comp f := by apply CoverHom.ext; apply AffOrbicurve.Hom.ext; rfl
  comp_id f := by apply CoverHom.ext; apply AffOrbicurve.Hom.ext; rfl
  assoc f g k := by apply CoverHom.ext; apply AffOrbicurve.Hom.ext; rfl

abbrev Closure := AlgebraicClosure (CoreFunctions h27 D S)

/-- The actual generic geometric point of the descended core. -/
def genericPoint : S.core.A →ₐ[WholeField D] Closure h27 D S :=
  IsScalarTower.toAlgHom _ _ _

/-- Actual generic geometric points above the fixed original core point. -/
def Fiber (X : Cover h27 D S) :=
  {t : X.curve.A →ₐ[WholeField D] Closure h27 D S //
    t.comp X.toCore.f = genericPoint h27 D S}

/-- Pullback is literal composition of coordinate maps of actual covers. -/
def fiber : Cover h27 D S ⥤ Type u where
  obj X := Fiber h27 D S X
  map {X Y} f := TypeCat.ofHom fun t => ⟨t.val.comp f.arrow.f,by
    rw [AlgHom.comp_assoc,f.commutes,t.property]⟩
  map_id X := by apply ConcreteCategory.hom_ext; intro t; apply Subtype.ext; rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro t; apply Subtype.ext; rfl

/-- Every actual cover is finite over the descended core. -/
instance coverAlgebra (X : Cover h27 D S) : Algebra S.core.A X.curve.A :=
  X.toCore.f.toRingHom.toAlgebra
instance coverTower (X : Cover h27 D S) :
    IsScalarTower (WholeField D) S.core.A X.curve.A :=
  IsScalarTower.of_algebraMap_eq (R := WholeField D) (S := S.core.A) (A := X.curve.A)
    fun x => (X.toCore.f.commutes x).symm
instance coverFinite (X : Cover h27 D S) : Module.Finite S.core.A X.curve.A := by
  letI : Algebra.IsIntegral S.core.A X.curve.A := ⟨X.toCore.isIntegral⟩
  letI : Algebra.FiniteType S.core.A X.curve.A :=
    Algebra.FiniteType.of_restrictScalars_finiteType (WholeField D) S.core.A X.curve.A
  exact Algebra.IsIntegral.finite

/-- Changing only the bundled scalar presentation retains every actual geometric point. -/
def fiberAsCoreHom (X : Cover h27 D S) :
    Fiber h27 D S X → (X.curve.A →ₐ[S.core.A] Closure h27 D S) := fun t =>
  { t.val.toRingHom with
    commutes' := fun x => congrArg (fun f : S.core.A →ₐ[WholeField D] Closure h27 D S => f x)
      t.property }

theorem fiberAsCoreHom_injective (X : Cover h27 D S) :
    Function.Injective (fiberAsCoreHom h27 D S X) := by
  intro t v h
  apply Subtype.ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : X.curve.A →ₐ[S.core.A] Closure h27 D S => f x) h

instance fiberFinite (X : Cover h27 D S) : Finite (Fiber h27 D S X) :=
  Finite.of_injective _ (fiberAsCoreHom_injective h27 D S X)

/-- The genuine pointed GLOBAL core group: ALL natural automorphisms of ALL fibers.
No field-Galois group is renamed as this group. -/
abbrev CorePi1 := FibreAut (fiber h27 D S)

instance corePi1Group : Group (CorePi1 h27 D S) := inferInstanceAs
  (Group (FibreAut (fiber h27 D S)))
instance corePi1Topology : TopologicalSpace (CorePi1 h27 D S) := inferInstanceAs
  (TopologicalSpace (FibreAut (fiber h27 D S)))
instance corePi1Compact : CompactSpace (CorePi1 h27 D S) := by
  letI : ∀ X, Finite ((fiber h27 D S).obj X) := fun X => fiberFinite h27 D S X
  exact FibreAut.compactSpace_of_finite _

instance corePi1TopologicalGroup : IsTopologicalGroup (CorePi1 h27 D S) := inferInstanceAs
  (IsTopologicalGroup (FibreAut (fiber h27 D S)))

/-- The actual absolute Galois group of the CORE FUNCTION FIELD. -/
abbrev RationalGalois := Closure h27 D S ≃ₐ[CoreFunctions h27 D S] Closure h27 D S

/-- Field Galois action on an actual cover point, before any quotient. -/
def pointAction (sigma : RationalGalois h27 D S) (X : Cover h27 D S)
    (t : Fiber h27 D S X) : Fiber h27 D S X :=
  ⟨(sigma.restrictScalars (WholeField D)).toAlgHom.comp t.val,by
    rw [AlgHom.comp_assoc,t.property]
    apply AlgHom.ext
    intro x
    exact sigma.commutes (algebraMap S.core.A (CoreFunctions h27 D S) x)⟩

def pointEquiv (sigma : RationalGalois h27 D S) (X : Cover h27 D S) :
    Fiber h27 D S X ≃ Fiber h27 D S X where
  toFun := pointAction h27 D S sigma X
  invFun := pointAction h27 D S sigma⁻¹ X
  left_inv t := by
    apply Subtype.ext; apply AlgHom.ext; intro x
    exact sigma.symm_apply_apply _
  right_inv t := by
    apply Subtype.ext; apply AlgHom.ext; intro x
    exact sigma.apply_symm_apply _

/-- The rational-to-core homomorphism is FORCED by all actual coordinate values. -/
def rationalToCore : RationalGalois h27 D S →* CorePi1 h27 D S where
  toFun sigma := FibreAut.ofEquivs (pointEquiv h27 D S sigma)
    (fun f t => by apply Subtype.ext; apply AlgHom.ext; intro x; rfl)
  map_one' := FibreAut.ext fun X t => by
    apply Subtype.ext; apply AlgHom.ext; intro x; rfl
  map_mul' sigma tau := FibreAut.ext fun X t => by
    apply Subtype.ext; apply AlgHom.ext; intro x; rfl

@[simp] theorem rationalToCore_value (sigma : RationalGalois h27 D S)
    (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A) :
    ((rationalToCore h27 D S sigma).app X t).val x = sigma (t.val x) := rfl
/-- Finite actual algebra generators suffice to test a point stabilizer. -/
def generators (X : Cover h27 D S) : Finset X.curve.A :=
  Classical.choose (inferInstance : Algebra.FiniteType (WholeField D) X.curve.A).out

theorem generators_adjoin (X : Cover h27 D S) :
    Algebra.adjoin (WholeField D) (generators h27 D S X : Set X.curve.A) = ⊤ :=
  Classical.choose_spec (inferInstance : Algebra.FiniteType (WholeField D) X.curve.A).out

/-- The actual rational-to-core action is continuous for the true two topologies. -/
theorem rationalToCore_continuous : Continuous (rationalToCore h27 D S) := by
  classical
  refine FibreAut.continuous_of_stabilizer _ _ fun T => ?_
  let U : Set (RationalGalois h27 D S) := ⋂ t ∈ T, ⋂ x ∈ generators h27 D S t.1,
    {sigma | sigma (t.2.val x) = t.2.val x}
  have hU : IsOpen U := isOpen_biInter_finset fun t _ =>
    isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral (t.2.val x)
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [U,Set.mem_iInter,Set.mem_setOf_eq]
    intro t ht x hx
    rfl
  · intro sigma hs t ht
    simp only [U,Set.mem_iInter,Set.mem_setOf_eq] at hs
    apply Subtype.ext
    apply AlgHom.ext_of_adjoin_eq_top (generators_adjoin h27 D S t.1)
    intro x hx
    exact hs t ht x hx

end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesCoreCovers
