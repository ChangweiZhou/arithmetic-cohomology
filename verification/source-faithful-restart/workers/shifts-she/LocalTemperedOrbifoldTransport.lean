import TemperedFundamentalGroups.Tempered.BaseChange
import TemperedFundamentalGroups.Andre.OrbGalois

/-!
# Restriction of actual scheme endpoint transport to the original orbifold

The map μ₁ : [Spec R / A₁] -> [Spec R / A] has A₁ trivial and retains the
SAME R and both endpoint algebra maps/valuations. The proved bcFunctor and
bcFibreIso therefore restrict any supplied scheme natural transformation,
and in particular any supplied scheme path, to the WHOLE original orbifold
cover category. No additional A-equivariance premise is imposed: naturality
on original orbifold arrows follows from the existing functor and natural
fibre isomorphisms.

This does not construct the input scheme family/path. Nontrivial native A is
not an additional descent geometry obstacle once the actual scheme path is
built, but no pinned-generic path or arithmetic section is asserted here.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj

namespace Iut.SourceFaithful.LocalTemperedOrbifoldTransport

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R]
  {A : Type u} [Group A] [MulSemiringAction A R]
  {A₁ : Type u} [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)

local notation "μ" => OrbGal.μ₁ (R := R) A A₁
local notation "B" => TempObj.bcFunctor (O := O) μ
local notation "Ψ₀" => tempFibre O R A₁ V₀ hV₀
local notation "Ψ₁" => tempFibre O R A₁ V₁ hV₁
local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁

/-- Restrict a genuine scheme natural transformation to every ORIGINAL
orbifold object and arrow, through the proved atlas fibre isomorphisms. -/
def transportTransformation (eta : Ψ₀ ⟶ Ψ₁) : Φ₀ ⟶ Φ₁ :=
  (TempObj.bcFibreIso μ V₀ hV₀).inv ≫ Functor.whiskerLeft B eta ≫
    (TempObj.bcFibreIso μ V₁ hV₁).hom

/-- The component uses the actual base-change fibre equivalences at both
endpoints and the SAME original cover pulled back along μ₁. -/
theorem transportTransformation_app (eta : Ψ₀ ⟶ Ψ₁)
    (X : TempObj O R A) (z : (Φ₀).obj X) :
    (transportTransformation V₀ hV₀ V₁ hV₁ eta).app X z =
      TempObj.bcFibreEquiv μ V₁ hV₁ X
        (eta.app (X.baseChange μ) ((TempObj.bcFibreEquiv μ V₀ hV₀ X).symm z)) := rfl

/-- Injectivity supplied on actual scheme fibres is retained at every
original orbifold cover. No quotient representative is chosen independently. -/
theorem transportTransformation_injective (eta : Ψ₀ ⟶ Ψ₁)
    (hinj : ∀ X : TempObj O R A₁, Function.Injective (eta.app X))
    (X : TempObj O R A) :
    Function.Injective ((transportTransformation V₀ hV₀ V₁ hV₁ eta).app X) := by
  intro z z' h
  rw [transportTransformation_app,transportTransformation_app] at h
  apply (TempObj.bcFibreEquiv μ V₀ hV₀ X).symm.injective
  exact hinj (X.baseChange μ) ((TempObj.bcFibreEquiv μ V₁ hV₁ X).injective h)

/-- A SUPPLIED actual scheme path descends along the existing atlas functor.
This is not an existence theorem for that scheme path. Native A is unchanged. -/
def transport (gamma : Ψ₀ ≅ Ψ₁) : Φ₀ ≅ Φ₁ :=
  (TempObj.bcFibreIso μ V₀ hV₀).symm ≪≫
    Functor.isoWhiskerLeft B gamma ≪≫ TempObj.bcFibreIso μ V₁ hV₁

/-- Actual component formula for the descended endpoint path. -/
theorem transport_app (gamma : Ψ₀ ≅ Ψ₁) (X : TempObj O R A) (z : (Φ₀).obj X) :
    (transport V₀ hV₀ V₁ hV₁ gamma).hom.app X z =
      TempObj.bcFibreEquiv μ V₁ hV₁ X
        (gamma.hom.app (X.baseChange μ)
          ((TempObj.bcFibreEquiv μ V₀ hV₀ X).symm z)) := rfl

/-- The inverse retains the same endpoint base-change maps in reverse order. -/
theorem transport_inv_app (gamma : Ψ₀ ≅ Ψ₁) (X : TempObj O R A) (z : (Φ₁).obj X) :
    (transport V₀ hV₀ V₁ hV₁ gamma).inv.app X z =
      TempObj.bcFibreEquiv μ V₀ hV₀ X
        (gamma.inv.app (X.baseChange μ)
          ((TempObj.bcFibreEquiv μ V₁ hV₁ X).symm z)) := rfl

end Iut.SourceFaithful.LocalTemperedOrbifoldTransport

#print axioms Iut.SourceFaithful.LocalTemperedOrbifoldTransport.transportTransformation
#print axioms Iut.SourceFaithful.LocalTemperedOrbifoldTransport.transportTransformation_app
#print axioms Iut.SourceFaithful.LocalTemperedOrbifoldTransport.transportTransformation_injective
#print axioms Iut.SourceFaithful.LocalTemperedOrbifoldTransport.transport
#print axioms Iut.SourceFaithful.LocalTemperedOrbifoldTransport.transport_app
#print axioms Iut.SourceFaithful.LocalTemperedOrbifoldTransport.transport_inv_app
