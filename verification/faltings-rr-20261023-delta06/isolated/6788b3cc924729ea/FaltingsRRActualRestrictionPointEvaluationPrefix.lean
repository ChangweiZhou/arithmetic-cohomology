import FaltingsRRActualRestrictionGreenFrame
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The inverse of the already fixed original support evaluation.
The gluing body is the existing original disjoint-support gluing construction,
now applied to the actual arbitrary coefficient N instead of the Serre target.
No new split, fibre coordinate, metric, or comparison map is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.SerreLambda
open scoped Classical
local macro "restrictionSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ) (N : C.X.Modules)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra;
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "Dσ" => arithmeticComplexSupport C σ E
local notation "iσ" => arithmeticComplexSupportInclusion C σ E
local notation "pσ" => primeHorizontalOriginalPoint C E σ
local notation "eσ" => primeHorizontalOriginalSupportSplit C E σ ≪≫
  primeHorizontalActualSupportIso C E σ
local notation "Wσ" => complexLine C σ N
local notation "Fσ" => (Scheme.Modules.pullback iσ).obj Wσ
local instance : Algebra ℂ Γ(Dσ, ⊤) := (arithmeticComplexSupportMap C σ E).sectionsAlgebra ⊤
local instance : Module ℂ Γ(Fσ, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Dσ, ⊤))

private instance actualRRRestrictionSupportPoint_open (j : J) :
    IsOpenImmersion (actualRRRestrictionSupportPoint C E σ j) := by
  dsimp only [actualRRRestrictionSupportPoint]
  infer_instance
private abbrev actualRRRestrictionSupportOpen (j : J) : (Dσ).Opens :=
  actualRRRestrictionSupportPoint C E σ j ''ᵁ (⊤ : (Spec (CommRingCat.of ℂ)).Opens)

private theorem actualRRRestrictionSupportPoint_base (j : J) :
    actualRRRestrictionSupportPoint C E σ j ≫ arithmeticComplexSupportMap C σ E =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
  rw [← arithmeticComplexSupportInclusion_map C σ E, ← Category.assoc]
  have h := primeHorizontalActualSupport_component C E σ j
  change actualRRRestrictionSupportPoint C E σ j ≫ iσ = (pσ j).val at h
  rw [h]
  exact (pσ j).property

/-- EXACT forward fibre comparison used in actualRRRestrictionPointEvaluation. -/
private def actualRRRestrictionSupportFibreIso (j : J) :
    (Scheme.Modules.pullback (actualRRRestrictionSupportPoint C E σ j)).obj Fσ ≅
      (Scheme.Modules.pullback (pσ j).val).obj Wσ :=
  (Scheme.Modules.pullbackComp (actualRRRestrictionSupportPoint C E σ j) iσ).app Wσ ≪≫
    (Scheme.Modules.pullbackCongr (by
      simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
        primeHorizontalActualSupport_component C E σ j)).app Wσ

private def actualRRRestrictionSupportLocalSection (j : J)
    (v : GeometricComplexPointFibre Wσ (pσ j).val) :
    Γ(Fσ, actualRRRestrictionSupportOpen C E σ j) :=
  ((Scheme.Modules.restrictFunctorIsoPullback
    (actualRRRestrictionSupportPoint C E σ j)).inv.app Fσ).app ⊤
      ((actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤ v)

private theorem actualRRRestrictionSupportLocalSection_injective (j : J) :
    Function.Injective (actualRRRestrictionSupportLocalSection C E σ N j) :=
  (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictFunctorIsoPullback
      (actualRRRestrictionSupportPoint C E σ j)).inv.app Fσ).app ⊤)).1.comp
    (ConcreteCategory.bijective_of_isIso
      ((actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤)).1

end ArithCoh.Faltings.RiemannRochConstruction
