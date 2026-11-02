import FaltingsRRActualRestrictionSectionsPointEvaluation
import FaltingsRRActualRestrictionPointEvaluationPrefix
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

local macro "actualRRRestrictionSupportOpen" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportOpen)
local macro "actualRRRestrictionSupportPoint_base" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportPoint_base)
local macro "actualRRRestrictionSupportFibreIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportFibreIso)
local macro "actualRRRestrictionSupportLocalSection" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection)
local macro "actualRRRestrictionSupportLocalSection_injective" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection_injective)

local macro "actualRRRestrictionSectionsPointEvaluation" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionSectionsPointEvaluation
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSectionsPointEvaluation)

local macro "simpRestrictionEvaluationDefinitions" : tactic => do
  let localSection := Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection)
  let pointEvaluation := Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualRestrictionSectionsPointEvaluation
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSectionsPointEvaluation)
  `(tactic| simp only [$localSection:ident, $pointEvaluation:ident,
    LinearMap.coe_mk, AddHom.coe_mk])

/-- The adjunction unit is restriction after the ORIGINAL restriction/pullback
comparison. This is the exact normalization needed to reuse the gluing body. -/
private theorem actualRRRestrictionSupportLocalSection_evaluation
    (j : J) (s : Γ(Fσ, ⊤)) :
    actualRRRestrictionSupportLocalSection C E σ N j
        (actualRRRestrictionSectionsPointEvaluation C E σ N j s) =
      (Fσ).presheaf.map
        (homOfLE (show actualRRRestrictionSupportOpen C E σ j ≤ ⊤ from le_top)).op s := by
  let r := actualRRRestrictionSupportPoint C E σ j
  have hu := congrArg (fun f : Fσ ⟶ (Scheme.Modules.pushforward r).obj
      ((Scheme.Modules.pullback r).obj Fσ) => f.app ⊤ s)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (Scheme.Modules.restrictAdjunction r)
      (Scheme.Modules.pullbackPushforwardAdjunction r) Fσ)
  have hunit : ((Scheme.Modules.restrictFunctorIsoPullback r).hom.app Fσ).app ⊤
      ((Fσ).presheaf.map (homOfLE (show actualRRRestrictionSupportOpen C E σ j ≤ ⊤
        from le_top)).op s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app Fσ).app ⊤ s) := by
    simpa only [Scheme.Modules.restrictFunctorIsoPullback,
      Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Hom.preimage_top] using hu
  simpRestrictionEvaluationDefinitions
  change ((Scheme.Modules.restrictFunctorIsoPullback r).inv.app Fσ).app ⊤
      ((actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤
        ((actualRRRestrictionSupportFibreIso C E σ N j).hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app Fσ).app ⊤ s))) = _
  have hfibre (x : Γ((Scheme.Modules.pullback r).obj Fσ, ⊤)) :
      (actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤
        ((actualRRRestrictionSupportFibreIso C E σ N j).hom.app ⊤ x) = x := by
    have h := congrArg
      (fun f : (Scheme.Modules.pullback r).obj Fσ ⟶
          (Scheme.Modules.pullback r).obj Fσ => f.app ⊤ x)
      (actualRRRestrictionSupportFibreIso C E σ N j).hom_inv_id
    simpa only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply] using h
  have hrestrict (x : Γ((Scheme.Modules.restrictFunctor r).obj Fσ, ⊤)) :
      ((Scheme.Modules.restrictFunctorIsoPullback r).inv.app Fσ).app ⊤
        (((Scheme.Modules.restrictFunctorIsoPullback r).hom.app Fσ).app ⊤ x) = x := by
    have h := congrArg
      (fun f : (Scheme.Modules.restrictFunctor r).obj Fσ ⟶
          (Scheme.Modules.restrictFunctor r).obj Fσ => f.app ⊤ x)
      (CategoryTheory.Iso.hom_inv_id_app (Scheme.Modules.restrictFunctorIsoPullback r) Fσ)
    simpa only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply] using h
  rw [hfibre, ← hunit, hrestrict]

end ArithCoh.Faltings.RiemannRochConstruction
