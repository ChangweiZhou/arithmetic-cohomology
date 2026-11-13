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

private def actualRRRestrictionSectionsPointEvaluation (j : J) :
    Γ(Fσ, ⊤) →ₗ[ℂ] GeometricComplexPointFibre Wσ (pσ j).val where
  toFun s := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualRRRestrictionSupportFibreIso C E σ N j)).hom
    (by simpa only [Scheme.Hom.preimage_top] using
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (actualRRRestrictionSupportPoint C E σ j)).unit.app Fσ).app ⊤ s))
  map_add' s t := by
    simp only [id_eq, map_add]
  map_smul' c s := by
    let r := actualRRRestrictionSupportPoint C E σ j
    let u := (Scheme.Modules.pullbackPushforwardAdjunction r).unit.app Fσ
    have hc : r.appTop (algebraMap ℂ Γ(Dσ, ⊤) c) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c := by
      have hscalar : algebraMap ℂ Γ(Dσ, ⊤) =
          baseHom (arithmeticComplexSupportMap C σ E) := by
        change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          (arithmeticComplexSupportMap C σ E).appLE ⊤ ⊤ le_top).hom =
            baseHom (arithmeticComplexSupportMap C σ E)
        have happ : (arithmeticComplexSupportMap C σ E).appLE ⊤ ⊤ le_top =
            (arithmeticComplexSupportMap C σ E).appTop := by
          simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
        rw [happ]
        rfl
      rw [hscalar]
      have hcomp : baseHom (r ≫ arithmeticComplexSupportMap C σ E) =
          r.appTop.hom.comp (baseHom (arithmeticComplexSupportMap C σ E)) :=
        ArithCoh.ClosedImmersion.baseHom_comp r (arithmeticComplexSupportMap C σ E)
      have hcomp_c := congrArg
        (fun f : ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) => f c) hcomp
      have hr : r ≫ arithmeticComplexSupportMap C σ E =
          𝟙 (Spec (CommRingCat.of ℂ)) :=
        actualRRRestrictionSupportPoint_base C E σ j
      have hbase : baseHom (r ≫ arithmeticComplexSupportMap C σ E) =
          baseHom (𝟙 (Spec (CommRingCat.of ℂ))) :=
        congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) =>
          baseHom f) hr
      have hbase_c := congrArg
        (fun f : ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) => f c) hbase
      calc
        r.appTop (baseHom (arithmeticComplexSupportMap C σ E) c) =
            baseHom (r ≫ arithmeticComplexSupportMap C σ E) c := hcomp_c.symm
        _ = baseHom (𝟙 (Spec (CommRingCat.of ℂ))) c := hbase_c
        _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c := rfl
    let T := (Scheme.Modules.pullback r).obj Fσ
    let sPull : Γ(T, ⊤) :=
      ArithCoh.ClosedImmersion.globalSectionsEquiv r T (u.app ⊤ s)
    have hunit : ArithCoh.ClosedImmersion.globalSectionsEquiv r T
        (u.app ⊤ ((algebraMap ℂ Γ(Dσ, ⊤) c) • s)) =
          r.appTop (algebraMap ℂ Γ(Dσ, ⊤) c) • sPull := by
      rw [Scheme.Modules.Hom.app_smul]
      exact ArithCoh.ClosedImmersion.globalSectionsEquiv_smul r T
        (algebraMap ℂ Γ(Dσ, ⊤) c) (u.app ⊤ s)
    have hwhole : ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        (actualRRRestrictionSupportFibreIso C E σ N j)).hom
      (ArithCoh.ClosedImmersion.globalSectionsEquiv r T
        (u.app ⊤ ((algebraMap ℂ Γ(Dσ, ⊤) c) • s))) =
      c • ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        (actualRRRestrictionSupportFibreIso C E σ N j)).hom sPull := by
      rw [hunit, hc]
      exact (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        (actualRRRestrictionSupportFibreIso C E σ N j)).hom.hom).map_smul c
          (show (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj T from sPull)
    simpa only [sPull, ArithCoh.ClosedImmersion.globalSectionsEquiv,
      ArithCoh.ClosedImmersion.sectionsEquiv_apply, id_eq] using hwhole

end ArithCoh.Faltings.RiemannRochConstruction
