import FaltingsRROriginalQuotientCoefficientUnitComposite02Check
import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Exact finite-support component of arithmetic RR.  This file constructs
H0 base change for the original supported restriction quotient using its
actual affine support, and retains the original restriction-unit sections.
It does not assert an unproved global base-change isomorphism of quotient sheaves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

-- The exact cancellation helper from the accepted coefficient-unit owner.
local macro "originalModuleIso_inv_hom_top" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
    `ArithCoh.Faltings.RiemannRochConstruction.originalModuleIso_inv_hom_top)

-- CHECKED COMPONENT SOURCE. Typed component reductions for the exact original Q mate.
-- These eliminate only identity/composition wrappers, never unfold pullback.
private theorem originalPullbackUnit_naturality_top {X Y : Scheme}
    (f : X ⟶ Y) {M N : Y.Modules} (u : M ⟶ N) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map u).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ x) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ (u.app ⊤ x) := by
  have h := congrArg (fun z => z.app ⊤ x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality u)
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    AddCommGrpCat.comp_apply] using h.symm

private theorem originalPullbackCounit_unit_top {X Y : Scheme}
    (f : X ⟶ Y) (M : X.Modules)
    (x : Γ((Scheme.Modules.pushforward f).obj M, ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pushforward f).obj M)).app ⊤ x) = x := by
  have h := congrArg (fun z => z.app ⊤ x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).right_triangle_components M)
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.Hom.id_app, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using h

private theorem originalPullbackMate_top {X Y : Scheme}
    (f : X ⟶ Y) (M : Y.Modules) (P : X.Modules)
    (u : (Scheme.Modules.pullback f).obj M ⟶ P) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M P u).app ⊤ x =
      u.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ x) := by
  have h := congrArg (fun z => z.app ⊤ x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit (f := u))
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    AddCommGrpCat.comp_apply] using h

-- CHECKED COMPONENT SOURCE. Requires the exact coefficient-unit theorem and typed component reductions.
theorem arithmeticOriginalQuotientSheafMap_unit_section
    (N : C.X.Modules) (x : Γ(restrictQuot E.ι N, ⊤)) :
    (arithmeticOriginalQuotientSheafMap C σ E N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).unit.app
        (restrictQuot E.ι N)).app ⊤ x) =
    (arithmeticComplexSupportCoefficientIso C σ E N).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (arithmeticComplexSupportFirst C σ E)).unit.app
          ((Scheme.Modules.pullback E.ι).obj N)).app ⊤ x) := by
  let M := (Scheme.Modules.pullback E.ι).obj N
  let Q := restrictQuot E.ι N
  let b := arithmeticComplexSupportFirst C σ E
  let q := arithmeticComplexSupportInclusion C σ E
  let j := complexFibreι C σ
  let ε := (Scheme.Modules.pullbackPushforwardAdjunction E.ι).counit.app M
  let βQ := arithmeticComplexSupportCoefficientIso C σ E Q
  let βN := arithmeticComplexSupportCoefficientIso C σ E N
  let y : Γ((Scheme.Modules.pullback E.ι).obj Q, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app Q).app ⊤ x
  let t : Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback E.ι).obj Q), ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app
      ((Scheme.Modules.pullback E.ι).obj Q)).app ⊤ y
  let w : Γ(complexLine C σ Q, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ x
  let u : Γ((Scheme.Modules.pullback q).obj (complexLine C σ Q), ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (complexLine C σ Q)).app ⊤ w
  have hβ : βQ.hom.app ⊤ t = u :=
    arithmeticComplexSupportCoefficientIso_unit C σ E Q x
  have hcanc : βQ.inv.app ⊤ u = t := by
    calc
      _ = βQ.inv.app ⊤ (βQ.hom.app ⊤ t) := congrArg (βQ.inv.app ⊤) hβ.symm
      _ = t := originalModuleIso_inv_hom_top βQ.symm t
  have ht : ε.app ⊤ y = x := originalPullbackCounit_unit_top E.ι M x
  have hn : ((Scheme.Modules.pullback b).map ε).app ⊤ t =
      ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app M).app ⊤ x := by
    calc
      _ = ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app M).app ⊤
          (ε.app ⊤ y) := originalPullbackUnit_naturality_top b ε y
      _ = _ := congrArg
        (((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app M).app ⊤) ht
  have hmate := originalPullbackMate_top q (complexLine C σ Q)
    ((Scheme.Modules.pullback q).obj (complexLine C σ N))
    (βQ.inv ≫ (Scheme.Modules.pullback b).map ε ≫ βN.hom) w
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply] at hmate
  calc
    _ = βN.hom.app ⊤ (((Scheme.Modules.pullback b).map ε).app ⊤
        (βQ.inv.app ⊤ u)) := hmate
    _ = βN.hom.app ⊤ (((Scheme.Modules.pullback b).map ε).app ⊤ t) :=
      congrArg (fun v => βN.hom.app ⊤ (((Scheme.Modules.pullback b).map ε).app ⊤ v)) hcanc
    _ = _ := congrArg (βN.hom.app ⊤) hn

#print axioms arithmeticOriginalQuotientSheafMap_unit_section
end ArithCoh.Faltings.RiemannRochConstruction
