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

-- Local component calculation for the exact original pullback comparison.
private theorem originalModuleIso_inv_hom_top {X : Scheme} {M P : X.Modules}
    (e : M ≅ P) (t : Γ(P, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ t) = t := by
  have h := congrArg (fun z : P ⟶ P => z.app ⊤ t) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using h

theorem arithmeticSupportPullbackComp_cancel_unit
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    let a := arithmeticComplexSupportFirst C σ E
    ((Scheme.Modules.pullbackComp a E.ι).hom.app N).app ⊤
      (((Scheme.Modules.pullbackComp a E.ι).inv.app N).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s := by
  exact originalModuleIso_inv_hom_top
    ((Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).app N) _

#check arithmeticSupportPullbackComp_cancel_unit
#print axioms arithmeticSupportPullbackComp_cancel_unit
end ArithCoh.Faltings.RiemannRochConstruction
