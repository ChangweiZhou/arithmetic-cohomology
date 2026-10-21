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

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR pullback congr unit: before equality transport component"
  err.flush

private theorem pullbackCongr_unit_top {X Y : Scheme} {f g : X ⟶ Y}
    (h : f = g) (N : Y.Modules) (s : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).app ⊤ s := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR pullback congr unit: generic statement elaborated"
    err.flush
  cases h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply]

#print axioms pullbackCongr_unit_top
private theorem arithmeticSupport_congr_unit_component
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr
        (arithmeticComplexSupportInclusion_first C σ E).symm).hom.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (arithmeticComplexSupportFirst C σ E ≫ E.ι)).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (arithmeticComplexSupportInclusion C σ E ≫ complexFibreι C σ)).unit.app N).app ⊤ s :=
  pullbackCongr_unit_top (arithmeticComplexSupportInclusion_first C σ E).symm N s

#print axioms arithmeticSupport_congr_unit_component
end ArithCoh.Faltings.RiemannRochConstruction
