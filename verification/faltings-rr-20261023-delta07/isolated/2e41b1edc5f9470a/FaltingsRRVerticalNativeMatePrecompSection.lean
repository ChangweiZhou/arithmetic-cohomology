import FaltingsRRVerticalNativeUnitArrowCore

/-! The actual native vertical insertion, followed by the existing fixed
positive tensor/unit comparison on the complex fibre. This is only the
original sheaf-arrow application, not a norm or full RR increment claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "unitCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeUnitArrowCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

namespace ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "BEGIN unitArrow_mate_precomp_section"

/-- Apply the two existing sheaf-map equalities before substituting any
concrete native frame. The middle scalar remains a section of the unit module. -/
private theorem unitArrow_mate_precomp_section {X Y : Scheme}
    (f : Y ⟶ X) (N M : X.Modules) (J : N ⟶ M)
    (φ : (Scheme.Modules.pullback f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (iM : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (iN : N ⟶ SheafOfModules.unit X.ringCatSheaf)
    (hMate : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M
      (SheafOfModules.unit Y.ringCatSheaf) φ = iM ≫ structureSheafMap f)
    (hComp : J ≫ iM = iN) (W : X.Opens) (g : Γ(N, W)) :
    φ.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W
        (J.app W g)) = f.app W (iN.app W g) := by
  have hi := (unitCore% unitArrow_section_comp) N M
    (SheafOfModules.unit X.ringCatSheaf) J iM iN hComp W g
  have hm := (unitCore% unitArrow_mate_section) f M φ iM hMate W (J.app W g)
  exact hm.trans (congrArg
    (fun r : Γ(SheafOfModules.unit X.ringCatSheaf, W) => f.app W r) hi)

#eval IO.eprintln "BODY COMPLETE unitArrow_mate_precomp_section"

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.unitArrow_mate_precomp_section
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.unitArrow_mate_precomp_section
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ABSTRACT PRECOMPOSITION AUDIT COMPLETE"
