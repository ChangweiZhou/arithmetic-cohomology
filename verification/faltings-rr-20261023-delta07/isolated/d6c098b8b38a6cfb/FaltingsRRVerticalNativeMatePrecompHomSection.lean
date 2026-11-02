import FaltingsRRVerticalNativeMatePrecompSection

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
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeUnitArrowCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "matePrecomp%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeMatePrecompSection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "BEGIN unitArrow_mate_precomp_hom_section"

/-- Transport only the existing unit-arrow hom equality while all sheaf
objects and arrows remain abstract. No geometric scalar identity is assumed. -/
private theorem unitArrow_mate_precomp_hom_section {X Y : Scheme}
    (f : Y ⟶ X) (N M : X.Modules) (J : N ⟶ M)
    (ψ φ : (Scheme.Modules.pullback f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (iM : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (iN : N ⟶ SheafOfModules.unit X.ringCatSheaf)
    (hHom : ψ = φ)
    (hMate : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M
      (SheafOfModules.unit Y.ringCatSheaf) φ = iM ≫ structureSheafMap f)
    (hComp : J ≫ iM = iN) (W : X.Opens) (g : Γ(N, W)) :
    ψ.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W
        (J.app W g)) = f.app W (iN.app W g) := by
  rw [hHom]
  exact (matePrecomp% unitArrow_mate_precomp_section)
    f N M J φ iM iN hMate hComp W g

#eval IO.eprintln "BODY COMPLETE unitArrow_mate_precomp_hom_section"

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.unitArrow_mate_precomp_hom_section
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.unitArrow_mate_precomp_hom_section
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ABSTRACT HOM TRANSPORT AUDIT COMPLETE"
