import FaltingsRRActualHorizontalPointGreenNorm
import RequestProject.Archimedean.ComplexPointInsertion.CoreWeightedHermitian

/- Source-only literal norm constructor. The frame and pole coefficient are
chosen together from the original Green producer on the same ordered point.
This is not yet a norm on the arithmetic prime fibre or on all O(D). -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField Set TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology ContDiff Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreenNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
  (σ : K →+* ℂ)
local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))



/-- Generic literal induced-norm conversion; no concrete Green core unfolds. -/
private theorem actualGreenCoreNorm_inducedNorm_receiver
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (v : V) :
    letI := c
    letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ArithCoh.Archimedean.ComplexPointInsertion.coreNorm c v = ‖v‖ := rfl

run_cmd do (← IO.getStderr).putStrLn "GREEN_NORM_PROBE: generic induced norm done"

local notation "q[" j "]" => (actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j
local notation "core[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenCore)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "coord[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenCoordinates)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "coef[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenCoefficient)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "d[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenData)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "UG[" j "]" => (show (complexFibre C σ).affineOpens from
  ⟨(complexFibre C σ).basicOpen (d[j]).1,
    (complexFibreChosenChart C σ hSmooth (q[j])).isAffineOpen.basicOpen (d[j]).1⟩)

private theorem actualGreenCoreNorm_originalFormula_receiver
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length)
    (v : GeometricComplexPointFibre (q[j]).val.ker.toModules (q[j]).val) :
    ArithCoh.Archimedean.ComplexPointInsertion.coreNorm (core[j]) v =
      ‖(coord[j]) v‖ / (coef[j]) :=
  (actualGreenCoreNorm_inducedNorm_receiver (core[j]) v).trans
    ((actualGreenNorm% actualRRHorizontalPointOriginalGreenCore_norm)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) v)

run_cmd do (← IO.getStderr).putStrLn "GREEN_NORM_PROBE: original induced norm application done"

private theorem actualGreenCoordinates_originalData_receiver
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) :
    coord[j] = cartierGeometricPointCoordinates (q[j]).val.ker (UG[j]) (d[j]).2.2.1
      (d[j]).2.2.2.1 (d[j]).2.2.2.2.1 (q[j]).val (d[j]).2.2.2.2.2.1 := rfl

run_cmd do (← IO.getStderr).putStrLn "GREEN_NORM_PROBE: original coordinate data done"
#print axioms actualGreenCoreNorm_inducedNorm_receiver
#print axioms actualGreenCoreNorm_originalFormula_receiver
#print axioms actualGreenCoordinates_originalData_receiver
end ArithCoh.Faltings.RiemannRochConstruction
