import FaltingsRROriginalCartierConeCycleNormalization
import FaltingsRRActualCanonicalResidueEvaluation
import FaltingsRRActualFrozenCorrectionCoefficient

/-! SOURCE ONLY / UNCOMPILED. Original point cone classes and fully
computed exponents. This data owner does not assert the pending geometric
cone quotient equality and imports no final adjoint, trace or norm result. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open HomologicalComplex CochainComplex ArithCoh.PNSerre
open scoped Classical TensorProduct BigOperators
local macro "signedTraceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (signedTraceLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (signedTraceLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (signedTraceLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (signedTraceLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (signedTraceLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (signedTraceLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _

local notation "CD" => originalCartierTotalDualCone C E w.embedding
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)

/-- Original kappa/H class, at the original supported-row degree. No
residue basis, trace value or auxiliary duality is used in its definition. -/
def actualRRCanonicalResiduePointConeClass (i : J) : (CD).homology c :=
  (eqToIso (congrArg (fun k : ℤ => (CD).homology k)
    (show n-1=c by have h := C.codimension_add_one; omega))).hom
    (originalCartierTotalCycleClass CD (n-1)
      ((pointConeData% originalPointCartierConeTerm) C E w.embedding i)
      (by simpa only [show n-1+1=n by omega] using
        (pointConeData% originalPointCartierConeTerm_closed) C E w.embedding i))

/-- Three computed signs and no scalar input: raw corrected Ext/triangle,
original dual-column conversion, and signed omegaPN chart to the raw ordered
point-linear differential wedge. The canonical presentation argument only
keeps this definition on the SAME actual geometric data as its consumers. -/
def actualRRCanonicalResidueLocalClassExponent (i : J) : ℕ :=
  (fun (_ : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
      P A hConnected omega_rel eOmega) =>
    actualRRFrozenCorrectionLocalExponent C hregular hdim w p hp
      (actualRRHorizontalResidueOrder C hregular hdim w p hp i) +
    C.codimension * (C.codimension-1) / 2 +
    ((pointConeData% originalPointChart) C E w.embedding i).val) hcanonical

/-- The SAME class exponent plus the original cone-pairing minus. -/
def actualRRCanonicalResidueConeExponent (i : J) : ℕ :=
  actualRRCanonicalResidueLocalClassExponent C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp i + 1

@[simp] theorem actualRRCanonicalResidueConeExponent_eq (i : J) :
    actualRRCanonicalResidueConeExponent C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp i =
    actualRRCanonicalResidueLocalClassExponent C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp i + 1 := rfl

end ArithCoh.Faltings.RiemannRochConstruction
