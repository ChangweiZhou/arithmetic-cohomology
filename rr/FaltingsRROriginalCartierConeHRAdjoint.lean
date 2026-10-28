import FaltingsRROriginalCartierTotalTraceHR
import FaltingsRROriginalCartierConeHomologyPairing

/-! SOURCE ONLY / UNCOMPILED. The exact fixed cone pairing, evaluated on
its original triangle boundary, is the OFFICIAL original point Serre
pairing. No local residue normalization or terminal TraceRows is imported.
The supported quotient-to-HR connecting square is deliberately separate:
this file does not rename the cone's minus projection as PointPair.seqδ. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.DRR.Divisor ArithCoh.Projective
local macro "coneHRData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "coneHRPair%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coneHRCycles%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConeHomologyPairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "P" => (coneHRData% originalPointPolyData) C σ
local notation "Q" => (coneHRData% originalPointCommonPolyData) C E σ
local notation "r" => (coneHRData% originalPointCommonRightPolyHom) C E σ
local notation "TP" => (totT ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "GP" => (totG ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "TQ" => (totT ℂ C.dimension Q (allSlots Q) (allSlots_ok Q)).complex
local notation "GQ" => (totG ℂ C.dimension Q (allSlots Q) (allSlots_ok Q)).complex
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "CD" => originalCartierTotalDualCone C E σ
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- Closedness of the literal original minus-first-projection boundary. -/
theorem originalCartierTotalPrimalBoundary_closed
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TQ).d 1 2 (originalCartierTotalPrimalBoundary C E σ x) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierTotalPrimalBoundary,coneHRPair% cartierConeBoundary_eq,map_neg,
    ((coneHRCycles% cartierPrimal_cycle_components) r x hx).1,neg_zero]

theorem originalCartierTotalDualBoundary_closed
    (z : (CD).X (n-1)) (hz : (CD).d (n-1) n z = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (GP).d n (n+1) (originalCartierTotalDualBoundary C E σ z) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierTotalDualBoundary,coneHRPair% cartierDualConeBoundary_eq,map_neg,
    ((coneHRCycles% cartierDual_cycle_components) r z hz).1,neg_zero]

/-- The actual original HR image of the primal cone boundary. It uses the
inverse of the EXISTING finite lift on homology, not a chosen scalar. -/
def originalCartierPrimalConeBoundaryPointH1
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalCartierCommonTotalPointH1 C E σ
    (originalCartierTotalCycleClass TQ 1 (originalCartierTotalPrimalBoundary C E σ x)
      (originalCartierTotalPrimalBoundary_closed C E σ x hx))

/-- SECOND actual cone adjoint read through the original full-H1 Serre
pairing. Both raw-cone minus signs have been retained before cancellation.
There is no remaining sign in THIS equality; comparison with the supported
geometric quotient still has its own explicit original-row normalization. -/
theorem originalCartierCone_originalPoint_delta
    (y : (GQ).X c) (hy : (GQ).d c (c+1) y = 0)
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ
      ((CochainComplex.mappingCone.inr (originalCartierTotalDualArrow C E σ)).f (n-1)
        (by simpa only [show n-1=c by have h := C.codimension_add_one; omega] using y)) x =
    originalPointSerrePairing1 C I hI σ
      (originalCartierCommonDualTotalPointH0 C E σ
        (originalCartierTotalCycleClass GQ c y hy))
      (originalCartierPrimalConeBoundaryPointH1 C E σ x hx) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : n-1=c := by have h := C.codimension_add_one; omega
  have hcone := originalCartierTotalConePairing_delta C E σ
    (by simpa only [hc] using y) x
  have htrace := originalCartierCommonTotalTrace_pointPairing1_cycle C E σ y hy
    (originalCartierTotalPrimalBoundary C E σ x)
    (originalCartierTotalPrimalBoundary_closed C E σ x hx)
  exact (by simpa only [hc] using hcone).trans htrace.symm

/-- Independent UNIT companion used by the residue point class. The
boundary is the actual minus projection from the SAME strict dual cone. -/
theorem originalCartierCone_originalPoint_q
    (z : (CD).X (n-1)) (hz : (CD).d (n-1) n z = 0)
    (b : (TP).X 0) (hb : (TP).d 0 1 b = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ z
      ((CochainComplex.mappingCone.inr (originalCartierTotalPrimalArrow C E σ)).f 0 b) =
    originalPointSerrePairing0 C O hO σ
      (originalCartierUnitDualTotalPointH1 C E σ
        (originalCartierTotalCycleClass GP (c+1)
          (by simpa only [show c+1=n by have h := C.codimension_add_one; omega] using
            originalCartierTotalDualBoundary C E σ z)
          (by simpa only [show c+1=n by have h := C.codimension_add_one; omega,
            show c+2=n+1 by have h := C.codimension_add_one; omega] using
              originalCartierTotalDualBoundary_closed C E σ z hz)))
      (originalCartierUnitTotalPointH0 C E σ (originalCartierTotalCycleClass TP 0 b hb)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : c+1=n := by have h := C.codimension_add_one; omega
  have hc' : c+2=n+1 := by omega
  have hcone := originalCartierTotalConePairing_q C E σ z b
  have htrace := originalCartierUnitTotalTrace_pointPairing0_cycle C E σ
    (by simpa only [hc] using originalCartierTotalDualBoundary C E σ z)
    (by simpa only [hc,hc'] using originalCartierTotalDualBoundary_closed C E σ z hz) b hb
  exact hcone.trans (by simpa only [hc] using htrace.symm)
end ArithCoh.Faltings.RiemannRochConstruction
