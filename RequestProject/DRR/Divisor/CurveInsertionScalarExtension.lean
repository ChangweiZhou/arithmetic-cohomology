module

public import RequestProject.DRR.Divisor.CurveInsertionPairing
public import RequestProject.DRR.PairingMaps.BaseChange

/-!
# Scalar-extension square for the original arithmetic divisor insertion pairing

This specializes the *proved* tensor/dual base-change square to the genuine
S6 insertion maps of the original projective-flat arithmetic curve and
finite-flat Cartier divisor, including the degree-one cohomology retained
in those actual determinant lines.

The result is an equality of concrete linear equivalences. It proves
ordinary scalar-extension naturality for this fixed insertion pairing.
It does NOT claim that the determinant line of a base-changed *geometric
curve* is itself identified with the scalar extension of the original
S6 complex; that cohomology-and-base-change comparison is still open.
It does not identify a Quillen metric, generic Mumford map or graded
global CUBE.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The geometric negative insertion cross-effect on the exact original
S6 lines commutes with scalar extension, using the SAME pair of original
geometric insertion maps and the explicit dual-evaluation comparison.
This is a map equality, not an equality of Picard classes. -/
theorem arithmeticNegativeInsertionCrossEffect_scalarExtension
    (S : Type*) [CommRing S] [Algebra (𝓞 K) S] :
    (PairingMaps.crossEffectExtension S).trans
      (PairingMaps.crossEffect
        (PairingMaps.extendedInsertion S (arithmeticInsertion C E N hN))
        (PairingMaps.extendedInsertion S
          (arithmeticInsertion C E
            (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)))) =
      (LinearEquiv.baseChange (𝓞 K) S _ _
        (arithmeticNegativeInsertionCrossEffect C E N hN)).trans
          (PairingMaps.dualTensorExtension S) := by
  exact PairingMaps.crossEffect_baseChange S
    (arithmeticInsertion C E N hN)
    (arithmeticInsertion C E
      (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))

end ArithCoh.DRR.Divisor
