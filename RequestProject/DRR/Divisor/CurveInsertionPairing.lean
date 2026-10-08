module

public import RequestProject.DRR.Divisor.CurveInsertionMaps
public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# Actual horizontal cross-effect from nonacyclic geometric insertion

The two genuine geometric insertion maps, for N and for the structure sheaf,
produce the negative-divisor cross-effect by actual dual evaluation and tensor
cancellation. The result is the inverse normalized quotient determinant line.
No acyclic kernel condition, Picard-class witness or free generator is used.
The original insertion signs remain inside the evaluation maps. Full graded
coherence, source-model/embedding coherence and global Mumford normalization
are not conclusions of this fixed-embedding construction.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor
open SerreLambda PairingMaps

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual source determinant factors of the negative horizontal cross-effect. -/
abbrev arithmeticNegativeInsertionCrossEffectLine :=
  CrossEffectLine (𝓞 K)
    (arithmeticLambdaLine C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN))
    (arithmeticLambdaLine C N hN)
    (arithmeticLambdaLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
      (locallyRankOne_twistDown E.ι _ E.cartier (locallyRankOne_unit C.X)))
    (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))

/-- Actual ordinary line-map realization of the inverse finite-divisor norm
cross-effect, using both geometric S6 insertions with full integral H¹. -/
def arithmeticNegativeInsertionCrossEffect :
    arithmeticNegativeInsertionCrossEffectLine C E N hN ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K)
        ↥((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N
          (hN := hN)).lattice : Submodule (𝓞 K) K) ⊗[𝓞 K]
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
          (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice) :=
  PairingMaps.crossEffect (arithmeticInsertion C E N hN)
    (arithmeticInsertion C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))

end ArithCoh.DRR.Divisor
