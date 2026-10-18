module

public import RequestProject.DRR.Divisor.OriginalFiniteGeometricQuotientFiltration
public import RequestProject.DRR.Divisor.OriginalFiniteStageGradedDeterminant

/-!
# R27: Koszul-signed integral insertion coherence on the TRUE corrected geometric finite quotient

Round 26 proved full graded finite-projective E/F 3x3 coherence using
a CHOSEN supported H0 splitting. R27 constructs the true
geometric total quotient defect θ as a REAL O_K-automorphism,
from the staged-to-direct S6 model comparison corrected by the
actual kernel-relative homotopy. It transports BOTH the total
quotient row and supported quotient row along θ, with the two
filtration squares still valid.

The theorem below instantiates the ALREADY PROVED
`canonicalInsertionMap_filtration` on this NEW original
GEOMETRICALLY CORRECTED finite 3x3 sequence. Crucially,
the TOTAL finite-projective quotient map is now EXACTLY the
strictified genuine geometric total quotient projection,
not the previously chosen H0 splitting.

Every determinant map is the real integral two-term
`canonicalInsertionMap` on actual finite projective terms,
including the unchanged original degree-one extension block.
The graded Koszul sign is computed from the original
filtration squares, not entered as a desired equality.

The supported quotient row is transported by θ as required
for genuine 3x3 commutativity. Its determinant may carry a
nontrivial integral unit relative to the original E/F
supported geometric map. Neither θ=1 nor det θ=1 is assumed,
and the full E/F vs F/E published insertion exchange
is NOT YET PROVED.

NO Lean compilation, kernel audit, or CI executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL geometrically strictified finite E/F 3x3
two-term determinant map coherence with full graded sign,
over O_K, retaining original nonacyclic extension blocks. -/
theorem originalFiniteGeometricCanonicalGradedFiltration
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let R := (𝓞 K)
    let A := originalTwoStageKernelFiniteModel C E F N hN
    let B := originalTwoStageIntermediateFiniteModel C E F N hN
    let D := originalTwoStageAmbientFiniteModel C E F N hN
    let a0 := integralDeterminantData R K A.P0
    let a1 := integralDeterminantData R K A.P1
    let b0 := integralDeterminantData R K B.P0
    let b1 := integralDeterminantData R K B.P1
    let c0 := curveInsertionQuotientData C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)
    let c1 := AcyclicModel.zeroDeterminantData (R := R) (K := K)
    let d0 := integralDeterminantData R K D.P0
    let d1 := integralDeterminantData R K D.P1
    let e0 := curveInsertionQuotientData C F N hN
    let e1 := AcyclicModel.zeroDeterminantData (R := R) (K := K)
    let f0 := originalDoubleSupportedS6H0DetData C E F N hN
    let f1 := AcyclicModel.zeroDeterminantData (R := R) (K := K)
    let P := originalFiniteStageFirstExact C E F N hN
    let Q := originalFiniteStageSecondExact C E F N hN
    let U := originalFiniteStageGeometricSupportedExact C E F N hN
    let V := originalFiniteStageGeometricTotalExact C E F N hN
    ((canonicalInsertionMap a0 a1 b0 b1 c0 c1 P).rTensor
        (LambdaLine e0.lattice e1.lattice)).trans
      (canonicalInsertionMap b0 b1 d0 d1 e0 e1 Q) =
    (TensorProduct.assoc R
      (LambdaLine a0.lattice a1.lattice)
      (LambdaLine c0.lattice c1.lattice)
      (LambdaLine e0.lattice e1.lattice)).trans
      (((canonicalInsertionMap c0 c1 f0 f1 e0 e1 U).lTensor
          (LambdaLine a0.lattice a1.lattice)).trans
        (canonicalInsertionMap a0 a1 d0 d1 f0 f1 V)) := by
  have hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI := curveInsertionQuotientH0_projective C E (twistDown F.ι N) hNF
  haveI := curveInsertionQuotientH0_projective C F N hN
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  exact canonicalInsertionMap_filtration
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P1)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
    (curveInsertionQuotientData C E (twistDown F.ι N) hNF)
    (AcyclicModel.zeroDeterminantData (R := 𝓞 K) (K := K))
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P1)
    (curveInsertionQuotientData C F N hN)
    (AcyclicModel.zeroDeterminantData (R := 𝓞 K) (K := K))
    (originalDoubleSupportedS6H0DetData C E F N hN)
    (AcyclicModel.zeroDeterminantData (R := 𝓞 K) (K := K))
    (originalFiniteStageFirstExact C E F N hN)
    (originalFiniteStageSecondExact C E F N hN)
    (originalFiniteStageGeometricSupportedExact C E F N hN)
    (originalFiniteStageGeometricTotalExact C E F N hN)
    (originalFiniteStageGeometricFiltrationSquare0 C E F N hN)
    (originalFiniteStageGeometricFiltrationSquare1 C E F N hN)

end ArithCoh.DRR.Divisor
