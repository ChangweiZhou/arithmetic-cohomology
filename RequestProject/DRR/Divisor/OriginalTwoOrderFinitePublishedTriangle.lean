module

public import RequestProject.DRR.Divisor.OriginalTwoStageFinitePublishedComparison

/-!
# Both Cartier insertion orders use the SAME published S6 determinant normalization

The original E/F and F/E finite-compatible insertion towers have an
actual original S6 target-model comparison
`originalTwoOrderAmbientFiniteDeterminant`.

Each staged model also has an ACTUAL model-to-published determinant
comparison `originalTwoStageFiniteToPublishedDeterminant`.
All three models are genuine `FiniteProjectiveModel` objects of
the SAME unchanged S6 ambient two-term complex of N, with their
original finite-projective degrees and possible nonzero H1.

By the already PROVED cone-normalized
`modelDeterminantComparison_trans`, the two ways to reach
the SAME originally chosen published determinant line of N
agree as full O_K-linear isomorphisms:
  EF ambient -> FE ambient -> published ambient
       = EF ambient -> published ambient.

This is NOT an equality of the original E/F and F/E
two-stage INSERTION maps; their sources differ by the
actual double-kernel source swap and by the original
finite-flat supported quotient tensor-factor ordering.
Those two source comparisons and the full graded
permutation/Koszul sign still require compatibility
with the finite-projective insertion determinants.

What this proves in source is that NO residual arbitrary
AMBIENT MODEL unit can be introduced when passing from
either compatible tower to the published arithmeticLambdaLine.
Together with the two individual published insertion
identifications, it isolates the original unresolved
D2 obstruction in the SOURCE / QUOTIENT graded exchange.

UNCOMPILED Lean source candidate. No axiom probes executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The two original E/F finite tower ambient comparison paths
to the SAME PUBLISHED arithmeticLambdaLine(C,N) agree
with the exact normalized S4-S6 cone/graded sign,
not just their underlying Picard classes. -/
theorem originalTwoOrderFinitePublishedDeterminant_triangle
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderAmbientFiniteDeterminant
      C.toProjectiveFlatRelativeCurve E F N hN).trans
        (originalTwoStageFiniteToPublishedDeterminant C F E N hN) =
      originalTwoStageFiniteToPublishedDeterminant C E F N hN := by
  let C₀ := C.toProjectiveFlatRelativeCurve
  let A := originalTwoStageAmbientFiniteModel C₀ E F N hN
  let B := originalTwoStageAmbientFiniteModel C₀ F E N hN
  let T := commonCechFiniteModel C₀ N hN
  let a0 := integralDeterminantData (𝓞 K) K A.P0
  let a1 := integralDeterminantData (𝓞 K) K A.P1
  let b0 := integralDeterminantData (𝓞 K) K B.P0
  let b1 := integralDeterminantData (𝓞 K) K B.P1
  let t0 := integralDeterminantData (𝓞 K) K T.P0
  let t1 := integralDeterminantData (𝓞 K) K T.P1
  change (modelDeterminantComparison A B a0 a1 b0 b1).trans
      (modelDeterminantComparison B T b0 b1 t0 t1) =
    modelDeterminantComparison A T a0 a1 t0 t1
  exact modelDeterminantComparison_trans A B T
    a0 a1 b0 b1 t0 t1

end ArithCoh.DRR.Divisor
