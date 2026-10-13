module

public import RequestProject.DRR.Divisor.OriginalFiniteOtherSupportedQuotientFactorization

/-!
# R25: BOTH original finite insertion orders form one actual H0 quotient diamond

The earlier R25 source now provides three GENUINE integral finite-model
homotopy squares, not independently assumed comparison maps:

1. A common TOTAL quotient projection T_EF -> H0(Q_EF) and
   T_FE -> H0(Q_EF) compatible with the actual original S6
   ambient projective-model comparison up to chain homotopy.
2. The actual original E-then-F OUTER F-supported finite
   projection factors through H0(Q_EF), on the full
   integral finite model H0.
3. The actual opposite F-then-E OUTER E-supported finite
   projection factors through the SAME H0(Q_EF), on its
   full integral finite model H0.

Here we combine those three original maps into a two-order
cohomological diamond ON THE SAME E/F FINITE AMBIENT MODEL:

                 H0(T_EF) --u--> H0(T_FE)
                    |                 |
                 q_total           q_total
                    |                 |
                    +--> H0(Q_EF) <--+
                          |    |
                          v    v
                       H0(Q_F)  H0(Q_E)

The F outer projection from T_EF and the E outer projection
from T_FE (transported through u) are EXACTLY the two
original geometric supported restrictions of the COMMON
total quotient map on all integral H0 classes.

No generic quotient model, Picard class, or independent
comparison scalar is imposed. The actual original nonacyclic
finite tower carries its full extension block and nonzero
possible H1, and the comparison uses a proven integral
two-term homotopy before passing to H0.

This is STILL NOT the graded determinant-line exchange:
a determinant of a 3-by-3 filtered finite-projective
two-term complex needs degreewise compatible quotient
maps and the exact Koszul permutation. Those are open.

Lean source candidate; no compilation or axiom audit.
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

/-- The two independent ORIGINAL outer finite-flat quotient
maps fit into ONE STRICT cohomological diamond through
the literal original total-supported quotient H0, with
the original finite E/F-versus-F/E ambient comparison.
Both conclusions are equalities of FULL O_K-linear maps. -/
theorem originalTwoOrderFiniteSupportedH0Diamond
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageFiniteOuterQuotientProjection C E F N hN).H0map =
      (originalTotalToLastConcentratedH0 C E F N).H0map ∘ₗ
        (originalFiniteTotalQuotientProjection C E F N hN
          (originalTwoStageAmbientFiniteModel C E F N hN)).H0map
    ∧
    (originalOtherTwoStageFiniteOuterQuotientProjection C E F N hN).H0map
        ∘ₗ (originalTwoOrderAmbientFiniteComparison C E F N hN).H0map =
      (originalTotalToFirstConcentratedH0 C E F N hN).H0map ∘ₗ
        (originalFiniteTotalQuotientProjection C E F N hN
          (originalTwoStageAmbientFiniteModel C E F N hN)).H0map := by
  constructor
  · exact (originalTwoStageFiniteOuterViaTotal_H0 C E F N hN).symm
  · apply LinearMap.ext
    intro x
    have hfirst := originalOtherTwoStageFiniteOuterViaTotal_H0 C E F N hN
    have hcommon := originalTwoOrderFiniteTotalQuotientSquare_H0 C E F N hN
    change
      (originalOtherTwoStageFiniteOuterQuotientProjection C E F N hN).H0map
        ((originalTwoOrderAmbientFiniteComparison C E F N hN).H0map x) =
      (originalTotalToFirstConcentratedH0 C E F N hN).H0map
        ((originalFiniteTotalQuotientProjection C E F N hN
          (originalTwoStageAmbientFiniteModel C E F N hN)).H0map x)
    calc
      _ = (originalTotalToFirstConcentratedH0 C E F N hN).H0map
          ((originalFiniteTotalQuotientProjection C E F N hN
            (originalTwoStageAmbientFiniteModel C F E N hN)).H0map
            ((originalTwoOrderAmbientFiniteComparison C E F N hN).H0map x)) :=
        (LinearMap.congr_fun hfirst
          ((originalTwoOrderAmbientFiniteComparison C E F N hN).H0map x)).symm
      _ = _ := congrArg
        (originalTotalToFirstConcentratedH0 C E F N hN).H0map
        (LinearMap.congr_fun hcommon x)

end ArithCoh.DRR.Divisor
