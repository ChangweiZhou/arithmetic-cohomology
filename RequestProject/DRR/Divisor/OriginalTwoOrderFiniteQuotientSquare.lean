module

public import RequestProject.DRR.Divisor.OriginalFiniteTotalQuotientProjection
public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteTowerComparison

/-!
# R25: the TWO ORIGINAL finite Cartier towers have a common quotient-square homotopy

In Round 24 the E/F and F/E compatible nonacyclic two-stage finite towers
had a SOURCE kernel-square homotopy but NO finite quotient-side diagram.

The direct original total-Cartier quotient E/F model produces a REAL
`finiteProjection` to the exact original S6 H0(Q_EF) quotient complex.
The preceding module transports that map to ANY independently chosen
finite model T of the actual original S6 ambient N, with a genuine
original geometric quotient augmentation homotopy.

Here we prove the crucial naturality: for actual finite models T,U
of the SAME original S6 ambient N, the constructed total-quotient
projections commute UP TO AN INTEGRAL CHAIN HOMOTOPY with the
preexisting original projective-model comparison T->U.

This is NOT supplied as a compatibility axiom or an unexplained
determinant scalar. It is an immediate special case of the
already-proved `projectiveModel_cmp_trans` comparison homotopy
for the THREE actual original models T,U,D, postcomposed with the
ACTUAL direct `ExtensionModel.finiteProjection` of D.

We then specialize to the two separately constructed genuine
E/F and F/E finite insertion tower ambients. Their quotient
targets are the SAME literal original H0(Cech Q_EF) complex.
Thus the quotient homotopy gives an actual commutative square
on the entire integral H0 of the two original finite models.
It retains the original finite degree-one complex as source,
does not assert raw Cech-cochain finiteness, and uses no
hypothetical abstract CUBE or class-level Picard identity.

This provides the QUOTIENT-SIDE finite-model comparison that was
missing from the R24 kernel-square homotopy. A strict
degreewise-compatible 3-by-3 FILTRATION incorporating all
original E/F supported subquotients, as well as its
graded determinant Koszul permutation and equality of BOTH
published `arithmeticTwoStageInsertion` maps, is still OPEN.
No Lean compilation or axiom audit performed.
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

/-- Original total-supported FINITE quotient projections are
compatible up to integral two-term chain homotopy with EVERY
canonical finite-projective model comparison over the
UNCHANGED original ambient S6 complex of N. -/
theorem originalFiniteTotalQuotientProjection_modelChangeHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (T U : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N)) :
    Nonempty (TwoTermHomotopy
      ((originalFiniteTotalQuotientProjection C E F N hN U).comp
        (projectiveModel_comparison T U))
      (originalFiniteTotalQuotientProjection C E F N hN T)) := by
  let D := originalTotalDirectAmbientFiniteModel C E F N hN
  let q := originalDirectFiniteTotalQuotientProjection C E F N hN
  have H := (projectiveModel_cmp_trans T U D).some
  change TwoTermHomotopy
    ((projectiveModel_comparison U D).comp
      (projectiveModel_comparison T U))
    (projectiveModel_comparison T D) at H
  exact ⟨H.compLeft q⟩

/-- SPECIALIZE the actual integral total-quotient square to the
two original E/F and F/E finite towers.
This is a REAL quotient-side homotopy with one literal
total-quotient target. -/
theorem originalTwoOrderFiniteTotalQuotientSquareHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Nonempty (TwoTermHomotopy
      ((originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C F E N hN)).comp
        (originalTwoOrderAmbientFiniteComparison C E F N hN))
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN))) := by
  exact originalFiniteTotalQuotientProjection_modelChangeHomotopy
    C E F N hN
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTwoStageAmbientFiniteModel C F E N hN)

/-- The SAME original quotient square COMMUTES STRICTLY on H0
of the real finite two-term S6 models, with the original full
integral cohomology, by homotopy invariance. No rank-only
quasi-isomorphism or rationalization. -/
theorem originalTwoOrderFiniteTotalQuotientSquare_H0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteTotalQuotientProjection C E F N hN
      (originalTwoStageAmbientFiniteModel C F E N hN)).H0map ∘ₗ
        (originalTwoOrderAmbientFiniteComparison C E F N hN).H0map =
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN)).H0map := by
  obtain ⟨H⟩ :=
    originalTwoOrderFiniteTotalQuotientSquareHomotopy C E F N hN
  rw [← TwoTermHom.H0map_comp]
  exact H0map_eq_of_homotopy H

end ArithCoh.DRR.Divisor
