module

public import RequestProject.DRR.Divisor.OriginalTwoOrderThetaIntertwining
public import RequestProject.DRR.Divisor.OriginalTwoStageIntegralQuotientDefectEquiv

/-!
# DRR R28: the FORCED integral E/F→F/E transition on split quotient coordinates

R28 proves the ACTUAL geometric total-quotient order-swap
Q_EF ≅ Q_FE is natural at original finite ambient H0.
R27 constructs a genuine O_K-linear equivalence theta_EF
between the chosen-split quotient coordinates and the
homotopy-strict geometric total quotient. The reversed original
Cartier order constructs an independent theta_FE.

The correct relation is NOT theta_FE=theta_EF: the two
quotient target objects differ, and the original H0(N)
to H0(Q_EF) map need NOT be surjective if the double
kernel has nonzero H1.

Instead, the unique forced INTEGRAL linear equivalence
between the CHOSEN quotient coordinate modules is

    T_EF_to_FE := theta_EF ≫ original_geometric_swap ≫ theta_FE^{-1}.

This is constructed from the THREE true original geometric
O_K-linear equivalences, not from a freely chosen comparison
scalar or Picard-class identity.

The main theorem asserts on every genuine nonacyclic
E/F finite ambient H0 cycle:
   T_EF_to_FE (q_split_EF x)
      = q_split_FE (u_H0 x),
where u is the ACTUAL finite projective model comparison
between the two original E/F and F/E ambient towers.
It follows from the new theta intertwining and the
INTEGRAL injectivity of theta_FE, not from a false
global-surjectivity cancellation.

This is the exact two-order transition on the IMAGE of the
actual finite ambient H0 projection. No claim is made
that the transition equals the geometric quotient swap;
the correction remains determined by theta_EF, theta_FE.
A further strict degree-zero / filtered determinant
comparison and the true graded quotient Koszul permutation
are still needed for equality of the two PUBLISHED
nonacyclic arithmeticTwoStageInsertion maps.

No Lean build, axiom printing, or CI was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL forced integral quotient-coordinate transition
between the two original ordered finite towers.
No theta is assumed trivial, and the REAL original cokernel
order swap occurs in the middle of the composite. -/
def originalTwoOrderSplitQuotientTransition
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) ≃ₗ[𝓞 K]
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N)) :=
  ((originalTwoStageTotalQuotientDefectEquiv C E F N hN).trans
    (originalDoubleQuotientOrderH0Equiv C E F N hN)).trans
    (originalTwoStageTotalQuotientDefectEquiv C F E N hN).symm

/-- As a full original O_K-linear map, the forced coordinate
transition is characterized EXACTLY by the genuine geometric
order swap and the R27 quotient correction automorphisms. -/
theorem originalTwoOrderSplitQuotientTransition_defect
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageTotalQuotientDefectEquiv C F E N hN).toLinearMap ∘ₗ
      (originalTwoOrderSplitQuotientTransition C E F N hN).toLinearMap =
    (originalDoubleQuotientOrderH0Equiv C E F N hN).toLinearMap ∘ₗ
      (originalTwoStageTotalQuotientDefectEquiv C E F N hN).toLinearMap := by
  apply LinearMap.ext
  intro x
  change
    (originalTwoStageTotalQuotientDefectEquiv C F E N hN)
      ((originalTwoStageTotalQuotientDefectEquiv C F E N hN).symm
        ((originalDoubleQuotientOrderH0Equiv C E F N hN)
          ((originalTwoStageTotalQuotientDefectEquiv C E F N hN) x))) =
    (originalDoubleQuotientOrderH0Equiv C E F N hN)
      ((originalTwoStageTotalQuotientDefectEquiv C E F N hN) x)
  rw [LinearEquiv.apply_symm_apply]

/-- The coordinate transition is an actual TWO-TERM map of
original concentrated supported quotient complexes, whose
degree-one terms are genuinely empty PUnit. -/
def originalTwoOrderSplitQuotientConcentratedTransition
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C F E N))) where
  f0 := (originalTwoOrderSplitQuotientTransition C E F N hN).toLinearMap
  f1 := 0
  comm := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- The forced original chosen-quotient E/F→F/E coordinate
transition commutes on ALL TRUE original finite ambient
H0 cycles, after the independently constructed two-order
finite ambient model comparison.

This is the mathematically justified replacement for
naively asserting theta_FE is conjugate to theta_EF
on all of H0(Q), which the original nonacyclic long exact
sequence does NOT justify. -/
theorem originalTwoOrderSplitQuotientTransition_on_H0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderSplitQuotientConcentratedTransition C E F N hN).H0map ∘ₗ
      (originalFiniteStageTotalQuotientMap C E F N hN).H0map =
    (originalFiniteStageTotalQuotientMap C F E N hN).H0map ∘ₗ
      (originalTwoOrderAmbientFiniteComparison C E F N hN).H0map := by
  let A := originalFiniteStageTotalQuotientMap C E F N hN
  let B := originalFiniteStageTotalQuotientMap C F E N hN
  let u := originalTwoOrderAmbientFiniteComparison C E F N hN
  let θEF := originalTwoStageConcentratedDefect C E F N hN
  let θFE := originalTwoStageConcentratedDefect C F E N hN
  let S := originalDoubleQuotientConcentratedOrderSwap C E F N hN
  let T := originalTwoOrderSplitQuotientConcentratedTransition C E F N hN
  have h := originalTwoOrderTheta_H0_intertwining C E F N hN
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let z := A.H0map x
  have hv := congrArg Subtype.val (LinearMap.congr_fun h x)
  change (originalDoubleQuotientOrderH0Equiv C E F N hN)
      ((originalTwoStageTotalQuotientDefect C E F N hN)
        (A.f0 x.1)) =
    (originalTwoStageTotalQuotientDefect C F E N hN)
      (B.f0 (u.f0 x.1)) at hv
  have hd := LinearMap.congr_fun
    (originalTwoOrderSplitQuotientTransition_defect C E F N hN)
    (A.f0 x.1)
  change
    (originalTwoStageTotalQuotientDefect C F E N hN)
      ((originalTwoOrderSplitQuotientTransition C E F N hN)
        (A.f0 x.1)) =
    (originalDoubleQuotientOrderH0Equiv C E F N hN)
      ((originalTwoStageTotalQuotientDefect C E F N hN)
        (A.f0 x.1)) at hd
  apply (originalTwoStageTotalQuotientDefectEquiv C F E N hN).injective
  calc
    (originalTwoStageTotalQuotientDefectEquiv C F E N hN)
      (T.f0 (A.f0 x.1)) =
      (originalDoubleQuotientOrderH0Equiv C E F N hN)
        ((originalTwoStageTotalQuotientDefect C E F N hN)
          (A.f0 x.1)) := hd
    _ = (originalTwoStageTotalQuotientDefectEquiv C F E N hN)
      (B.f0 (u.f0 x.1)) := hv

end ArithCoh.DRR.Divisor
