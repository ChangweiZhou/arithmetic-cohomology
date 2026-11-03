module

public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingImageDefect
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6FiniteModel

/-!
# R29: torsion in the original connecting image cannot affect the quotient discrepancy

The R29 two-order transition mismatch is now a precise O_K-linear map
  omega : im(delta_EF) -> H0([H0_S6(Q_FE) -> 0]).

The original F/E total-supported quotient H0 is FINITE PROJECTIVE
over O_K by the true finite-flat supported cohomology argument.
It is therefore torsion-free over the arithmetic Dedekind domain O_K.

As a consequence, omega KILLS ALL TORSION ELEMENTS of
the ORIGINAL connecting image, including arbitrary finite-order
classes in the integral H1 of the double Cartier kernel:
  r ≠ 0, r*z = 0   ->   omega(z) = 0.

This is the exact mathematical reduction: the only possible
failure of the two genuine quotient transitions to agree
can come from the NON-TORSION part of the connecting image.
No finiteness/free-basis claim about raw Cech cochains is used.

In particular, if the entire connecting IMAGE is torsion, then
omega is ZERO and the two original quotient transitions agree
on ALL integral total quotient H0 classes. We prove this as an
explicit conditional theorem; we DO NOT assert its hypothesis
holds for an arbitrary original line sheaf or set H1=0.

The general non-torsion connecting-image defect and the
full graded supported-factor Koszul permutation remain
genuine D2 open leaves. No Lean compilation/axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL original two-order quotient transition defect
annihilates every torsion element in the REAL integral Snake
connecting image. The target is torsion-free because the
geometric F/E total-supported H0 module is finite projective. -/
theorem originalTwoOrderConnectingImageDefect_torsion_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : LinearMap.range
      (originalFiniteStageTotalExact C E F N hN).connecting)
    (r : 𝓞 K) (hr : r ≠ 0) (hz : r • z = 0) :
    originalTwoOrderConnectingImageDefect C E F N hN z = 0 := by
  haveI : Module.IsTorsionFree (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N))) :=
    originalDoubleSupportedS6H0_torsionFree C F E N hN
  let omega := originalTwoOrderConnectingImageDefect C E F N hN
  have hsmul : r • omega z = 0 := by
    rw [← map_smul, hz, map_zero]
  have hval : r • (omega z).val = 0 :=
    congrArg Subtype.val hsmul
  have hzero : (omega z).val = 0 :=
    (smul_eq_zero.mp hval).resolve_left hr
  apply Subtype.ext
  exact hzero

/-- Under the EXPLICIT condition that the entire original
connecting image is torsion, the two quotient transitions
agree globally. This condition is not assumed by DRR or
asserted to hold for general original double Cartier kernels. -/
theorem originalTwoOrderConnectingImageDefect_zero_of_torsion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (hTor : ∀ z : LinearMap.range
        (originalFiniteStageTotalExact C E F N hN).connecting,
      ∃ r : 𝓞 K, r ≠ 0 ∧ r • z = 0) :
    originalTwoOrderConnectingImageDefect C E F N hN = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨r,hr,hz⟩ := hTor z
  exact originalTwoOrderConnectingImageDefect_torsion_zero
    C E F N hN z r hr hz

/-- The real ORIGINAL two-order finite quotient transitions agree
on ALL original total-supported H0 coordinates whenever the
ACTUAL integral connecting image is torsion.
The non-torsion case remains an independent mathematical gap. -/
theorem originalTwoOrderFullQuotientAgreement_of_torsionConnectingImage
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (hTor : ∀ z : LinearMap.range
        (originalFiniteStageTotalExact C E F N hN).connecting,
      ∃ r : 𝓞 K, r ≠ 0 ∧ r • z = 0) :
    (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map =
      (originalTwoOrderSplitQuotientConcentratedTransition
        C E F N hN).H0map := by
  apply (originalTwoOrderConnectingImageDefect_zero_iff
    C E F N hN).mp
  exact originalTwoOrderConnectingImageDefect_zero_of_torsion
    C E F N hN hTor

end ArithCoh.DRR.Divisor
