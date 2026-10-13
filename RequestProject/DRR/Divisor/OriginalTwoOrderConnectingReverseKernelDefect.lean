module

public import RequestProject.DRR.Divisor.OriginalForcedQuotientConnectingNaturality
public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingImageDefect
public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingTorsionReduction

/-!
# DRR Round 30: exact REVERSE connecting kernel as target of the original defect

R29 isolated the exact original nonacyclic discrepancy between
the STRICT finite E/F→F/E quotient transition and the theta-corrected
GEOMETRIC quotient transition as

   Delta(x) = Omega_EF(delta_EF(x)),

where Omega_EF maps the ACTUAL integral connecting image
im(delta_EF) ⊆ H1(double Cartier kernel) into H0(Q_FE).

The previous result did NOT identify the connecting behavior of
Omega_EF in the REVERSE F/E short exact sequence.

R30 has now proved two independent and TRUE original boundary
naturality theorems for ALL quotient H0 classes:
  delta_FE ∘ strict_T  = kernelComparison_H1 ∘ delta_EF,
  delta_FE ∘ forced_T  = kernelComparison_H1 ∘ delta_EF.

Subtracting gives
  delta_FE (Omega_EF(z)) = 0
for EVERY z in the ORIGINAL connecting image im(delta_EF).

Therefore the genuine residual defect DOES NOT take values in
the whole original supported quotient H0(Q_FE); it lands in the
STRICTLY SMALLER original module

    ker(delta_FE) = im(H0(original N) -> H0(Q_FE)).

This is a concrete source-level refinement: the unproved part is
an integral shear from original double-kernel connecting H1 into the
image of the opposite-order ambient H0, not an arbitrary automorphism
of the full total-supported quotient. Original nonacyclic H1 and
torsion are preserved.

No assertion that Omega=0, that H1 vanishes, or that the entire
E/F-vs-F/E published determinant comparison has been proved.
No Lean compilation or executed axiom audit.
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

/-- The SPECIFIC original discrepancy Omega_EF has image in the
REVERSE original Snake connecting kernel. This follows from
BOTH genuine strict and forced connecting naturality equations,
not from an H0-surjectivity assumption. -/
theorem originalTwoOrderConnectingImageDefect_mem_reverseKer
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : LinearMap.range
      (originalFiniteStageTotalExact C E F N hN).connecting) :
    (originalTwoOrderConnectingImageDefect C E F N hN) z ∈
      LinearMap.ker
        (originalFiniteStageTotalExact C F E N hN).connecting := by
  let EF := originalFiniteStageTotalExact C E F N hN
  let FE := originalFiniteStageTotalExact C F E N hN
  let ξ := originalTwoOrderKernelFiniteComparison C E F N hN
  let strict := originalTwoOrderStrictSplitQuotientChainMap C E F N hN
  let forced := originalTwoOrderSplitQuotientConcentratedTransition C E F N hN
  let omega := originalTwoOrderConnectingImageDefect C E F N hN
  obtain ⟨x,hx⟩ := z.property
  have hstrict := LinearMap.congr_fun
    (originalTwoOrderStrictFiniteTotalConnecting_naturality
      C E F N hN) x
  have hforced := LinearMap.congr_fun
    (originalTwoOrderForcedConnecting_naturality
      C E F N hN) x
  have hdifference := originalTwoOrderTransitionDifference_fromConnecting
    C E F N hN x
  have hz : omega z = (strict.H0map - forced.H0map) x := by
    have hh : z =
        ⟨EF.connecting x, ⟨x,rfl⟩⟩ := Subtype.ext hx.symm
    rw [hh]
    exact hdifference.symm
  apply LinearMap.mem_ker.mpr
  rw [hz]
  change FE.connecting (strict.H0map x - forced.H0map x) = 0
  rw [map_sub]
  calc
    FE.connecting (strict.H0map x) - FE.connecting (forced.H0map x) =
      ξ.H1map (EF.connecting x) -
        ξ.H1map (EF.connecting x) := by
        rw [hstrict,hforced]
    _ = 0 := sub_self _

/-- The actual remaining original integral obstruction
takes values in the REVERSE connecting KERNEL, not in the
whole supported quotient cohomology module.

Its codomain is precisely the image of original ambient H0
under the reverse F/E total-supported quotient map, by the
already proved genuine Snake exactness theorem. -/
def originalTwoOrderConnectingImageDefectToReverseKer
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    LinearMap.range
      (originalFiniteStageTotalExact C E F N hN).connecting
      →ₗ[𝓞 K]
    LinearMap.ker
      (originalFiniteStageTotalExact C F E N hN).connecting :=
  (originalTwoOrderConnectingImageDefect C E F N hN).codRestrict _
    (originalTwoOrderConnectingImageDefect_mem_reverseKer C E F N hN)

/-- The new smaller-codomain defect agrees with the previous
EXACT original Omega_EF after the genuine reverse kernel
inclusion into H0(Q_FE). No scalar or quotient-class map was
chosen to obtain this comparison. -/
theorem originalTwoOrderConnectingImageDefectToReverseKer_val
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : LinearMap.range
      (originalFiniteStageTotalExact C E F N hN).connecting) :
    ((originalTwoOrderConnectingImageDefectToReverseKer
      C E F N hN z) :
      TwoTermH0 (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C F E N)))) =
      (originalTwoOrderConnectingImageDefect C E F N hN) z := rfl

end ArithCoh.DRR.Divisor
