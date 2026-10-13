module

public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingNaturality
public import RequestProject.DRR.Divisor.OriginalTwoOrderSplitQuotientTransition
public import RequestProject.DRR.Divisor.OriginalFiniteTotalH0ConnectingObstruction
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# R29: the remaining original two-order quotient discrepancy factors via H1 connecting

R29 has TWO integral quotient maps from the actual E/F finite supported
quotient model to the actual F/E quotient model:

  T_strict — descends from the genuine finite E/F→F/E
    projective-model comparison corrected by its original
    double-kernel-relative integral chain homotopy;

  T_geom — the previously constructed FORCED integral transition
    theta_EF ≫ geometric cokernel E/F swap ≫ theta_FE.symm.

Both are actual O_K-linear maps on the FULL original finite
H0_S6(Q_EF) module; neither requires H0(N)→H0(Q_EF)
to be surjective.

The existing R28 two-order theorem shows that T_geom intertwines
the finite ambient maps on their ACTUAL integral H0 cycles. The
R29 STRICT degree-zero quotient square shows the same for T_strict:
its ambient model comparison is homotopic to the R24 original
comparison, so the two transitions agree on

  im(H0(M_N)→H0(Q_EF)) = ker δ_EF.

The second equality comes from the pinned ACTUAL Snake connecting
exactness, not from a false global H0 surjectivity hypothesis.

Thus the precise residual O_K-linear difference

  Δ = T_strict - T_geom

ANNIHILATES ker δ_EF and uniquely descends to

  H0(Q_EF)/ker δ_EF ≅ im δ_EF ⊆ H1(M_doublekernel).

We construct this ACTUAL quotient map and the first isomorphism
theorem equivalence to the original integral connecting image.
This gives the next mathematical leaf:
  prove that this SPECIFIC obstruction map vanishes on im δ,
  by comparing the original off-diagonal connecting block,
  or identify its nonzero action and compensate its determinant.

No assertion that Δ=0, theta=1, or the original graded Koszul
permutation is already known. The actual full PUBLISHED E/F
versus F/E insertion identity and CUBE/VAR remain open.

UNCOMPILED source-only Lean candidates, no axiom execution.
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

/-- The REAL strict finite projective quotient comparison commutes with
the two original finite total ExactTwoTerm quotient projections,
not just with their geometric H0 cohomology maps. -/
theorem originalTwoOrderStrictSplitQuotientChainSquare
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).comp
      (originalFiniteStageTotalQuotientMap C E F N hN) =
    (originalFiniteStageTotalQuotientMap C F E N hN).comp
      (originalTwoOrderStrictAmbientFiniteComparison C E F N hN) := by
  apply TwoTermHom.ext'
  · exact originalTwoOrderStrictSplitQuotientMap_square C E F N hN
  · apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- The two REAL integral total quotient transitions agree on the
IMAGE of the original finite ambient H0 projection, even though
that image can be proper when the original connecting class
has nonzero H1. No ambient-H0 cancellation. -/
theorem originalTwoOrderTransitions_agree_on_ambient_H0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
      (originalTwoOrderSplitQuotientConcentratedTransition
        C E F N hN).H0map) ∘ₗ
      (originalFiniteStageTotalQuotientMap C E F N hN).H0map = 0 := by
  let qEF := originalFiniteStageTotalQuotientMap C E F N hN
  let qFE := originalFiniteStageTotalQuotientMap C F E N hN
  let a := originalTwoOrderStrictAmbientFiniteComparison C E F N hN
  let b := originalTwoOrderAmbientFiniteComparison C E F N hN
  let t := originalTwoOrderStrictSplitQuotientChainMap C E F N hN
  let s := originalTwoOrderSplitQuotientConcentratedTransition C E F N hN
  have hq : t.H0map ∘ₗ qEF.H0map = qFE.H0map ∘ₗ a.H0map := by
    have hh := congrArg (fun f => f.H0map)
      (originalTwoOrderStrictSplitQuotientChainSquare C E F N hN)
    simpa only [TwoTermHom.H0map_comp] using hh
  have hs : s.H0map ∘ₗ qEF.H0map = qFE.H0map ∘ₗ b.H0map :=
    originalTwoOrderSplitQuotientTransition_on_H0 C E F N hN
  have hab : a.H0map = b.H0map :=
    (H0map_eq_of_homotopy
      (originalTwoOrderStrictAmbientFiniteComparison_homotopy
        C E F N hN)).symm
  apply LinearMap.ext
  intro x
  change t.H0map (qEF.H0map x) - s.H0map (qEF.H0map x) = 0
  rw [LinearMap.congr_fun hq x, LinearMap.congr_fun hs x, hab, sub_self]

/-- BISECTION LEAF: Δ=T_strict-T_geom annihilates precisely the
actual KERNEL of the original nonacyclic Snake connecting map.

No assumptions on vanishing H1, torsion, flatness of raw Cech
cochains, or surjectivity of H0(N)→H0(Q_EF) enter the proof. -/
theorem originalTwoOrderTransitionDifference_kills_connectingKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let Erow := originalFiniteStageTotalExact C E F N hN
    LinearMap.ker Erow.connecting ≤
      LinearMap.ker
        ((originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
          (originalTwoOrderSplitQuotientConcentratedTransition
            C E F N hN).H0map) := by
  let Erow := originalFiniteStageTotalExact C E F N hN
  let q := originalFiniteStageTotalQuotientMap C E F N hN
  let Δ := (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
    (originalTwoOrderSplitQuotientConcentratedTransition C E F N hN).H0map
  have hΔ := originalTwoOrderTransitions_agree_on_ambient_H0 C E F N hN
  intro x hx
  have hx' : x ∈ LinearMap.range q.H0map := by
    rw [show LinearMap.range q.H0map =
      LinearMap.ker Erow.connecting from
        originalFiniteStageTotalH0_range_eq_connectingKernel C E F N hN]
    exact hx
  obtain ⟨y, hy⟩ := hx'
  apply LinearMap.mem_ker.mpr
  have hz := LinearMap.congr_fun hΔ y
  simpa only [LinearMap.comp_apply, hy] using hz

/-- The precise residual original integral quotient-order discrepancy
descends through the NONACYCLIC connecting obstruction.

This quotient domain is H0(Q_EF)/ker δ, NOT all of H0(Q_EF)
and not obtained by replacing original H1 by zero. -/
def originalTwoOrderConnectingObstructionMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (TwoTermH0
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) ⧸
      LinearMap.ker
        (originalFiniteStageTotalExact C E F N hN).connecting)
      →ₗ[𝓞 K]
      TwoTermH0
        (ExtensionModel.quotientDifferential
          (dC := commonCechTruncation C
            (originalDoubleSupportedQuotient C F E N))) :=
  Submodule.liftQ _
    ((originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
      (originalTwoOrderSplitQuotientConcentratedTransition
        C E F N hN).H0map)
    (originalTwoOrderTransitionDifference_kills_connectingKernel
      C E F N hN)

/-- The original connecting obstruction quotient is canonically
the ACTUAL image of the Snake δ into full integral H1 of the
original double Cartier kernel finite model, by the pinned
first isomorphism theorem. -/
def originalTwoOrderConnectingObstructionEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (TwoTermH0
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) ⧸
      LinearMap.ker
        (originalFiniteStageTotalExact C E F N hN).connecting)
      ≃ₗ[𝓞 K]
      LinearMap.range
        (originalFiniteStageTotalExact C E F N hN).connecting :=
  (originalFiniteStageTotalExact C E F N hN).connecting.quotKerEquivRange

/-- The original map Δ is exactly the descent along the
canonical integral quotient H0(Q_EF)→im δ. This is the
ACTUAL remaining extension obstruction and cannot be
erased without a new theorem about the differential block. -/
theorem originalTwoOrderConnectingObstructionMap_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderConnectingObstructionMap C E F N hN) ∘ₗ
      (LinearMap.ker
        (originalFiniteStageTotalExact C E F N hN).connecting).mkQ =
      (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
        (originalTwoOrderSplitQuotientConcentratedTransition
          C E F N hN).H0map := by
  apply LinearMap.ext
  intro x
  exact Submodule.liftQ_apply _ _ _ x

end ArithCoh.DRR.Divisor
