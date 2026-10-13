module

public import RequestProject.DRR.Divisor.OriginalFiniteGeometricConnectingComparison
public import RequestProject.DRR.Divisor.OriginalTwoOrderKernelFiniteComparison
public import RequestProject.DRR.Divisor.OriginalGeometricDoubleKernelConnectingNaturality
public import RequestProject.DRR.Divisor.OriginalTwoOrderSplitQuotientTransition

/-!
# R30 — naturality of the FORCED geometric E/F quotient transition on all H1 classes

R29 constructed the actual original finite E/F→F/E comparison
strict over the double Cartier kernel. Its quotient map respects
the full Snake connecting boundary on all total-supported H0
classes, but it was not known whether it agreed with the
R28 forced theta-corrected geometric quotient transition.

We now prove the MISSING geometric boundary naturality:
the forced integral quotient-coordinate isomorphism

  theta_EF ≫ true_geometric_Qswap ≫ theta_FE.symm

also respects the true integral Snake connecting map from
the original double-kernel ExactTwoTerm source.

The proof is NONCIRCULAR: it composes the three genuine
previously constructed integral comparison squares:

(1) R30: the actual staged double kernel Snake boundary
    transported by theta_EF is the ORIGINAL SHEAF/S6
    geometric connecting map under the finite kernel
    H1 augmentation.
(2) R30: the original SHEAF/S6 geometric connecting map
    is natural under the genuine original E/F→F/E
    double-twist and total cokernel isomorphisms.
(3) R24: the finite E/F→F/E double-kernel model comparison
    is homotopic OVER THE ORIGINAL SHEAF double-twist,
    so its H1 map transports precisely the same true
    geometric H1 comparison, including torsion.

Neither θ is assumed to be identity, and no projection
H0(N)→H0(Q_EF) is cancelled. This is an equality of the
ACTUAL full original integral connecting maps on ALL
supported quotient H0 classes.

It does NOT prove that the strict and geometric quotient
transitions agree globally: their difference may still
land in the reverse-order connecting kernel. This is
the next precise bisection leaf and the target for the
remaining determinant/Koszul calculation.

All source candidates UNCOMPILED; no axiom audit or CI.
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

/-- The R24 actual finite double-kernel model comparison is
natural on the full integral H1 cokernel under the original
S6 geometric double-twist sheaf isomorphism.

This is derived from the TRUE projective-model lifting
homotopy, not imposed as a determinant comparison scalar. -/
theorem originalTwoOrderKernelFiniteH1_geometric
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageKernelFiniteModel C F E N hN).toC.H1map ∘ₗ
      (originalTwoOrderKernelFiniteComparison C E F N hN).H1map =
    (originalTwoOrderKernelS6Map C E F N hN).H1map ∘ₗ
      (originalTwoStageKernelFiniteModel C E F N hN).toC.H1map := by
  have H := originalTwoOrderKernelFiniteComparison_homotopy
    C E F N hN
  have hh := H1map_eq_of_homotopy H
  simpa only [TwoTermHom.H1map_comp] using hh

/-- The FORCED R28 theta-corrected original geometric
quotient-coordinate transition satisfies the COMPLETE
nonacyclic finite Snake connecting comparison, including
classes outside the image of ambient H0 and torsion in H1.

This is not the same statement as global equality
of the strict and geometric quotient maps. -/
theorem originalTwoOrderForcedConnecting_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let EF := originalFiniteStageTotalExact C E F N hN
    let FE := originalFiniteStageTotalExact C F E N hN
    let ξ := originalTwoOrderKernelFiniteComparison C E F N hN
    let T := originalTwoOrderSplitQuotientConcentratedTransition C E F N hN
    FE.connecting ∘ₗ T.H0map = ξ.H1map ∘ₗ EF.connecting := by
  let M := originalTwoStageKernelFiniteModel C E F N hN
  let M' := originalTwoStageKernelFiniteModel C F E N hN
  let EF := originalFiniteStageTotalExact C E F N hN
  let FE := originalFiniteStageTotalExact C F E N hN
  let G := originalDoubleKernelTotalS6Exact C E F N hN
  let G' := originalDoubleKernelTotalS6Exact C F E N hN
  let θ := originalTwoStageConcentratedDefect C E F N hN
  let θ' := originalTwoStageConcentratedDefect C F E N hN
  let inc := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))
  let inc' := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N))
  let S := originalDoubleQuotientConcentratedOrderSwap C E F N hN
  let ξ := originalTwoOrderKernelFiniteComparison C E F N hN
  let T := originalTwoOrderSplitQuotientConcentratedTransition C E F N hN
  have hstage := originalStagedTotalConnecting_toGeometric C E F N hN
  have hstage' := originalStagedTotalConnecting_toGeometric C F E N hN
  have hgeo := originalDoubleKernelGeometricS6_order_connecting
    C E F N hN
  have hH1 := originalTwoOrderKernelFiniteH1_geometric C E F N hN
  have hswap := originalDoubleQuotientConcentratedOrderSwap_augmentation
    C E F N hN
  have hθ : θ'.H0map ∘ₗ T.H0map =
      S.H0map ∘ₗ θ.H0map := by
    have h := originalTwoOrderSplitQuotientTransition_defect C E F N hN
    have h' := congrArg (fun f => f) h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun h' x.1
  have hinc : inc'.H0map ∘ₗ S.H0map =
      (originalDoubleQuotientCechSwap C E F N hN).H0map ∘ₗ
        inc.H0map := by
    simpa only [TwoTermHom.H0map_comp] using
      congrArg (fun f => f.H0map) hswap
  apply LinearMap.ext
  intro x
  apply M'.quasiIso.2.1
  -- Equivalently apply injectivity of the original finite-kernel H1
  -- comparison with genuine geometric H1.
  calc
    M'.toC.H1map (FE.connecting (T.H0map x)) =
      G'.connecting (inc'.H0map (θ'.H0map (T.H0map x))) := by
        exact (LinearMap.congr_fun hstage' (T.H0map x)).symm
    _ = G'.connecting
          ((originalDoubleQuotientCechSwap C E F N hN).H0map
            (inc.H0map (θ.H0map x))) := by
          congr 1
          calc
            inc'.H0map (θ'.H0map (T.H0map x)) =
              inc'.H0map (S.H0map (θ.H0map x)) :=
                congrArg inc'.H0map (LinearMap.congr_fun hθ x)
            _ = (originalDoubleQuotientCechSwap C E F N hN).H0map
                  (inc.H0map (θ.H0map x)) :=
                LinearMap.congr_fun hinc (θ.H0map x)
    _ = (originalTwoOrderKernelS6Map C E F N hN).H1map
          (G.connecting (inc.H0map (θ.H0map x))) := by
          exact LinearMap.congr_fun hgeo (inc.H0map (θ.H0map x))
    _ = (originalTwoOrderKernelS6Map C E F N hN).H1map
          (M.toC.H1map (EF.connecting x)) := by
          rw [LinearMap.congr_fun hstage x]
    _ = M'.toC.H1map (ξ.H1map (EF.connecting x)) := by
          exact (LinearMap.congr_fun hH1 (EF.connecting x)).symm

end ArithCoh.DRR.Divisor
