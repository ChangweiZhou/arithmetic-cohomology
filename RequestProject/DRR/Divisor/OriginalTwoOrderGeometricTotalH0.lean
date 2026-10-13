module

public import RequestProject.DRR.Divisor.OriginalDoubleQuotientOrderH0
public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteQuotientSquare

/-!
# DRR R28: original E/F quotient order-change on FINITE ambient H0

The original geometric sheaf cokernel order-change gives an integral
equivalence H0_S6(Q_EF) ≃ H0_S6(Q_FE). The independently constructed
E/F and F/E finite-projective insertion towers both model the SAME
original ambient S6 complex of N, and its projective-model comparison
has an actual augmentation homotopy.

A statement that the finite quotient maps commute STRICTLY on
every finite degree-zero cochain would be false in general:
their independently chosen lifts may differ by a true chain
homotopy through the NONACYCLIC degree-one extension block.

We prove the correct original map-level statement on the
ACTUAL finite H0 cycles, with NO H1(N) vanishing:

    Qswap ∘ (finite q_EF)_H0
      = (finite q_FE)_H0 ∘ (ambient model comparison)_H0.

The proof uses only:
  * R20 ORIGINAL cokernel order-swap/projection square,
  * the REAL R25 finite total quotient augmentation homotopies,
  * the TRUE original finite model comparison augmentation homotopy,
  * and injectivity of the actual quotient-cycle inclusion
    H0(Q_FE) -> unchanged Q_FE S6 zero-cycle module.

It is equality of full integral O_K-linear H0 maps, NOT a
generic-fibre class equality. No comparison scalar is supplied
by hypothesis. The graded determinant and theta_EF/theta_FE
relative correction remain separate mathematical obligations.

No Lean compilation or axiom audit is executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL quotient-cycle embedding into the original
S6 complex is injective on H0, over the integral base.
No projectivity or vanishing of the ambient H1 is needed. -/
theorem originalTotalQuotientCycleInclusion_H0_injective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    Function.Injective
      (ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))).H0map := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg Subtype.val hxy

/-- The genuine ORIGINAL geometric quotient order swap and the
TRUE independently chosen finite S6 ambient model comparison
yield a commuting square on actual integral H0 cycles:
both routes use the same original sheaf quotient map out of N. -/
theorem originalFiniteTotalQuotientOrder_H0_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (T U : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C N)) :
    (originalDoubleQuotientConcentratedOrderSwap C E F N hN).H0map ∘ₗ
      (originalFiniteTotalQuotientProjection C E F N hN T).H0map =
    (originalFiniteTotalQuotientProjection C F E N hN U).H0map ∘ₗ
      (projectiveModel_comparison T U).H0map := by
  let iEF := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))
  let iFE := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N))
  let s := originalDoubleQuotientCechSwap C E F N hN
  let πEF := originalDoubleQuotientCechProjection C E F N
  let πFE := originalDoubleQuotientCechProjection C F E N
  let qEF := originalFiniteTotalQuotientProjection C E F N hN T
  let qFE := originalFiniteTotalQuotientProjection C F E N hN U
  let u := projectiveModel_comparison T U
  let sc := originalDoubleQuotientConcentratedOrderSwap C E F N hN
  have hInc : iFE.H0map ∘ₗ sc.H0map =
      s.H0map ∘ₗ iEF.H0map := by
    have H := originalDoubleQuotientConcentratedOrderSwap_augmentation
      C E F N hN
    simpa only [TwoTermHom.H0map_comp] using congrArg
      (fun f => f.H0map) H
  have hEF : iEF.H0map ∘ₗ qEF.H0map =
      πEF.H0map ∘ₗ T.toC.H0map := by
    have H := H0map_eq_of_homotopy
      (originalFiniteTotalQuotientProjection_augmentationHomotopy
        C E F N hN T)
    simpa only [TwoTermHom.H0map_comp] using H
  have hFE : iFE.H0map ∘ₗ qFE.H0map =
      πFE.H0map ∘ₗ U.toC.H0map := by
    have H := H0map_eq_of_homotopy
      (originalFiniteTotalQuotientProjection_augmentationHomotopy
        C F E N hN U)
    simpa only [TwoTermHom.H0map_comp] using H
  have hModel : U.toC.H0map ∘ₗ u.H0map = T.toC.H0map := by
    have H := H0map_eq_of_homotopy
      (projectiveModel_comparison_spec T U).some
    simpa only [TwoTermHom.H0map_comp] using H
  have hπ := originalDoubleQuotientOrderH0_projection C E F N hN
  have hπ' : s.H0map ∘ₗ πEF.H0map = πFE.H0map := hπ
  apply LinearMap.ext
  intro x
  apply originalTotalQuotientCycleInclusion_H0_injective C F E N
  calc
    iFE.H0map (sc.H0map (qEF.H0map x)) =
      s.H0map (iEF.H0map (qEF.H0map x)) :=
        LinearMap.congr_fun hInc (qEF.H0map x)
        |>.trans (by
          simp only [LinearMap.comp_apply])
    _ = s.H0map (πEF.H0map (T.toC.H0map x)) := by
      rw [show iEF.H0map (qEF.H0map x) =
        πEF.H0map (T.toC.H0map x) from LinearMap.congr_fun hEF x]
    _ = πFE.H0map (T.toC.H0map x) := by
      exact LinearMap.congr_fun hπ' (T.toC.H0map x)
    _ = πFE.H0map (U.toC.H0map (u.H0map x)) := by
      rw [← LinearMap.congr_fun hModel x]
    _ = iFE.H0map (qFE.H0map (u.H0map x)) := by
      exact (LinearMap.congr_fun hFE (u.H0map x)).symm

/-- Specialize to the ACTUAL two original finite E/F and F/E
nonacyclic towers; equality is on all integral H0 cycles,
with no chosen inverse to any raw Cech cochain differential. -/
theorem originalTwoOrderFiniteTotalQuotientOrder_H0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientConcentratedOrderSwap C E F N hN).H0map ∘ₗ
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN)).H0map =
    (originalFiniteTotalQuotientProjection C F E N hN
        (originalTwoStageAmbientFiniteModel C F E N hN)).H0map ∘ₗ
      (originalTwoOrderAmbientFiniteComparison C E F N hN).H0map :=
  originalFiniteTotalQuotientOrder_H0_naturality C E F N hN
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTwoStageAmbientFiniteModel C F E N hN)

end ArithCoh.DRR.Divisor
