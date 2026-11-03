module

public import RequestProject.DRR.Divisor.OriginalTwoOrderGeometricTotalH0
public import RequestProject.DRR.Divisor.OriginalTwoStageStrictTotalQuotient

/-!
# DRR R28: the TWO original quotient defects intertwine on TRUE finite S6 H0

R27 proved the genuine geometric-versus-chosen finite total
quotient relation, for every original pair of Cartier divisors:
  q_geo(E,F) ≃ theta_EF ∘ q_split(E,F)
as ACTUAL integral chain maps. R28 has now proved the
independently constructed geometric quotient order-swap
Q_EF≅Q_FE is natural for BOTH original finite insertion
ambient models on their full integral H0 cycles.

These statements imply the exact intertwinement
    swap_H0 ∘ theta_EF ∘ q_split(E,F)_H0
      = theta_FE ∘ q_split(F,E)_H0 ∘ u_H0
where u is the ACTUAL original two-order ambient finite
projective model comparison over the unchanged S6(N).

We prove precisely this, from actual original map/homotopy
sources. theta_EF and theta_FE are not assumed equal or 1.
The domain is the TRUE nonacyclic finite model H0; the
statement is not merely a rationalized generic-fibre rank.

IMPORTANT MATHEMATICAL BOUNDARY:
  H0(N) -> H0(Q_EF) need NOT be surjective when H1 of
  N(-F)(-E) is nonzero. Hence this intertwinement CANNOT
  be cancelled to assert conjugacy theta_FE=swap theta_EF
  swap^{-1} on all Q_EF without additional input.
The next step constructs the exact induced comparison on
CHOSEN split quotient coordinates, retaining that limitation.

All Lean source here is UNCOMPILED and not axiom-certified.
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

/-- Exact O_K-linear map on the concentrated original total
quotient complex induced by the R27 FORCED correction theta_EF.
It is not an arbitrary scalar or a degree-one truncation. -/
def originalTwoStageConcentratedDefect
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) where
  f0 := originalTwoStageTotalQuotientDefect C E F N hN
  f1 := 0
  comm := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- The original R25 GEOMETRIC finite total quotient projection
equals theta_EF times the R26 chosen split projection on
actual finite-model H0 cycles. This is proved from the TRUE
R27 integral chain homotopy, with no ambient H1 vanishing. -/
theorem originalTwoStageGeometricTotalProjection_H0_factor
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN)).H0map =
      (originalTwoStageConcentratedDefect C E F N hN).H0map ∘ₗ
        (originalFiniteStageTotalQuotientMap C E F N hN).H0map := by
  have h := H0map_eq_of_homotopy
    (originalTwoStageGeometricVsSplitTotalProjection C E F N hN)
  change
    (originalFiniteTotalQuotientProjection C E F N hN
      (originalTwoStageAmbientFiniteModel C E F N hN)).H0map =
    ((originalTwoStageConcentratedDefect C E F N hN).comp
      (originalFiniteStageTotalQuotientMap C E F N hN)).H0map at h
  simpa only [TwoTermHom.H0map_comp] using h

/-- BISECTION R28: the two ACTUAL corrections theta_EF and
theta_FE intertwine with the genuine quotient order swap
ON THE IMAGE OF THE ORIGINAL FINITE AMBIENT H0 MAP.

Both paths are actual O_K-linear maps on the full integral
H0 of the nonacyclic E/F ambient model of N; their equality
uses the true geometric order-swap and R27 integral
quotient homotopies, NOT an assumed determinant identity. -/
theorem originalTwoOrderTheta_H0_intertwining
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let S := originalDoubleQuotientConcentratedOrderSwap C E F N hN
    let θEF := originalTwoStageConcentratedDefect C E F N hN
    let θFE := originalTwoStageConcentratedDefect C F E N hN
    let qEF := originalFiniteStageTotalQuotientMap C E F N hN
    let qFE := originalFiniteStageTotalQuotientMap C F E N hN
    let u := originalTwoOrderAmbientFiniteComparison C E F N hN
    (S.H0map ∘ₗ θEF.H0map) ∘ₗ qEF.H0map =
      (θFE.H0map ∘ₗ qFE.H0map) ∘ₗ u.H0map := by
  let S := originalDoubleQuotientConcentratedOrderSwap C E F N hN
  let θEF := originalTwoStageConcentratedDefect C E F N hN
  let θFE := originalTwoStageConcentratedDefect C F E N hN
  let qEF := originalFiniteStageTotalQuotientMap C E F N hN
  let qFE := originalFiniteStageTotalQuotientMap C F E N hN
  let u := originalTwoOrderAmbientFiniteComparison C E F N hN
  let gEF := originalFiniteTotalQuotientProjection C E F N hN
    (originalTwoStageAmbientFiniteModel C E F N hN)
  let gFE := originalFiniteTotalQuotientProjection C F E N hN
    (originalTwoStageAmbientFiniteModel C F E N hN)
  have hEF := originalTwoStageGeometricTotalProjection_H0_factor
    C E F N hN
  have hFE := originalTwoStageGeometricTotalProjection_H0_factor
    C F E N hN
  have hSwap := originalTwoOrderFiniteTotalQuotientOrder_H0
    C E F N hN
  apply LinearMap.ext
  intro x
  change
    S.H0map (θEF.H0map (qEF.H0map x)) =
      θFE.H0map (qFE.H0map (u.H0map x))
  calc
    _ = S.H0map (gEF.H0map x) := by
      exact congrArg S.H0map (LinearMap.congr_fun hEF x).symm
    _ = gFE.H0map (u.H0map x) :=
      LinearMap.congr_fun hSwap x
    _ = θFE.H0map (qFE.H0map (u.H0map x)) :=
      LinearMap.congr_fun hFE (u.H0map x)

end ArithCoh.DRR.Divisor
