module

public import RequestProject.DRR.Divisor.AcyclicInsertionMaps
public import RequestProject.DRR.Divisor.CurveCrossEffect

/-!
# Actual acyclic insertion maps on projective flat arithmetic curves

The curve, line bundle and finite-flat Cartier divisor supply all H⁰
finiteness, actual generic determinant lattices and quotient projectivity.
Only H¹(N(-D)) vanishing remains as the explicit acyclic-locus condition.
No finite-model determinant or final DRR conclusion is an input.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual kernel H⁰ determinant data, finite by geometric curve finiteness. -/
def curveAcyclicKernelData : IntegralDeterminantData (𝓞 K) K
    (HR (baseHom C.f) (twistDown E.ι N) 0) := by
  haveI := curve_HR_finite C _ (locallyRankOne_twistDown E.ι N E.cartier hN) 0
  exact acyclicDeterminantData K _

/-- The actual middle H⁰ determinant data, finite by geometric curve finiteness. -/
def curveAcyclicMiddleData : IntegralDeterminantData (𝓞 K) K (HR (baseHom C.f) N 0) := by
  haveI := curve_HR_finite C N hN 0
  exact acyclicDeterminantData K _

/-- The actual supported H⁰ determinant data, finite by geometric insertion. -/
def curveAcyclicQuotientData : IntegralDeterminantData (𝓞 K) K
    (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := curve_restrict_H0_finite C E N hN
  exact acyclicDeterminantData K _

include hN in
/-- Finite-flat support proves quotient projectivity without an acyclicity
assumption or supplied finite/projective-module data. -/
theorem curveAcyclicQuotient_projective : Module.Projective (𝓞 K)
    (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := curve_restrict_H0_finite C E N hN
  exact H0_projective E _ (pullback_locallyRankOne E.ι N hN)

variable [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- A genuine arithmetic-curve insertion map on actual H⁰ determinant
lattices, with all finite and projective inputs proved from the geometry. -/
def curveAcyclicInsertionDeterminant :
    ((curveAcyclicKernelData C E N (hN := hN)).lattice ⊗[𝓞 K]
      (curveAcyclicQuotientData C E N (hN := hN)).lattice) ≃ₗ[𝓞 K]
        (curveAcyclicMiddleData C N (hN := hN)).lattice := by
  haveI := curveAcyclicQuotient_projective C E N hN
  exact rowDeterminantMap (curveAcyclicKernelData C E N (hN := hN))
    (curveAcyclicMiddleData C N (hN := hN)) (curveAcyclicQuotientData C E N (hN := hN))
    (acyclicInsertionRow E N hN) (acyclicInsertionRow E N hN).chooseSection

/-- The geometric determinant map does not depend on the chosen integral section. -/
theorem curveAcyclicInsertionDeterminant_eq_of_section
    (s : (acyclicInsertionRow E N hN).Section) :
    curveAcyclicInsertionDeterminant C E N hN =
      rowDeterminantMap (curveAcyclicKernelData C E N (hN := hN)) (curveAcyclicMiddleData C N (hN := hN))
        (curveAcyclicQuotientData C E N (hN := hN)) (acyclicInsertionRow E N hN) s := by
  unfold curveAcyclicInsertionDeterminant
  exact rowDeterminantMap_section_independent _ _ _ _ _ _

end ArithCoh.DRR.Divisor
