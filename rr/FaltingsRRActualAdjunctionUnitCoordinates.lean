import FaltingsRRActualAdjunctionDeterminantScalar
import RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates

/-! SOURCE ONLY, NOT COMPILED. The numerator already uses canonical
restriction-H0 coordinates. The scalar denominator still requires the
actual pullback-unit cohomology map; this file retains its determinant. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "R" => 𝓞 K

/-- Same restriction-H0 frame recipe, not merely equal determinant classes. -/
theorem originalAdjunctionQuotientData_eq_canonical
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN) =
      originalSupportedCanonicalDetData C.toProjectiveFlatRelativeCurve E N hN := rfl

private def originalAdjunctionPullbackUnitGeneric :=
  baseChangeEquiv (K := K)
    (originalSupportedPullbackUnitH0Equiv C.toProjectiveFlatRelativeCurve E)

private theorem originalAdjunctionPullbackUnit_rank :
    (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (originalAdjunctionUnitSheaf C) (hN := hO)).rank =
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).rank := by
  have h := Fintype.card_congr
    (((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (originalAdjunctionUnitSheaf C) (hN := hO)).basis.map
        (originalAdjunctionPullbackUnitGeneric C E)).indexEquiv
      (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).basis)
  simpa only [Fintype.card_fin] using h

def originalAdjunctionPullbackUnitScalar : K :=
  determinantScalar
    ((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (originalAdjunctionUnitSheaf C) (hN := hO)).basis.reindex
        (finCongr (originalAdjunctionPullbackUnit_rank C E hO)))
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).basis
    (originalAdjunctionPullbackUnitGeneric C E)

theorem originalAdjunctionPullbackUnitScalar_ne_zero :
    originalAdjunctionPullbackUnitScalar C E hO ≠ 0 := determinantScalar_ne_zero _ _ _

theorem originalAdjunctionPullbackUnit_lattice :
    ((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice : Submodule R K) =
      Submodule.span R {originalAdjunctionPullbackUnitScalar C E hO} *
        (originalAdjunctionScalarQuotientDet C E hO : Submodule R K) := by
  let d := curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (originalAdjunctionUnitSheaf C) (hN := hO)
  let e := originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E
  have h := detIdeal_map_normalized
    (d.basis.reindex (finCongr (originalAdjunctionPullbackUnit_rank C E hO))) e.basis
    (baseChangeEquiv (K := K)
      (originalSupportedPullbackUnitH0Equiv C.toProjectiveFlatRelativeCurve E))
    (canLattice R K (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (originalAdjunctionUnitSheaf C)) 0))
  rw [canLattice_map_baseChangeEquiv] at h
  simpa only [originalAdjunctionPullbackUnitScalar, originalAdjunctionPullbackUnitGeneric,
    detIdeal_reindex, ← d.lattice_eq, ← e.lattice_eq] using h

/-- Actual integral determinant map of the original pullback-unit H0
isomorphism, including its literal nonzero coordinate determinant. -/
def originalAdjunctionPullbackUnitDet :
    originalAdjunctionScalarQuotientDet C E hO ≃ₗ[R]
      (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :=
  scalarLatticeEquiv (originalAdjunctionPullbackUnitScalar C E hO)
    (originalAdjunctionPullbackUnitScalar_ne_zero C E hO) _ _
    (originalAdjunctionPullbackUnit_lattice C E hO)

/-- The original adjunction map in the denominator frame used by b_E.
The numerator remains the SAME canonical restriction H0(SI) frame. -/
def originalAdjunctionCanonicalPairing :
    ((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice ⊗[R]
      originalAdjunctionDualQuotientDet C E) ≃ₗ[R] R :=
  (TensorProduct.congr (originalAdjunctionPullbackUnitDet C E hO).symm
    (LinearEquiv.refl R _)).trans (originalAdjunctionIntegralPairing C E hO)

/-- Canonical-frame scalar: the unit denominator transport divides it.
This is not the retained originalMiddleQbasis scalar. -/
def originalAdjunctionCanonicalScalar : K :=
  originalAdjunctionGenericScalar C E hO / originalAdjunctionPullbackUnitScalar C E hO

theorem originalAdjunctionCanonicalScalar_ne_zero :
    originalAdjunctionCanonicalScalar C E hO ≠ 0 :=
  div_ne_zero (originalAdjunctionGenericScalar_ne_zero C E hO)
    (originalAdjunctionPullbackUnitScalar_ne_zero C E hO)

end ArithCoh.Faltings.RiemannRochConstruction
