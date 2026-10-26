import FaltingsRRActualAdjunctionDeterminantScalar02
import RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
import FaltingsRRActualAdjunctionUnitCoordinates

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

/-- Pure determinant evaluation in the literal original quotient frames. -/
theorem originalAdjunctionIntegralPairing_coordinate
    (b : originalAdjunctionScalarQuotientDet C E hO)
    (w : originalAdjunctionDualQuotientDet C E) :
    algebraMap R K (originalAdjunctionIntegralPairing C E hO (b ⊗ₜ[R] w)) =
      originalAdjunctionGenericScalar C E hO * ((b : K) * (w : K)) := by
  have h := originalAdjunctionGenericScalar_coordinate C E hO
    ((Submodule.tensorEquivMul (originalAdjunctionScalarQuotientDet C E hO)
      (originalAdjunctionDualQuotientDet C E)) (b ⊗ₜ[R] w))
  simpa only [originalAdjunctionIntegralProductCoordinate,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using h

/-- The exact generic coordinate after the genuine pullback-unit transport. -/
theorem originalAdjunctionCanonicalPairing_coordinate
    (b : (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice)
    (w : originalAdjunctionDualQuotientDet C E) :
    algebraMap R K (originalAdjunctionCanonicalPairing C E hO (b ⊗ₜ[R] w)) =
      originalAdjunctionCanonicalScalar C E hO * ((b : K) * (w : K)) := by
  change algebraMap R K (originalAdjunctionIntegralPairing C E hO
    ((originalAdjunctionPullbackUnitDet C E hO).symm b ⊗ₜ[R] w)) = _
  rw [originalAdjunctionIntegralPairing_coordinate C E hO]
  change originalAdjunctionGenericScalar C E hO *
    ((originalAdjunctionPullbackUnitScalar C E hO)⁻¹ * (b : K) * (w : K)) = _
  unfold originalAdjunctionCanonicalScalar
  ring

abbrev originalAdjunctionCanonicalProductLattice : (Submodule R K)ˣ :=
  (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice *
    originalAdjunctionDualQuotientDet C E

def originalAdjunctionCanonicalProductCoordinate :
    originalAdjunctionCanonicalProductLattice C E ≃ₗ[R] R :=
  (Submodule.tensorEquivMul
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice
    (originalAdjunctionDualQuotientDet C E)).symm.trans
      (originalAdjunctionCanonicalPairing C E hO)

/-- Coordinate formula on the full determinant lattice, not only pure tensors. -/
theorem originalAdjunctionCanonicalProductCoordinate_apply
    (z : originalAdjunctionCanonicalProductLattice C E) :
    algebraMap R K (originalAdjunctionCanonicalProductCoordinate C E hO z) =
      originalAdjunctionCanonicalScalar C E hO * (z : K) := by
  obtain ⟨t, rfl⟩ := (Submodule.tensorEquivMul
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice
    (originalAdjunctionDualQuotientDet C E)).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero, mul_zero]
  | tmul b w =>
    simpa only [originalAdjunctionCanonicalProductCoordinate,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
        originalAdjunctionCanonicalPairing_coordinate C E hO b w
  | add x y hx hy =>
    simp only [map_add, AddSubmonoidClass.coe_add, mul_add, hx, hy]

/-- The product-formula input on EXACTLY the denominator used in b_E and
canonical restriction-H0(SI) numerator. No determinant degree is a premise. -/
theorem originalAdjunctionCanonicalScalar_lattice :
    Submodule.span R {originalAdjunctionCanonicalScalar C E hO} *
      (originalAdjunctionCanonicalProductLattice C E : Submodule R K) = 1 := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hxz⟩ := Submodule.mem_span_singleton_mul.mp hz
    rw [Submodule.one_eq_range]
    refine ⟨originalAdjunctionCanonicalProductCoordinate C E hO ⟨x, hx⟩, ?_⟩
    exact (originalAdjunctionCanonicalProductCoordinate_apply C E hO ⟨x, hx⟩).trans hxz
  · intro hz
    rw [Submodule.one_eq_range] at hz
    obtain ⟨r, rfl⟩ := hz
    let x := (originalAdjunctionCanonicalProductCoordinate C E hO).symm r
    refine Submodule.mem_span_singleton_mul.mpr ⟨(x : K), x.property, ?_⟩
    exact (originalAdjunctionCanonicalProductCoordinate_apply C E hO x).symm.trans
      (congrArg (algebraMap R K)
        ((originalAdjunctionCanonicalProductCoordinate C E hO).apply_symm_apply r))

end ArithCoh.Faltings.RiemannRochConstruction
