import FaltingsRRActualAdjunctionDeterminantCancel

/-! SOURCE ONLY, NOT COMPILED. Actual generic scalar of the original
integral determinant pairing. The scalar is extracted from that map, not
supplied, selected from Picard equality, or fixed by a residue convention. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "R" => 𝓞 K

abbrev originalAdjunctionProductLattice : (Submodule R K)ˣ :=
  originalAdjunctionScalarQuotientDet C E hO * originalAdjunctionDualQuotientDet C E

/-- Multiplication is the original coordinate of the tensor of fractional
lattices. The only following map is the already constructed theta. -/
def originalAdjunctionIntegralProductCoordinate :
    ↥((originalAdjunctionProductLattice C E hO : (Submodule R K)ˣ) : Submodule R K) ≃ₗ[R] R :=
  (Submodule.tensorEquivMul (originalAdjunctionScalarQuotientDet C E hO)
    (originalAdjunctionDualQuotientDet C E)).symm.trans
      (originalAdjunctionIntegralPairing C E hO)

/-- The preimage of 1 under the ACTUAL original map, not a chosen basis. -/
def originalAdjunctionIntegralProductGenerator :
    ↥((originalAdjunctionProductLattice C E hO : (Submodule R K)ˣ) : Submodule R K) :=
  (originalAdjunctionIntegralProductCoordinate C E hO).symm 1

theorem originalAdjunctionIntegralProductGenerator_ne_zero :
    (originalAdjunctionIntegralProductGenerator C E hO : K) ≠ 0 := by
  intro h
  have hsub : originalAdjunctionIntegralProductGenerator C E hO = 0 := Subtype.ext h
  have hz := congrArg (originalAdjunctionIntegralProductCoordinate C E hO) hsub
  simp only [originalAdjunctionIntegralProductGenerator,
    LinearEquiv.apply_symm_apply, map_zero] at hz
  exact one_ne_zero hz

/-- The canonical generic coordinate scalar of theta in its original
quotient determinant frames. No generic generator needs to be selected. -/
def originalAdjunctionGenericScalar : K :=
  (originalAdjunctionIntegralProductGenerator C E hO : K)⁻¹

theorem originalAdjunctionGenericScalar_ne_zero :
    originalAdjunctionGenericScalar C E hO ≠ 0 :=
  inv_ne_zero (originalAdjunctionIntegralProductGenerator_ne_zero C E hO)

/-- Literal original-map multiplication formula on every integral element. -/
theorem originalAdjunctionGenericScalar_coordinate
    (z : ↥((originalAdjunctionProductLattice C E hO : (Submodule R K)ˣ) : Submodule R K)) :
    algebraMap R K (originalAdjunctionIntegralProductCoordinate C E hO z) =
      originalAdjunctionGenericScalar C E hO * (z : K) := by
  let e := originalAdjunctionIntegralProductCoordinate C E hO
  have hz : z = e z • originalAdjunctionIntegralProductGenerator C E hO := by
    apply e.injective
    simp only [map_smul, originalAdjunctionIntegralProductGenerator,
      e, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hzK := congrArg (fun z : ↥((originalAdjunctionProductLattice C E hO : (Submodule R K)ˣ) : Submodule R K) => (z : K)) hz
  change (z : K) = algebraMap R K (e z) *
    (originalAdjunctionIntegralProductGenerator C E hO : K) at hzK
  change algebraMap R K (e z) =
    (originalAdjunctionIntegralProductGenerator C E hO : K)⁻¹ * (z : K)
  rw [hzK, mul_left_comm, inv_mul_cancel₀
    (originalAdjunctionIntegralProductGenerator_ne_zero C E hO), mul_one]

/-- Exact integral image equality before taking degrees or absolute values. -/
theorem originalAdjunctionGenericScalar_lattice :
    Submodule.span R {originalAdjunctionGenericScalar C E hO} *
      (originalAdjunctionProductLattice C E hO : Submodule R K) = 1 := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hxz⟩ := Submodule.mem_span_singleton_mul.mp hz
    rw [Submodule.one_eq_range]
    refine ⟨originalAdjunctionIntegralProductCoordinate C E hO ⟨x, hx⟩, ?_⟩
    exact (originalAdjunctionGenericScalar_coordinate C E hO ⟨x, hx⟩).trans hxz
  · intro hz
    rw [Submodule.one_eq_range] at hz
    obtain ⟨r, rfl⟩ := hz
    let x := (originalAdjunctionIntegralProductCoordinate C E hO).symm r
    refine Submodule.mem_span_singleton_mul.mpr ⟨(x : K), x.property, ?_⟩
    exact (originalAdjunctionGenericScalar_coordinate C E hO x).symm.trans
      (congrArg (algebraMap R K)
        ((originalAdjunctionIntegralProductCoordinate C E hO).apply_symm_apply r))

end ArithCoh.Faltings.RiemannRochConstruction
