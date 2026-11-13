module

public import RequestProject.Faltings.ActualArithmeticChiTorsion
public import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore

/-!
# The two actual integral cohomology rows inside arithmetic χ

The original differential is split into its kernel, actual boundaries,
saturated boundaries and full H¹ modulo its separately retained torsion.
The determinant maps are the accepted normalized maps of these actual rows.
No covolume or metric equation is assumed by a splitting.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Faltings.ActualRR

open DRR.InsertionMaps SerreLambda

variable {R P0 P1 : Type*} [CommRing R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  (d : P0 →ₗ[R] P1)

/-- The actual kernel-boundary exact row. -/
def cohomologyKernelRow : ExactRow R (LinearMap.ker d) P0 (LinearMap.range d) where
  i := (LinearMap.ker d).subtype
  q := d.rangeRestrict
  injective := Subtype.val_injective
  surjective := d.surjective_rangeRestrict
  exact := by
    intro x
    constructor
    · intro hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      exact congrArg Subtype.val hx
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2

/-- The actual saturated-boundary/free-cohomology exact row. -/
def cohomologyFreeRow : ExactRow R (saturatedBoundaries d) P1 (integralH1Free d) where
  i := (saturatedBoundaries d).subtype
  q := toIntegralH1Free d
  injective := Subtype.val_injective
  surjective := toIntegralH1Free_surjective d
  exact := by
    rw [LinearMap.exact_iff, toIntegralH1Free_ker, Submodule.range_subtype]

/-- The original boundary inclusion into its saturation. -/
def actualBoundaryInclusion : LinearMap.range d →ₗ[R] saturatedBoundaries d :=
  Submodule.inclusion (range_le_saturatedBoundaries d)

/-- A normal form with H⁰, H¹-free and the actual torsion presentation all
present. The central map is not replaced by an isomorphism over R. -/
def integralCohomologyNormalDifferential :
    (LinearMap.ker d × LinearMap.range d) →ₗ[R]
      (saturatedBoundaries d × integralH1Free d) :=
  (actualBoundaryInclusion d ∘ₗ LinearMap.snd R _ _).prod 0

theorem integralCohomologyNormalDifferential_comm
    (s0 : (cohomologyKernelRow d).Section) (s1 : (cohomologyFreeRow d).Section)
    (x : LinearMap.ker d × LinearMap.range d) :
    d ((cohomologyKernelRow d).split s0 x) =
      (cohomologyFreeRow d).split s1 (integralCohomologyNormalDifferential d x) := by
  have hs : d (s0.1 x.2) = (x.2 : P1) :=
    congrArg Subtype.val (LinearMap.congr_fun s0.2 x.2)
  change d ((x.1 : P0) + s0.1 x.2) = (x.2 : P1) + s1.1 0
  rw [map_add, x.1.2, zero_add, map_zero, add_zero, hs]

section Determinant

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]
  (h0 : IntegralDeterminantData R K (LinearMap.ker d))
  (p0 : IntegralDeterminantData R K P0)
  (b : IntegralDeterminantData R K (LinearMap.range d))
  (s : IntegralDeterminantData R K (saturatedBoundaries d))
  (p1 : IntegralDeterminantData R K P1)
  (h1 : IntegralDeterminantData R K (integralH1Free d))

/-- Multiplication coordinates on the actual kernel row determinant. -/
def cohomologyKernelDeterminant (s0 : (cohomologyKernelRow d).Section) :
    ((h0.lattice * b.lattice : (Submodule R K)ˣ) : Submodule R K) ≃ₗ[R]
      (p0.lattice : Submodule R K) :=
  (Submodule.tensorEquivMul h0.lattice b.lattice).symm.trans
    (rowDeterminantMap h0 p0 b (cohomologyKernelRow d) s0)

/-- Multiplication coordinates on the actual free-cohomology row determinant. -/
def cohomologyFreeDeterminant (s1 : (cohomologyFreeRow d).Section) :
    ((s.lattice * h1.lattice : (Submodule R K)ˣ) : Submodule R K) ≃ₗ[R]
      (p1.lattice : Submodule R K) :=
  (Submodule.tensorEquivMul s.lattice h1.lattice).symm.trans
    (rowDeterminantMap s p1 h1 (cohomologyFreeRow d) s1)

/-- The original integral λ decomposes into the actual cohomology determinants
and the actual boundary/saturation determinant factor. This does NOT erase the
latter factor or assert that it is integrally trivial. -/
def integralCohomologyDeterminantDecomposition
    (s0 : (cohomologyKernelRow d).Section) (s1 : (cohomologyFreeRow d).Section) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R]
      LambdaLine (h0.lattice * b.lattice) (s.lattice * h1.lattice) :=
  TensorProduct.congr
    (cohomologyKernelDeterminant d h0 p0 b s0).symm
    (cohomologyFreeDeterminant d s p1 h1 s1).dualMap

/-- The retained integral cohomology determinant map is independent of both
auxiliary integral sections, by the original determinant-one shear theorem. -/
theorem integralCohomologyDeterminantDecomposition_sections
    (s0 t0 : (cohomologyKernelRow d).Section) (s1 t1 : (cohomologyFreeRow d).Section) :
    integralCohomologyDeterminantDecomposition d h0 p0 b s p1 h1 s0 s1 =
      integralCohomologyDeterminantDecomposition d h0 p0 b s p1 h1 t0 t1 := by
  simp only [integralCohomologyDeterminantDecomposition, cohomologyKernelDeterminant,
    cohomologyFreeDeterminant]
  rw [rowDeterminantMap_section_independent h0 p0 b (cohomologyKernelRow d) t0 s0,
    rowDeterminantMap_section_independent s p1 h1 (cohomologyFreeRow d) t1 s1]

end Determinant
end ArithCoh.Faltings.ActualRR
