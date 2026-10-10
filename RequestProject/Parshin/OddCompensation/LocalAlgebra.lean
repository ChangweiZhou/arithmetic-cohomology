module
public import RequestProject.Parshin.OddCompensation.Tower
public import RequestProject.Parshin.OddCompensation.Lattices
public import Mathlib.LinearAlgebra.Quotient.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OddCompensation
open Matrix ArithCoh.Parshin.Horikawa
variable {R : Type*} [CommRing R]

/-- The obstruction to surjectivity of the explicit Petri presentation is exactly
its sixth coordinate modulo (a). No Hodge cohomology identification is assumed. -/
theorem canonical_image_iff (a : R) (w : Fin 6 → R) :
    (∃ v, (canonicalMultiplication a).mulVec v = w) ↔ a ∣ w 5 := by
  constructor
  · rintro ⟨v, hv⟩
    have hh := congrFun hv 5
    simp [canonicalMultiplication, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    exact ⟨v 5, hh.symm⟩
  · rintro ⟨r, hr⟩
    refine ⟨![w 0,w 1,w 2-r,w 3,w 4,r], ?_⟩
    ext i
    fin_cases i <;>
      simp [canonicalMultiplication, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hr]

/-- Actual products in the monic coordinate ring satisfy the presented matrix. -/
theorem tower_multiplication (a x z : R) :
    let S := Tower.CoordinateRing a x z
    let X := algebraMap R S x
    let Z := algebraMap R S z
    let A := algebraMap R S a
    let Y := Tower.y a x z
    let U := Tower.u a x z
    (canonicalMultiplication A).transpose.mulVec ![X^2,X*Y,Y^2,Y*Z,Z^2,U] =
      ![X^2,X*Y,Y^2,Y*Z,Z^2,X*Z] := by
  dsimp
  apply canonical_ring_image
  have hy := Tower.y_relation a x z
  rw [map_mul] at hy
  linear_combination -hy

def cokernelProjection (a : R) : (Fin 6 → R) →ₗ[R] R ⧸ Ideal.span {a} :=
  (Ideal.span {a}).mkQ.comp (LinearMap.proj 5)

theorem cokernelProjection_surjective (a : R) : Function.Surjective (cokernelProjection a) := by
  intro q
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {a}) q
  exact ⟨fun _ => r, rfl⟩

theorem presentation_range_eq_kernel (a : R) :
    (canonicalMultiplication a).mulVecLin.range = (cokernelProjection a).ker := by
  ext w
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ v, (canonicalMultiplication a).mulVec v = w) ↔
    (Submodule.Quotient.mk (w 5) : R ⧸ Ideal.span {a}) = 0
  rw [canonical_image_iff, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]

/-- A constructed equivalence for the cokernel of the explicit multiplication
presentation. Identifying it with the stable Hodge multiplication remains open. -/
def presentationCokernelEquiv (a : R) :
    ((Fin 6 → R) ⧸ (canonicalMultiplication a).mulVecLin.range) ≃ₗ[R]
      R ⧸ Ideal.span {a} :=
  (Submodule.quotEquivOfEq _ _ (presentation_range_eq_kernel a)).trans
    ((cokernelProjection a).quotKerEquivOfSurjective (cokernelProjection_surjective a))

end ArithCoh.Parshin.OddCompensation
