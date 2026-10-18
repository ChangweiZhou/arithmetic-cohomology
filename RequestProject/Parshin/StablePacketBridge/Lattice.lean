import RequestProject.Parshin.StablePacketBridge.Coordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.StablePacketBridge
variable {R : Type*} [CommRing R]

/-- Exact image criterion for the explicit integral inclusion. Its quotient
has precisely the two independent mod-s coordinates, without a valuation premise. -/
theorem algebra_image (r b s : R) (hr : r^2-r+1=0) (y : Fin 4→R) :
    (∃ x, (algebraFrame r b s).mulVec x=y) ↔
      ∃ a c, y 2=s*a ∧ y 3=s*c := by
  have hsurj : Function.Surjective (algebraFrame r b 1).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (algebra_unit_frame r b hr))
  have hd (v : Fin 4→R) (i : Fin 4) :
      (Matrix.diagonal ![1,1,s,s]).mulVec v i = (![1,1,s,s] i)*v i := by
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal]
  rw [algebra_diagonal_factor]
  constructor
  · rintro ⟨x,hx⟩
    rw [←Matrix.mulVec_mulVec] at hx
    refine ⟨((algebraFrame r b 1).mulVec x) 2,
      ((algebraFrame r b 1).mulVec x) 3,?_,?_⟩
    · have hh := (congrFun hx 2).symm
      rw [hd] at hh
      simpa using hh
    · have hh := (congrFun hx 3).symm
      rw [hd] at hh
      simpa using hh
  · rintro ⟨a,c,ha,hc⟩
    obtain ⟨x,hx⟩ := hsurj ![y 0,y 1,a,c]
    refine ⟨x,?_⟩
    rw [←Matrix.mulVec_mulVec,hx]
    ext i
    rw [hd]
    fin_cases i <;> simp_all

/-- Every image vector has zero final residues, and the image contains all
vectors with zero final residues. This is an exact kernel description. -/
theorem algebra_image_ideal (r b s : R) (hr : r^2-r+1=0) (y : Fin 4→R) :
    (∃ x, (algebraFrame r b s).mulVec x=y) ↔
      y 2 ∈ Ideal.span {s} ∧ y 3 ∈ Ideal.span {s} := by
  rw [algebra_image r b s hr y]
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,c,ha,hc⟩
    exact ⟨⟨a,ha⟩,⟨c,hc⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    exact ⟨a,c,ha,hc⟩

end ArithCoh.Parshin.StablePacketBridge
