module

public import RequestProject.Archimedean.ProjectiveCoordinateDifferentials
public import RequestProject.Archimedean.ProjectiveRatioJacobianDeterminant
public import Mathlib.Data.Fintype.Card

/-! Attach the explicit ratio Jacobian to the actual projective coordinate
differentials. The target denominator's old slot carries the inverse
coordinate; all other slots retain their original coordinate labels. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.Projective

theorem projectiveRatioJacobian_smul_sum
    {A ι M : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module A M]
    (u : Aˣ) (x : ι → A) (j a : ι) (v : ι → M) :
    (∑ b, projectiveRatioJacobian u x j a b • v b) =
      if a = j then -((↑(u⁻¹) : A) ^ 2) • v j
      else (↑(u⁻¹) : A) • v a - (x a * (↑(u⁻¹) : A) ^ 2) • v j := by
  have hentry (b : ι) : projectiveRatioJacobian u x j a b =
      (if a = j then 0 else if b = a then (↑(u⁻¹) : A) else 0) +
      (if b = j then (if a = j then -((↑(u⁻¹) : A) ^ 2)
        else -(x a * (↑(u⁻¹) : A) ^ 2)) else 0) := by
    by_cases hab : a = b <;> by_cases haj : a = j <;> by_cases hbj : b = j <;>
      simp_all [projectiveRatioJacobian_apply, eq_comm] <;> ring
  simp_rw [hentry, add_smul]
  rw [Finset.sum_add_distrib]
  by_cases ha : a = j <;> simp [ha, ite_smul, sub_eq_add_neg]

variable (R : Type) [CommRing R] (N : ℕ)

abbrev ProjectiveCoordinateIndex (i : Fin (N + 1)) := {l : Fin (N + 1) // l ≠ i}

theorem projectiveCoordinateIndex_card (i : Fin (N + 1)) :
    Fintype.card (ProjectiveCoordinateIndex N i) = N := by
  simpa [ProjectiveCoordinateIndex] using
    (Fintype.card_subtype_compl (fun l : Fin (N + 1) => l = i))

/-- The coefficient matrix is made from the actual coordinate sections and
the actual invertible denominator ratio, on the original common open. -/
def projectiveCoordinateDifferentialMatrix
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    Matrix (ProjectiveCoordinateIndex N i) (ProjectiveCoordinateIndex N i) Γ(space R N, W) :=
  projectiveRatioJacobian (coordinateRatioUnitOn R N i j hi hj)
    (fun l => resO hi (coordinateSection R N i l.val)) ⟨j, hji⟩

theorem projectiveCoordinateDifferentialMatrix_det
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    (projectiveCoordinateDifferentialMatrix R N i j hji hi hj).det =
      -((↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1)) := by
  rw [projectiveCoordinateDifferentialMatrix, projectiveRatioJacobian_det,
    projectiveCoordinateIndex_card]

/-- The computed matrix acts on the universal differentials of the actual
source coordinates to produce the actual target-coordinate differentials. -/
theorem projectiveCoordinateDifferentialMatrix_action
    {k : Type*} [CommRing k]
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} [Algebra k Γ(space R N, W)]
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j)
    (a : ProjectiveCoordinateIndex N i) :
    KaehlerDifferential.D k Γ(space R N, W)
      (if a = ⟨j, hji⟩ then resO hj (coordinateSection R N j i)
       else resO hj (coordinateSection R N j a.val)) =
      ∑ b, projectiveCoordinateDifferentialMatrix R N i j hji hi hj a b •
        KaehlerDifferential.D k Γ(space R N, W) (resO hi (coordinateSection R N i b.val)) := by
  let D := KaehlerDifferential.D k Γ(space R N, W)
  have hu : (coordinateRatioUnitOn R N i j hi hj)⁻¹ =
      coordinateRatioUnitOn R N j i hj hi := by
    apply inv_eq_of_mul_eq_one_right
    rw [coordinateRatioUnitOn_comp, coordinateRatioUnitOn_self]
  change D _ = ∑ b, projectiveRatioJacobian (coordinateRatioUnitOn R N i j hi hj)
    (fun l : ProjectiveCoordinateIndex N i => resO hi (coordinateSection R N i l.val))
    ⟨j, hji⟩ a b • D (resO hi (coordinateSection R N i b.val))
  rw [projectiveRatioJacobian_smul_sum, hu, coordinateRatioUnitOn_val]
  by_cases ha : a = ⟨j, hji⟩
  · simp only [ha, ↓reduceIte]
    exact D.leibniz_of_mul_eq_one (by
      rw [coordinateSection_comp_twoCharts R N j i j hj hi, coordinateSection_self])
  · simp only [if_neg ha]
    exact coordinateSection_kaehler_transition R N i j a.val hi hj

end ArithCoh.Projective
