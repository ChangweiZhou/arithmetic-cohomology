module

public import RequestProject.Archimedean.ProjectiveCoordinateDifferentialMatrix
public import RequestProject.Archimedean.ProjectiveComplementPermutationAction

/-! The genuine ratio Jacobian in the natural increasing coordinate orders
on both projective charts. Its exact determinant includes the orientation
factor from deleting the two different denominator coordinates. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Matrix Equiv
open ArithCoh.Geom

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveOrderedDifferentialMatrix
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) : Matrix (Fin N) (Fin N) Γ(space R N, W) :=
  (projectiveCoordinateDifferentialMatrix R N i j hji hi hj).submatrix
    (projectiveComplementImage (Equiv.swap j i) i j (Equiv.swap_apply_left j i))
    (finSuccAboveEquiv i)

 theorem projectiveOrderedDifferentialMatrix_factor
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    projectiveOrderedDifferentialMatrix R N i j hji hi hj =
      projectiveComplementPermutationMatrix Γ(space R N, W) N (Equiv.swap j i) i j *
      (projectiveCoordinateDifferentialMatrix R N i j hji hi hj).submatrix
        (finSuccAboveEquiv i) (finSuccAboveEquiv i) := by
  classical
  ext a b
  symm
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, smul_eq_mul,
      projectiveOrderedDifferentialMatrix] using
    projectiveComplementPermutationMatrix_smul_sum
      (R := Γ(space R N, W)) (Equiv.swap j i) i j (Equiv.swap_apply_left j i)
      (fun l => projectiveCoordinateDifferentialMatrix R N i j hji hi hj l
        (finSuccAboveEquiv i b)) a

/-- The exact naturally ordered determinant of the actual coordinate
transition, including both denominator labels and the exponent N+1. -/
 theorem projectiveOrderedDifferentialMatrix_det
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    (projectiveOrderedDifferentialMatrix R N i j hji hi hj).det =
      (-1 : Γ(space R N, W)) ^ (i.val + j.val) *
        (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1) := by
  classical
  rw [projectiveOrderedDifferentialMatrix_factor, Matrix.det_mul,
    projectiveComplementSwapMatrix_det _ N i j hji,
    Matrix.det_submatrix_equiv_self, projectiveCoordinateDifferentialMatrix_det,
    pow_succ]
  ring

/-- The matrix acts on the actual universal differentials with the source
and target coordinates both in their natural increasing order. -/
 theorem projectiveOrderedDifferentialMatrix_action
    {k : Type*} [CommRing k]
    (i j : Fin (N + 1)) (hji : j ≠ i)
    {W : (space R N).Opens} [Algebra k Γ(space R N, W)]
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) (a : Fin N) :
    KaehlerDifferential.D k Γ(space R N, W)
        (resO hj (coordinateSection R N j (j.succAbove a))) =
      ∑ b, projectiveOrderedDifferentialMatrix R N i j hji hi hj a b •
        KaehlerDifferential.D k Γ(space R N, W)
          (resO hi (coordinateSection R N i (i.succAbove b))) := by
  classical
  let l := projectiveComplementImage (Equiv.swap j i) i j
    (Equiv.swap_apply_left j i) a
  have hcoord :
      (if l = ⟨j, hji⟩ then resO hj (coordinateSection R N j i)
       else resO hj (coordinateSection R N j l.val)) =
      resO hj (coordinateSection R N j (j.succAbove a)) := by
    by_cases ht : j.succAbove a = i
    · simp [l, projectiveComplementImage, ht]
    · have hs : Equiv.swap j i (j.succAbove a) = j.succAbove a :=
        Equiv.swap_apply_of_ne_of_ne (j.succAbove_ne a) ht
      have hl : l ≠ ⟨j, hji⟩ := by
        intro he
        have hv := congrArg Subtype.val he
        change Equiv.swap j i (j.succAbove a) = j at hv
        rw [hs] at hv
        exact j.succAbove_ne a hv
      simp only [if_neg hl]
      change resO hj (coordinateSection R N j (Equiv.swap j i (j.succAbove a))) = _
      rw [hs]
  have hact := projectiveCoordinateDifferentialMatrix_action R N (k := k) i j hji hi hj l
  rw [hcoord] at hact
  rw [hact]
  symm
  exact (finSuccAboveEquiv i).sum_comp
    (fun b => projectiveCoordinateDifferentialMatrix R N i j hji hi hj l b •
      KaehlerDifferential.D k Γ(space R N, W)
        (resO hi (coordinateSection R N i b.val)))

end ArithCoh.Projective
