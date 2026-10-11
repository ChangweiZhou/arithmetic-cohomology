module

public import RequestProject.ProjectiveTwists.CoordinateRatios
public import RequestProject.Round4E.ProjectiveCurve

/-! Actual dehomogenization on the degree-zero localization. The chosen
homogeneous coordinate is sent to one and the other coordinate fractions
are sent to independent polynomial variables. -/

@[expose] public noncomputable section

open MvPolynomial HomogeneousLocalization

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

abbrev DehomogeneousPolynomial (i : Fin (N + 1)) :=
  MvPolynomial {j : Fin (N + 1) // j ≠ i} (grading R N 0)

 def projectiveDehomVariable (i j : Fin (N + 1)) : DehomogeneousPolynomial R N i :=
  if h : j = i then 1 else X ⟨j, h⟩

 def projectiveDehomEval (i : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) R →+* DehomogeneousPolynomial R N i :=
  eval₂Hom (C.comp (constants R N)) (projectiveDehomVariable R N i)

@[simp] theorem projectiveDehomEval_denominator (i : Fin (N + 1)) :
    projectiveDehomEval R N i (X i) = 1 := by
  simp [projectiveDehomEval, projectiveDehomVariable]

 def projectiveDehomLift (i : Fin (N + 1)) :
    Localization.Away (X i : MvPolynomial (Fin (N + 1)) R) →+*
      DehomogeneousPolynomial R N i :=
  IsLocalization.Away.lift (X i)
    (g := projectiveDehomEval R N i) (by simp)

 def projectiveDehomogenize (i : Fin (N + 1)) :
    Away (grading R N) (X i) →+* DehomogeneousPolynomial R N i :=
  (projectiveDehomLift R N i).comp
    (algebraMap (Away (grading R N) (X i))
      (Localization.Away (X i : MvPolynomial (Fin (N + 1)) R)))

 theorem projectiveDehomogenize_mk (i : Fin (N + 1)) (n : ℕ)
    (p : MvPolynomial (Fin (N + 1)) R)
    (hp : p ∈ grading R N (n • 1)) :
    projectiveDehomogenize R N i (Away.mk (grading R N) (coordinate_mem R N i) n p hp) =
      projectiveDehomEval R N i p := by
  change projectiveDehomLift R N i
    (Localization.mk p ⟨X i ^ n, by use n⟩) = _
  rw [Localization.mk_eq_mk']
  have h := congrArg (projectiveDehomLift R N i)
    (IsLocalization.mk'_spec
      (Localization.Away (X i : MvPolynomial (Fin (N + 1)) R)) p
      (⟨X i ^ n, by use n⟩ : Submonoid.powers (X i)))
  simpa only [map_mul, projectiveDehomLift, IsLocalization.Away.lift_eq,
    map_pow, projectiveDehomEval_denominator, one_pow, mul_one] using h

@[simp] theorem projectiveDehomogenize_coordinate (i : Fin (N + 1))
    (j : {j : Fin (N + 1) // j ≠ i}) :
    projectiveDehomogenize R N i (coordinateFraction R N i j.val) = X j := by
  rw [coordinateFraction, projectiveDehomogenize_mk]
  simp [projectiveDehomEval, projectiveDehomVariable, j.property]

@[simp] theorem projectiveDehomogenize_scalar (i : Fin (N + 1)) (r : grading R N 0) :
    projectiveDehomogenize R N i
      (algebraMap (grading R N 0) (Away (grading R N) (X i)) r) = C r := by
  obtain ⟨a, rfl⟩ := (constants_bijective R N).2 r
  change projectiveDehomLift R N i (Localization.mk (C a) 1) = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]
  simp [projectiveDehomLift, IsLocalization.Away.lift_eq, projectiveDehomEval]

end ArithCoh.Projective
