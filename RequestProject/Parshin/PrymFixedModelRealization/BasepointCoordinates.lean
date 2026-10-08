import RequestProject.Parshin.PrymFixedModelRealization.BasepointLocal

/-! The coordinate change used by the local-ring proof is an actual ring
isomorphism from the frozen `Z=1` double-plane equation. The projective
base locus has no point outside this chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
open Polynomial
variable {K : Type} [Field K] [CharZero K]

def originalQuartic : Plane (K := K) :=
  X^4 + X^3*C X + 2*X*C X + C (X^4 + X^3 + 3*X + 1)
def originalEquation : Polynomial (Plane (K := K)) := X^2 - C originalQuartic
abbrev OriginalSurface := AdjoinRoot (originalEquation (K := K))

def coordinateShift : Plane (K := K) ≃ₐ[Polynomial K] Plane (K := K) :=
  Polynomial.algEquivAevalXAddC (X^2)

@[simp] theorem coordinateShift_X : coordinateShift (K := K) X = X + C (X^2) := by
  simp [coordinateShift, Polynomial.algEquivAevalXAddC_apply]
@[simp] theorem coordinateShift_C (p : Polynomial K) : coordinateShift (C p) = C p := by
  simp [coordinateShift, Polynomial.algEquivAevalXAddC_apply]

theorem coordinateShift_quartic : coordinateShift (originalQuartic (K := K)) = translatedQuartic := by
  simp only [originalQuartic, translatedQuartic, map_add, map_mul, map_pow,
    coordinateShift_X, coordinateShift_C, map_ofNat]

def ambientCoordinateShift : Polynomial (Plane (K := K)) ≃+* Polynomial (Plane (K := K)) :=
  Polynomial.mapEquiv (coordinateShift (K := K)).toRingEquiv

theorem ambientCoordinateShift_equation :
    (ambientCoordinateShift (K := K)) (originalEquation (K := K)) = (surfaceEquation (K := K)) := by
  simp [ambientCoordinateShift, originalEquation, surfaceEquation,
    Polynomial.mapEquiv_apply, coordinateShift_quartic]

/-- An actual equivalence of the two hypersurface coordinate rings. -/
def surfaceCoordinateEquiv : OriginalSurface (K := K) ≃+* Surface (K := K) :=
  AdjoinRoot.mapRingEquiv (coordinateShift (K := K)).toRingEquiv
    (originalEquation (K := K)) (surfaceEquation (K := K))
    (Associated.of_eq ambientCoordinateShift_equation)

theorem surfaceCoordinateEquiv_q :
    surfaceCoordinateEquiv (K := K)
      (AdjoinRoot.of (originalEquation (K := K)) (X - C (X^2))) = q := by
  simp [surfaceCoordinateEquiv, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of,
    map_sub, q]

theorem surfaceCoordinateEquiv_w :
    surfaceCoordinateEquiv (K := K) (AdjoinRoot.root (originalEquation (K := K))) = w := by
  simp [surfaceCoordinateEquiv, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root, w]

def homogeneousQuartic (X Y Z : K) : K :=
  X^4 + Y^4 + Z^4 + X^3*Y + 2*X*Y*Z^2 + 3*Y*Z^3 + Y^3*Z

/-- Every projective basepoint of the frozen pencil is in `Z ≠ 0`. -/
theorem basepoint_Z_ne_zero (X Y Z : K)
    (hq : X*Z - Y^2 = 0) (hf : homogeneousQuartic X Y Z = 0)
    (hp : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) : Z ≠ 0 := by
  intro hz
  have hy : Y = 0 := by
    have : Y^2 = 0 := by simpa [hz] using (neg_eq_zero.mp (by simpa [hz] using hq))
    exact sq_eq_zero_iff.mp this
  have hx : X = 0 := by
    have : X^4 = 0 := by simpa [homogeneousQuartic, hz, hy] using hf
    exact eq_zero_of_pow_eq_zero this
  rcases hp with hp | hp | hp
  · exact hp hx
  · exact hp hy
  · exact hp hz

theorem normalized_basepoint_q (X Y Z : K) (hz : Z ≠ 0) (hq : X*Z - Y^2 = 0) :
    X/Z = (Y/Z)^2 := by
  field_simp
  linear_combination hq

/-- The affine parameter of every projective basepoint is a root of the
same octavic used to produce the local regular-parameter theorem. -/
theorem normalized_basepoint_branch (X Y Z : K) (hz : Z ≠ 0)
    (hq : X*Z - Y^2 = 0) (hf : homogeneousQuartic X Y Z = 0) :
    (branch (K := K)).eval (Y/Z) = 0 := by
  have hq' := normalized_basepoint_q X Y Z hz hq
  have hf' : PrymDoubleConic.Certificates.f (X/Z) (Y/Z) = 0 := by
    dsimp [PrymDoubleConic.Certificates.f]
    field_simp
    dsimp [homogeneousQuartic] at hf
    linear_combination hf
  rw [hq'] at hf'
  rw [branch_eval]
  convert hf' using 1 <;>
    dsimp [PrymDoubleConic.Certificates.f, PrymDoubleConic.Certificates.octavic] <;> ring

end ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
