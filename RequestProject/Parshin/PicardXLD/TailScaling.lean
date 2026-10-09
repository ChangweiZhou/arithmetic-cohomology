import RequestProject.Parshin.PicardXLB2.Overlap

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLD
open ArithCoh.Parshin.PicardXLB2

/-- The actual tail substitution factors the original curve equation. -/
theorem tail_pullback_identity {R : Type*} [CommRing R] (s X Y alpha beta : R) :
    (s^2*Y)^3-((s^3*X)^2-s^6)*overlapH alpha beta (s^3*X)=
      s^6*(Y^3-(X^2-1)*overlapH alpha beta (s^3*X)) := by ring

theorem tail_special_equation {R : Type*} [CommRing R] (X Y alpha beta : R) :
    Y^3-(X^2-1)*overlapH alpha beta ((0:R)^3*X)=Y^3-beta*(X^2-1) := by
  simp [overlapH];ring

/-- Rational differential coefficients after dz=s³ dX. dX is represented
by the common scalar w; a geometric differential module is not constructed. -/
theorem tail_fraction_coefficients {K : Type*} [Field K] (s X Y w : K)
    (hs : s≠0) (hy : Y≠0) :
    s*(s^3*w)/(s^2*Y)^2=w/Y^2 ∧
    (s^3*X)*(s^3*w)/(s^2*Y)^2=s^2*X*w/Y^2 ∧
    (s^3*w)/(s^2*Y)=s*w/Y := by
  constructor
  · field_simp [hs,hy] <;> ring
  constructor <;> field_simp [hs,hy] <;> ring

/-- The resulting regular expressions use the inverse of Y only; after
simplification they remain defined at s=0 on this tail open. -/
def tailCoefficients {R : Type*} [CommRing R] (s X w : R) (Y : Rˣ) : Fin 3→R :=
  ![w*(↑(Y⁻¹):R)^2,s^2*X*w*(↑(Y⁻¹):R)^2,s*w*(↑(Y⁻¹):R)]

theorem tail_coefficients_specialize {R : Type*} [CommRing R] (X w : R) (Y : Rˣ) :
    tailCoefficients 0 X w Y=![w*(↑(Y⁻¹):R)^2,0,0] := by
  simp [tailCoefficients]

end ArithCoh.Parshin.PicardXLD
