import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicEllipticTrace

def evenQuarticCubic {R : Type*} [CommRing R] (A B C : R) : WeierstrassCurve R :=
  ⟨0, -2*B, 0, B^2-4*A*C, 0⟩

theorem even_quartic_c4 {R : Type*} [CommRing R] (A B C : R) :
    (evenQuarticCubic A B C).c₄=16*(B^2+12*A*C) := by
  simp [evenQuarticCubic, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem even_quartic_discriminant {R : Type*} [CommRing R] (A B C : R) :
    (evenQuarticCubic A B C).Δ=256*A*C*(B^2-4*A*C)^2 := by
  simp [evenQuarticCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

 theorem quotient_discriminant {R : Type*} [CommRing R] (a : R) :
    (evenQuarticCubic (1+2*a^2) 4 2).Δ =
      2^15*(1+2*a^2)*(1-2*a^2)^2 := by
  rw [even_quartic_discriminant]; ring

 theorem quotient_c4 {R : Type*} [CommRing R] (a : R) :
    (evenQuarticCubic (1+2*a^2) 4 2).c₄ = 2^7*(5+6*a^2) := by
  rw [even_quartic_c4]; ring

 theorem constant_quotient_discriminant {R : Type*} [CommRing R] :
    (evenQuarticCubic (1:R) 0 1).Δ = 2^12 := by
  rw [even_quartic_discriminant]; ring

/-- The explicit Deuring family, using Mathlib's actual Weierstrass structure. -/
def deuring {R : Type*} [CommRing R] (t : R) : WeierstrassCurve R := ⟨t,0,1,0,0⟩

theorem deuring_c4 {R : Type*} [CommRing R] (t : R) :
    (deuring t).c₄=t^4-24*t := by
  simp [deuring, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem deuring_discriminant {R : Type*} [CommRing R] (t : R) :
    (deuring t).Δ=t^3-27 := by
  simp [deuring, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem deuring_root_polynomial {R : Type*} [CommRing R] (r j : R) :
    r*(r-24)^3-j*(r-27) = r^4-72*r^3+1728*r^2-(13824+j)*r+27*j := by ring

/-- Denominator-cleared quartic-to-cubic birational equation.
The scalar equation for x avoids assuming any inverse at a zero of t. -/
theorem quartic_to_cubic {R : Type*} [CommRing R] (A B c t r x : R)
    (hr : r^2=A*t^4+B*t^2+c^2) (hx : (x-B)*t^2=2*c*(r+c)) :
    t^4*(x^2-2*B*x+B^2-4*A*c^2) = 4*c^2*x*t^2 := by
  have hs := congrArg (fun q : R => q^2) hx
  linear_combination hs + 4*c^2*hr - 4*c^2*hx

end ArithCoh.Parshin.DyadicEllipticTrace
