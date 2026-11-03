import RequestProject.Parshin.PicardNodeWeierstrass.SquarefreeFraction
import Mathlib.Tactic

/-!
# Quadratic trace-norm integrality forces integral coordinates

This is the second, independent algebraic step in the Picard completed-node
normality proof: given genuine integral trace and norm of a quadratic
element, squarefree discriminant forces *both* basis coordinates to be
integral. The argument does not assume normality of the quadratic order.

The subsequent theorem must derive integral trace/norm from the actual
integrality of an element in the fraction field of the quadratic order.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A : Type*} [CommRing A] [IsDomain A]
  [GCDMonoid A] [DecompositionMonoid A]

/-- For `T^2 - w*T + s=0`, an element `x+y*T` with integral
quadratic trace and norm has integral coordinates, assuming 2 is a unit
and the quadratic discriminant is squarefree.

The hypotheses are the *explicit* trace and norm equations in the
fraction ring. No integrally closedness of the target quadratic
algebra is assumed. -/
theorem quadratic_coordinates_of_trace_norm
    (w s : A) (h2 : IsUnit (2 : A))
    (hD : Squarefree (w^2 - 4*s))
    (x y : FractionRing A) (tr nm : A)
    (htr : (2 : FractionRing A) * x +
      algebraMap A (FractionRing A) w * y =
      algebraMap A (FractionRing A) tr)
    (hnm : x^2 + algebraMap A (FractionRing A) w * x*y +
      algebraMap A (FractionRing A) s*y^2 =
      algebraMap A (FractionRing A) nm) :
    ∃ a b : A, algebraMap A (FractionRing A) a = x ∧
      algebraMap A (FractionRing A) b = y := by
  let f : A →+* FractionRing A := algebraMap A (FractionRing A)
  have hdisc : y^2 * f (w^2 - 4*s) = f (tr^2 - 4*nm) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [←htr, ←hnm]
    ring
  obtain ⟨b, hb⟩ := squarefree_fraction_denominator
    (w^2-4*s) hD y ⟨tr^2 - 4*nm, hdisc⟩
  obtain ⟨u, hu⟩ := h2
  let a : A := (↑(u⁻¹ : Aˣ) : A) * (tr-w*b)
  have htwok : f (u : A) = (2 : FractionRing A) := by
    rw [hu]
    simp only [map_ofNat]
  have hinv : f (↑(u⁻¹ : Aˣ) : A) * (2:FractionRing A) = 1 := by
    rw [←htwok, ←map_mul]
    simp
  have hmul : (2:FractionRing A)*x = f (tr-w*b) := by
    simp only [map_sub, map_mul]
    have hfb : f b = y := hb
    rw [hfb]
    linear_combination htr
  refine ⟨a, b, ?_, hb⟩
  calc
    f a = f (↑(u⁻¹ : Aˣ) : A) * f (tr - w*b) := by
      simp only [a, map_mul]
    _ = f (↑(u⁻¹ : Aˣ) : A) * ((2:FractionRing A)*x) := by rw [←hmul]
    _ = x := by rw [←mul_assoc,hinv,one_mul]

end ArithCoh.Parshin.PicardNodeWeierstrass
