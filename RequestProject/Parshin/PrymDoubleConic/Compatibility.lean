import RequestProject.Parshin.PrymDoubleConic.PolynomialCertificates
import RequestProject.Parshin.PrymDoubleConic.ModularCertificates
import RequestProject.Parshin.PrymDoubleConic.FiniteChart
import RequestProject.Parshin.PrymDoubleConic.PolynomialGrowth
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymDoubleConic

variable {K : Type} [Field K] [CharZero K]

@[simp] private theorem pderiv_natCast {R : Type*} [CommSemiring R] (i : Fin 4) (n : ℕ) :
    MvPolynomial.pderiv i (n : MvPolynomial (Fin 4) R) = 0 :=
  Derivation.map_natCast _ n

@[simp] private theorem pderiv_numeral {R : Type*} [CommSemiring R] (i : Fin 4)
    (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (OfNat.ofNat n : MvPolynomial (Fin 4) R) = 0 := by
  change MvPolynomial.pderiv i (n : MvPolynomial (Fin 4) R) = 0
  exact Derivation.map_natCast _ n


/-- The finite coordinate equations use exactly the polynomial certified below. -/
theorem quadraticEquation_affine_eval (s x y w : K) :
    MvPolynomial.eval ![x,y,1,w] (quadraticEquation s) =
      Certificates.q x y - s*w := by
  simp [quadraticEquation, Certificates.q]
  ring

theorem pencilQuartic_affine_eval (x y w : K) :
    MvPolynomial.eval ![x,y,1,w] (pencilQuartic (R := K)) = Certificates.f x y := by
  simp [pencilQuartic, Certificates.f]
  ring

theorem quarticEquation_affine_eval (x y w : K) :
    MvPolynomial.eval ![x,y,1,w] (quarticEquation (R := K)) = w^2-Certificates.f x y := by
  simp [quarticEquation, pencilQuartic_affine_eval]

theorem planePencil_affine_eval (T x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic) =
      Certificates.q x y^2 - T*Certificates.f x y := by
  simp [quadraticEquation_affine_eval, pencilQuartic_affine_eval]

/-- These are actual partial derivatives of the displayed polynomial. -/
theorem pencilQuartic_affine_pderivX (x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (0 : Fin 4) (pencilQuartic (R := K))) =
      Certificates.fX x y := by
  simp [pencilQuartic, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Certificates.fX]
  ring

theorem pencilQuartic_affine_pderivY (x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (1 : Fin 4) (pencilQuartic (R := K))) =
      Certificates.fY x y := by
  simp [pencilQuartic, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Certificates.fY]
  ring

theorem pencilQuartic_branch_eval (a b w : K) :
    MvPolynomial.eval ![a^2,a*b,b^2,w] (pencilQuartic (R := K)) =
      Certificates.homogeneousOctavic a b := by
  simp [pencilQuartic, Certificates.homogeneousOctavic]
  ring

/-- The growth polynomial and the critical-value census have identical coefficients. -/
theorem criticalPolynomial_scalar_eval (T : K) :
    criticalPolynomial.eval₂ (Int.castRingHom K) T = Certificates.p T := by
  norm_num [criticalPolynomial, leading, coefficients, Fin.sum_univ_succ, Certificates.p]
  ring

theorem criticalPolynomial_scalar_map :
    criticalPolynomial.map (Int.castRingHom K) = Certificates.pPolynomial := by
  norm_num [criticalPolynomial, leading, coefficients, Fin.sum_univ_succ,
    Certificates.pPolynomial, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.C_eq_natCast, Polynomial.C_ofNat, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
  ring

theorem boundaryPolynomial_scalar_eval (s : K) :
    boundaryPolynomial.eval₂ (Int.castRingHom K) s = Certificates.p (s^2) := by
  simp [boundaryPolynomial, Polynomial.eval₂_comp, criticalPolynomial_scalar_eval]

theorem boundaryPolynomial_scalar_map :
    boundaryPolynomial.map (Int.castRingHom K) = Certificates.boundaryPolynomial := by
  simp [boundaryPolynomial, Certificates.boundaryPolynomial,
    Polynomial.map_comp, criticalPolynomial_scalar_map]

theorem criticalReal_eq_certified (T : ℝ) : criticalReal T = Certificates.p T :=
  (criticalReal_eval T).symm.trans (criticalPolynomial_scalar_eval T)

/-- Direct reduction, checked with integer coefficients in characteristic 101. -/
private def criticalMod101Carry (T : ZMod 101) : ZMod 101 :=
  (28007399114380 : ZMod 101) * T ^ 13 +
    (-198113422461532 : ZMod 101) * T ^ 12 +
    (628663286916172 : ZMod 101) * T ^ 11 +
    (-1200964600135154 : ZMod 101) * T ^ 10 +
    (1542235277525603 : ZMod 101) * T ^ 9 +
    (-1349662211501441 : ZMod 101) * T ^ 8 +
    (704061243306890 : ZMod 101) * T ^ 7 +
    (-52509526483335 : ZMod 101) * T ^ 6 +
    (-216741045580255 : ZMod 101) * T ^ 5 +
    (149676733829936 : ZMod 101) * T ^ 4 +
    (-29515781778464 : ZMod 101) * T ^ 3 +
    (-11268897299309 : ZMod 101) * T ^ 2 +
    (7440865242689 : ZMod 101) * T ^ 1 +
    (-1304649979398 : ZMod 101)

theorem criticalPolynomial_mod101_eval (T : ZMod 101) :
    criticalPolynomial.eval₂ (Int.castRingHom (ZMod 101)) T = Mod101.p T := by
  have h : criticalPolynomial.eval₂ (Int.castRingHom (ZMod 101)) T =
      Mod101.p T + 101 * criticalMod101Carry T := by
    norm_num [criticalPolynomial, leading, coefficients, Fin.sum_univ_succ,
      Mod101.p, criticalMod101Carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h

theorem pencilQuartic_mod101_eval (x y w : ZMod 101) :
    MvPolynomial.eval ![x,y,1,w] (pencilQuartic (R := ZMod 101)) = Mod101.f x y := by
  simp [pencilQuartic, Mod101.f]
  ring_nf <;> norm_num

theorem pencilQuartic_mod101_branch_eval (a b w : ZMod 101) :
    MvPolynomial.eval ![a^2,a*b,b^2,w] (pencilQuartic (R := ZMod 101)) =
      Mod101.homogeneousOctavic a b := by
  simp [pencilQuartic, Mod101.homogeneousOctavic]
  ring_nf <;> norm_num

theorem planePencil_affine_pderivX (T x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (0 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic)) =
      Certificates.affineGradientX T x y := by
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.affineGradientX, Certificates.q, Certificates.fX]
  ring

theorem planePencil_affine_pderivY (T x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (1 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic)) =
      Certificates.affineGradientY T x y := by
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.affineGradientY, Certificates.q, Certificates.fY]
  ring

theorem planePencil_infinity_pderivX (T x w : K) :
    MvPolynomial.eval ![x,1,0,w]
      (MvPolynomial.pderiv (0 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic)) =
      Certificates.infinityGradientX x T := by
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.infinityGradientX] <;> ring

theorem planePencil_infinity_pderivY (T x w : K) :
    MvPolynomial.eval ![x,1,0,w]
      (MvPolynomial.pderiv (1 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic)) =
      Certificates.infinityGradientY x T := by
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.infinityGradientY] <;> ring

theorem planePencil_infinity_pderivZ (T x w : K) :
    MvPolynomial.eval ![x,1,0,w]
      (MvPolynomial.pderiv (2 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic)) =
      Certificates.infinityGradientZ x T := by
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.infinityGradientZ] <;> ring

theorem planePencil_affine_pderivXX (T x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.pderiv (0 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic))) =
      2-T*Certificates.fXX x y := by
  have h2 : MvPolynomial.pderiv (0 : Fin 4) (2 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.C (2 : K)) = 0
    exact MvPolynomial.pderiv_C
  have h3 : MvPolynomial.pderiv (0 : Fin 4) (3 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.C (3 : K)) = 0
    exact MvPolynomial.pderiv_C
  have h4 : MvPolynomial.pderiv (0 : Fin 4) (4 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.C (4 : K)) = 0
    exact MvPolynomial.pderiv_C
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.q, Certificates.fXX]
  simp only [h2, h3, h4, map_zero]
  ring

theorem planePencil_affine_pderivYY (T x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.pderiv (1 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic))) =
      -4*Certificates.q x y+8*y^2-T*Certificates.fYY y := by
  have h2 : MvPolynomial.pderiv (1 : Fin 4) (2 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.C (2 : K)) = 0
    exact MvPolynomial.pderiv_C
  have h3 : MvPolynomial.pderiv (1 : Fin 4) (3 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.C (3 : K)) = 0
    exact MvPolynomial.pderiv_C
  have h4 : MvPolynomial.pderiv (1 : Fin 4) (4 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.C (4 : K)) = 0
    exact MvPolynomial.pderiv_C
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.q, Certificates.fYY]
  simp only [h2, h3, h4, map_zero]
  ring

theorem planePencil_affine_pderivXY (T x y w : K) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.pderiv (0 : Fin 4)
        (quadraticEquation (0 : K)^2 - MvPolynomial.C T * pencilQuartic))) =
      -4*y-T*Certificates.fXY x := by
  have h2 : MvPolynomial.pderiv (1 : Fin 4) (2 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.C (2 : K)) = 0
    exact MvPolynomial.pderiv_C
  have h3 : MvPolynomial.pderiv (1 : Fin 4) (3 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.C (3 : K)) = 0
    exact MvPolynomial.pderiv_C
  have h4 : MvPolynomial.pderiv (1 : Fin 4) (4 : MvPolynomial (Fin 4) K) = 0 := by
    change MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.C (4 : K)) = 0
    exact MvPolynomial.pderiv_C
  simp [quadraticEquation, pencilQuartic, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
    Certificates.fXY]
  simp only [h2, h3, h4, map_zero]
  ring


/-- The explicit conic parameterization is contained in the central quadratic equation. -/
theorem quadraticEquation_conic_eval (a b w : K) :
    MvPolynomial.eval ![a^2,a*b,b^2,w] (quadraticEquation (0 : K)) = 0 := by
  simp [quadraticEquation]
  ring

/-- The second equation excludes the weighted projective vertex. -/
theorem quarticEquation_vertex_excluded {w : K}
    (h : MvPolynomial.eval ![0,0,0,w] (quarticEquation (R := K)) = 0) : w = 0 := by
  have hpow : w^2 = 0 := by simpa [quarticEquation, pencilQuartic] using h
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hpow

/-- The remaining derivatives also agree with the direct characteristic-101 certificates. -/
theorem pencilQuartic_mod101_pderivX (x y w : ZMod 101) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (0 : Fin 4) (pencilQuartic (R := ZMod 101))) =
      Mod101.fX x y := by
  simp [pencilQuartic, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Mod101.fX]
  ring_nf <;> norm_num

theorem pencilQuartic_mod101_pderivY (x y w : ZMod 101) :
    MvPolynomial.eval ![x,y,1,w]
      (MvPolynomial.pderiv (1 : Fin 4) (pencilQuartic (R := ZMod 101))) =
      Mod101.fY x y := by
  simp [pencilQuartic, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Mod101.fY]
  ring_nf <;> norm_num

end ArithCoh.Parshin.PrymDoubleConic
