import RequestProject.Parshin.PicardXLB.ChartRings
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB
open Polynomial

lemma integral_cube_root {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) (u : S) (hu : u^3=algebraMap R S r) : IsIntegral R u := by
  refine ⟨X^3-C r,?_,?_⟩
  · monicity!
  · simp [hu]

lemma integral_unit_scaled_cube_root {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (A : Rˣ) (z : R) (u : S)
    (hu : algebraMap R S (A:R)*u^3=algebraMap R S z) : IsIntegral R u := by
  apply integral_cube_root ((↑(A⁻¹):R)*z) u
  have hunit : algebraMap R S (↑(A⁻¹):R)*algebraMap R S (A:R)=1 := by
    rw [←map_mul];simp
  calc
    u^3=(algebraMap R S (↑(A⁻¹):R)*algebraMap R S (A:R))*u^3 := by rw [hunit,one_mul]
    _=algebraMap R S (↑(A⁻¹):R)*(algebraMap R S (A:R)*u^3) := by ring
    _=algebraMap R S ((↑(A⁻¹):R)*z) := by rw [hu,map_mul]

variable (R : Type*) [CommRing R]

def coverCoordinate (i : Fin 4) : CoverRing R :=
  Ideal.Quotient.mk (coverIdeal R) (MvPolynomial.X i)

/-- V is integral over the actual source cover ring: its cube is q(1-q^2).
This does not alone prove that the entire chart is the normalization. -/
theorem chart_v_integral :
    letI : Algebra (CoverRing R) (ChartRing R) := (coverToChart R).toAlgebra
    IsIntegral (CoverRing R) (chartCoordinate R 1) := by
  letI : Algebra (CoverRing R) (ChartRing R) := (coverToChart R).toAlgebra
  apply integral_cube_root
    (coverCoordinate R 2*(1-coverCoordinate R 2^2)) (chartCoordinate R 1)
  change chartCoordinate R 1^3=coverToChart R
    (coverCoordinate R 2*(1-coverCoordinate R 2^2))
  simp only [map_mul,map_sub,map_one,map_pow,coverCoordinate,coverToChart_coordinate]
  exact chart_branch R

/-- U is integral whenever 1-q^2 is a unit in the source ring. This is the
precise localization needed in the paper's finite-chart argument. -/
theorem chart_u_integral (A : (CoverRing R)ˣ)
    (hA : (A:CoverRing R)=1-coverCoordinate R 2^2) :
    letI : Algebra (CoverRing R) (ChartRing R) := (coverToChart R).toAlgebra
    IsIntegral (CoverRing R) (chartCoordinate R 0) := by
  letI : Algebra (CoverRing R) (ChartRing R) := (coverToChart R).toAlgebra
  apply integral_unit_scaled_cube_root A (coverCoordinate R 0) (chartCoordinate R 0)
  change coverToChart R (A:CoverRing R)*chartCoordinate R 0^3=
    coverToChart R (coverCoordinate R 0)
  simp only [hA,map_sub,map_one,map_pow,coverCoordinate,coverToChart_coordinate]
  rfl

end ArithCoh.Parshin.PicardXLB
