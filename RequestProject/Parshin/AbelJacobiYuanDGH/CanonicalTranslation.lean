module
public import RequestProject.Parshin.AbelJacobiYuanDGH.AbelPullback
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

theorem canonical_pullback (g : ℚ) (W baseN A : B)
    (hA : A = (2*g-2)^2 • W+(2*(2*g-2)) • W-baseN) :
    A = (4*g*(g-1)) • W-baseN := by rw [hA]; module

/-- Specialization of the proved relative Abel--Jacobi square with alpha=omega. -/
theorem canonical_square (g : ℚ) (N square : B)
    (h : square = (2*g-2)^4 • N+(4*(2*g-2)^3) • N-
      (4*(g-1)*(2*g-2)^2) • N) :
    square = (16*g*(g-1)^3) • N := by rw [h]; module

/-- Universal translations: use the proved mismatch decomposition and the
canonical [-(2g-2)]^*Theta=(2g-2)^2 Theta law, then cancel g-1. -/
theorem universal_translation_square (g : ℚ) (hg : g ≠ 1)
    (N Theta square : B)
    (h : (g-1) • square = (g*(2*g-2)^4) • N+
      (2*g-2)^2 • ((2*g-2)^2 • Theta)) :
    square = (16*(g-1)^3) • Theta+(16*g*(g-1)^3) • N := by
  apply smul_right_injective (M := B) (sub_ne_zero.mpr hg)
  dsimp only
  rw [h]
  module

theorem genus_three_coefficients :
    4*(3:ℚ)*(3-1) = 24 ∧ 16*3*(3-1)^3 = 384 ∧
    16*(3-1)^3 = 128 ∧ 2*3*(2*3-2)^2 = 96 ∧ 6*4^2 = 96 := by norm_num

theorem canonical_genus_three (W N A square : B)
    (hA : A = (2*(3:ℚ)-2)^2 • W+(2*(2*(3:ℚ)-2)) • W-N)
    (hSquare : square = (2*(3:ℚ)-2)^4 • N+(4*(2*(3:ℚ)-2)^3) • N-
      (4*((3:ℚ)-1)*(2*3-2)^2) • N) :
    A = (24:ℚ) • W-N ∧ square = (384:ℚ) • N := by
  constructor
  · have h := canonical_pullback 3 W N A hA
    norm_num at h
    exact h
  · have h := canonical_square 3 N square hSquare
    norm_num at h
    exact h

theorem translation_genus_three (N Theta square : B)
    (h : (2:ℚ) • square = (768:ℚ) • N+(256:ℚ) • Theta) :
    square = (128:ℚ) • Theta+(384:ℚ) • N := by
  have hh := universal_translation_square 3 (by norm_num) N Theta square (by norm_num [smul_smul]; exact h)
  norm_num at hh
  exact hh

end ArithCoh.Parshin.AbelJacobiYuanDGH
