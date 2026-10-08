import RequestProject.Parshin.PrymDoubleConic.PolynomialCertificates
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# The actual canonical-cover infinity equations and Jacobian certificates

The ramified base change r=u² and rescaling z=uζ are reversible away from
u=0. The rescaled central fibre has a nonzero two-by-two Jacobian minor
at every projective point. These are polynomial and matrix statements;
they do not assert a scheme-theoretic smooth/stable model or identify a
dualizing sheaf, integral Hodge lattice, or metric.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymCanonicalCover

namespace Infinity

open PrymDoubleConic.Certificates

variable {K : Type} [Field K] [CharZero K]

def rawEquations (r x y z : K) : Prop :=
  z^2 = r*q x y ∧ f x y = z^4

def rescaledEquations (u x y z : K) : Prop :=
  z^2 = q x y ∧ f x y = u^4*(q x y)^2

theorem rescaled_to_raw {u x y z : K} (h : rescaledEquations u x y z) :
    rawEquations (u^2) x y (u*z) := by
  rcases h with ⟨hq,hf⟩
  constructor
  · rw [mul_pow,hq]
  · rw [hf,mul_pow,show z^4 = (z^2)^2 by ring,hq]

/-- Cancelling the base-change parameter is legal only on the punctured base. -/
theorem rescaled_iff_raw {u x y z : K} (hu : u ≠ 0) :
    rescaledEquations u x y z ↔ rawEquations (u^2) x y (u*z) := by
  constructor
  · exact rescaled_to_raw
  · rintro ⟨hq,hf⟩
    have hz : z^2 = q x y := by
      rw [mul_pow] at hq
      exact mul_left_cancel₀ (pow_ne_zero 2 hu) hq
    exact ⟨hz,by rw [hf,mul_pow,show z^4 = (z^2)^2 by ring,hz]⟩

theorem raw_iff_divided {u x y z : K} (hu : u ≠ 0) :
    rawEquations (u^2) x y z ↔ rescaledEquations u x y (z/u) := by
  rw [rescaled_iff_raw hu]
  rw [mul_div_cancel₀ z hu]

def centralAffineEquations (x y z : K) : Prop :=
  z^2 = q x y ∧ f x y = 0

@[simp] theorem rescaled_zero (x y z : K) :
    rescaledEquations 0 x y z ↔ centralAffineEquations x y z := by
  simp [rescaledEquations,centralAffineEquations]

def affineMinorXY (x y : K) : K := fY x y + 2*y*fX x y
def affineMinorXZ (x y z : K) : K := 2*z*fX x y
def affineMinorYZ (x y z : K) : K := 2*z*fY x y

theorem branch_value (y : K) : f (y^2) y = octavic y := by
  dsimp [f,octavic]
  ring

theorem branch_gradient (y : K) :
    affineMinorXY (y^2) y = octavicDerivative y := by
  dsimp [affineMinorXY,fX,fY,octavicDerivative]
  ring

/-- The three quantities are minors of the two actual affine equation rows.
At a branch point, the nonzero minor is the existing octavic derivative. -/
theorem centralAffine_nonzero_minor {x y z : K}
    (h : centralAffineEquations x y z) :
    affineMinorXY x y ≠ 0 ∨ affineMinorXZ x y z ≠ 0 ∨ affineMinorYZ x y z ≠ 0 := by
  rcases h with ⟨hq,hf⟩
  by_cases hz : z = 0
  · have hx : x = y^2 := by
      have hx' : q x y = 0 := by simpa [hz] using hq.symm
      have hx'' : x-y^2 = 0 := by simpa [q,sub_eq_add_neg] using hx'
      exact sub_eq_zero.mp hx''
    left
    rw [hx,branch_gradient]
    exact branch_derivative_nonzero (by simpa [hx,branch_value] using hf)
  · rcases affine_f_smooth x y with hnf | hnfx | hnfy
    · exact False.elim (hnf hf)
    · exact Or.inr (Or.inl (mul_ne_zero
        (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hz) hnfx))
    · exact Or.inr (Or.inr (mul_ne_zero
        (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hz) hnfy))

def affineJacobian (x y z : K) : Matrix (Fin 2) (Fin 3) K :=
  ![![1,-2*y,-2*z],![fX x y,fY x y,0]]

def affineColumnPair (k : Fin 3) : Fin 2 → Fin 3 :=
  ![![0,1],![0,2],![1,2]] k

theorem affineJacobian_minor (x y z : K) (k : Fin 3) :
    (affineJacobian x y z |>.submatrix id (affineColumnPair k)).det =
      ![affineMinorXY x y,affineMinorXZ x y z,affineMinorYZ x y z] k := by
  fin_cases k <;> simp [affineJacobian,affineColumnPair,Matrix.det_fin_two,
    affineMinorXY,affineMinorXZ,affineMinorYZ]

theorem centralAffine_rank_two {x y z : K}
    (h : centralAffineEquations x y z) : (affineJacobian x y z).rank = 2 := by
  have hm : ∃ k : Fin 3,
      (affineJacobian x y z |>.submatrix id (affineColumnPair k)).det ≠ 0 := by
    rcases centralAffine_nonzero_minor h with hxy | hxz | hyz
    · exact ⟨0,by simpa [affineJacobian_minor] using hxy⟩
    · exact ⟨1,by simpa [affineJacobian_minor] using hxz⟩
    · exact ⟨2,by simpa [affineJacobian_minor] using hyz⟩
  obtain ⟨k,hk⟩ := hm
  have hl : (2 : ℕ) ≤ (affineJacobian x y z).rank := by
    have hsub := Matrix.rank_submatrix_le (affineColumnPair k) (Equiv.refl (Fin 2))
      (affineJacobian x y z).transpose
    have hr : (affineJacobian x y z |>.submatrix id (affineColumnPair k)).rank = 2 := by
      simpa using Matrix.rank_of_isUnit _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk))
    have he : (affineJacobian x y z).transpose.submatrix
        (affineColumnPair k) (Equiv.refl (Fin 2)) =
        (affineJacobian x y z |>.submatrix id (affineColumnPair k)).transpose := rfl
    rw [he,Matrix.rank_transpose,hr,Matrix.rank_transpose] at hsub
    exact hsub
  exact le_antisymm (by simpa using (affineJacobian x y z).rank_le_card_height) hl

def projectiveQuartic (X Y Z : K) : K :=
  X^4+X^3*Y+2*X*Y*Z^2+Y^4+Y^3*Z+3*Y*Z^3+Z^4

def projectiveFX (X Y Z : K) : K := 4*X^3+3*X^2*Y+2*Y*Z^2
def projectiveFY (X Y Z : K) : K := X^3+2*X*Z^2+4*Y^3+3*Y^2*Z+3*Z^3
def projectiveFZ (X Y Z : K) : K := 4*X*Y*Z+Y^3+9*Y*Z^2+4*Z^3

def centralProjectiveEquations (X Y Z z : K) : Prop :=
  z^2 = X*Z-Y^2 ∧ projectiveQuartic X Y Z = 0

def projectiveMinorXY (X Y Z : K) : K :=
  Z*projectiveFY X Y Z + 2*Y*projectiveFX X Y Z
def projectiveMinorXZ (X Y Z z : K) : K := 2*z*projectiveFX X Y Z
def projectiveMinorYZ (X Y Z z : K) : K := 2*z*projectiveFY X Y Z
def projectiveMinorZz (X Y Z z : K) : K := 2*z*projectiveFZ X Y Z

theorem centralProjective_nonzero_minor {X Y Z z : K}
    (hp : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 ∨ z ≠ 0)
    (h : centralProjectiveEquations X Y Z z) :
    projectiveMinorXY X Y Z ≠ 0 ∨ projectiveMinorXZ X Y Z z ≠ 0 ∨
      projectiveMinorYZ X Y Z z ≠ 0 ∨ projectiveMinorZz X Y Z z ≠ 0 := by
  rcases h with ⟨hq,hf⟩
  by_cases hZ : Z = 0
  · by_cases hY : Y = 0
    · have hz : z = 0 := by
        have hzz : z^2 = 0 := by simpa [hZ,hY] using hq
        exact eq_zero_of_pow_eq_zero hzz
      have hX : X ≠ 0 := by simpa [hZ,hY,hz] using hp
      have hf' : X^4 = 0 := by simpa [projectiveQuartic,hZ,hY] using hf
      exact False.elim ((pow_ne_zero 4 hX) hf')
    · have hz : z ≠ 0 := by
        intro hz
        have hyy : Y^2 = 0 := by simpa [hz,hZ] using hq.symm
        exact (pow_ne_zero 2 hY) hyy
      exact Or.inr (Or.inr (Or.inr (by
        simpa [projectiveMinorZz,projectiveFZ,hZ] using
          mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hz) (pow_ne_zero 3 hY))))
  · have ha : centralAffineEquations (X/Z) (Y/Z) (z/Z) := by
      constructor
      · dsimp [q]
        field_simp [hZ]
        linear_combination hq
      · have hs : projectiveQuartic X Y Z = Z^4*f (X/Z) (Y/Z) := by
          dsimp [projectiveQuartic,f]
          field_simp
        rw [hs] at hf
        exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 4 hZ)
    have hxy : projectiveMinorXY X Y Z = Z^4*affineMinorXY (X/Z) (Y/Z) := by
      dsimp [projectiveMinorXY,projectiveFX,projectiveFY,affineMinorXY,fX,fY]
      field_simp
    have hxz : projectiveMinorXZ X Y Z z = Z^4*affineMinorXZ (X/Z) (Y/Z) (z/Z) := by
      dsimp [projectiveMinorXZ,projectiveFX,affineMinorXZ,fX]
      field_simp
    have hyz : projectiveMinorYZ X Y Z z = Z^4*affineMinorYZ (X/Z) (Y/Z) (z/Z) := by
      dsimp [projectiveMinorYZ,projectiveFY,affineMinorYZ,fY]
      field_simp
    rcases centralAffine_nonzero_minor ha with hxy' | hxz' | hyz'
    · exact Or.inl (by rw [hxy]; exact mul_ne_zero (pow_ne_zero 4 hZ) hxy')
    · exact Or.inr (Or.inl (by rw [hxz]; exact mul_ne_zero (pow_ne_zero 4 hZ) hxz'))
    · exact Or.inr (Or.inr (Or.inl (by rw [hyz]; exact mul_ne_zero (pow_ne_zero 4 hZ) hyz')))

def projectiveJacobian (X Y Z z : K) : Matrix (Fin 2) (Fin 4) K :=
  ![![Z,-2*Y,X,-2*z],![projectiveFX X Y Z,projectiveFY X Y Z,projectiveFZ X Y Z,0]]

def projectiveColumnPair (k : Fin 4) : Fin 2 → Fin 4 :=
  ![![0,1],![0,3],![1,3],![2,3]] k

theorem projectiveJacobian_minor (X Y Z z : K) (k : Fin 4) :
    (projectiveJacobian X Y Z z |>.submatrix id (projectiveColumnPair k)).det =
      ![projectiveMinorXY X Y Z,projectiveMinorXZ X Y Z z,
        projectiveMinorYZ X Y Z z,projectiveMinorZz X Y Z z] k := by
  fin_cases k <;> simp [projectiveJacobian,projectiveColumnPair,Matrix.det_fin_two,
    projectiveMinorXY,projectiveMinorXZ,projectiveMinorYZ,projectiveMinorZz]

theorem centralProjective_rank_two {X Y Z z : K}
    (hp : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 ∨ z ≠ 0)
    (h : centralProjectiveEquations X Y Z z) :
    (projectiveJacobian X Y Z z).rank = 2 := by
  have hm : ∃ k : Fin 4,
      (projectiveJacobian X Y Z z |>.submatrix id (projectiveColumnPair k)).det ≠ 0 := by
    rcases centralProjective_nonzero_minor hp h with hxy | hxz | hyz | hzz
    · exact ⟨0,by simpa [projectiveJacobian_minor] using hxy⟩
    · exact ⟨1,by simpa [projectiveJacobian_minor] using hxz⟩
    · exact ⟨2,by simpa [projectiveJacobian_minor] using hyz⟩
    · exact ⟨3,by simpa [projectiveJacobian_minor] using hzz⟩
  obtain ⟨k,hk⟩ := hm
  have hl : (2 : ℕ) ≤ (projectiveJacobian X Y Z z).rank := by
    have hsub := Matrix.rank_submatrix_le (projectiveColumnPair k) (Equiv.refl (Fin 2))
      (projectiveJacobian X Y Z z).transpose
    have hr : (projectiveJacobian X Y Z z |>.submatrix id (projectiveColumnPair k)).rank = 2 := by
      simpa using Matrix.rank_of_isUnit _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk))
    have he : (projectiveJacobian X Y Z z).transpose.submatrix
        (projectiveColumnPair k) (Equiv.refl (Fin 2)) =
        (projectiveJacobian X Y Z z |>.submatrix id (projectiveColumnPair k)).transpose := rfl
    rw [he,Matrix.rank_transpose,hr,Matrix.rank_transpose] at hsub
    exact hsub
  exact le_antisymm (by simpa using (projectiveJacobian X Y Z z).rank_le_card_height) hl

end Infinity

end ArithCoh.Parshin.PrymCanonicalCover
