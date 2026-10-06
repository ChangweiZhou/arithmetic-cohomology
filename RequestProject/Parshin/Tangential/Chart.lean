module
public import RequestProject.Parshin.Transition
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Tangential
variable {R : Type*} [CommRing R]

def H (b : Fin 5 → R) (x y z : R) : R := x^4+z^4+b 0*x^3*z+b 1*x^2*y*z+b 2*x^2*z^2+b 3*x*y*z^2+b 4*x*z^3

theorem branch_restriction (b : Fin 5 → R) (u v : R) :
    H b (u^2) (u*v) (v^2) = u^8+v^8+b 0*u^6*v^2+b 1*u^5*v^3+b 2*u^4*v^4+b 3*u^3*v^5+b 4*u^2*v^6 := by unfold H; ring

theorem weighted_elimination (q s h w : R) :
    q^2-s^2*h = (q-s*w)*(q+s*w)+s^2*(w^2-h) := by ring

/-- Binary basis order: U⁸,U⁷V,UV⁷,V⁸,U⁶V²,U⁵V³,U⁴V⁴,U³V⁵,U²V⁶.
The first four columns are the GL₂ orbit; the last five are the parameters. -/
def tangentMatrix : Matrix (Fin 9) (Fin 9) ℚ := Matrix.diagonal ![8,8,8,8,1,1,1,1,1]

theorem tangent_det : tangentMatrix.det = 8^4 := by
  rw [tangentMatrix,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem tangent_injective : Function.Injective (tangentMatrix.mulVec) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det tangentMatrix).mpr
  rw [tangent_det]
  norm_num

def restrict4 (h : Fin 15 → R) : Fin 9 → R :=
  ![h 14,h 13,h 11+h 12,h 8+h 10,h 4+h 7+h 9,h 3+h 6,h 2+h 5,h 1,h 0]
def lift8 (b : Fin 9 → R) : Fin 15 → R :=
  ![b 8,b 7,0,0,0,b 6,b 5,0,0,b 4,b 3,0,b 2,b 1,b 0]
def conicMultiple (k : Fin 6 → R) : Fin 15 → R :=
  ![0,0,-k 5,-k 4,-k 3,k 5,k 4,k 3-k 2,-k 1,k 2,k 1,-k 0,k 0,0,0]
def remainder4 (h : Fin 15 → R) : Fin 6 → R :=
  ![-h 11,-h 8,-h 7-h 4,-h 4,-h 3,-h 2]

theorem restriction_surjective : Function.Surjective (restrict4 (R := R)) := by
  intro b; refine ⟨lift8 b,?_⟩
  ext i; fin_cases i <;> simp [restrict4,lift8,Matrix.cons_val_two]

theorem restriction_kernel (k : Fin 6 → R) : restrict4 (conicMultiple k) = 0 := by
  ext i; fin_cases i <;> simp [restrict4,conicMultiple,Matrix.cons_val_two] <;> ring

theorem conic_multiple_injective : Function.Injective (conicMultiple (R := R)) := by
  intro k l h
  have hk (i : Fin 15) := congrFun h i
  have h0 : k 0 = l 0 := by simpa [conicMultiple,Matrix.cons_val_two] using hk 12
  have h1 : k 1 = l 1 := by simpa [conicMultiple,Matrix.cons_val_two] using hk 10
  have h2 : k 2 = l 2 := by simpa [conicMultiple,Matrix.cons_val_two] using hk 9
  have h3 : k 3 = l 3 := by simpa [conicMultiple,Matrix.cons_val_two] using hk 4
  have h4 : k 4 = l 4 := by simpa [conicMultiple,Matrix.cons_val_two] using hk 6
  have h5 : k 5 = l 5 := by simpa [conicMultiple,Matrix.cons_val_two] using hk 5
  ext i; fin_cases i <;> assumption

theorem lift_decomposition (h : Fin 15 → R) : h = lift8 (restrict4 h)+conicMultiple (remainder4 h) := by
  ext i; fin_cases i <;> simp [restrict4,lift8,conicMultiple,remainder4,Matrix.cons_val_two] <;> ring

theorem kernel_exact {h : Fin 15 → R} : restrict4 h = 0 ↔ ∃ k, h = conicMultiple k := by
  constructor
  · intro hh; refine ⟨remainder4 h,?_⟩
    have hz : lift8 (0:Fin 9 → R) = 0 := by ext i; fin_cases i <;> simp [lift8,Matrix.cons_val_two]
    calc h = lift8 (restrict4 h)+conicMultiple (remainder4 h) := lift_decomposition h
         _ = conicMultiple (remainder4 h) := by rw [hh,hz,zero_add]
  · rintro ⟨k,rfl⟩; exact restriction_kernel k

/-- Derive descent from lift invariance and the explicit exact sequence. -/
theorem leading_descent {K : Type*} {leading : (Fin 15 → R) → K}
    (hinvariant : ∀ h k, leading (h+conicMultiple k) = leading h) :
    ∃ descended : (Fin 9 → R) → K, ∀ h, leading h = descended (restrict4 h) := by
  refine ⟨fun b => leading (lift8 b),?_⟩
  intro h
  calc leading h = leading (lift8 (restrict4 h)+conicMultiple (remainder4 h)) := congrArg leading (lift_decomposition h)
       _ = leading (lift8 (restrict4 h)) := hinvariant _ _

def ternary (h : Fin 15 → R) (x y z : R) : R :=
  h 0*z^4+h 1*y*z^3+h 2*y^2*z^2+h 3*y^3*z+h 4*y^4+h 5*x*z^3+h 6*x*y*z^2+h 7*x*y^2*z+h 8*x*y^3+
  h 9*x^2*z^2+h 10*x^2*y*z+h 11*x^2*y^2+h 12*x^3*z+h 13*x^3*y+h 14*x^4

def binary (b : Fin 9 → R) (u v : R) : R :=
  b 0*u^8+b 1*u^7*v+b 2*u^6*v^2+b 3*u^5*v^3+b 4*u^4*v^4+b 5*u^3*v^5+b 6*u^2*v^6+b 7*u*v^7+b 8*v^8

theorem restriction_actual (h : Fin 15 → R) (u v : R) :
    ternary h (u^2) (u*v) (v^2) = binary (restrict4 h) u v := by
  simp [ternary,binary,restrict4,Matrix.cons_val_two]; ring

theorem kernel_actual (k : Fin 6 → R) (x y z : R) :
    ternary (conicMultiple k) x y z = (x*z-y^2)*(k 0*x^2+k 1*x*y+k 2*x*z+k 3*y^2+k 4*y*z+k 5*z^2) := by
  simp [ternary,conicMultiple,Matrix.cons_val_two]; ring

/-- Tangential coefficients enter through H_y only; the same residue
comparison therefore works for every quartic in the full chart. -/
theorem residue_transition (s y w q Hy : R) (hq : q = s*w) :
    -4*y*q-s^2*Hy = s*(-4*y*w-s*Hy) := by rw [hq]; ring

theorem residue_jacobian (s y w Hy : R) :
    Matrix.det (!![-2*y,-s; -Hy,2*w] : Matrix (Fin 2) (Fin 2) R) = -4*y*w-s*Hy := by
  rw [Matrix.det_fin_two]; simp; ring

theorem stable_frame_det (s : R) :
    (Matrix.diagonal (![s,s,s] : Fin 3 → R)).det = s^3 := by
  rw [Matrix.det_diagonal]; simp [Fin.prod_univ_succ]; ring


/-- Actual infinitesimal GL₂ action on U⁸+V⁸. These are the first four
columns used in the reordered binary tangent basis. -/
def centralBinary : MvPolynomial (Fin 2) R := MvPolynomial.X 0^8+MvPolynomial.X 1^8

theorem orbit_directions :
    (MvPolynomial.X 0*MvPolynomial.pderiv 0 (centralBinary (R := R)),
     MvPolynomial.X 1*MvPolynomial.pderiv 0 (centralBinary (R := R)),
     MvPolynomial.X 0*MvPolynomial.pderiv 1 (centralBinary (R := R)),
     MvPolynomial.X 1*MvPolynomial.pderiv 1 (centralBinary (R := R))) =
    (8*MvPolynomial.X 0^8,8*MvPolynomial.X 0^7*MvPolynomial.X 1,
     8*MvPolynomial.X 0*MvPolynomial.X 1^7,8*MvPolynomial.X 1^8) := by
  simp [centralBinary,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X,Pi.single_apply,Fin.ext_iff]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end ArithCoh.Parshin.Tangential
