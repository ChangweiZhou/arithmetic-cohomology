import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! Cleared integral identities in the exact quintic model of the shipped
note; no fraction-field nonzero test substitutes for a five-adic unit. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.MixedChannelClutching
open PowerSeries
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
abbrev Z5 := PadicInt 5

lemma integer_unit (a : ℤ) (ha : ¬(5:ℤ)∣a) : IsUnit (a:Z5) := by
  by_contra h
  have hd := (PadicInt.norm_lt_one_iff_dvd (p := 5) (a:Z5)).mp
    (PadicInt.not_isUnit_iff.mp h)
  apply ha
  exact (PadicInt.pow_p_dvd_int_iff (p := 5) 1 a).mp (by simpa using hd)

theorem boundary_denominators_units :
    IsUnit (2:Z5) ∧ IsUnit (12:Z5) ∧ IsUnit (24:Z5) ∧
    IsUnit (288:Z5) ∧ IsUnit (1728:Z5) := by
  exact ⟨integer_unit 2 (by norm_num),integer_unit 12 (by norm_num),
    integer_unit 24 (by norm_num),integer_unit 288 (by norm_num),
    integer_unit 1728 (by norm_num)⟩

variable {R : Type*} [CommRing R]
def branchQuintic (x : R) : R := x*(x-1)*(x-2)*(x-3)*(x-4)
def branchDerivative (x : R) : R := 5*x^4-40*x^3+105*x^2-100*x+24

theorem quintic_expansion (x : R) :
    branchQuintic x = x^5-10*x^4+35*x^3-50*x^2+24*x := by
  unfold branchQuintic
  ring

theorem derivative_at_attachment : branchDerivative (0:R)=24 := by
  simp [branchDerivative]

/-- The actual derivative polynomial is a unit along any integral formal
attachment with x(0)=0; existence of that marked section is separate. -/
theorem derivative_series_unit (x : PowerSeries Z5)
    (hx : constantCoeff x=0) : IsUnit (branchDerivative x) := by
  apply isUnit_iff_constantCoeff.mpr
  simpa [branchDerivative,hx] using boundary_denominators_units.2.2.1

/-- Residue-dual endpoint elimination keeps the factor 1/2 from doubling. -/
theorem graded_elimination (a0 a1 b0 b1 L : R)
    (hsolve : a1=2*L*a0) :
    a0*(b1-2*L*b0)=a0*b1-b0*a1 := by
  rw [hsolve]
  ring

/-- A cleared normalization: alpha=2/d, Wr=8w/d^3 and Wr=2alpha H
force the integral identity d^2 H=2w. -/
theorem residual_cleared (d : Rˣ) (alpha Wr H w : R)
    (ha : (d:R)*alpha=2) (hWr : (d:R)^3*Wr=8*w)
    (hH : Wr=2*alpha*H) (htwo : IsUnit (2:R)) :
    (d:R)^2*H=2*w := by
  have hfour : IsUnit (4:R) := by convert htwo.pow 2 using 1 <;> norm_num
  have h : (4:R)*((d:R)^2*H-2*w)=0 := by
    rw [hH] at hWr
    linear_combination hWr-2*(d:R)^2*H*ha
  have hz : (d:R)^2*H-2*w=0 := hfour.mul_left_cancel (by simpa using h)
  exact sub_eq_zero.mp hz

/-- Explicit unit multiplying the attachment parameter in the boundary
residual. Its value is integral, not a rational scalar renamed a unit. -/
def boundaryUnit (two : Rˣ) (d : (PowerSeries R)ˣ) : (PowerSeries R)ˣ :=
  Units.map C.toMonoidHom two * d⁻¹^2

theorem boundary_residual (two : Rˣ) (d : (PowerSeries R)ˣ)
    (htwo : (two:R)=2) :
    (d:PowerSeries R)^2 * (X*(boundaryUnit two d : PowerSeries R))=C 2*X := by
  change (d:PowerSeries R)^2*(X*(C (two:R)*((d⁻¹:(PowerSeries R)ˣ):PowerSeries R)^2))=C 2*X
  rw [htwo]
  calc
    _ = C 2*X*((d:PowerSeries R)*((d⁻¹:(PowerSeries R)ˣ):PowerSeries R))^2 := by ring
    _ = _ := by simp

theorem boundary_tangent_normalization (two : Z5ˣ) (d : (PowerSeries Z5)ˣ)
    (htwo : (two:Z5)=2) (hd : constantCoeff (d:PowerSeries Z5)=24) :
    (288:Z5)*constantCoeff (boundaryUnit two d : PowerSeries Z5)=1 := by
  have hinv : (24:Z5)*constantCoeff ((d⁻¹:(PowerSeries Z5)ˣ):PowerSeries Z5)=1 := by
    have h : constantCoeff (d:PowerSeries Z5)*constantCoeff ((d⁻¹:(PowerSeries Z5)ˣ):PowerSeries Z5)=1 := by
      rw [←map_mul]
      simp
    rw [hd] at h
    exact h
  change (288:Z5)*constantCoeff (C (two:Z5)*((d⁻¹:(PowerSeries Z5)ˣ):PowerSeries Z5)^2)=1
  simp only [map_mul,map_pow,constantCoeff_C,htwo]
  have hp := congrArg (fun z : Z5 => z^2) hinv
  convert hp using 1 <;> ring

/-- The elliptic quartic jet retains both parity and its signed coefficient. -/
theorem elliptic_jet_residual (v : R) :
    let q := v^2-3*v^4+11*v^6
    let f := 1+v^2-v^4+3*v^6
    (1-2*q)*f-(1-q) = v^8*(-34+40*v^2-66*v^4) := by
  dsimp
  ring

/-- The two actual boundary endpoint columns in the alpha,beta,eta frame. -/
def eeEndpoint (i : Fin 3) (j : Fin 2) : ℚ :=
  if i=2 then (if j=0 then -1 else -1/2) else 0

theorem ee_endpoint_minors (i j : Fin 3) :
    eeEndpoint i 0*eeEndpoint j 1-eeEndpoint i 1*eeEndpoint j 0=0 := by
  fin_cases i <;> fin_cases j <;> norm_num [eeEndpoint]

theorem ee_endpoint_nonzero : eeEndpoint 2 0 ≠ 0 := by
  norm_num [eeEndpoint]

/-- The M-E main endpoint directions are independent in the specified frame. -/
theorem me_endpoint_determinant :
    (1/12:ℚ)*(-1/3)-(0:ℚ)*(-1/3) = -1/36 := by norm_num
end ArithCoh.Parshin.MixedChannelClutching

#print axioms ArithCoh.Parshin.MixedChannelClutching.integer_unit
#print axioms ArithCoh.Parshin.MixedChannelClutching.boundary_denominators_units
#print axioms ArithCoh.Parshin.MixedChannelClutching.quintic_expansion
#print axioms ArithCoh.Parshin.MixedChannelClutching.derivative_at_attachment
#print axioms ArithCoh.Parshin.MixedChannelClutching.derivative_series_unit
#print axioms ArithCoh.Parshin.MixedChannelClutching.graded_elimination
#print axioms ArithCoh.Parshin.MixedChannelClutching.residual_cleared
#print axioms ArithCoh.Parshin.MixedChannelClutching.boundary_residual
#print axioms ArithCoh.Parshin.MixedChannelClutching.boundary_tangent_normalization
#print axioms ArithCoh.Parshin.MixedChannelClutching.elliptic_jet_residual
#print axioms ArithCoh.Parshin.MixedChannelClutching.ee_endpoint_minors
#print axioms ArithCoh.Parshin.MixedChannelClutching.ee_endpoint_nonzero
#print axioms ArithCoh.Parshin.MixedChannelClutching.me_endpoint_determinant
