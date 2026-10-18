import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.TorsionChannelsCusp.Stress
open Polynomial

def U : ℚ[X] := 110592*X^4-1
def V : ℚ[X] := 5283615080448*X^12-859963392*X^8+48816*X^4-1
def z : ℚ[X] := 110592*X^4

theorem sharp_factorization :
    (432*(5*X-110592*X^5)^4-1 : ℚ[X]) = U^2*V := by
  unfold U V
  ring

theorem U_separable : U.Separable := by
  have h : -4*U+X*U.derivative=4 := by
    norm_num [U, derivative_pow, derivative_mul, C_ofNat]
    ring
  refine ⟨-4*C (1/4), X*C (1/4), ?_⟩
  calc
    _ = C (1/4)*(-4*U+X*U.derivative) := by ring
    _ = C (1/4)*4 := by rw [h]
    _ = 1 := by change C (1/4)*C 4=1; rw [←C_mul]; norm_num

theorem V_separable : V.Separable := by
  have h : (-12*z^2-20)*V+X*(z^2-6*z+5)*V.derivative=20 := by
    norm_num [V, z, derivative_pow, derivative_mul, C_ofNat]
    ring
  refine ⟨(-12*z^2-20)*C (1/20), X*(z^2-6*z+5)*C (1/20), ?_⟩
  calc
    _ = C (1/20)*((-12*z^2-20)*V+X*(z^2-6*z+5)*V.derivative) := by ring
    _ = C (1/20)*20 := by rw [h]
    _ = 1 := by change C (1/20)*C 20=1; rw [←C_mul]; norm_num

theorem sharp_factors_coprime : IsCoprime U V := by
  have h : (z^2-17*z+96)*U-256*V=160 := by unfold U V z; ring
  refine ⟨(z^2-17*z+96)*C (1/160), -256*C (1/160), ?_⟩
  calc
    _ = C (1/160)*((z^2-17*z+96)*U-256*V) := by ring
    _ = C (1/160)*160 := by rw [h]
    _ = 1 := by change C (1/160)*C 160=1; rw [←C_mul]; norm_num

theorem sharp_factor_degrees : U.natDegree = 4 ∧ V.natDegree = 12 := by
  constructor
  · unfold U; compute_degree!
  · unfold V; compute_degree!

/-- Over every algebraically closed extension the two disjoint simple-root
factors have four and twelve roots. Together with the proved factorization,
these certify the double/simple profile rather than assuming it. -/
theorem sharp_root_counts {K : Type*} [Field K] [IsAlgClosed K] [Algebra ℚ K] :
    Fintype.card (U.rootSet K) = 4 ∧ Fintype.card (V.rootSet K) = 12 := by
  constructor
  · rw [Polynomial.card_rootSet_eq_natDegree U_separable (IsAlgClosed.splits _)]
    exact sharp_factor_degrees.1
  · rw [Polynomial.card_rootSet_eq_natDegree V_separable (IsAlgClosed.splits _)]
    exact sharp_factor_degrees.2

theorem sharp_weight_and_threshold :
    (4*(1-(Nat.gcd 6 2:ℚ)/6)+12*(1-(Nat.gcd 6 1:ℚ)/6))/20 = 19/30 ∧
    (19:ℚ)/30 = 7/12+1/20 ∧ (1:ℚ)/9 < 19/30 := by norm_num

/-- Algebraic coefficient functions on the smooth implicit chart F(x)=u².
The geometric identification of relative Jacobian incidence is separate. -/
def fp (x : ℚ) : ℚ := 5*x^4-40*x^3+105*x^2-100*x+24
def rho (u x : ℚ) : ℚ := -2*u/(fp x*(x-1)*(x-2))
def wr (u x : ℚ) : ℚ := 8*u/(fp x)^3
def comparisonUnit (x : ℚ) : ℚ := -(fp x)^2/(4*(x-1)*(x-2))

theorem exact_channel_comparison (u x : ℚ) (hf : fp x ≠ 0)
    (h1 : x-1 ≠ 0) (h2 : x-2 ≠ 0) :
    wr u x * comparisonUnit x = rho u x := by
  unfold wr comparisonUnit rho
  field_simp
  <;> ring

theorem boundary_unit : comparisonUnit 0 = -72 := by norm_num [comparisonUnit, fp]

theorem channel_zero_equivalences (u x : ℚ) (hf : fp x ≠ 0)
    (h1 : x-1 ≠ 0) (h2 : x-2 ≠ 0) :
    (rho u x = 0 ↔ u=0) ∧ (wr u x = 0 ↔ u=0) := by
  simp [rho, wr, hf, h1, h2]

/-- Exact wedge after eliminating the common endpoint direction. -/
theorem endpoint_projection {R : Type*} [CommRing R]
    (s a b da db : R) : a*(s^2*db)-b*(s^2*da)=s^2*(a*db-b*da) := by ring

def rawMM {k : Type*} [Field k] (n m : ℕ) : PowerSeries k :=
  PowerSeries.X^n*PowerSeries.X^m
def rawEE {k : Type*} [Field k] (n m : ℕ) : PowerSeries k :=
  (PowerSeries.X^n)^2*PowerSeries.X^m

theorem raw_orders {k : Type*} [Field k] (n m : ℕ)
    (a b : (PowerSeries k)ˣ) :
    ((a:PowerSeries k)*rawMM n m).order = ↑(n+m) ∧
    ((b:PowerSeries k)*rawEE n m).order = ↑(2*n+m) := by
  constructor
  · rw [PowerSeries.order_mul, PowerSeries.order_zero_of_unit a.isUnit]
    simp [rawMM, PowerSeries.order_mul, PowerSeries.order_X_pow]
  · rw [PowerSeries.order_mul, PowerSeries.order_zero_of_unit b.isUnit]
    simp [rawEE, PowerSeries.order_mul, PowerSeries.order_X_pow, ← pow_mul]
    norm_cast
    omega

/-- Stripping the displayed vertical factor leaves arbitrary primitive depth.
This is not a saturated relative-Jacobian incidence theorem. -/
theorem primitive_orders {k : Type*} [Field k] (m : ℕ)
    (a b : (PowerSeries k)ˣ) :
    ((a:PowerSeries k)*PowerSeries.X^m).order= (m:ℕ∞) ∧
    ((b:PowerSeries k)*PowerSeries.X^m).order= (m:ℕ∞) := by
  constructor <;> rw [PowerSeries.order_mul]
  · rw [PowerSeries.order_zero_of_unit a.isUnit, PowerSeries.order_X_pow, zero_add]
  · rw [PowerSeries.order_zero_of_unit b.isUnit, PowerSeries.order_X_pow, zero_add]

theorem no_depth_bound {k : Type*} [Field k] (B n : ℕ)
    (a b : (PowerSeries k)ˣ) :
    ∃ m : ℕ, B<m ∧
      ((a:PowerSeries k)*rawMM n m).order=↑(n+m) ∧
      ((b:PowerSeries k)*rawEE n m).order=↑(2*n+m) := by
  exact ⟨B+1, by omega, (raw_orders n (B+1) a b).1, (raw_orders n (B+1) a b).2⟩

/-- An explicit intrinsic-lift ambiguity survives the known boundary jet. -/
theorem shifted_incidence_arc {k : Type*} [Field k] (n N : ℕ) :
    ((PowerSeries.X^n)^2 *
      ((PowerSeries.X^n+PowerSeries.X^N)-PowerSeries.X^n):PowerSeries k).order =
      (2*n+N:ℕ) := by
  have h : ((PowerSeries.X^n)^2 *
      ((PowerSeries.X^n+PowerSeries.X^N)-PowerSeries.X^n):PowerSeries k) =
      PowerSeries.X^(2*n+N) := by
    rw [add_sub_cancel_left, ← pow_mul, ← pow_add, Nat.mul_comm n 2]
  rw [h, PowerSeries.order_X_pow]

/-- Arithmetic consequence only: this does not construct the node's Weil
class group or prove the geometric Cartier criterion. -/
theorem possible_two_twister_thickness (n : ℕ) (hn : 0<n) :
    n ∣ 2 ↔ n=1 ∨ n=2 := Nat.dvd_prime Nat.prime_two

/-- Exact elliptic identity, stronger than a finite even-jet regression. -/
theorem elliptic_relation (v t : ℚ) (h : t=v^2*(1-t)*(1-2*t))
    (hd : 1-2*t ≠ 0) : (1-t)/(1-2*t)-1=v^2*(1-t) := by
  rw [div_sub_one hd]
  apply (div_eq_iff hd).mpr
  nlinarith [h]

/-- F'(x) never vanishes modulo five, at any residue of x. -/
theorem fp_prime_to_five (x : ℤ) :
    ¬(5:ℤ) ∣ 5*x^4-40*x^3+105*x^2-100*x+24 := by
  norm_num [Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.sub_emod, Int.mul_emod]

/-- The explicit polynomial remainder underlying each finite Hensel lift. -/
theorem hensel_taylor {R : Type*} [CommRing R] (x h : R) :
    (x+h)*(x+h-1)*(x+h-2)*(x+h-3)*(x+h-4) =
    x*(x-1)*(x-2)*(x-3)*(x-4)+h*(5*x^4-40*x^3+105*x^2-100*x+24)+
    h^2*(10*x^3-60*x^2+105*x-50+h*(10*x^2-40*x+35)+h^2*(5*x-10)+h^3) := by
  ring

/-- Coprimality rules out overlapping zeros in every extension. -/
theorem sharp_roots_disjoint {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    aeval x U ≠ 0 ∨ aeval x V ≠ 0 :=
  Polynomial.aeval_ne_zero_of_isCoprime sharp_factors_coprime x

/-- A square of a separable factor times a coprime separable factor has
exact multiplicities two and one at their respective zeros. -/
theorem double_simple_multiplicities {K : Type*} [Field K] (p q : K[X])
    (hp : p.Separable) (hq : q.Separable) (hc : IsCoprime p q) (x : K) :
    (p.IsRoot x → (p^2*q).rootMultiplicity x=2) ∧
    (q.IsRoot x → (p^2*q).rootMultiplicity x=1) := by
  have hn : p^2*q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero
  have hpq : p*p ≠ 0 := mul_ne_zero hp.ne_zero hp.ne_zero
  have hd : p.eval x ≠ 0 ∨ q.eval x ≠ 0 := by
    rcases hc with ⟨a,b,h⟩
    by_contra! hh
    have he := congrArg (Polynomial.eval x) h
    simp [hh.1, hh.2] at he
  have hmult : (p^2*q).rootMultiplicity x =
      2*p.rootMultiplicity x+q.rootMultiplicity x := by
    rw [pow_two, rootMultiplicity_mul (by simpa [pow_two] using hn),
      rootMultiplicity_mul hpq]
    omega
  rw [hmult]
  constructor
  · intro hx
    have hp1 := (rootMultiplicity_pos hp.ne_zero).mpr hx
    have hp2 := rootMultiplicity_le_one_of_separable hp x
    have hq0 := rootMultiplicity_eq_zero (show ¬q.IsRoot x from
      hd.resolve_left (by simpa [Polynomial.IsRoot] using hx))
    omega
  · intro hx
    have hq1 := (rootMultiplicity_pos hq.ne_zero).mpr hx
    have hq2 := rootMultiplicity_le_one_of_separable hq x
    have hp0 := rootMultiplicity_eq_zero (show ¬p.IsRoot x from
      hd.resolve_right (by simpa [Polynomial.IsRoot] using hx))
    omega

/-- Exact multiplicity-profile replay. The corresponding map/factorization
checks are recorded in results.json; only the sharp map's factors are proved
separable and coprime above. No unproved geometric profile is assumed here. -/
def profiles : List (ℕ × Bool × List (ℕ × ℕ)) :=
  [
    (1, true, [(4, 1)]),
    (1, true, [(4, 1)]),
    (1, false, [(4, 1)]),
    (1, false, [(4, 1)]),
    (2, true, [(8, 1)]),
    (2, true, [(8, 1)]),
    (2, false, [(8, 1)]),
    (2, false, [(8, 1)]),
    (3, true, [(12, 1)]),
    (3, true, [(12, 1)]),
    (3, false, [(12, 1)]),
    (3, false, [(12, 1)]),
    (4, true, [(16, 1)]),
    (4, true, [(16, 1)]),
    (4, false, [(16, 1)]),
    (4, false, [(16, 1)]),
    (5, true, [(20, 1)]),
    (5, true, [(20, 1)]),
    (5, false, [(20, 1)]),
    (5, false, [(20, 1)]),
    (6, true, [(24, 1)]),
    (6, true, [(24, 1)]),
    (6, false, [(24, 1)]),
    (6, false, [(24, 1)]),
    (7, true, [(28, 1)]),
    (7, true, [(28, 1)]),
    (7, false, [(28, 1)]),
    (7, false, [(28, 1)]),
    (8, true, [(32, 1)]),
    (8, true, [(32, 1)]),
    (8, false, [(32, 1)]),
    (8, false, [(32, 1)]),
    (5, true, [(4, 2), (12, 1)])
  ]

def profilePass (r : ℕ × Bool × List (ℕ × ℕ)) : Bool :=
  let d := r.1
  let p := r.2.2
  let total := (p.map fun z => z.1*z.2).sum
  let ram := (p.map fun z => z.1*(z.2-1)).sum
  let weighted := (p.map fun z => z.1*(6-Nat.gcd 6 z.2)).sum
  decide (0<d ∧ total=4*d ∧
    ram ≤ (if r.2.1 then d-1 else 2*d-2) ∧
    (if r.2.1 then 14*d+6 else 8*d+12) ≤ weighted ∧ 24*d<9*weighted)

theorem stress_profiles_checked : profiles.length=33 ∧ profiles.all profilePass=true := by
  decide

end ArithCoh.Parshin.TorsionChannelsCusp.Stress

-- Recursive axiom reports for every theorem in this producer.
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.sharp_factorization
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.U_separable
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.V_separable
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.sharp_factors_coprime
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.sharp_factor_degrees
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.sharp_root_counts
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.sharp_weight_and_threshold
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.exact_channel_comparison
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.boundary_unit
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.channel_zero_equivalences
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.endpoint_projection
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.raw_orders
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.primitive_orders
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.no_depth_bound
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.shifted_incidence_arc
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.possible_two_twister_thickness
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.elliptic_relation
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.fp_prime_to_five
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.hensel_taylor
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.sharp_roots_disjoint
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.stress_profiles_checked

#print axioms ArithCoh.Parshin.TorsionChannelsCusp.Stress.double_simple_multiplicities
