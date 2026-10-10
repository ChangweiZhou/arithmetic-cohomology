import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriWronskianBoundary
variable {R : Type*} [CommRing R]

/-- Numerator jets of quadratic forms with poles of order at most two.
The two coordinates are the double-pole and simple-pole coefficients. -/
def principalPart : PowerSeries R →ₗ[R] (Fin 2 → R) where
  toFun p := ![PowerSeries.coeff 0 p, PowerSeries.coeff 1 p]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

lemma principalPart_surjective : Function.Surjective (principalPart (R:=R)) := by
  intro v
  refine ⟨PowerSeries.mk (fun n => if n=0 then v 0 else if n=1 then v 1 else 0), ?_⟩
  ext i
  fin_cases i <;> simp [principalPart]

/-- The kernel is exactly the holomorphic numerators, not a postulated quotient. -/
theorem principalPart_kernel (p : PowerSeries R) :
    p ∈ LinearMap.ker principalPart ↔ (PowerSeries.X : PowerSeries R)^2 ∣ p := by
  rw [LinearMap.mem_ker, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h n hn
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    interval_cases n
    · simpa [principalPart] using h0
    · simpa [principalPart] using h1
  · intro h
    ext i
    fin_cases i
    · change PowerSeries.coeff 0 p=0
      exact h 0 (by decide)
    · change PowerSeries.coeff 1 p=0
      exact h 1 (by decide)

def principalPartQuotientEquiv :
    (PowerSeries R ⧸ LinearMap.ker (principalPart (R:=R))) ≃ₗ[R] (Fin 2 → R) :=
  (principalPart (R:=R)).quotKerEquivOfSurjective principalPart_surjective

@[simp] theorem quotient_principalPart (p : PowerSeries R) :
    principalPartQuotientEquiv (R:=R) (Submodule.Quotient.mk p) = principalPart p :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- Multiplying by a common formal series acts triangularly on principal parts. -/
def commonFactorMatrix (a : PowerSeries R) : Matrix (Fin 2) (Fin 2) R :=
  !![PowerSeries.coeff 0 a, 0; PowerSeries.coeff 1 a, PowerSeries.coeff 0 a]

theorem principalPart_mul (a b : PowerSeries R) :
    principalPart (a*b) = (commonFactorMatrix a).mulVec (principalPart b) := by
  ext i
  fin_cases i <;> simp [principalPart, commonFactorMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero] <;> ring

def wronskian (b c : PowerSeries R) : R :=
  PowerSeries.coeff 0 b * PowerSeries.coeff 1 c -
    PowerSeries.coeff 0 c * PowerSeries.coeff 1 b

def principalPartMatrix (b c : PowerSeries R) : Matrix (Fin 2) (Fin 2) R :=
  !![PowerSeries.coeff 0 b, PowerSeries.coeff 0 c;
     PowerSeries.coeff 1 b, PowerSeries.coeff 1 c]

@[simp] theorem principalPartMatrix_det (b c : PowerSeries R) :
    (principalPartMatrix b c).det = wronskian b c := by
  simp [principalPartMatrix, Matrix.det_fin_two, wronskian]

theorem commonFactorMatrix_det (a : PowerSeries R) :
    (commonFactorMatrix a).det = (PowerSeries.coeff 0 a)^2 := by
  simp [commonFactorMatrix, Matrix.det_fin_two, pow_two]

theorem principalPartMatrix_mul (a b c : PowerSeries R) :
    principalPartMatrix (a*b) (a*c) = commonFactorMatrix a * principalPartMatrix b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [principalPartMatrix, commonFactorMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] <;> ring

/-- Cancellation of the common elliptic derivative follows from the actual
multiplication action on the formal principal-part quotient. -/
theorem wronskian_common_factor (a b c : PowerSeries R) :
    wronskian (a*b) (a*c) = (PowerSeries.coeff 0 a)^2 * wronskian b c := by
  rw [← principalPartMatrix_det, principalPartMatrix_mul, Matrix.det_mul,
    commonFactorMatrix_det, principalPartMatrix_det]

theorem principal_parts_span_iff (a b c : PowerSeries R)
    (ha : IsUnit (PowerSeries.coeff 0 a)) :
    Function.Surjective (principalPartMatrix (a*b) (a*c)).mulVec ↔
      IsUnit (wronskian b c) := by
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    principalPartMatrix_det, wronskian_common_factor]
  simp only [IsUnit.mul_iff, ha.pow 2, true_and]
end ArithCoh.Parshin.PetriWronskianBoundary
