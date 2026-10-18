import ActualNativeTateBase
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Genuine regular local equations of the source quadratic theta divisor

EtTh§1pp16-17 prescribes coefficient j² for the vertical divisor on the
2N-root Tate chain. At the node between components j and j+1, with xy=r
and r=q_X^(1/(2N)), regular local equations are
  r^(j²) y^(2j+1)             if j ≥ 0,
  r^((j+1)²) x^(-(2j+1))      if j < 0.
All exponents used in the actual polynomial ring are nonnegative.
The two adjacent equations differ by the genuine overlap unit T².
This constructs the source divisor's actual local arithmetic data; it
is not an arbitrary unit torsor or a replacement for the missing L_N
identification and genuine tempered theta actions.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualQuadraticThetaDivisor
open NumberField Iut.LocalConstruct LaurentPolynomial
open ActualNativeTateBase
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (w : FinitePlace D.Kt)
variable (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The actual local quadratic divisor equation in the ORIGINAL integer polynomial chart. -/
def localEquation (j : ℤ) : MvPolynomial (Fin 2) (Integers D w) :=
  if 0 ≤ j then
    MvPolynomial.C (parameter D w htwo hw ^ (j^2).toNat) *
      MvPolynomial.X 1 ^ (2*j+1).toNat
  else
    MvPolynomial.C (parameter D w htwo hw ^ ((j+1)^2).toNat) *
      MvPolynomial.X 0 ^ (-(2*j+1)).toNat

/-- The forward branch coordinate x=T,y=r/T, before actual adic completion. -/
def forward : MvPolynomial (Fin 2) (Integers D w) →+*
    LaurentPolynomial (Integers D w) :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C
    (fun i => if i=0 then T 1 else C (parameter D w htwo hw)*T (-1))

/-- The adjacent backward branch y=T^-1,x=rT gives the original inversion gluing. -/
def backward : MvPolynomial (Fin 2) (Integers D w) →+*
    LaurentPolynomial (Integers D w) :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C
    (fun i => if i=0 then C (parameter D w htwo hw)*T 1 else T (-1))

/-- All square coefficients are actual nonnegative integral exponents. -/
theorem square_toNat (j : ℤ) : ((j^2).toNat : ℤ) = j^2 :=
  Int.toNat_of_nonneg (sq_nonneg j)

/-- The exact forward valuation and unit factor of the ORIGINAL quadratic local equation. -/
theorem forward_localEquation (j : ℤ) :
    forward D w htwo hw (localEquation D w htwo hw j) =
      C (parameter D w htwo hw ^ ((j+1)^2).toNat) * T (-(2*j+1)) := by
  by_cases hj : 0 ≤ j
  · have hk : 0 ≤ 2*j+1 := by omega
    have he : (j^2).toNat+(2*j+1).toNat = ((j+1)^2).toNat := by
      apply Int.ofNat_inj.mp
      simp only [Nat.cast_add,Int.toNat_of_nonneg (sq_nonneg j),Int.toNat_of_nonneg hk,
        Int.toNat_of_nonneg (sq_nonneg (j+1))]
      ring
    simp only [localEquation,if_pos hj,forward,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X',if_neg (by decide : (1:Fin 2) ≠ 0),mul_pow,T_pow,
      ← map_pow,← map_mul,← pow_add,he]
    congr 1
    congr 1
    rw [Int.toNat_of_nonneg hk]
    ring
  · have hk : 0 ≤ -(2*j+1) := by omega
    simp only [localEquation,if_neg hj,forward,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X',ite_true,T_pow]
    congr 1
    congr 1
    rw [Int.toNat_of_nonneg hk]
    ring

/-- The exact backward valuation and unit factor of the ORIGINAL quadratic local equation. -/
theorem backward_localEquation (j : ℤ) :
    backward D w htwo hw (localEquation D w htwo hw j) =
      C (parameter D w htwo hw ^ (j^2).toNat) * T (-(2*j+1)) := by
  by_cases hj : 0 ≤ j
  · have hk : 0 ≤ 2*j+1 := by omega
    simp only [localEquation,if_pos hj,backward,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X',if_neg (by decide : (1:Fin 2) ≠ 0),T_pow]
    congr 1
    congr 1
    rw [Int.toNat_of_nonneg hk]
    ring
  · have hk : 0 ≤ -(2*j+1) := by omega
    have he : ((j+1)^2).toNat+(-(2*j+1)).toNat = (j^2).toNat := by
      apply Int.ofNat_inj.mp
      simp only [Nat.cast_add,Int.toNat_of_nonneg (sq_nonneg j),Int.toNat_of_nonneg hk,
        Int.toNat_of_nonneg (sq_nonneg (j+1))]
      ring
    simp only [localEquation,if_neg hj,backward,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X',ite_true,mul_pow,T_pow,← map_pow,← map_mul,← pow_add,he]
    congr 1
    congr 1
    rw [Int.toNat_of_nonneg hk]
    ring

/-- Consecutive ORIGINAL Gaussian-divisor equations glue by the actual invertible T² factor. -/
theorem adjacent_transition (j : ℤ) :
    forward D w htwo hw (localEquation D w htwo hw j) =
      T 2 * backward D w htwo hw (localEquation D w htwo hw (j+1)) := by
  rw [forward_localEquation,backward_localEquation,mul_comm (T 2),mul_T_assoc]
  congr 1
  congr 1
  ring

end Iut.SourceFaithful.ActualQuadraticThetaDivisor
