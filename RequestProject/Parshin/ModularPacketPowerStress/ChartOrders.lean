import RequestProject.Parshin.ModularPacketPowerStress.CuspFactorizations
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Charts
open ArithCoh.Parshin.IntrinsicDescent.Certificate
/-- Factor multiplicity with a cofactor invertible modulo the divisor. -/
def ExactDivisorOrder (r P : Polynomial GQ) (n : ℕ) : Prop :=
  ∃ U, P=r^n*U ∧ IsCoprime U r

theorem lambda_cusp_orders : ExactDivisorOrder lambdaCusp.factor lambdaCusp.numerator 2 ∧
    ExactDivisorOrder lambdaCusp.factor lambdaCusp.denominator 0 :=
  ⟨⟨_,lambdaCusp.num_factorization,lambdaCusp.num_unit_coprime⟩,
   ⟨_,lambdaCusp.den_factorization,lambdaCusp.den_unit_coprime⟩⟩
theorem sigma_cusp_orders : ExactDivisorOrder sigmaCusp.factor sigmaCusp.numerator 0 ∧
    ExactDivisorOrder sigmaCusp.factor sigmaCusp.denominator 4 :=
  ⟨⟨_,sigmaCusp.num_factorization,sigmaCusp.num_unit_coprime⟩,
   ⟨_,sigmaCusp.den_factorization,sigmaCusp.den_unit_coprime⟩⟩
theorem z_cusp_orders : ExactDivisorOrder zCusp.factor zCusp.numerator 1 ∧
    ExactDivisorOrder zCusp.factor zCusp.denominator 0 :=
  ⟨⟨_,zCusp.num_factorization,zCusp.num_unit_coprime⟩,
   ⟨_,zCusp.den_factorization,zCusp.den_unit_coprime⟩⟩
theorem source_cusp_orders : ExactDivisorOrder sourceCusp.factor sourceCusp.numerator 3 ∧
    ExactDivisorOrder sourceCusp.factor sourceCusp.denominator 0 :=
  ⟨⟨_,sourceCusp.num_factorization,sourceCusp.num_unit_coprime⟩,
   ⟨_,sourceCusp.den_factorization,sourceCusp.den_unit_coprime⟩⟩
theorem lambda_tri_orders : ExactDivisorOrder lambdaTri.factor lambdaTri.numerator 3 ∧
    ExactDivisorOrder lambdaTri.factor lambdaTri.denominator 0 :=
  ⟨⟨_,lambdaTri.num_factorization,lambdaTri.num_unit_coprime⟩,
   ⟨_,lambdaTri.den_factorization,lambdaTri.den_unit_coprime⟩⟩
theorem sigma_tri_orders : ExactDivisorOrder sigmaTri.factor sigmaTri.numerator 3 ∧
    ExactDivisorOrder sigmaTri.factor sigmaTri.denominator 0 :=
  ⟨⟨_,sigmaTri.num_factorization,sigmaTri.num_unit_coprime⟩,
   ⟨_,sigmaTri.den_factorization,sigmaTri.den_unit_coprime⟩⟩
end ArithCoh.Parshin.ModularPacketPowerStress.Charts
