module

public import RequestProject.SerreLambda.IntegralDualDeterminantCoherence

/-!
# Actual-line normalization regressions for reversed duality

These regressions instantiate the integral line maps themselves at concrete
finite bases. They cover degree zero, degree one, a rank-one contractible
pair, and a harmonic summand plus an acyclic pair. The last example rules out
the tempting but incorrect correction by the product of the term ranks.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open DRR

variable (K : Type*) [Field K]

/-- The literal determinant data for a field basis, using the canonical
self-base-change comparison rather than a separately chosen generic basis. -/
def fieldBasisDeterminantData {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} (b : Module.Basis (Fin n) K M) : IntegralDeterminantData K K M := by
  letI : Module.Finite K M := Module.Finite.of_basis b
  exact IntegralDeterminantData.ofBasis K K M (b.map (TensorProduct.lid K M).symm)

def unitDeterminantData : IntegralDeterminantData K K K :=
  fieldBasisDeterminantData K (Module.Basis.singleton (Fin 1) K)

def zeroDeterminantData : IntegralDeterminantData K K PUnit :=
  fieldBasisDeterminantData K (Module.Basis.empty (ι := Fin 0) (R := K) PUnit)

def harmonicPairDeterminantData : IntegralDeterminantData K K (K × K) :=
  fieldBasisDeterminantData K (Module.Basis.finTwoProd K)

/-- A complex concentrated in degree zero retains raw ordinary evaluation. -/
theorem degreeZero_dualDeterminant_normalization :
    integralDualDeterminant (unitDeterminantData K) (zeroDeterminantData K)
        (0 : K →ₗ[K] PUnit) =
      integralDualDeterminantRaw (unitDeterminantData K) (zeroDeterminantData K) 0 :=
  integralDualDeterminant_zero _ _

/-- A complex concentrated in degree one retains raw ordinary evaluation. -/
theorem degreeOne_dualDeterminant_normalization :
    integralDualDeterminant (zeroDeterminantData K) (unitDeterminantData K)
        (0 : PUnit →ₗ[K] K) =
      integralDualDeterminantRaw (zeroDeterminantData K) (unitDeterminantData K) 0 :=
  integralDualDeterminant_zero _ _

/-- The actual rank-one identity complex contributes one negative sign. -/
theorem contractible_dualDeterminant_normalization
    (x : IntegralLambdaLine (unitDeterminantData K) (unitDeterminantData K)
      (LinearMap.id : K →ₗ[K] K)) :
    integralDualDeterminant (unitDeterminantData K) (unitDeterminantData K)
        (LinearMap.id : K →ₗ[K] K) x =
      -(integralDualDeterminantRaw (unitDeterminantData K) (unitDeterminantData K)
        (LinearMap.id : K →ₗ[K] K) x) :=
  integralDualDeterminant_rankOneAcyclic _ _ (LinearEquiv.refl K K) rfl x

/-- The contractible projection commutes with the actual corrected line map
and the actual negative-transpose dual comparison. -/
theorem contractible_projection_dualDeterminant_square :
    (twoTermDetTransport (unitDeterminantData K) (unitDeterminantData K)
        (zeroDeterminantData K) (zeroDeterminantData K)
        (rankOneContractibleEquiv K).hom (rankOneContractibleEquiv K).isQuasiIso).trans
      (integralDualDeterminant (zeroDeterminantData K) (zeroDeterminantData K) 0) =
    (integralDualDeterminant (unitDeterminantData K) (unitDeterminantData K) LinearMap.id).trans
      (twoTermDetTransport (zeroDeterminantData K).dual (zeroDeterminantData K).dual
        (unitDeterminantData K).dual (unitDeterminantData K).dual
        (dualHom (rankOneContractibleEquiv K).hom)
        (dualHom_isQuasiIso _ (rankOneContractibleEquiv K).isQuasiIso)).symm :=
  integralDualDeterminant_naturality _ _ _ _ _ _

/-- The harmonic-plus-acyclic projection commutes with the actual corrected
line map. The dual source and target have ranks `(0,1)` and `(1,2)`, so this
regression genuinely distinguishes the differential-rank correction. -/
theorem harmonicPair_projection_dualDeterminant_square :
    (twoTermDetTransport (harmonicPairDeterminantData K) (unitDeterminantData K)
        (unitDeterminantData K) (zeroDeterminantData K)
        (harmonicPairProjectionEquiv K).hom (harmonicPairProjectionEquiv K).isQuasiIso).trans
      (integralDualDeterminant (unitDeterminantData K) (zeroDeterminantData K) 0) =
    (integralDualDeterminant (harmonicPairDeterminantData K) (unitDeterminantData K)
        (LinearMap.snd K K K)).trans
      (twoTermDetTransport (zeroDeterminantData K).dual (unitDeterminantData K).dual
        (unitDeterminantData K).dual (harmonicPairDeterminantData K).dual
        (dualHom (harmonicPairProjectionEquiv K).hom)
        (dualHom_isQuasiIso _ (harmonicPairProjectionEquiv K).isQuasiIso)).symm :=
  integralDualDeterminant_naturality _ _ _ _ _ _

end ArithCoh.SerreLambda
