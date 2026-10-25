import GateANativeThetaCompletedIntegers
import ActualNativeTateBase
import ActualLocalFieldRealization
import GateANativeThetaSourceNormBall

/-!
UNVERIFIED DRAFT. The concrete ORIGINAL integer-ring map into the completed
SAME native algebraic closure. Boundedness uses the checked equality of UNIT
BALLS with the spectral norm, never an isometry of the two normalizations.
No root system, chart evaluation or source-action comparison is assumed.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceIntegerMap
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualLocalFieldRealization
open GateANativeThetaCompletedIntegers
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]

local instance completionPadicAlgebra : Algebra ℚ_[prime] (Iut.completionAt D.Kt w) :=
  padicAlgebra (Fact.out : residueChar w = (prime : ℕ))

/-- Original coefficients, through the retained completion embedding and its
canonical embedding into its actual completion. -/
def originalIntegerHom : Integers D w →+* ℂ_[prime] :=
  (algebraMap (PadicAlgCl prime) ℂ_[prime]).comp
    ((completionEmbedding prime w).toRingHom.comp
      (algebraMap (Integers D w) (Iut.completionAt D.Kt w)))

/-- Correct unit-ball comparison; no equality of the two norm functions. -/
theorem originalIntegerHom_norm (x : Integers D w) :
    ‖originalIntegerHom D w prime x‖ ≤ 1 := by
  have hwprime : residueChar w = (prime : ℕ) := Fact.out
  letI := padicAlgebra hwprime
  haveI := finite_padicAlgebra hwprime
  have hx : ‖(x : Iut.completionAt D.Kt w)‖ ≤ 1 :=
    (mem_integers_iff D w _).mp x.prop
  have hb := (GateANativeThetaSourceNormBall.original_unitBall hwprime
    (x : Iut.completionAt D.Kt w)).mp hx
  change ‖((completionEmbedding prime w (x : Iut.completionAt D.Kt w)) : ℂ_[prime])‖ ≤ 1
  rw [PadicComplex.norm_extends, completionEmbedding_norm]
  simpa only [PadicField.nrm_apply] using hb

/-- The actual original integer map, codomain-restricted by proved boundedness. -/
def originalIntegerMap : Integers D w →+* CompletedIntegers prime :=
  (originalIntegerHom D w prime).codRestrict (NormedField.valuation (K := ℂ_[prime])).integer
    (fun x => by
      change ‖originalIntegerHom D w prime x‖₊ ≤ 1
      exact NNReal.coe_le_coe.mp (originalIntegerHom_norm D w prime x))

@[simp] theorem originalIntegerMap_val (x : Integers D w) :
    (originalIntegerMap D w prime x : ℂ_[prime]) = originalIntegerHom D w prime x := rfl

end Iut.SourceFaithful.GateANativeThetaSourceIntegerMap
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIntegerMap.originalIntegerHom
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIntegerMap.originalIntegerHom_norm
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIntegerMap.originalIntegerMap
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIntegerMap.originalIntegerMap_val
