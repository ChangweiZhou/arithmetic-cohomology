import GateANativeThetaSourceIdeal

/-!
Source-only. The original field map is the BASE RESTRICTION of the already
retained source closure embedding, not a fresh embedding. Bounds below are
proved from the original unit ball and genuine strict contraction, not a norm
isometry. These are the inputs for continuous theta-series transport.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualLocalFieldRealization
open GateASourceConstTower.Actual GateANativeThetaCompletedIntegers
open GateANativeThetaSourceIntegerMap GateANativeThetaSourceClosureMap
open GateANativeThetaSourceIdeal
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
local instance completionPadicAlgebra : Algebra ℚ_[prime] (Iut.completionAt D.Kt w) :=
  padicAlgebra (Fact.out : residueChar w = (prime : ℕ))

/-- The SAME original retained embedding restricted to the original base. -/
def baseFieldMap : Kw D w →+* ℂ_[prime] :=
  (originalClosureCompleted D w prime).comp (algebraMap (Kw D w) (Ωw D w))

theorem baseFieldMap_eq (x : Kw D w) :
    baseFieldMap D w prime x = (completionEmbedding prime w x : ℂ_[prime]) :=
  originalClosureCompleted_base D w prime x

theorem baseFieldMap_integer (a : Integers D w) :
    baseFieldMap D w prime (a : Kw D w) = (originalIntegerMap D w prime a : ℂ_[prime]) := by
  rw [baseFieldMap_eq, originalIntegerMap_val]
  rfl

/-- Honest original-unit-ball bound for the same field map. -/
theorem baseFieldMap_unitBall (x : Kw D w) (hx : ‖x‖ ≤ 1) :
    ‖baseFieldMap D w prime x‖ ≤ 1 := by
  let a : Integers D w := ⟨x, (mem_integers_iff D w x).mpr hx⟩
  have ha := originalIntegerHom_norm D w prime a
  rw [← originalIntegerMap_val, ← baseFieldMap_integer] at ha
  exact ha

/-- Strict contraction also uses the original norm, without claiming equality. -/
theorem baseFieldMap_contracts (x : Kw D w) (hx : ‖x‖ < 1) :
    ‖baseFieldMap D w prime x‖ < 1 := by
  rw [baseFieldMap_eq, PadicComplex.norm_extends]
  exact nativeBase_norm_lt D w prime x hx

end Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds.baseFieldMap
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds.baseFieldMap_eq
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds.baseFieldMap_integer
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds.baseFieldMap_unitBall
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingBounds.baseFieldMap_contracts
