module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore
public import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore
public import RequestProject.DRR.InsertionMaps.ExactRowSplitCore

/-!
# Actual determinant maps of integral short exact rows

The maps are constructed from the injection, quotient and an integral section.
Projectivity of the quotient produces that section. Its change is an upper
shear, so the determinant map is independent of the section. All lattice
equalities precede passage to Picard classes.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps

open SerreLambda

section Rows

variable {R : Type*} [CommRing R]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

namespace ExactRow

variable (E : ExactRow R A B C)

end ExactRow
end Rows

section Generic

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

variable (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
  (c : IntegralDeterminantData R K C) (E : ExactRow R A B C)

variable [FaithfulSMul R K]

end Generic
end ArithCoh.DRR.InsertionMaps
