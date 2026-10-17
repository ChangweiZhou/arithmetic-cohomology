module

public import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore

/-! Original actual projective Cech row declarations with narrow imports.
Verification status is recorded in source-bound receipts under verification/.
No positive-degree comparison, smart-truncation exactness or finite-model claim. -/

@[expose] public section
noncomputable section
namespace ArithCoh.DRR.InsertionMaps

section Differential
variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- A degreewise short exact sequence with actual commuting differentials. -/
structure ExactTwoTerm (dA : A0 →ₗ[R] A1) (dB : B0 →ₗ[R] B1)
    (dC : C0 →ₗ[R] C1) where
  row0 : ExactRow R A0 B0 C0
  row1 : ExactRow R A1 B1 C1
  square_i : row1.i ∘ₗ dA = dB ∘ₗ row0.i
  square_q : row1.q ∘ₗ dB = dC ∘ₗ row0.q

end Differential
end ArithCoh.DRR.InsertionMaps
