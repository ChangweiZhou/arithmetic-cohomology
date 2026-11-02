import FaltingsRROriginalQuotientH0Construction07Check

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.RiemannRochConstruction

-- Only the coercion through the original equivalence's target-module transport.
-- Its source instances and motive are parameters, inferred from the original term.
private theorem originalQuotientLinearEquiv_rec_apply
    {I R A B : Type} [Semiring R] [AddCommMonoid A] [AddCommMonoid B] [Module R A]
    (m : I → Module R B) {i j : I} (h : i = j)
    (e : letI := m i; A ≃ₗ[R] B) (x : A) :
    (letI := m j;
      (@Eq.rec I i (fun k _ => letI := m k; A ≃ₗ[R] B) e j h) x) =
      (letI := m i; e x) := by
  cases h
  rfl

#print axioms originalQuotientLinearEquiv_rec_apply
end ArithCoh.Faltings.RiemannRochConstruction
