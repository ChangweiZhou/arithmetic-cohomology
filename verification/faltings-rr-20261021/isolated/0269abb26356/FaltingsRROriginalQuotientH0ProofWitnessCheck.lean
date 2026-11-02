import FaltingsRROriginalQuotientH0Construction07Check

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local macro "originalQuotientSectionsHasExt" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections._proof_4)

/-- Exact proof witnesses diagnosed in the original H0 coercion, not module data. -/
private theorem originalQuotientH0_smallProof_eq :
    @HR._proof_4.{0} (complexFibre C σ) = originalQuotientSectionsHasExt C σ :=
  Subsingleton.elim _ _

#print axioms originalQuotientH0_smallProof_eq
end ArithCoh.Faltings.RiemannRochConstruction
