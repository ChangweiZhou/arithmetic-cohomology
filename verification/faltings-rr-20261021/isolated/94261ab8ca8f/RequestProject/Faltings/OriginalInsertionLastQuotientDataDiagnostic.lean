import RequestProject.Faltings.OriginalInsertionLastKernel

/-! Narrow elaboration diagnostic, not a new quotient theorem.
Only aliases of the actual original quotient domain are tested. In particular,
no separately inferred additive or module data are re-installed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private def originalLastSQuotient_owner_application :
    (originalLastAf C E N ⧸ originalLastS C E N hN) ≃ₗ[𝓞 K] originalLastBf C N := by
  let A : Type := originalLastAf C E N
  let S : Submodule (𝓞 K) A := originalLastS C E N hN
  let u := originalLastSQuotientEquiv C E N hN
  have hu : (A ⧸ S) ≃ₗ[𝓞 K] originalLastBf C N := u
  exact hu

#print axioms originalLastSQuotient_owner_application
end ArithCoh.Faltings.RiemannRochConstruction
