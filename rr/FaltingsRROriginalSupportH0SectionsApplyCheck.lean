import FaltingsRROriginalQuotientH0Construction07Check

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.ClosedImmersion
namespace ArithCoh.Faltings.RiemannRochConstruction

local macro "supportH0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.supportH0Sections)

/-- Computation of the already constructed support H0 map, before specialization. -/
private theorem originalSupportH0Sections_apply
    {R : Type} [CommRing R] {D X : Scheme}
    (i : D ⟶ X) (p : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules)
    (x : HR (baseHom p) (restrictQuot i N) 0) :
    supportH0Sections i p N x = H0AddEquiv (modAb (restrictQuot i N)) ⊤ x := rfl

#print axioms originalSupportH0Sections_apply
end ArithCoh.Faltings.RiemannRochConstruction
