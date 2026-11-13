import FaltingsOriginalCoefficientPastedNaturality
import FaltingsOriginalCoefficientHomRules

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean
local macro "coefficientPaste%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientPastedNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientTransformation_naturality)
local macro "coefficientDirectComponents%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientHomRules
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientDirect_components)

local macro "coefficientRestrictApp%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientAssocTerms
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientRestrictApp)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Apply the accepted opaque component equalities directly to the accepted
original square, without exporting a normalized proof or unfolding map data. -/
private def originalCoefficientMap_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') := by
  have hp := coefficientPaste% C σ u
  have hL := coefficientDirectComponents% C σ L
  have hL' := coefficientDirectComponents% C σ L'
  rw [← Iso.app_hom (Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
        (pullback.fst C.f (complexArithmeticBaseMap K σ))) L',
    ← Iso.app_hom (Scheme.Modules.pullbackCongr (complexFibreDirectIso_hom_fst C σ)) L',
    ← Iso.app_hom (Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
        (pullback.fst C.f (complexArithmeticBaseMap K σ))) L,
    ← Iso.app_hom (Scheme.Modules.pullbackCongr (complexFibreDirectIso_hom_fst C σ)) L] at hp
  conv at hp =>
    lhs
    arg 2
    arg 1
    change coefficientRestrictApp% C σ L'
  conv at hp =>
    rhs
    arg 1
    arg 1
    change coefficientRestrictApp% C σ L
  -- These are the only two object-node differences found by diagnostic18.
  -- `dsimp` performs rfl conversion of those names, without constructing a
  -- normalized component proof or reducing any pullback/map implementation.
  dsimp only [complexLine, Functor.comp_obj] at hL hL'
  rw [← hL', ← hL] at hp
  exact hp

#check originalCoefficientMap_naturality
#print axioms originalCoefficientMap_naturality
end ArithCoh.Faltings.RiemannRochConstruction
