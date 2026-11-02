import FaltingsOriginalCoefficientComponentNaturality
import FaltingsOriginalCoefficientCompMapStages

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
local macro "coefficientDirectComponents%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientHomRules
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientDirect_components)
local macro "coefficientComponent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientComponentNaturality
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

/-- Three ordinary square equations, pasted with opaque category data. -/
private theorem originalCoefficient_paste_three
    {D : Type*} [Category D] {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : D}
    {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {a₀ : A₀ ⟶ A₁} {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃}
    {b₀ : B₀ ⟶ B₁} {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃}
    (h₀ : f₀ ≫ b₀ = a₀ ≫ f₁) (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂)
    (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃) :
    f₀ ≫ (b₀ ≫ (b₁ ≫ b₂)) = (a₀ ≫ (a₁ ≫ a₂)) ≫ f₃ := by
  calc
    _ = a₀ ≫ (f₁ ≫ (b₁ ≫ b₂)) := by
      rw [← Category.assoc, h₀, Category.assoc]
    _ = a₀ ≫ (a₁ ≫ (f₂ ≫ b₂)) := by
      rw [← Category.assoc f₁ b₁ b₂, h₁, Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local macro "coefficientNestedNaturality%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientCompMapStages
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficient_compMap_naturality)
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COEFFICIENT PASTE: checked component and comp_map imports reached"
  err.flush

/-- Only an inferred application of the three separately checked original
component squares. No whiskered/composite natural transformation is built. -/
private def originalCoefficientTransformation_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  originalCoefficient_paste_three
    ((coefficientComponent% originalCoefficientRestrict_naturality) C σ u)
    (coefficientNestedNaturality% C σ u)
    ((coefficientComponent% originalCoefficientPullbackCongr_naturality) C σ u)
set_option stderrAsMessages false in
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COEFFICIENT PASTE: three checked component squares composed"
  err.flush

#print axioms originalCoefficientTransformation_naturality
end ArithCoh.Faltings.RiemannRochConstruction
