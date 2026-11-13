import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation

/-! Public access to the exact checked actual arithmetic torsion finiteness. -/
noncomputable section
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
local macro "actualTorsionDensity%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalHRTorsion_finite)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
include hL in
theorem originalArithmeticHqTorsion_finite (q : ℕ) :
    Finite (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)) :=
  (actualTorsionDensity%) C L hL q
#print axioms originalArithmeticHqTorsion_finite
end ArithCoh.Faltings.RiemannRochConstruction
