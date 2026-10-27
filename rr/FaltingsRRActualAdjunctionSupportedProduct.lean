import FaltingsRRActualAdjunctionPointPairings
import RequestProject.DRR.Divisor.TwistUnitIdealCore

/-! PRIVATE SOURCE / UNCOMPILED. Literal original unit and supported product
used in the two remaining adjoint squares. Neither is selected by a trace or
by a point-evaluation inverse. The product is actual O_{E_C} multiplication
on the original pulled-back coefficient sheaf, transported only by the
existing original quotient H0/sections comparison and canonical unit maps.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.TwistGeneration
local macro "adjProductSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Xσ" => complexFibre C₀ σ
local notation "jσ" => complexFibreι C₀ σ
local notation "Dσ" => arithmeticComplexSupport C₀ σ E
local notation "iσ" => arithmeticComplexSupportInclusion C₀ σ E
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => immersionIdealSheaf E.ι
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "BU" => HR φ (restrictQuot iσ (complexLine C₀ σ O)) 0
local notation "RW" => HR φ (restrictQuot iσ (complexLine C₀ σ SI)) 0

/-- The literal global unit of the ORIGINAL pulled-back structure sheaf.
The canonical pullback-unit inverse is retained, not treated as identity. -/
def originalAdjunctionPointUnitH0 : HR φ (complexLine C₀ σ O) 0 :=
  (H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤).symm
    ((pullbackUnitIso' jσ).inv.app ⊤
      (Scheme.Modules.unitSection (⊤ : (Xσ).Opens)))

/-- Actual structure-ring coordinate on the supported scalar sheaf. Both
canonical pullback-unit maps are kept in their original order. -/
def originalAdjunctionSupportScalarSection (x : BU) : Γ(Dσ, ⊤) :=
  (((Scheme.Modules.pullback iσ).mapIso (pullbackUnitIso' jσ) ≪≫
    pullbackUnitIso' iσ).hom.app ⊤)
      ((adjProductSections%) C₀ σ E O x)

/-- The genuine supported multiplication, before any split point readback. -/
def originalAdjunctionSupportedProduct (w : RW) (x : BU) : RW :=
  ((adjProductSections%) C₀ σ E SI).symm
    (originalAdjunctionSupportScalarSection C E σ x •
      ((adjProductSections%) C₀ σ E SI w))

end ArithCoh.Faltings.RiemannRochConstruction
