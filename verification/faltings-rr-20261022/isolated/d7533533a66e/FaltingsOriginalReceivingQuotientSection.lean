import FaltingsOriginalConnectingDirectRow
import FaltingsRROriginalQuotientH0TmulOriginal07Check

/-! Private source-only application to the original receiving quotient section.
The original Q, direct coefficient, row τ₃, quotient map, and QH0 comparison are
retained. This is not a replacement quotient comparison or a proof of hba′. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

local macro "originalDirectCoefficient%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient)
local macro "originalDirectRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)
local macro "originalPullbackCongrUnitTop%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
    `ArithCoh.Faltings.RiemannRochConstruction.pullbackCongr_unit_top)
local macro "originalIsoInvHomTop%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
    `ArithCoh.Faltings.RiemannRochConstruction.originalModuleIso_inv_hom_top)

-- Pass the private declaration as an identifier, not its term macro's
-- function value, to the existing definitional simplifier.
local macro "originalDirectCoefficientDsimp" : tactic => do
  let coefficient := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient)
  `(tactic| dsimp only [$coefficient:ident, Iso.trans_hom, Iso.app_hom])

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

/- Exact subproof bisection of quotient06. This diagnostic does not assert
or replace the full receiving section statement. -/
private theorem diagnosticOriginalCoefficientUnit (Q : C.X.Modules) :
    originalDirectCoefficient% C σ Q =
      (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreDirectIso C σ).hom).unit.app
        (directComplexLine C σ Q) ≫
      (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
        (complexLineDirectBaseChangeIso C σ Q).hom := by
  originalDirectCoefficientDsimp
  rw [Functor.map_comp, ← Category.assoc, originalRestrictPullback_unit]
#print axioms diagnosticOriginalCoefficientUnit

private theorem diagnosticOriginalCompUnit (Q : C.X.Modules) (s : Γ(Q, ⊤)) :
    let i := (complexFibreDirectIso C σ).hom
    let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
    ((Scheme.Modules.pullbackComp i j).inv.app Q).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (i ≫ j)).unit.app Q).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      ((Scheme.Modules.pullback j).obj Q)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ s) := by
  let i := (complexFibreDirectIso C σ).hom
  let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
  exact congrArg (fun u => u.app ⊤ s) (originalPullbackComp_unit i j Q)
#print axioms diagnosticOriginalCompUnit

private theorem diagnosticOriginalCompHom (Q : C.X.Modules) (s : Γ(Q, ⊤)) :
    let i := (complexFibreDirectIso C σ).hom
    let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
    ((Scheme.Modules.pullbackComp i j).hom.app Q).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        ((Scheme.Modules.pullback j).obj Q)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ s)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (i ≫ j)).unit.app Q).app ⊤ s := by
  let i := (complexFibreDirectIso C σ).hom
  let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
  exact (congrArg (fun t => ((Scheme.Modules.pullbackComp i j).hom.app Q).app ⊤ t)
    (diagnosticOriginalCompUnit C σ Q s).symm).trans
      (originalIsoInvHomTop% ((Scheme.Modules.pullbackComp i j).app Q) _)
#print axioms diagnosticOriginalCompHom
end ArithCoh.Faltings.RiemannRochConstruction
