import FaltingsOriginalConnectingDirectRow
import FaltingsRROriginalQuotientH0TmulOriginal07Check

/-! Private checked component application to the original receiving quotient section.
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

/-- Pointwise pushforward composition, with abstract section receivers.
The actual coefficient is supplied only after this identity is checked. -/
private theorem originalReceivingPushforward_comp {X Y : Scheme}
    (i : X ⟶ Y) {L : Y.Modules} {M N : X.Modules}
    (α : L ⟶ pushforward i M) (β : M ⟶ N) (t : Γ(L, ⊤)) :
    globalSectionsEquiv i N ((α ≫ (Scheme.Modules.pushforward i).map β).app ⊤ t) =
      β.app ⊤ (α.app ⊤ t) := by
  rw [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply]
  exact sectionsEquiv_naturality i M β ⊤ (α.app ⊤ t)

/-- The original pullback-composition/congruence unit, checked with
abstract scheme/module receivers before the actual fibre maps are supplied. -/
private theorem originalPullbackCompCongr_unit_top {X Y Z : Scheme}
    (i : X ⟶ Y) (j : Y ⟶ Z) {k : X ⟶ Z} (h : i ≫ j = k)
    (Q : Z.Modules) (s : Γ(Q, ⊤)) :
    (((Scheme.Modules.pullbackComp i j).app Q ≪≫
      (Scheme.Modules.pullbackCongr h).app Q).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        ((Scheme.Modules.pullback j).obj Q)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app Q).app ⊤ s := by
  have hu := congrArg (fun u => u.app ⊤ s) (originalPullbackComp_unit i j Q)
  have hc := (congrArg
    (fun t => ((Scheme.Modules.pullbackComp i j).hom.app Q).app ⊤ t) hu.symm).trans
      (originalIsoInvHomTop% ((Scheme.Modules.pullbackComp i j).app Q) _)
  have hg := congrArg
    (fun t => ((Scheme.Modules.pullbackCongr h).hom.app Q).app ⊤ t) hc
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply]
  exact hg.trans (originalPullbackCongrUnitTop% h Q s)

/-- Exact first component, with inferred endpoint type. -/
private def originalQuotientUnitCoefficientComponent (Q : C.X.Modules) (s : Γ(Q, ⊤)) :=
  let i := (complexFibreDirectIso C σ).hom
  let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
  let t := ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ s
  congrArg (fun u => globalSectionsEquiv i (complexLine C σ Q) (u.app ⊤ t))
    (diagnosticOriginalCoefficientUnit C σ Q)
#print axioms originalQuotientUnitCoefficientComponent

/-- Exact second component, with inferred endpoint type. -/
private def originalQuotientUnitPushforwardComponent (Q : C.X.Modules) (s : Γ(Q, ⊤)) :=
  let i := (complexFibreDirectIso C σ).hom
  let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (directComplexLine C σ Q)
  let β := (complexLineDirectBaseChangeIso C σ Q).hom
  let t := ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ s
  originalReceivingPushforward_comp i η β t
#print axioms originalQuotientUnitPushforwardComponent

/-- Exact third component, with inferred endpoint type. -/
private def originalQuotientUnitPullbackComponent (Q : C.X.Modules) (s : Γ(Q, ⊤)) :=
  originalPullbackCompCongr_unit_top (complexFibreDirectIso C σ).hom
    (pullback.fst C.f (complexArithmeticBaseMap K σ)) (complexFibreDirectIso_hom_fst C σ) Q s
#print axioms originalQuotientUnitPullbackComponent

/-- Compose the same separately checked components after normalizing only
node12's exact object/section type wrappers; no component is reconstructed. -/
private def originalQuotientUnitInferred (Q : C.X.Modules) (s : Γ(Q, ⊤)) := by
  have hf := originalQuotientUnitCoefficientComponent C σ Q s
  have ha := originalQuotientUnitPushforwardComponent C σ Q s
  have hu := originalQuotientUnitPullbackComponent C σ Q s
  dsimp only [ArithCoh.ClosedImmersion.pushforward, directComplexLine,
    complexLineDirectBaseChangeIso, directComplexFibre, Functor.id_obj,
    Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at hf ha hu
  exact hf.trans (ha.trans hu)
#print axioms originalQuotientUnitInferred
#check originalQuotientUnitInferred
end ArithCoh.Faltings.RiemannRochConstruction
