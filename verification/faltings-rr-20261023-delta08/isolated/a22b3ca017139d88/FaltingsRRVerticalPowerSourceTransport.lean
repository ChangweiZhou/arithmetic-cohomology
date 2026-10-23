import FaltingsRRVerticalPowerZeroCoercionReadback

/-! The single dependent source-transport evaluation needed by the original
Power successor. Both transports use the original sheaf equality directly,
so substituting its reflexive proof computes the casts without unfolding any
actual determinant map or cohomology instance. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

theorem verticalPowerSourceTransport_evaluation
    (Y X : Scheme.{0})
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (H : Y.Modules → X.Modules) (φ : ℂ →+* Γ(X, ⊤))
    (L L' : Y.Modules) (Q : X.Modules) (h : L = L')
    (e : H L' ≅ Q) (ν : cohomologyLine φ Q → ℝ)
    (t : cohomologyLine φ (H L)) :
    ν (determinantEquiv φ
      ((Eq.rec (motive := fun S _ => (H S ≅ Q) → (H L ≅ Q))
        (fun f => f) h) e) t) =
      ν (determinantEquiv φ e
        (Eq.rec (motive := fun S _ => cohomologyLine φ (H S)) t h)) := by
  cases h
  rfl

#eval IO.eprintln "SINGLE SOURCE TRANSPORT EVALUATION DECLARATION RETURNED"
end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSourceTransport_evaluation
  let .thmInfo _ ← Lean.getConstInfo name | throwError "Source transport must be an opaque theorem"
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in source transport: {axioms}"
