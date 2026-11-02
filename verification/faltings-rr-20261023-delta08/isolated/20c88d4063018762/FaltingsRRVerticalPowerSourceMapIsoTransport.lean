import FaltingsRRVerticalPowerSourceTransport

/-! Source transport before the original functor.mapIso. The original isomorphism
is retained as data; only its source and the corresponding section are transported
along the same sheaf equality. This has no norm, rank, or recurrence premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

theorem verticalPowerSourceMapIsoTransport_evaluation
    (Y X : Scheme.{0})
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (f : Y.Modules ⥤ X.Modules) (J : Y.Modules → Y.Modules)
    (φ : ℂ →+* Γ(X, ⊤))
    (L L' Q : Y.Modules) (h : L = L')
    (e : J L' ≅ Q) (ν : cohomologyLine φ (f.obj Q) → ℝ)
    (t : cohomologyLine φ (f.obj (J L))) :
    ν (determinantEquiv φ
      (f.mapIso ((Eq.rec (motive := fun S _ => (J S ≅ Q) → (J L ≅ Q))
        (fun g => g) h) e)) t) =
      ν (determinantEquiv φ (f.mapIso e)
        (Eq.rec (motive := fun S _ => cohomologyLine φ (f.obj (J S))) t h)) := by
  cases h
  rfl

#eval IO.eprintln "ORIGINAL SOURCE TRANSPORT BEFORE MAPISO DECLARATION RETURNED"
end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSourceMapIsoTransport_evaluation
  let .thmInfo _ ← Lean.getConstInfo name | throwError "Source transport must be an opaque theorem"
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in original mapIso source transport: {axioms}"
