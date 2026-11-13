import FaltingsRRVerticalFixedPositiveNormEvaluation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only the existing two-factor evaluation applied twice, before any actual
power/suffix substitution. The original successor map supplies h. -/
theorem verticalPowerNormEvaluation_threeFactors
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L M N Q : X.Modules}
    (e : L ≅ Q) (f : L ≅ M) (g : M ≅ N) (k : N ≅ Q)
    [FiniteDimensional ℂ (HR φ L 0)] [FiniteDimensional ℂ (HR φ L 1)]
    [FiniteDimensional ℂ (HR φ M 0)] [FiniteDimensional ℂ (HR φ M 1)]
    (h : e = f ≪≫ g ≪≫ k) (ν : cohomologyLine φ Q → ℝ)
    (t : cohomologyLine φ L) :
    ν (determinantEquiv φ k (determinantEquiv φ g (determinantEquiv φ f t))) =
      ν (determinantEquiv φ e t) := by
  exact (fixedPositiveNormEvaluation_of_factorization φ (g ≪≫ k) g k rfl ν
    (determinantEquiv φ f t)).trans
      (fixedPositiveNormEvaluation_of_factorization φ e f (g ≪≫ k) h ν t)

#eval IO.eprintln "ABSTRACT EXISTING THREE-FACTOR EVALUATION RETURNED"
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalPowerNormEvaluation_threeFactors
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
