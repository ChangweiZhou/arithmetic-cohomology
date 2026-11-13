import FaltingsRRVerticalFixedPositiveHeadCore

/- Abstract evaluation of the existing determinant composition law.
The actual consumer supplies the original cached factorization proof and seed-derived norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

theorem fixedPositiveNormEvaluation_of_factorization
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L M N : X.Modules}
    (e : L ≅ N) (f : L ≅ M) (g : M ≅ N)
    [FiniteDimensional ℂ (HR φ L 0)] [FiniteDimensional ℂ (HR φ L 1)]
    (h : e = f ≪≫ g) (ν : cohomologyLine φ N → ℝ) (t : cohomologyLine φ L) :
    ν (determinantEquiv φ g (determinantEquiv φ f t)) =
      ν (determinantEquiv φ e t) := by
  rw [h, fixedHeadDeterminantEquiv_trans] <;> rfl

#eval IO.eprintln "ABSTRACT FIXED POSITIVE DETERMINANT EVALUATION COMPLETE"
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.fixedPositiveNormEvaluation_of_factorization
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.fixedPositiveNormEvaluation_of_factorization
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
