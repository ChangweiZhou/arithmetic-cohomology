import FaltingsRRVerticalNativeHaarComparison

/- The existing determinant map is independent of its Prop-valued HasExt witness.
This is an abstract application readback, not a norm compatibility premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

theorem verticalHeadDeterminantApplication_hasExt_readback
    (X : Scheme.{0})
    (h₁ h₂ : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{0}))
    (φ : ℂ →+* Γ(X, ⊤)) (M N : X.Modules) (e : M ≅ N)
    (ν : cohomologyLine φ N → ℝ) (t : cohomologyLine φ M) :
    ν ((@determinantEquiv X h₁ φ M N e) t) =
      ν ((@determinantEquiv X h₂ φ M N e) t) := by
  cases Subsingleton.elim h₁ h₂
  rfl

#eval IO.eprintln "ABSTRACT DETERMINANT HAS-EXT APPLICATION READBACK COMPLETE"
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadDeterminantApplication_hasExt_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadDeterminantApplication_hasExt_readback
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
