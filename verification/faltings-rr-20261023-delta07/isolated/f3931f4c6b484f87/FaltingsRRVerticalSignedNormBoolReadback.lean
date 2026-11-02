import FaltingsRRVerticalHeadDeterminantProofReadback

/- Exact497 representation boundary only: literal Bool choices in the existing
signed-factor carrier and Prop-valued HasExt witnesses. The maps and evaluation
function are unchanged. This is not a supplied norm or cancellation identity. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

theorem verticalSignedNormBoolDeterminant_readback
    (X Y : Scheme.{0})
    (h₁ h₂ : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Y) AddCommGrpCat.{0}))
    (F : X.Modules ⥤ Y.Modules)
    (φ : ℂ →+* Γ(Y, ⊤)) (P I N : X.Modules)
    (f : F.obj (sheafTensor P (sheafTensor I N)) ≅ F.obj (sheafTensor I N))
    (g : F.obj (sheafTensor I N) ≅ F.obj N)
    (ν : cohomologyLine φ (F.obj N) → ℝ)
    (t : cohomologyLine φ (F.obj (sheafTensor P (sheafTensor I N)))) :
    ν ((@determinantEquiv Y h₁ φ
        (F.obj (sheafTensor (if (false : Bool) then P else I) N)) (F.obj N) g)
      ((@determinantEquiv Y h₁ φ
        (F.obj (sheafTensor (if (true : Bool) then P else I) (sheafTensor I N)))
        (F.obj (sheafTensor I N)) f) t)) =
    ν ((@determinantEquiv Y h₂ φ
        (F.obj (sheafTensor I N)) (F.obj N) g)
      ((@determinantEquiv Y h₂ φ
        (F.obj (sheafTensor P (sheafTensor I N)))
        (F.obj (sheafTensor I N)) f) t)) := by
  cases Subsingleton.elim h₁ h₂
  rfl

#eval IO.eprintln "ABSTRACT LITERAL BOOL / HAS-EXT DOUBLE DETERMINANT READBACK RETURNED"
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalSignedNormBoolDeterminant_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalSignedNormBoolDeterminant_readback
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
