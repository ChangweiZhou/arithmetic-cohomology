import FaltingsRRVerticalHeadDeterminantProofReadback

/- Exact514 remaining parameter only: HasExt in the additive/module instances
used by the two LinearEquiv coercions. The determinant witness, maps, literal
Bool carriers, norm and section are identical on both sides. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

theorem verticalSignedNormCoercion_hasExt_readback
    (X Y : Scheme.{0})
    (hMap h₁ h₂ : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Y) AddCommGrpCat.{0}))
    (F : X.Modules ⥤ Y.Modules)
    (φ : ℂ →+* Γ(Y, ⊤)) (P I N : X.Modules)
    (f : F.obj (sheafTensor P (sheafTensor I N)) ≅ F.obj (sheafTensor I N))
    (g : F.obj (sheafTensor I N) ≅ F.obj N)
    (ν : cohomologyLine φ (F.obj N) → ℝ)
    (t : cohomologyLine φ (F.obj (sheafTensor P (sheafTensor I N)))) :
    (letI := h₁
     ν ((@determinantEquiv Y hMap φ
        (F.obj (sheafTensor (if (false : Bool) then P else I) N)) (F.obj N) g)
       ((@determinantEquiv Y hMap φ
        (F.obj (sheafTensor (if (true : Bool) then P else I) (sheafTensor I N)))
        (F.obj (sheafTensor I N)) f) t))) =
    (letI := h₂
     ν ((@determinantEquiv Y hMap φ
        (F.obj (sheafTensor (if (false : Bool) then P else I) N)) (F.obj N) g)
       ((@determinantEquiv Y hMap φ
        (F.obj (sheafTensor (if (true : Bool) then P else I) (sheafTensor I N)))
        (F.obj (sheafTensor I N)) f) t))) := by
  cases Subsingleton.elim h₁ h₂
  rfl

#eval IO.eprintln "ABSTRACT ACTUAL COERCION HAS-EXT READBACK RETURNED"
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalSignedNormCoercion_hasExt_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalSignedNormCoercion_hasExt_readback
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
