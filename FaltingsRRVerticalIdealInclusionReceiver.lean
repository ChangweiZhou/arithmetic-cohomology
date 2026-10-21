import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ThetaFamily
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem idealModules_cast_inclusion (X : Scheme.{0})
    (A B : X.IdealSheafData) (h : A = B) :
    (eqToIso (congrArg (fun J : X.IdealSheafData => J.toModules) h)).hom ≫
      B.toModulesι = A.toModulesι := by
  cases h
  exact Category.id_comp _

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "NATIVE_RECEIVER: literal equality-transport inclusion passed"
  h.flush

/-- Only the three existing original ideal-inclusion identities. -/
theorem verticalOriginalIdealKernelIso_inclusion {X Y Z : Scheme.{0}}
    (i : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : i.ker = j.ker) :
    (originalClosedImmersion_idealModulesIso i ≪≫
      eqToIso (congrArg (fun J : X.IdealSheafData => J.toModules) h) ≪≫
      (originalClosedImmersion_idealModulesIso j).symm).hom ≫
        immersionIdealInclusion j = immersionIdealInclusion i := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_RECEIVER: exact statement elaborated"
    h.flush
  have hi : (originalClosedImmersion_idealModulesIso i).hom ≫
      i.ker.toModulesι = immersionIdealInclusion i :=
    originalClosedIdealIso_inclusion i
  have hj : (originalClosedImmersion_idealModulesIso j).inv ≫
      immersionIdealInclusion j = j.ker.toModulesι :=
    originalClosedIdealIso_inv_inclusion j
  have hc := idealModules_cast_inclusion X i.ker j.ker h
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_RECEIVER: three fully typed existing identities elaborated"
    h.flush
  calc
    _ = (originalClosedImmersion_idealModulesIso i).hom ≫
        (eqToIso (congrArg (fun J : X.IdealSheafData => J.toModules) h)).hom ≫
          ((originalClosedImmersion_idealModulesIso j).inv ≫
            immersionIdealInclusion j) := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (originalClosedImmersion_idealModulesIso i).hom ≫
        (eqToIso (congrArg (fun J : X.IdealSheafData => J.toModules) h)).hom ≫
          j.ker.toModulesι := congrArg (fun f =>
            (originalClosedImmersion_idealModulesIso i).hom ≫
              (eqToIso (congrArg (fun J : X.IdealSheafData => J.toModules) h)).hom ≫ f) hj
    _ = (originalClosedImmersion_idealModulesIso i).hom ≫ i.ker.toModulesι :=
      congrArg (fun f => (originalClosedImmersion_idealModulesIso i).hom ≫ f) hc
    _ = immersionIdealInclusion i := hi

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalOriginalIdealKernelIso_inclusion
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
