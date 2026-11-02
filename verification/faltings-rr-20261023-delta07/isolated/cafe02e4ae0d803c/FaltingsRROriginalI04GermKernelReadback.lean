import RequestProject.Faltings.Calculus.IdealSheafStalkComap

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Move the existing ideal-sheaf equality through its fixed affine germ
before substituting the original geometric data. No geometric premise is added. -/
theorem originalIdealSheaf_germ_kernelReadback
    {Y : Scheme} {I J : Y.IdealSheafData}
    (y : Y) (U : Y.affineOpens) (hy : y ∈ U.1)
    {A : Ideal (Y.presheaf.stalk y)}
    (hI : I = J)
    (hA : A = (I.ideal U).map (Y.presheaf.germ U.1 y hy).hom) :
    (J.ideal U).map (Y.presheaf.germ U.1 y hy).hom = A := by
  cases hI
  exact hA.symm

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ABSTRACT I04 GERM KERNEL READBACK RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction
#check @ArithCoh.Faltings.RiemannRochConstruction.originalIdealSheaf_germ_kernelReadback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalIdealSheaf_germ_kernelReadback
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalIdealSheaf_germ_kernelReadback] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
