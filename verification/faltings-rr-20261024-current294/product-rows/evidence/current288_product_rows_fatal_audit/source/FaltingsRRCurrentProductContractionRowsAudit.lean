import FaltingsRROriginalProductContractionRows
import Lean

/-! Full original public type and fatal standard-axiom audit only. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original row-contraction audit requires ordinary kernel checking"
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalContraction_rowSquares
  unless (← Lean.getEnv).contains name do
    throwError "Missing original row-contraction declaration {name}"
  let err ← IO.getStderr
  err.putStrLn s!"PRODUCT_ROWS TYPE BEGIN {name}"
  err.flush
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  err.putStrLn s!"PRODUCT_ROWS TYPE RETURNED {name}"
  err.flush
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in original row-contraction declaration {name}: {axioms}"
  err.putStrLn s!"PRODUCT_ROWS AXIOMS RETURNED {name}"
  err.flush
