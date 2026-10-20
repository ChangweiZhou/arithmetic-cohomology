import ActualOriginalThetaConstantCoverPath

run_cmd do
  let env ← Lean.getEnv
  let mut out := ""
  for n in [`Iut.Anabelian.Genuine.pi1EquivC, `Iut.Anabelian.Genuine.pi1EquivC._proof_1] do
    match env.find? n with
    | none => out := out ++ "NOT FOUND: " ++ toString n ++ "\n"
    | some ci =>
      out := out ++ toString n ++ " TYPE RAW\n" ++ reprStr ci.type ++ "\nVALUE RAW\n"
      match ci.value? (allowOpaque := true) with
      | some v => out := out ++ reprStr v ++ "\nVALUE DEBUG\n" ++ toString v ++ "\n\n"
      | none => out := out ++ "NO BODY\n"
  Lean.Elab.Command.liftIO (IO.FS.writeFile
    "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/native-pi1EquivC-source-raw.txt" out)
