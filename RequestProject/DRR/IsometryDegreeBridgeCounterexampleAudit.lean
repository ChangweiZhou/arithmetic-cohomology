import RequestProject.DRR.IsometryDegreeBridgeCounterexample
#print axioms ArithCoh.DRR.Isometry.no_universal_isometryDegreeBridge

-- The assembly quarantine now targets the historical type only.
example : ¬ Nonempty ArithCoh.DRR.Isometry.LegacyUniversalDegreeBridge := by
  rintro ⟨B⟩
  exact ArithCoh.DRR.Isometry.no_universal_isometryDegreeBridge B
