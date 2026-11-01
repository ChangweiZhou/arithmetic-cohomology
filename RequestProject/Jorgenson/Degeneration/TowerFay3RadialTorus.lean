module

public import RequestProject.Jorgenson.Degeneration.TowerFay3Torus
public import RequestProject.Jorgenson.Degeneration.PairOneGenusTwoTransfer
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1

/-!
# The Hodge input on the flat torus with reserved pairs

* `torusAtlasR_genus`: `genus (torusAtlasR b hb d) = 1` (the charts of `torusBaseAtlas b hb` are
  charts of `torusAtlasR b hb d`, `PairOne.sub_genus`, and `torus_genus`);
* `torusAtlasR_hodge`: `HodgeDecompositionExistsSmooth (torusAtlasR b hb d)`, from (S1)
  `smoothExactRel_torus` relative to the two loops of `towerTorusMarkingQ`;
* `torusLevel_hodge`: the same at the bottom level, via `TowerFay3.hodge (torusFay3 d)`.
-/

@[expose] public noncomputable section

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-- **The genus of the marked flat torus with `d` reserved pairs is `1`.** -/
theorem torusAtlasR_genus : ArithCoh.Theta.genus (torusAtlasR b hb d) = 1 := by
  rw [← ArithCoh.Jorgenson.Degeneration.PairOne.sub_genus (U := torusAtlasR b hb d)
    (S := torusBaseAtlas b hb) (e := Sum.inl) (fun _ => rfl)]
  exact ArithCoh.Jorgenson.Degeneration.PairZero.torus_genus b hb

/-- **The Hodge input on the marked flat torus with `d` reserved pairs.** -/
theorem torusAtlasR_hodge : ArithCoh.Theta.HodgeDecompositionExistsSmooth (torusAtlasR b hb d) := by
  refine hodgeDecompositionExistsSmooth_of_smoothExactRel (towerTorusLoops b hb d)
    (smoothExactRel_torus b hb d) ?_
  rw [torusAtlasR_genus]; rfl

/-- **The Hodge input at the bottom level**, via `TowerFay3.hodge`. -/
theorem torusLevel_hodge : ArithCoh.Theta.HodgeDecompositionExistsSmooth (torusLevel d).S :=
  (torusFay3 d).hodge (torusAtlasR_genus _ _ d)

end ArithCoh.Jorgenson.Degeneration.TowerFay3
