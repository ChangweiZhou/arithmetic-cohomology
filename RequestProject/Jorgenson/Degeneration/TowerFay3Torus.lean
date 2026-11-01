module

public import RequestProject.Jorgenson.Degeneration.TowerFay3Data
public import RequestProject.Jorgenson.Degeneration.TowerFay3TorusExact
public import RequestProject.Jorgenson.Degeneration.TowerTorusArcPackage

/-!
# The base case of route D: `TowerFay3` on the flat torus

* `torusFay2Q d : TowerFay2 (torusLevel d)`: the bottom-level data with the **explicit** arc package
  `torusArcPackage d` (`TowerFay2Torus.torusFay2` takes its arcs by `Classical.choice` from the arc
  residual, so their geometry is not available);
* `torusRadial d : RadialAvoid (torusLevel d) (torusFay2Q d)`: the marking loops (on `Im W = b/8`
  and on `Re W = 1/4`) avoid the whole marked chart domains (`|W − p| < 2ε = 1/8` around points
  `p` with `Re p ∈ {1/2, 1}`, `b/4 ≤ Im p ≤ 3b/4`), hence their radial segments; the base arc (at
  heights `[3b/4, 3b/4 + 1/16]`) avoids the reserved chart domains (heights `≤ b/2 − 3/4`);
* `torusExact d`: (S1) relative to the marking loops (`smoothExactRel_torus`);
* **`torusFay3 d : TowerFay3 (torusLevel d)`**, `torusFayLevel3`, and the route-D tower
  `syncTower3 hR hE hRad = syncLevel3 hR hE hRad torusFayLevel3`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.TowerTorusBase ArithCoh.Jorgenson.Degeneration.TowerFay2
open ArithCoh.Jorgenson.Degeneration.TowerTorusArc

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

variable {b : ℝ} {hb : 0 < b} {d : ℕ}

/-! ### Geometry of the marking loops -/

/-- A point of a marked chart domain is the image of a flat point within `2ε` of the centre. -/
theorem markedChart_source_near {k : Bool × Bool} {p : ℂ} {P : FlatTorus}
    (hP : P ∈ (markedChart b hb k p).source) :
    ∃ W', ‖W' - p‖ < 2 * eps b ∧ proj b hb W' = P := by
  obtain ⟨hs, hbl⟩ := markedChart_source b hb hP
  refine ⟨torusChart 0 b hb k P, ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_eq_norm] at hbl
  · rw [← torusChart_symm_eq_proj b hb k]; exact (torusChart 0 b hb k).left_inv hs

/-- **The marking loops avoid a marked chart domain** centred at `p` with `Re p ∈ {1/2, 1}` and
`b/4 ≤ Im p ≤ 3b/4` (`2 ≤ b`). -/
theorem loops_avoid_marked (hb2 : 2 ≤ b) {k : Bool × Bool} {p : ℂ}
    (hre : p.re = 1 / 2 ∨ p.re = 1) (him1 : b / 4 ≤ p.im) (him2 : p.im ≤ 3 * b / 4) :
    Disjoint (loopImage ((towerTorusMarkingQ b hb d).a ())) (markedChart b hb k p).source ∧
      Disjoint (loopImage ((towerTorusMarkingQ b hb d).b ())) (markedChart b hb k p).source := by
  have he := eps_of_one_le (b := b) (by linarith)
  constructor
  · rw [Set.disjoint_left]
    intro P hP hQ
    obtain ⟨W', hW', hWP⟩ := aLoop_image hP
    obtain ⟨W, hW, hWQ⟩ := markedChart_source_near hQ
    rw [he] at hW
    have h1 := (Complex.abs_im_le_norm (W - p)).trans_lt hW
    rw [sub_im, abs_lt] at h1
    exact proj_ne_of_im_gap (W := W) (W' := W') 0 (by rw [hW']; push_cast; linarith)
      (by rw [hW']; push_cast; linarith) (hWQ.trans hWP.symm)
  · rw [Set.disjoint_left]
    intro P hP hQ
    obtain ⟨W', hW', hWP⟩ := bLoop_image hP
    obtain ⟨W, hW, hWQ⟩ := markedChart_source_near hQ
    rw [he] at hW
    have h1 := (Complex.abs_re_le_norm (W - p)).trans_lt hW
    rw [sub_re, abs_lt] at h1
    rcases hre with hr | hr <;>
    exact proj_ne_of_re_gap (W := W) (W' := W') (by rw [hW']; linarith) (by rw [hW']; linarith)
      (hWQ.trans hWP.symm)

variable (hbd : (d : ℝ) + 2 ≤ b)
include hbd

theorem two_le_b : (2 : ℝ) ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith

/-- The marking loops avoid the old marked chart domains. -/
theorem loops_avoid_base (x : Unit ⊕ Unit) :
    Disjoint (chainImage (markingLoops (towerTorusMarkingQ b hb d) x).chain)
      (pairSources (torusBase b hb)) := by
  have hb2 := two_le_b hbd
  have h1 := loops_avoid_marked (hb := hb) (d := d) hb2 (k := (false, true)) (p := pt₁ b)
    (by simp) (by simp; linarith) (by simp)
  have h2 := loops_avoid_marked (hb := hb) (d := d) hb2 (k := (true, true)) (p := pt₂ b)
    (by simp) (by simp; linarith) (by simp)
  rw [pairSources, Set.disjoint_union_right]
  rcases x with ⟨⟩ | ⟨⟩
  · exact ⟨h1.1, h2.1⟩
  · exact ⟨h1.2, h2.2⟩

/-- The marking loops avoid the reserved chart domains. -/
theorem loops_avoid_reserved (k : Fin d) (x : Unit ⊕ Unit) :
    Disjoint (chainImage (markingLoops (towerTorusMarkingQ b hb d) x).chain)
      (pairSources (torusReservedBaseR b hb hbd k)) := by
  have hb2 := two_le_b hbd
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  have h1 := loops_avoid_marked (hb := hb) (d := d) hb2 (k := (false, false))
    (p := rpt b d k false) (by simp) (by simp; linarith) (by simp; linarith)
  have h2 := loops_avoid_marked (hb := hb) (d := d) hb2 (k := (true, false))
    (p := rpt b d k true) (by simp) (by simp; linarith) (by simp; linarith)
  rw [pairSources, Set.disjoint_union_right]
  rcases x with ⟨⟩ | ⟨⟩
  · exact ⟨h1.1, h2.1⟩
  · exact ⟨h1.2, h2.2⟩

/-- The old (base) arc avoids the reserved chart domains. -/
theorem oldArc_avoid_reserved (k : Fin d) :
    Disjoint (arcGeomQ (oldSpec b hb d) (one_le_b hbd)).image
      (pairSources (torusReservedBaseR b hb hbd k)) := by
  have hb2 := two_le_b hbd
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  have hh : (oldSpec b hb d).h = 3 * b / 4 := rfl
  rw [pairSources, Set.disjoint_union_right]
  constructor
  · refine arc_avoid_marked _ (one_le_b hbd) (k := (false, false)) (p := rpt b d k false) 0 ?_ ?_
      <;> rw [hh, rpt_im] <;> push_cast <;> linarith
  · refine arc_avoid_marked _ (one_le_b hbd) (k := (true, false)) (p := rpt b d k true) 0 ?_ ?_
      <;> rw [hh, rpt_im] <;> push_cast <;> linarith

omit hbd

/-! ### The bottom level -/

variable (d)

/-- **The bottom-level `TowerFay2` data with the explicit arc package.** -/
def torusFay2Q : TowerFay2 (torusLevel d) where
  toTowerFay := torusFay d
  oldB := torusOldB d
  oldR := torusOldR d
  arcs := torusArcPackage d

/-- **Radial avoidance at the bottom level.** -/
theorem torusRadial : RadialAvoid (torusLevel d) (torusFay2Q d) where
  loopsB x := disjoint_pairRadial_of_pairSources (loops_avoid_base (towerB_le d) x)
  loopsR k x := disjoint_pairRadial_of_pairSources (loops_avoid_reserved (towerB_le d) k x)
  arcB k := disjoint_pairRadial_of_pairSources (oldArc_avoid_reserved (towerB_le d) k)

/-- **(S1) at the bottom level.** -/
theorem torusExact :
    ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike.SmoothExactRel (torusLevel d).S
      (markingLoops (torusFay2Q d).mB) :=
  smoothExactRel_torus (towerB d) (towerB_pos d) d

/-- **The route-D data of the bottom level.** -/
def torusFay3 : TowerFay3 (torusLevel d) where
  toTowerFay2 := torusFay2Q d
  radial := torusRadial d
  exact := torusExact d

theorem torusFay3_toTowerFay2 : (torusFay3 d).toTowerFay2 = torusFay2Q d := rfl

/-- The bottom route-D level. -/
def torusFayLevel3 : FayLevel3 1 d := ⟨torusLevel d, torusFay3 d⟩

/-- **The route-D tower over the flat torus**, from the step residuals and the two route-D step
requirements. -/
def syncTower3 (hR : StepResiduals) (hE : StepExact) (hRad : StepRadial) (j r : ℕ) :
    FayLevel3 (1 + j) r :=
  syncLevel3 hR hE hRad torusFayLevel3 j r

end ArithCoh.Jorgenson.Degeneration.TowerFay3
