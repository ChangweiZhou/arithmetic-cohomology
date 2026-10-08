import RequestProject.Parshin.Genus3MixedGraph.Tau
import RequestProject.Parshin.Genus3MixedGraph.Base

/-! Exact electrical epsilon and defect of the actual finite networks.
Identifying electrical epsilon with an admissible curve invariant remains
a separate standard geometric input. No Quillen saving is inferred. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.Genus3MixedGraph

def epsilon (x y : ℝ) (p : Vertex) : ℝ := (512/129)*tau x y p + theta x y/258
def epsilonClosed (x y : ℝ) : ℝ := 8*(337*x^2+4936*x*y+12072*y^2)/(387*(x+4*y))

theorem epsilon_closed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    epsilon x y p = epsilonClosed x y := by
  have hd : x+4*y ≠ 0 := by positivity
  rw [epsilon, tau_closed hx hy, theta_closed hd]
  unfold tauClosed thetaClosed epsilonClosed
  generalize hD : x+4*y = d at *
  field_simp [hd]
  ring

def defect (x y : ℝ) (p : Vertex) : ℝ :=
  delta x y + epsilon x y p - 64*(baseDelta x y + baseEpsilon x y 0)

def defectClosed (x y : ℝ) : ℝ :=
  -8*(891*x^2+4088*x*y+2856*y^2)/(129*(x+4*y))

theorem defect_closed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    defect x y p = defectClosed x y := by
  have hd : x+4*y ≠ 0 := by positivity
  rw [defect, delta_value, epsilon_closed hx hy, baseDelta_value, baseEpsilon_value hx hy]
  unfold epsilonClosed defectClosed
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

theorem defect_interaction {x y : ℝ} (hd : x+4*y ≠ 0) :
    defectClosed x y = -(2376/43)*x - (1904/43)*y + 1520*x*y/(129*(x+4*y)) := by
  unfold defectClosed
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

theorem defect_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    defect x y p + (1904/43)*(x+y) = -8*x*(177*x+518*y)/(129*(x+4*y)) := by
  have hd : x+4*y ≠ 0 := by positivity
  rw [defect_closed hx hy]
  unfold defectClosed
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

theorem defect_strict_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    defect x y p < -(1904/43)*(x+y) := by
  have he := defect_gap hx hy p
  have hpos : 0 < 8*x*(177*x+518*y)/(129*(x+4*y)) := by positivity
  have hneg : -8*x*(177*x+518*y)/(129*(x+4*y)) < 0 := by
    convert neg_neg_of_pos hpos using 1 <;> ring
  linarith

theorem defect_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) : defect x y p < 0 := by
  have h := defect_strict_upper hx hy p
  have hpos : 0 < (1904/43:ℝ)*(x+y) := by positivity
  linarith

theorem defect_reference_independent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : Vertex) :
    defect x y p = defect x y q := by rw [defect_closed hx hy, defect_closed hx hy]

theorem thetaClosed_loop_boundary {x : ℝ} (hx : x ≠ 0) : thetaClosed x 0 = 512*x := by
  unfold thetaClosed
  field_simp [hx]
  ring
theorem thetaClosed_bridge_boundary {y : ℝ} (hy : y ≠ 0) : thetaClosed 0 y = 12672*y := by
  unfold thetaClosed
  field_simp [hy]
  ring
theorem tauClosed_loop_boundary {x : ℝ} (hx : x ≠ 0) : tauClosed x 0 = 241*x/192 := by
  unfold tauClosed
  field_simp [hx]
  ring
theorem tauClosed_bridge_boundary {y : ℝ} (hy : y ≠ 0) : tauClosed 0 y = 107*y/32 := by
  unfold tauClosed
  field_simp [hy]
  ring
theorem epsilonClosed_loop_boundary {x : ℝ} (hx : x ≠ 0) : epsilonClosed x 0 = 2696*x/387 := by
  unfold epsilonClosed
  field_simp [hx]
  ring
theorem epsilonClosed_bridge_boundary {y : ℝ} (hy : y ≠ 0) : epsilonClosed 0 y = 8048*y/129 := by
  unfold epsilonClosed
  field_simp [hy]
  ring
theorem defectClosed_loop_boundary {x : ℝ} (hx : x ≠ 0) : defectClosed x 0 = -(2376/43)*x := by
  unfold defectClosed
  field_simp [hx]
  ring
theorem defectClosed_bridge_boundary {y : ℝ} (hy : y ≠ 0) : defectClosed 0 y = -(1904/43)*y := by
  unfold defectClosed
  field_simp [hy]
  ring

/-- The positive interaction proves nonadditivity throughout the mixed cone. -/
theorem defect_not_additive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    defectClosed x 0 + defectClosed 0 y < defect x y p := by
  have hd : x+4*y ≠ 0 := by positivity
  rw [defect_closed hx hy, defect_interaction hd,
    defectClosed_loop_boundary hx.ne', defectClosed_bridge_boundary hy.ne']
  have h : 0 < 1520*x*y/(129*(x+4*y)) := by positivity
  linarith

end ArithCoh.Parshin.Genus3MixedGraph
