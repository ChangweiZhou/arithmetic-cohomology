import RequestProject.Parshin.Genus3MixedGraph.Results
import RequestProject.Parshin.PrymOneNodeBosonization.NodeRR

/-! The mixed Quillen/RR ledger is conditional on individual metrized
comparisons. It retains every error and does not manufacture a geometric
intrinsic-to-character isometry from two formal profiles. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph
open PrymArakelovSeparating PrymSeparatingRR PrymOneNodeBosonization

def baseCoefficient (x y : ℝ) : ℝ := 11*x/108 + 2*y/9
def correctedCoefficient (x y : ℝ) : ℝ := (31*x-60*y)/108
def rawCoefficient (x y : ℝ) : ℝ := -(71*x+420*y)/756
def sectorCoefficient (x y : ℝ) : ℝ := 68*x/27+128*y/9
def anomalyClosed (x y : ℝ) : ℝ :=
  -2*(117*x^2+992*x*y+2856*y^2)/(387*(x+4*y))

theorem correctedCoefficient_exact (x y : ℝ) :
    correctedCoefficient x y = x+y-7*baseCoefficient x y := by
  unfold correctedCoefficient baseCoefficient
  ring

theorem rawCoefficient_exact (x y : ℝ) :
    -(13*baseCoefficient x y-(x+y)) +
      (2/21)*(63*baseCoefficient x y-4*x) = rawCoefficient x y := by
  unfold baseCoefficient rawCoefficient
  ring

theorem correctedCoefficient_sign (x y : ℝ) :
    0 < correctedCoefficient x y ↔ 60*y < 31*x := by
  unfold correctedCoefficient
  constructor <;> intro h <;> linarith

theorem correctedCoefficient_zero (x y : ℝ) :
    correctedCoefficient x y = 0 ↔ 31*x = 60*y := by
  unfold correctedCoefficient
  constructor <;> intro h <;> linarith

theorem correctedCoefficient_two_one : correctedCoefficient 2 1 = 1/54 := by
  norm_num [correctedCoefficient]
theorem correctedCoefficient_two_two : correctedCoefficient 2 2 = -29/54 := by
  norm_num [correctedCoefficient]

theorem negative_defect_positive_cost (p : Vertex) :
    defect 2 1 p < 0 ∧ 0 < correctedCoefficient 2 1 := by
  exact ⟨defect_neg (by norm_num) (by norm_num) p, by rw [correctedCoefficient_two_one]; norm_num⟩

theorem negative_defect_negative_cost (p : Vertex) :
    defect 2 2 p < 0 ∧ correctedCoefficient 2 2 < 0 := by
  exact ⟨defect_neg (by norm_num) (by norm_num) p, by rw [correctedCoefficient_two_two]; norm_num⟩

/-- A no-go for the stated direct implication, not a counterexample to BMY. -/
theorem graph_negativity_does_not_force_packet_nonpositive (p : Vertex) :
    ¬(∀ x y : ℝ, 0 < x → 0 < y → defect x y p < 0 → correctedCoefficient x y ≤ 0) := by
  intro h
  have he := h 2 1 (by norm_num) (by norm_num) (negative_defect_positive_cost p).1
  rw [correctedCoefficient_two_one] at he
  norm_num at he

theorem anomaly_exact {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    64*baseCoefficient x y + defect x y p/12 - sectorCoefficient x y =
      defect x y p/12 + 4*x := by
  unfold baseCoefficient sectorCoefficient
  ring

theorem anomaly_closed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    defect x y p/12+4*x = anomalyClosed x y := by
  have hd : x+4*y ≠ 0 := by positivity
  rw [defect_closed hx hy]
  unfold defectClosed anomalyClosed
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

theorem anomaly_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : anomalyClosed x y < 0 := by
  unfold anomalyClosed
  apply div_neg_of_neg_of_pos
  · have h : 0 < 2*(117*x^2+992*x*y+2856*y^2) := by positivity
    convert neg_neg_of_pos h using 1 <;> ring
  · positivity

theorem anomaly_loop_boundary {x : ℝ} (hx : x ≠ 0) : anomalyClosed x 0 = -(26/43)*x := by
  unfold anomalyClosed
  field_simp [hx]
  ring
theorem anomaly_bridge_boundary {y : ℝ} (hy : y ≠ 0) : anomalyClosed 0 y = -(476/129)*y := by
  unfold anomalyClosed
  field_simp [hy]
  ring

section Profiles
variable {X : Type*} {l : Filter X} {L : X → ℝ}

theorem base_quillen_from_hodge_delta (x y c : ℝ)
    {hodge deltaQ base : X → ℝ}
    (hH : LogExpansion l L hodge 0 (1/2))
    (hD : LogExpansion l L deltaQ (11*x/9+8*y/3) (-6))
    (hCompare : ∀ᶠ z in l, 12*base z = 12*hodge z+deltaQ z+c) :
    LogExpansion l L base (baseCoefficient x y) 0 := by
  have h := logExpansion_add (logExpansion_smul hH 12) hD
  have hq := expansion_from_twelfth h (expansion_const l L c) hCompare
  convert hq using 1 <;> dsimp [baseCoefficient] <;> ring

theorem ramified_vertical_profile (x : ℝ) {vertical : Fin 63 → X → ℝ}
    (ramified : Finset (Fin 63)) (hCard : ramified.card=32)
    (hV : ∀ i, LogExpansion l L (vertical i) (if i∈ramified then -x/4 else 0) 0) :
    LogExpansion l L (fun z => ∑ i, vertical i z) (-8*x) 0 := by
  classical
  have h := expansion_sum hV
  have hs : (∑ i : Fin 63, if i∈ramified then -x/4 else 0) = -8*x := by
    rw [Finset.sum_ite]
    simp [hCard]
    ring
  rw [hs] at h
  simpa only [Finset.sum_const_zero] using h

theorem root_sum_profile (x y : ℝ) {base : X → ℝ}
    {roots vertical errors : Fin 63 → X → ℝ}
    (hBase : LogExpansion l L base (baseCoefficient x y) 0)
    (hV : LogExpansion l L (fun z => ∑ i, vertical i z) (-8*x) 0)
    (hError : ∀ i, LogExpansion l L (errors i) 0 0)
    (hRoots : ∀ᶠ z in l, ∀ i, 12*roots i z = 12*base z+6*vertical i z+errors i z) :
    LogExpansion l L (fun z => ∑ i, roots i z) ((29*x+168*y)/12) 0 := by
  have he := expansion_sum hError
  simp only [Finset.sum_const_zero] at he
  have h := logExpansion_add
    (logExpansion_add (logExpansion_smul hBase 63) (logExpansion_smul hV (1/2)))
    (logExpansion_smul he (1/12))
  have hs : 63*baseCoefficient x y + (1/2)*(-8*x) + (1/12)*0 = (29*x+168*y)/12 := by
    unfold baseCoefficient
    ring
  rw [hs] at h
  norm_num only [mul_zero, add_zero] at h
  apply expansion_congr h
  filter_upwards [hRoots] with z hz
  have ha := node_root_sum_exact (base z) (fun i => roots i z)
    (fun i => vertical i z) (fun i => errors i z) hz
  linarith

theorem target_profile (x y : ℝ) {base target error : X → ℝ}
    (hBase : LogExpansion l L base (baseCoefficient x y) 0)
    (hError : LogExpansion l L error 0 0)
    (hTarget : ∀ᶠ z in l,
      12*target z = 156*base z-12*(x+y)*L z+error z) :
    LogExpansion l L target ((35*x+204*y)/108) 0 := by
  have hL : LogExpansion l L L 1 0 := ⟨0,le_rfl,Eventually.of_forall (by intro z; simp)⟩
  have h := expansion_from_twelfth
    (logExpansion_sub (logExpansion_smul hBase 156) (logExpansion_smul hL (12*(x+y))))
    hError (by simpa only [mul_assoc] using hTarget)
  convert h using 1 <;> dsimp [baseCoefficient] <;> ring

/-- Full correlated correction, retaining even unbounded individual errors.
Only the base profile and the actual twelfth-power relations are assumed. -/
theorem full_corrected_cost_profile (x y : ℝ)
    {base target targetError : X → ℝ} {roots vertical errors : Fin 63 → X → ℝ}
    (hBase : LogExpansion l L base (baseCoefficient x y) 0)
    (hRoots : ∀ᶠ z in l, ∀ i, 12*roots i z = 12*base z+6*vertical i z+errors i z)
    (hTarget : ∀ᶠ z in l, 12*target z = 156*base z-12*((x+y)*L z)+targetError z) :
    LogExpansion l L (fun z => nodeCorrectedCost (target z)
      (fun i => roots i z) (fun i => vertical i z) (fun i => errors i z) (targetError z))
      (correctedCoefficient x y) 0 := by
  have hL : LogExpansion l L L 1 0 := ⟨0,le_rfl,Eventually.of_forall (by intro z; simp)⟩
  have h := logExpansion_sub (logExpansion_smul hL (x+y)) (logExpansion_smul hBase 7)
  simp only [mul_one, mul_zero, sub_zero] at h
  rw [← correctedCoefficient_exact] at h
  norm_num only [mul_zero, sub_zero] at h
  apply expansion_congr h
  filter_upwards [hRoots,hTarget] with z hr ht
  exact (node_corrected_cost_exact ((x+y)*L z) (base z) (target z) (targetError z)
    (fun i => roots i z) (fun i => vertical i z) (fun i => errors i z) hr ht).symm

end Profiles
end ArithCoh.Parshin.Genus3MixedGraph
