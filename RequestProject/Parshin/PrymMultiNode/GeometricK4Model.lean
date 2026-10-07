import RequestProject.Parshin.PrymMultiNode.Census
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.PrymMultiNode

/-- Edge order is 12,13,23,01,02,03. The four sign edges form the cut
between the two ordinary-edge components {0,1} and {2,3}. -/
def fourCutGhost : Vector 6 := ![1,1,0,0,1,1]
def fourCutNodeCharacters : Vector 3 := ![1,1,0]

theorem fourCut_sign_pattern :
    (fun i => dot fourCutNodeCharacters (k4Cycles i)) = fourCutGhost := by decide +kernel

theorem fourCut_ghost_nonzero : fourCutGhost ≠ 0 := by decide +kernel

theorem fourCut_fixes_root_label (p : Vector 3) :
    ghostAction k4Cycles fourCutGhost (p,fourCutNodeCharacters) =
      (p,fourCutNodeCharacters) := by
  have hz : ∀ j : Fin 3,
      (∑ i : Fin 6, fourCutGhost i * dot fourCutNodeCharacters (k4Cycles i) *
        k4Cycles i j) = 0 := by decide +kernel
  apply Prod.ext
  · funext j
    change p j + (∑ i : Fin 6, fourCutGhost i * dot fourCutNodeCharacters (k4Cycles i) *
      k4Cycles i j) = p j
    rw [hz j, add_zero]
  · rfl

/-- The four-cycle sign-root model has one constant section on each rational
component. The two ordinary nodes are 01 and23; sign nodes impose no
invariant-fiber matching. The geometric realization of these coordinates
is separate from the linear algebra formalized here. -/
def fourCycleMatching : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun s := ![s 0 - s 1, s 2 - s 3]
  map_add' s t := by funext j; fin_cases j <;> simp <;> ring
  map_smul' a s := by funext j; fin_cases j <;> simp <;> ring

abbrev FourCycleSections := LinearMap.ker fourCycleMatching

theorem fourCycleSections_iff (s : Fin 4 → ℚ) :
    s ∈ FourCycleSections ↔ s 0 = s 1 ∧ s 2 = s 3 := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · have hh := congrFun h 0
      simpa [fourCycleMatching, sub_eq_zero] using hh
    · have hh := congrFun h 1
      simpa [fourCycleMatching, sub_eq_zero] using hh
  · rintro ⟨h0,h1⟩
    funext j; fin_cases j <;> simp [fourCycleMatching,h0,h1]

def fourCycleCoordinates : (ℚ × ℚ) ≃ₗ[ℚ] FourCycleSections where
  toFun x := ⟨![x.1,x.1,x.2,x.2], by
    rw [fourCycleSections_iff]; simp⟩
  invFun s := (s.val 0,s.val 2)
  left_inv x := rfl
  right_inv s := by
    apply Subtype.ext
    have hs := (fourCycleSections_iff s.val).mp s.property
    funext j; fin_cases j <;> simp [hs.1,hs.2]
  map_add' x y := by
    apply Subtype.ext
    funext j; fin_cases j <;> rfl
  map_smul' a x := by
    apply Subtype.ext
    funext j; fin_cases j <;> rfl

theorem fourCycleSections_rank : Module.finrank ℚ FourCycleSections = 2 := by
  rw [← fourCycleCoordinates.finrank_eq]
  simp [Module.finrank_prod]

/-- Component gauge for the ghost product crossing the four-cycle cut. -/
def fourCycleGauge (s : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![s 0,s 1,-s 2,-s 3]

theorem fourCycleGauge_preserves_matching (s : Fin 4 → ℚ)
    (hs : s ∈ FourCycleSections) : fourCycleGauge s ∈ FourCycleSections := by
  rw [fourCycleSections_iff] at hs ⊢
  simpa [fourCycleGauge] using And.intro hs.1 (congrArg Neg.neg hs.2)

def fourCycleSectionGhost (s : FourCycleSections) : FourCycleSections :=
  ⟨fourCycleGauge s.val, fourCycleGauge_preserves_matching s.val s.property⟩

theorem fourCycleSectionGhost_coordinates (x : ℚ × ℚ) :
    fourCycleSectionGhost (fourCycleCoordinates x) = fourCycleCoordinates (x.1,-x.2) := by
  apply Subtype.ext
  funext j; fin_cases j <;> rfl

theorem fourCycleSectionGhost_involutive : Function.Involutive fourCycleSectionGhost := by
  intro s
  apply Subtype.ext
  funext j; fin_cases j <;> simp [fourCycleSectionGhost,fourCycleGauge]

def fourCycleSquareGhost : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1,-1,1]

/-- Symmetric-square coordinates obtained by multiplying linear polynomial
functions on the section-parameter space, in the basis x²,xy,y².
These are source coordinates, not asserted independent multiplication
images on the normalized curve components. -/
def sectionProduct (x y : ℚ × ℚ) : Fin 3 → ℚ :=
  ![x.1*y.1,x.1*y.2+x.2*y.1,x.2*y.2]

/-- Actual componentwise products in the constant-section normalization
model. Sections supported on the two ordinary-edge components have
disjoint support, so the mixed source coordinate maps to zero. -/
def componentProduct (s t : FourCycleSections) : Fin 4 → ℚ :=
  fun i => s.val i * t.val i

theorem componentProduct_coordinates (x y : ℚ × ℚ) :
    componentProduct (fourCycleCoordinates x) (fourCycleCoordinates y) =
      ![x.1*y.1,x.1*y.1,x.2*y.2,x.2*y.2] := by
  funext i; fin_cases i <;> rfl

theorem disjoint_section_component_product :
    componentProduct (fourCycleCoordinates (1,0)) (fourCycleCoordinates (0,1)) = 0 := by
  rw [componentProduct_coordinates]
  funext i; fin_cases i <;> norm_num

/-- The linear multiplication image on component coordinates. The xy
source coordinate is omitted because its supported-section product is zero. -/
def componentMultiplication : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun c := ![c 0,c 0,c 2,c 2]
  map_add' c d := by funext i; fin_cases i <;> rfl
  map_smul' a c := by funext i; fin_cases i <;> rfl

theorem componentMultiplication_sectionProduct (x y : ℚ × ℚ) :
    componentMultiplication (sectionProduct x y) =
      componentProduct (fourCycleCoordinates x) (fourCycleCoordinates y) := by
  rw [componentProduct_coordinates]
  funext i; fin_cases i <;> rfl

theorem mixed_coordinate_in_multiplication_kernel :
    ![0,1,0] ∈ LinearMap.ker componentMultiplication := by
  rw [LinearMap.mem_ker]
  funext i; fin_cases i <;> simp [componentMultiplication]

theorem sectionProduct_basis :
    sectionProduct (1,0) (1,0) = ![1,0,0] ∧
    sectionProduct (1,0) (0,1) = ![0,1,0] ∧
    sectionProduct (0,1) (0,1) = ![0,0,1] := by norm_num [sectionProduct]

theorem sectionProduct_ghost (x y : ℚ × ℚ) :
    sectionProduct (x.1,-x.2) (y.1,-y.2) =
      fourCycleSquareGhost.mulVec (sectionProduct x y) := by
  funext j
  fin_cases j
  all_goals simp [sectionProduct,fourCycleSquareGhost,Matrix.mulVec_diagonal]
  all_goals ring

theorem fourCycleSquareGhost_trace : Matrix.trace fourCycleSquareGhost = 1 := by
  norm_num [fourCycleSquareGhost,Matrix.trace,Fin.sum_univ_succ]

theorem fourCycleSquareGhost_determinant : fourCycleSquareGhost.det = -1 := by
  norm_num [fourCycleSquareGhost,Matrix.det_diagonal,Fin.prod_univ_succ]

theorem fourCycleSquareGhost_not_identity : fourCycleSquareGhost ≠ 1 := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 1 1) h
  norm_num [fourCycleSquareGhost] at hh

end ArithCoh.Parshin.PrymMultiNode
