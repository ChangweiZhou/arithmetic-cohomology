import RequestProject.Parshin.IterationEighteen.K4Quartic
import RequestProject.Parshin.IterationEighteen.K4Graph

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ArithCoh.Parshin.IterationEighteen

def nodeCoordinates : Fin 6 → Fin 3 → ℤ :=
  ![![0,0,1],![0,1,0],![1,0,0],![0,1,-1],![1,0,-1],![1,-1,0]]
def nodeEdge : Equiv.Perm (Fin 6) := Equiv.swap 2 3

def lineEquation {R : Type*} [CommRing R] (v : Fin 4) (x : Fin 3 → R) : R :=
  ![x 0,x 1,x 2,x 0+x 1+x 2] v

theorem four_lines_factorization {R : Type*} [CommRing R] (x : Fin 3 → R) :
    fourLines (x 0) (x 1) (x 2)=∏ v : Fin 4, lineEquation v x := by
  simp [fourLines,lineEquation,Fin.prod_univ_succ]
  ring

/-- Exactly the two endpoint lines vanish at each actual residual point.
Thus the actual six-point incidence list is K4, not just a graph label. -/
theorem node_line_incidence (i : Fin 6) (v : Fin 4) :
    lineEquation v (fun j => (nodeCoordinates i j:ZMod 7))=0 ↔
      v=src (nodeEdge i) ∨ v=dst (nodeEdge i) := by
  fin_cases i <;> fin_cases v <;> decide

theorem six_distinct_projective_points (i j : Fin 6)
    (h : ∀ v : Fin 4,
      lineEquation v (fun k => (nodeCoordinates i k:ZMod 7))=0 ↔
      lineEquation v (fun k => (nodeCoordinates j k:ZMod 7))=0) : i=j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [node_line_incidence i 0,node_line_incidence j 0] at h0
  rw [node_line_incidence i 1,node_line_incidence j 1] at h1
  rw [node_line_incidence i 2,node_line_incidence j 2] at h2
  rw [node_line_incidence i 3,node_line_incidence j 3] at h3
  clear h
  fin_cases i <;> fin_cases j <;>
    simp_all [src,dst,nodeEdge,Equiv.swap_apply_def,Fin.ext_iff]

end ArithCoh.Parshin.IterationEighteen
