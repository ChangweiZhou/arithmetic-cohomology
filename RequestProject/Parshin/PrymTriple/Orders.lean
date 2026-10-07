module
public import RequestProject.Parshin.PrymTriple.Raw
public import RequestProject.Parshin.PrymTriple.Grade
public import RequestProject.Parshin.PrymTriple.Labels
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed PrymDesign IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem good_stable_order (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) (z : Label × Label) (hz : z∈goodLabels) :
    addVal R ((stablePacket r b C).submatrix id (goodSelection z hz)).det=
      grade C z*addVal R r :=
  good_stable_order_of_grade_nonnegative r hr0 hr b C hC h z hz (grade_nonnegative C hC z hz)

/-- A unit detector exists at every triple placement; its columns are selected
from the constructed stable packet. -/
theorem every_triple_surjective (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) :
    Function.Surjective (stableFinMatrix r b C).mulVec := by
  have hc := (census C hC).1
  have hp : (goodLabels.filter (fun z => 2*internalEdges C z=2 ∧ hodgeChanges C z=0 ∧ grade C z=0)).Nonempty :=
    Finset.card_pos.mp (by rw [hc]; decide)
  obtain ⟨z,hz⟩ := hp
  obtain ⟨hzg,_,_,hg⟩ := Finset.mem_filter.mp hz
  let s : Fin 6 → Fin 189 := fun j => columnEquiv (goodSelection z hzg j)
  apply PrymUniversal.surjective_of_unit_minor _ s
  have he : (stableFinMatrix r b C).submatrix id s=
      (stablePacket r b C).submatrix id (goodSelection z hzg) := by
    ext i j; simp [s,stableFinMatrix,Matrix.submatrix_apply]
  rw [he]
  apply addVal_eq_zero_iff.mp
  rw [good_stable_order r hr0 hr b C hC h z hzg,hg]; simp

end ArithCoh.Parshin.PrymTriple
