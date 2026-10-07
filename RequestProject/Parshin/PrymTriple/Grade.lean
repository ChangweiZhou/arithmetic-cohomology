module
public import RequestProject.Parshin.PrymTriple.SupportOrders
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed PrymDesign IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem good_stable_order_of_grade_nonnegative (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) (z : Label × Label) (hz : z∈goodLabels)
    (hp : 2≤2*internalEdges C z+3*hodgeChanges C z) :
    addVal R ((stablePacket r b C).submatrix id (goodSelection z hz)).det=
      grade C z*addVal R r := by
  have hn : addVal R r≠⊤ := fun hh => hr0 (addVal_eq_top_iff.mp hh)
  have hl := stable_minor_order r b C hC (goodSelection z hz)
  rw [good_raw_order r hr b C h z hz,good_weights] at hl
  have hg : grade C z+2=2*internalEdges C z+3*hodgeChanges C z := by
    unfold grade; omega
  have he : 2*addVal R r+addVal R ((stablePacket r b C).submatrix id (goodSelection z hz)).det=
      2*addVal R r+grade C z*addVal R r := by
    rw [hl]
    have hh := congrArg (fun k : ℕ => (k:ℕ∞)) hg
    push_cast at hh
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [←add_mul,←hh,add_mul]
    ring
  have h2 : (2:ℕ∞)*addVal R r≠⊤ := WithTop.mul_ne_top (by simp) hn
  exact ENat.add_right_injective_of_ne_top h2 he

end ArithCoh.Parshin.PrymTriple
