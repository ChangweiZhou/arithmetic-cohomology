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

theorem every_triple_raw_surjective (r : R) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) :
    Function.Surjective (fullFinMatrix (branches r b C)).mulVec := by
  have hc : Cᶜ.card=5 := by rw [Finset.card_compl,(Finset.mem_powersetCard.mp hC).2]; decide
  let l := Cᶜ.orderEmbOfFin hc
  have hout (i : Fin 5) : l i∉C := Finset.mem_compl.mp (Cᶜ.orderEmbOfFin_mem hc i)
  let p : PairIndex := ⟨(l 0,l 1),l.strictMono (by decide)⟩
  let q : PairIndex := ⟨(l 2,l 3),l.strictMono (by decide)⟩
  let Q : FourIndex := ⟨{0,1,2,3},by decide⟩
  let t : Fin 6 → PacketIndex := ![.inl (p,0),.inl (p,1),.inl (p,2),
    .inl (q,0),.inl (q,1),.inr (Q,2)]
  let s : Fin 6 → Fin 189 := fun j => columnEquiv (t j)
  have hm : (fullFinMatrix (branches r b C)).submatrix id s=
      jointMatrix (b (l 0)) (b (l 1)) (quadratic (b (l 2)) (b (l 3)))
        (shiftedQuadratic (b (l 2)) (b (l 3))) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fullFinMatrix,s,t,p,q,Q,Matrix.submatrix_apply,fullPacket,fullColumn,qColumn,
        oddColumn,jointMatrix,quadratic,shiftedQuadratic,branches,hout]
  apply PrymUniversal.surjective_of_unit_minor _ s
  rw [hm,coprime_determinant]
  have hu (i j : Fin 5) (hij : i≠j) : IsUnit (b (l i)-b (l j)) :=
    h.outside_difference _ _ (hout i) (hout j) (l.injective.ne hij)
  exact (((hu 0 2 (by decide)).mul (hu 0 3 (by decide))).mul (hu 1 2 (by decide))).mul
    (hu 1 3 (by decide))


end ArithCoh.Parshin.PrymTriple
