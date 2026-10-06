module
public import RequestProject.Parshin.PrymMixed.Minors
public import Mathlib.Data.Finset.Sort
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymPair PrymBoundary
variable {R : Type*} [CommRing R]

abbrev PairIndex := {ij : Fin 8 × Fin 8 // ij.1 < ij.2}
abbrev QIndex := PairIndex × Fin 3
abbrev FourIndex := {S : Label // S ∈ fourLabels}
abbrev PacketIndex := QIndex ⊕ (FourIndex × Fin 3)

def qColumn (a b : R) (k : Fin 3) : Six R :=
  match k.val with
  | 0 => ![a*b,-(a+b),1,0,0,0]
  | 1 => ![0,a*b,-(a+b),1,0,0]
  | _ => ![0,0,a*b,-(a+b),1,0]
def oddColumn : Six R := ![0,0,0,0,0,1]

def rawImage (a : Fin 8 → R) : Submodule R (Six R) :=
  Submodule.span R (Set.range (fun z : QIndex => qColumn (a z.1.val.1) (a z.1.val.2) z.2) ∪ {oddColumn})

def orderedQuartic (a : Fin 8 → R) (S : Label) (hS : S.card=4) : Fin 5 → R :=
  let l := S.orderEmbOfFin hS
  quartic (a (l 0)) (rootsCubic (a (l 1)) (a (l 2)) (a (l 3)))

theorem four_card (S : FourIndex) : S.val.card=4 := by
  have h := S.property
  simp only [fourLabels,Finset.mem_filter,Finset.mem_powersetCard] at h
  exact h.1.2

def fullColumn (a : Fin 8 → R) : PacketIndex → Six R
  | Sum.inl z => qColumn (a z.1.val.1) (a z.1.val.2) z.2
  | Sum.inr (S,k) =>
    if k=0 then extended (orderedQuartic a S.val (by
      exact four_card S))
    else if k=1 then extended (orderedQuartic a S.valᶜ (by
      have hS : S.val.card=4 := by
        exact four_card S
      rw [Finset.card_compl,hS]; decide))
    else oddColumn

def fullPacket (a : Fin 8 → R) : Matrix (Fin 6) PacketIndex R := fun i j => fullColumn a j i

theorem packet_column_count : Fintype.card PacketIndex=189 := by decide

theorem qColumn_swap (a b : R) (k : Fin 3) : qColumn a b k=qColumn b a k := by
  ext i; fin_cases k <;> fin_cases i <;> simp [qColumn] <;> ring

theorem q_mem (a : Fin 8 → R) (i j : Fin 8) (hij : i ≠ j) (k : Fin 3) :
    qColumn (a i) (a j) k ∈ rawImage a := by
  by_cases ht : i<j
  · exact Submodule.subset_span (Or.inl (Set.mem_range.mpr ⟨(⟨(i,j),ht⟩,k),rfl⟩))
  · have hjt : j < i := lt_of_le_of_ne (le_of_not_gt ht) hij.symm
    rw [qColumn_swap]
    exact Submodule.subset_span (Or.inl (Set.mem_range.mpr ⟨(⟨(j,i),hjt⟩,k),rfl⟩))

theorem odd_mem (a : Fin 8 → R) : (oddColumn : Six R) ∈ rawImage a :=
  Submodule.subset_span (Or.inr (Set.mem_singleton _))

theorem quartic_compression (a b c d : R) :
    extended (quartic a (rootsCubic b c d))=
      (c*d) • qColumn a b 0 - (c+d) • qColumn a b 1 + qColumn a b 2 := by
  ext i; fin_cases i <;> simp [extended,quartic,rootsCubic,qColumn] <;> ring

theorem quartic_mem (a : Fin 8 → R) (S : Label) (hS : S.card=4) :
    extended (orderedQuartic a S hS) ∈ rawImage a := by
  unfold orderedQuartic
  rw [quartic_compression]
  have hij : S.orderEmbOfFin hS 0 ≠ S.orderEmbOfFin hS 1 :=
    (S.orderEmbOfFin hS).injective.ne (by decide)
  exact (rawImage a).add_mem ((rawImage a).sub_mem
    ((rawImage a).smul_mem _ (q_mem a _ _ hij 0))
    ((rawImage a).smul_mem _ (q_mem a _ _ hij 1))) (q_mem a _ _ hij 2)

/-- The actual 189-column coefficient image is compressed without deleting
any mixed minor or assuming its generic rank. -/
theorem full_image_compression (a : Fin 8 → R) : LinearMap.range (fullPacket a).mulVecLin=rawImage a := by
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases j with z | ⟨S,k⟩
    · exact q_mem a _ _ (ne_of_lt z.1.property) z.2
    · fin_cases k
      · change extended (orderedQuartic a _ _) ∈ rawImage a
        exact quartic_mem a _ _
      · change extended (orderedQuartic a _ _) ∈ rawImage a
        exact quartic_mem a _ _
      · exact odd_mem a
  · apply Submodule.span_le.mpr
    rintro x (hx | hx)
    · obtain ⟨z,rfl⟩ := hx
      exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl z,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      let S : FourIndex := ⟨{0,1,2,3},by decide⟩
      exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr (S,2),by
        ext i; simp [fullPacket,Matrix.col,fullColumn]⟩)

theorem q_evaluation (a b x : R) (k : Fin 3) :
    evaluate x (qColumn a b k)=(x-a)*(x-b)*x^(k.val) := by
  fin_cases k <;> simp [evaluate,qColumn] <;> ring
end ArithCoh.Parshin.PrymMixed
