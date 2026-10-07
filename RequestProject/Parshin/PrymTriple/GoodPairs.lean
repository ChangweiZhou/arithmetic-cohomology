module
public import RequestProject.Parshin.PrymTriple.PolynomialColumns
public import RequestProject.Parshin.PrymTriple.Regime
public import RequestProject.Parshin.PrymTriple.Weights
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed PrymDesign Polynomial

theorem exists_label_frame (z : Label × Label) (hz : z∈goodLabels) :
    ∃ l : Fin 8 ≃ Fin 8, z.1={l 0,l 1} ∧ z.2={l 0,l 2,l 3,l 4} := by
  obtain ⟨hprod,hsep⟩ := Finset.mem_filter.mp hz
  obtain ⟨hI,hJ⟩ := Finset.mem_product.mp hprod
  have hic : z.1.card=2 := (Finset.mem_powersetCard.mp hI).2
  have hjc : z.2.card=4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
  obtain ⟨a,b,ha,haj,hb,hbj,hab,heI,hrest,hrest'⟩ := split_label_data hic hjc hsep
  have hAJ : z.1 ∩ z.2={a} := by
    rw [heI]; ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hBJ : z.1 \ z.2={b} := by
    rw [heI]; ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    aesop
  let A := (z.2.erase a).orderEmbOfFin hrest
  let B := (z.2ᶜ.erase b).orderEmbOfFin hrest'
  have hA (i : Fin 3) : A i ≠ a ∧ A i ∈ z.2 :=
    Finset.mem_erase.mp ((z.2.erase a).orderEmbOfFin_mem hrest i)
  have hB (i : Fin 3) : B i ≠ b ∧ B i ∉ z.2 := by
    have h := Finset.mem_erase.mp ((z.2ᶜ.erase b).orderEmbOfFin_mem hrest' i)
    exact ⟨h.1,Finset.mem_compl.mp h.2⟩
  let f : Fin 8 → Fin 8 := ![a,b,A 0,A 1,A 2,B 0,B 1,B 2]
  have hu3 : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide
  have hu8 : (Finset.univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide
  have hJA : z.2={a,A 0,A 1,A 2} := by
    have he := (z.2.erase a).image_orderEmbOfFin_univ hrest
    have hh := Finset.insert_erase haj
    rw [← he] at hh
    simpa only [hu3,Finset.image_insert,Finset.image_singleton] using hh.symm
  have hJB : z.2ᶜ={b,B 0,B 1,B 2} := by
    have he := (z.2ᶜ.erase b).image_orderEmbOfFin_univ hrest'
    have hh := Finset.insert_erase (Finset.mem_compl.mpr hbj)
    rw [← he] at hh
    simpa only [hu3,Finset.image_insert,Finset.image_singleton] using hh.symm
  have himage : Finset.univ.image f=Finset.univ := by
    have he : Finset.univ.image f=z.2 ∪ z.2ᶜ := by
      rw [hu8,hJB,hJA]
      simp only [Finset.image_insert,Finset.image_singleton]
      change {a,b,A 0,A 1,A 2,B 0,B 1,B 2} =
        {a,A 0,A 1,A 2} ∪ {b,B 0,B 1,B 2}
      ext v
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    rw [he,Finset.union_compl]
  have hf : Function.Surjective f := by
    intro v
    have hv : v ∈ Finset.univ.image f := himage.symm ▸ Finset.mem_univ v
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
    exact ⟨i,hi⟩
  let l := Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr hf,hf⟩
  refine ⟨l,?_,?_⟩
  · simpa [l,f] using heI
  · simpa [l,f] using hJA

def labelFrame (z : Label × Label) (hz : z∈goodLabels) : Fin 8 ≃ Fin 8 :=
  Classical.choose (exists_label_frame z hz)

theorem labelFrame_spec (z : Label × Label) (hz : z∈goodLabels) :
    z.1={labelFrame z hz 0,labelFrame z hz 1} ∧
      z.2={labelFrame z hz 0,labelFrame z hz 2,labelFrame z hz 3,labelFrame z hz 4} :=
  Classical.choose_spec (exists_label_frame z hz)

theorem labelFrame_complement (z : Label × Label) (hz : z∈goodLabels) :
    z.2ᶜ={labelFrame z hz 1,labelFrame z hz 5,labelFrame z hz 6,labelFrame z hz 7} := by
  let l := labelFrame z hz
  have hj : z.2={l 0,l 2,l 3,l 4} := (labelFrame_spec z hz).2
  change z.2ᶜ={l 1,l 5,l 6,l 7}
  ext x
  obtain ⟨k,rfl⟩ := l.surjective x
  fin_cases k <;> simp [hj,l.injective.eq_iff]

theorem labelFrame_support (z : Label × Label) (hz : z∈goodLabels) :
    rawSupport (labelFrame z hz)=pairSupport z.1 z.2 := by
  let l := labelFrame z hz
  have hi : z.1={l 0,l 1} := (labelFrame_spec z hz).1
  have hj : z.2={l 0,l 2,l 3,l 4} := (labelFrame_spec z hz).2
  have hc : z.2ᶜ={l 1,l 5,l 6,l 7} := labelFrame_complement z hz
  have hA : z.1∩z.2={l 0} := by
    ext x; obtain ⟨k,rfl⟩ := l.surjective x
    fin_cases k <;> simp [hi,hj,l.injective.eq_iff]
  have hB : z.1\z.2={l 1} := by
    ext x; obtain ⟨k,rfl⟩ := l.surjective x
    fin_cases k <;> simp [hi,hj,l.injective.eq_iff]
  have hu : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  unfold pairSupport
  rw [hA,hB,Finset.singleton_biUnion,Finset.singleton_biUnion,hc,hj]
  simp [rawSupport,rawEdge,leftEnd,rightEnd,hu,Finset.pair_comm]
  ext e; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]; tauto

variable {R : Type*} [CommRing R]

def sortedPair (a b : Fin 8) (h : a≠b) : PairIndex :=
  if hab : a<b then ⟨(a,b),hab⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩

theorem sortedPair_set (a b : Fin 8) (h : a≠b) :
    ({(sortedPair a b h).val.1,(sortedPair a b h).val.2}:Label)={a,b} := by
  unfold sortedPair; split <;> simp [Finset.pair_comm]

theorem sortedPair_column (x : Fin 8 → R) (a b : Fin 8) (h : a≠b) (k : Fin 3) :
    qColumn (x (sortedPair a b h).val.1) (x (sortedPair a b h).val.2) k=qColumn (x a) (x b) k := by
  unfold sortedPair; split
  · rfl
  · exact qColumn_swap _ _ _

def goodSelection (z : Label × Label) (hz : z∈goodLabels) : Fin 6 → PacketIndex :=
  let l := labelFrame z hz
  let p := sortedPair (l 0) (l 1) (l.injective.ne (by decide))
  let Q : FourIndex := ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2⟩
  ![.inl (p,0),.inl (p,1),.inl (p,2),.inr (Q,0),.inr (Q,1),.inr (Q,2)]


theorem good_raw_matrix (a : Fin 8 → R) (z : Label × Label) (hz : z∈goodLabels) :
    (fullPacket a).submatrix id (goodSelection z hz)=branchMatrix (a ∘ labelFrame z hz) := by
  let l := labelFrame z hz
  let p := sortedPair (l 0) (l 1) (l.injective.ne (by decide))
  let Q : FourIndex := ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2⟩
  have hm : (fullPacket a).submatrix id (goodSelection z hz)=jointMatrix (a (l 0)) (a (l 1))
      (orderedQuartic a z.2 (four_card Q)) (orderedQuartic a z.2ᶜ (by
        rw [Finset.card_compl,four_card Q]; decide)) := by
    ext i j
    fin_cases j
    · have hq := congrFun (sortedPair_column a (l 0) (l 1) (l.injective.ne (by decide)) 0) i
      fin_cases i <;> simpa [goodSelection,fullPacket,fullColumn,jointMatrix,qColumn,l] using hq
    · have hq := congrFun (sortedPair_column a (l 0) (l 1) (l.injective.ne (by decide)) 1) i
      fin_cases i <;> simpa [goodSelection,fullPacket,fullColumn,jointMatrix,qColumn,l] using hq
    · have hq := congrFun (sortedPair_column a (l 0) (l 1) (l.injective.ne (by decide)) 2) i
      fin_cases i <;> simpa [goodSelection,fullPacket,fullColumn,jointMatrix,qColumn,l] using hq
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  rw [hm,orderedQuartic_frame a l _ _ (labelFrame_spec z hz).2,
    orderedQuartic_frame_complement a l _ _ (labelFrame_complement z hz)]
  rfl

theorem good_weights (C : Label) (z : Label × Label) (hz : z∈goodLabels) :
    (∑ j,weight C (goodSelection z hz j))=3*hodgeChanges C z := by
  let l := labelFrame z hz
  have hi := (labelFrame_spec z hz).1
  have hp := sortedPair_set (l 0) (l 1) (l.injective.ne (by decide))
  have he : ({(sortedPair (l 0) (l 1) (l.injective.ne (by decide))).val.1,
      (sortedPair (l 0) (l 1) (l.injective.ne (by decide))).val.2}:Label)=z.1 := hp.trans hi.symm
  have h : pairWeight C z.1 0+pairWeight C z.1 1+pairWeight C z.1 2=
      3*(if hit C z.1=0 then 1 else 0) := by
    simpa [Fin.sum_univ_succ,add_assoc] using pair_weights_sum C z.1
  have h' : fourWeight C z.2 0+fourWeight C z.2 1+fourWeight C z.2 2=
      3*(if hit C z.2=0 ∨ hit C z.2=3 then 1 else 0) := by
    simpa [Fin.sum_univ_succ,add_assoc] using four_weights_sum C z.2
  change ({(sortedPair (labelFrame z hz 0) (labelFrame z hz 1) (by exact (labelFrame z hz).injective.ne (by decide))).val.1,
    (sortedPair (labelFrame z hz 0) (labelFrame z hz 1) (by exact (labelFrame z hz).injective.ne (by decide))).val.2}:Label)=z.1 at he
  simp only [goodSelection,weight,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,he]
  change pairWeight C z.1 0+(pairWeight C z.1 1+(pairWeight C z.1 2+
    (fourWeight C z.2 0+(fourWeight C z.2 1+(fourWeight C z.2 2+0)))))=_
  change _=3*((if hit C z.1=0 then 1 else 0)+(if hit C z.2=0 ∨ hit C z.2=3 then 1 else 0))
  omega

end ArithCoh.Parshin.PrymTriple
