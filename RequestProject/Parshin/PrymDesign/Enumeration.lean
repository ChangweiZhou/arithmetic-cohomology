module
public import RequestProject.Parshin.PrymDesign.Frames
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymDesign
open PrymPair PrymBoundary

/-- Construct a relabelling for every good pair from its two anchors and
ordered enumerations of the three leaves on each side. -/
theorem exists_frame (z : Label × Label) (hz : z ∈ goodLabels) :
    ∃ l : Fin 8 ≃ Fin 8, rawSupport l=pairSupport z.1 z.2 := by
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
  refine ⟨l,?_⟩
  have hu7 : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  unfold pairSupport
  rw [hAJ,hBJ,Finset.singleton_biUnion,Finset.singleton_biUnion,hJB,hJA]
  simp [rawSupport,rawEdge,leftEnd,rightEnd,l,f,hu7,Finset.pair_comm]
  ext e
  simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
  tauto

/-- All 560 relabelled determinant frames are supplied by construction. -/
def frames (z : Label × Label) : Fin 8 ≃ Fin 8 :=
  if hz : z ∈ goodLabels then Classical.choose (exists_frame z hz) else Equiv.refl _

theorem frames_support (z : Label × Label) (hz : z ∈ goodLabels) :
    rawSupport (frames z)=pairSupport z.1 z.2 := by
  simp only [frames,dif_pos hz]
  exact Classical.choose_spec (exists_frame z hz)

/-- The norm identity requires no separate assumption about the frame family. -/
theorem canonical_determinant_norm {R : Type*} [CommRing R] (a : Fin 8 → R) :
    (∏ z ∈ goodLabels, (branchMatrix (a ∘ frames z)).det) =
      (∏ z ∈ goodLabels, frameSign (R := R) (frames z)) *
        (discriminant (edgeDifference a))^70 :=
  determinant_norm a frames frames_support
theorem determinant_norm_up_to_sign {R : Type*} [CommRing R] (a : Fin 8 → R) :
    (∏ z ∈ goodLabels, (branchMatrix (a ∘ frames z)).det) =
        (discriminant (edgeDifference a))^70 ∨
    (∏ z ∈ goodLabels, (branchMatrix (a ∘ frames z)).det) =
        -(discriminant (edgeDifference a))^70 := by
  rw [canonical_determinant_norm]
  have hh := product_sign goodLabels (fun z => frameSign (R := R) (frames z))
    (fun z _ => frameSign_eq_one_or_neg_one (frames z))
  rcases hh with hh | hh <;> simp [hh]
end ArithCoh.Parshin.PrymDesign
