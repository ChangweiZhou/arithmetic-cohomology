module
public import RequestProject.Parshin.PrymBoundary.Supports
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair

def toricI (K I : Label) : Bool := decide (Disjoint K I)
def toricJ (K J : Label) : Bool := decide (K ⊆ J ∨ K ⊆ Jᶜ)
def statusPairs (K : Label) (u v : Bool) : Finset (Label × Label) :=
  goodLabels.filter (fun z => toricI K z.1=u ∧ toricJ K z.2=v)
/-- The seven determinant edges for a separated pair: the anchor edge
and the three edges from each anchor to the opposite half. -/
def pairSupport (I J : Label) : Finset Edge :=
  ((I ∩ J).biUnion (fun a => Jᶜ.image (fun c => ({a,c} : Edge)))) ∪
    ((I \ J).biUnion (fun b => J.image (fun c => ({b,c} : Edge))))

theorem edge_equality : ∀ a c r s : Fin 8,
    ({a,c} : Edge)={r,s} ↔ (a=r ∧ c=s) ∨ (a=s ∧ c=r) := by decide

theorem support_toric_criterion : ∀ K ∈ twoLabels, ∀ z ∈ goodLabels,
    K ∈ pairSupport z.1 z.2 ↔ toricI K z.1=false ∧ toricJ K z.2=false := by
  intro K hK z hz
  have hkc : K.card=2 := (Finset.mem_powersetCard.mp hK).2
  obtain ⟨r,s,hrs,rfl⟩ := Finset.card_eq_two.mp hkc
  obtain ⟨hprod,hsep⟩ := Finset.mem_filter.mp hz
  obtain ⟨hI,hJ⟩ := Finset.mem_product.mp hprod
  have hic : z.1.card=2 := (Finset.mem_powersetCard.mp hI).2
  have hjc : z.2.card=4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
  obtain ⟨a,b,ha,haj,hb,hbj,hab,heI,hrest,hrest'⟩ := split_label_data hic hjc hsep
  have hA : z.1 ∩ z.2={a} := by
    rw [heI]
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hB : z.1 \ z.2={b} := by
    rw [heI]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hi (anchor : Fin 8) (L : Label) :
      ({r,s} : Edge) ∈ L.image (fun c => ({anchor,c} : Edge)) ↔
        (anchor=r ∧ s ∈ L) ∨ (anchor=s ∧ r ∈ L) := by
    simp only [Finset.mem_image,edge_equality,and_or_left,exists_or]
    simp [and_comm]
  simp only [pairSupport,hA,hB,Finset.singleton_biUnion,Finset.mem_union,hi,Finset.mem_compl]
  simp only [toricI,toricJ,decide_eq_false_iff_not,Finset.disjoint_left,heI,
    Finset.mem_insert,Finset.mem_singleton,Finset.subset_iff,Finset.mem_compl]
  simp only [show a=r ↔ r=a from eq_comm,show b=r ↔ r=b from eq_comm,
    show a=s ↔ s=a from eq_comm,show b=s ↔ s=b from eq_comm,
    show b=a ↔ a=b from eq_comm]
  by_cases hra : r=a <;> by_cases hrb : r=b <;>
    by_cases hsa : s=a <;> by_cases hsb : s=b <;>
    by_cases hrj : r ∈ z.2 <;> by_cases hsj : s ∈ z.2 <;> simp_all <;>
    first | exact ⟨b,fun _ => rfl⟩ | aesop

theorem edge_image_injective (a : Fin 8) : Function.Injective (fun c => ({a,c} : Edge)) := by
  intro c d he
  rcases (edge_equality a c a d).mp he with ⟨_,h⟩ | ⟨ha,hc⟩
  · exact h
  · exact hc.trans ha

theorem support_size : ∀ z ∈ goodLabels, (pairSupport z.1 z.2).card=7 := by
  intro z hz
  obtain ⟨hprod,hsep⟩ := Finset.mem_filter.mp hz
  obtain ⟨hI,hJ⟩ := Finset.mem_product.mp hprod
  have hic : z.1.card=2 := (Finset.mem_powersetCard.mp hI).2
  have hjc : z.2.card=4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
  obtain ⟨a,b,ha,haj,hb,hbj,hab,heI,hrest,hrest'⟩ := split_label_data hic hjc hsep
  have hA : z.1 ∩ z.2={a} := by
    rw [heI]; ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hB : z.1 \ z.2={b} := by
    rw [heI]; ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    aesop
  let A := z.2ᶜ.image (fun c => ({a,c} : Edge))
  let B := z.2.image (fun c => ({b,c} : Edge))
  have he : A ∩ B={({a,b} : Edge)} := by
    ext K
    simp only [A,B,Finset.mem_inter,Finset.mem_image,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨c,hc,rfl⟩,d,hd,hed⟩
      rcases (edge_equality b d a c).mp hed with ⟨hba,_⟩ | ⟨hbc,hda⟩
      · exact False.elim (hab hba.symm)
      · rw [←hbc]
    · intro hK
      subst K
      refine ⟨⟨b,Finset.mem_compl.mpr hbj,rfl⟩,a,haj,?_⟩
      ext x; simp [or_comm]
  have hcA : A.card=4 := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (edge_image_injective a),Finset.card_compl,hjc]
    decide
  have hcB : B.card=4 := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (edge_image_injective b),hjc]
  have hh := Finset.card_union_add_card_inter A B
  rw [he,Finset.card_singleton,hcA,hcB] at hh
  have hshape : pairSupport z.1 z.2=A ∪ B := by
    simp [pairSupport,hA,hB,A,B]
  rw [hshape]
  omega

theorem census_00 : ∀ K ∈ twoLabels, (statusPairs K false false).card=140 := by decide
theorem census_01 : ∀ K ∈ twoLabels, (statusPairs K false true).card=120 := by decide
theorem census_10 : ∀ K ∈ twoLabels, (statusPairs K true false).card=180 := by decide
theorem census_11 : ∀ K ∈ twoLabels, (statusPairs K true true).card=120 := by decide

theorem usable_count : ∀ K ∈ twoLabels,
    (goodLabels.filter (fun z => K ∉ pairSupport z.1 z.2)).card=420 := by
  intro K hK
  have he : goodLabels.filter (fun z => K ∈ pairSupport z.1 z.2)=statusPairs K false false := by
    ext z
    simp only [statusPairs,Finset.mem_filter]
    constructor
    · rintro ⟨hz,hs⟩
      exact ⟨hz,(support_toric_criterion K hK z hz).mp hs⟩
    · rintro ⟨hz,hs⟩
      exact ⟨hz,(support_toric_criterion K hK z hz).mpr hs⟩
  have hh := Finset.card_filter_add_card_filter_not (s := goodLabels)
    (p := fun z => K ∈ pairSupport z.1 z.2)
  rw [he,census_00 K hK,good_pair_count] at hh
  omega

theorem specified_toric_ranks :
    toricI {1,2} {0,1}=false ∧ toricJ {1,2} {0,2,3,4}=false ∧
    toricI {1,2} {2,5}=false ∧ toricJ {1,2} {1,2,3,4}=true := by decide

theorem specified_supports : pairSupport {0,1} {0,2,3,4}=edges₁ ∧
    pairSupport {2,5} {1,2,3,4}=edges₂ := by decide
end ArithCoh.Parshin.PrymBoundary
