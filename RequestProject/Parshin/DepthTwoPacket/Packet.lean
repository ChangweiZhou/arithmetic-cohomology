import RequestProject.Parshin.DepthTwoPacket.Module
import RequestProject.Parshin.DepthTwoPacket.Certificates
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Model

theorem even_filter_card (pred : Fin 16 → Bool)
    (h : ∀ z, pred z=true → evenIndex z) :
    (Finset.univ.filter (fun z => pred z)).card=
      (Finset.univ.filter (fun i : Fin 4 => pred (evenCode i))).card := by
  have he : Finset.univ.filter (fun z => pred z)=
      (Finset.univ.filter (fun i : Fin 4 => pred (evenCode i))).image evenCode := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := (evenCode_range z).mp (h z hz)
      exact ⟨i,hz,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact hi
  rw [he,Finset.card_image_of_injective _ evenCode_injective]

theorem all_tail_bound (p : Index) (b : Plane) : (spanSet p ∩ tailSet b).card ≤ 2 := by
  have h : ∀ z, member p (tail b z)=true → evenIndex z := by
    intro z hz
    have he : span p (recover p (tail b z))=tail b z := of_decide_eq_true hz
    have hh := short_vectors p (recover p (tail b z))
    rw [he] at hh
    exact (tail_even b z).mp (hh (tail_in_W b z))
  rw [tail_intersection_card,even_filter_card _ h]
  have hr : (Finset.univ.filter (fun i : Fin 4 => member p (tail b (evenCode i))))=
      (Finset.univ.filter (fun i : Fin 4 => member p (tail (binaryPlane (reducePlane b)) (evenCode i)))) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [even_tail_reduction b i]
  rw [hr]
  exact small_counts p (reducePlane b)

def basisMap (p : Index) : (Fin 3 → ZMod 4) →ₗ[ZMod 4] V where
  toFun w k := w 0*rows p 0 k+w 1*rows p 1 k+w 2*rows p 2 k
  map_add' := by intro x y; funext i; dsimp; ring
  map_smul' := by intro a x; funext i; dsimp; ring

theorem basisMap_pivot (p : Index) (w : Fin 3 → ZMod 4) (i : Fin 3) :
    basisMap p w (pivot p i)=w i := by
  fin_cases i <;> simp [basisMap,pivot_identity]

theorem basisMap_injective (p : Index) : Function.Injective (basisMap p) := by
  intro a b h
  funext i
  have hh := congrFun h (pivot p i)
  simpa only [basisMap_pivot] using hh

theorem span_code (p : Index) (w : Fin 3 → ZMod 4) :
    span p (code (w 0) (w 1) (w 2))=basisMap p w := by
  funext i
  have hh := decode_code (w 0) (w 1) (w 2)
  simp only [span,basisMap,LinearMap.coe_mk,AddHom.coe_mk,hh.1,hh.2.1,hh.2.2]

theorem basisMap_image (p : Index) : Finset.univ.image (basisMap p)=spanSet p := by
  ext v
  simp only [spanSet,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨w,rfl⟩; exact ⟨code (w 0) (w 1) (w 2),span_code p w⟩
  · rintro ⟨c,rfl⟩; exact ⟨coord c,rfl⟩

structure FreeLagrangian (s : Finset V) where
  frame : (Fin 3 → ZMod 4) →ₗ[ZMod 4] V
  injective : Function.Injective frame
  image_eq : Finset.univ.image frame=s
  isotropic : ∀ x ∈ s, ∀ y ∈ s, pair x y=0

def IntrinsicPacket (s : Finset V) : Prop :=
  Nonempty (FreeLagrangian s) ∧ (s ∩ Uset).card=2 ∧
    ∀ b : Plane, (s ∩ tailSet b).card ≤ 2

theorem certified_member (p : Index) : IntrinsicPacket (spanSet p) := by
  refine ⟨⟨⟨basisMap p,basisMap_injective p,basisMap_image p,spanSet_isotropic p⟩⟩,?_,all_tail_bound p⟩
  rw [u_intersection_card]
  exact u_counts p

def setSignature (s : Finset V) : ℕ := ∑ v ∈ s,pointHash v

theorem set_signature (p : Index) : setSignature (spanSet p)=stamp p := by
  rw [setSignature,spanSet,Finset.sum_image]
  · exact signatures p
  · intro a ha b hb h; exact span_injective p h

theorem spanSets_distinct : Function.Injective spanSet := by
  intro a b h
  have hh := congrArg setSignature h
  rw [set_signature,set_signature] at hh
  have hi := congrArg unstamp hh
  simpa only [restore_stamp] using hi

def certifiedPacket : Finset (Finset V) := Finset.univ.image spanSet

theorem certifiedPacket_card : certifiedPacket.card=576 := by
  rw [certifiedPacket,Finset.card_image_of_injective _ spanSets_distinct]
  rfl

theorem certifiedPacket_sound : ∀ s ∈ certifiedPacket, IntrinsicPacket s := by
  intro s hs
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
  exact certified_member p

theorem intrinsic_nonempty : ∃ s, IntrinsicPacket s := ⟨spanSet 0,certified_member 0⟩
end ArithCoh.Parshin.DepthTwoPacket.Model
