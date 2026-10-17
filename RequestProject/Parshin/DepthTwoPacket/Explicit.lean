import RequestProject.Parshin.DepthTwoPacket.Packet
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model

def explicitSpan (c : Coeff) : V := ![0,coord c 0,coord c 1,2*coord c 2,2*coord c 1,coord c 2]
def explicitSet : Finset V := Finset.univ.image explicitSpan

theorem explicit_left_inverse (c : Coeff) :
    code (explicitSpan c 1) (explicitSpan c 2) (explicitSpan c 5)=c := encode_coord c

theorem explicit_injective : Function.Injective explicitSpan := by
  intro a b h
  have hh := congrArg (fun v : V => code (v 1) (v 2) (v 5)) h
  simpa only [explicit_left_inverse] using hh

theorem explicit_card : explicitSet.card=64 := by
  rw [explicitSet,Finset.card_image_of_injective _ explicit_injective]
  rfl

theorem explicit_inside_first : ∀ c, member 0 (explicitSpan c)=true := by decide +kernel

theorem explicit_eq_first : explicitSet=spanSet 0 := by
  have hs : explicitSet ⊆ spanSet 0 := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    exact (membership _ _).mpr (explicit_inside_first c)
  apply Finset.eq_of_subset_of_card_le hs
  rw [span_card,explicit_card]

theorem explicit_in_packet : IntrinsicPacket explicitSet := by
  rw [explicit_eq_first]
  exact certified_member 0

theorem explicit_all_tails (b : Plane) : (explicitSet ∩ tailSet b).card ≤ 2 :=
  explicit_in_packet.2.2 b
end ArithCoh.Parshin.DepthTwoPacket.Model
