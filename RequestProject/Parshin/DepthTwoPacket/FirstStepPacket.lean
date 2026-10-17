import RequestProject.Parshin.DepthTwoPacket.Packet
import RequestProject.Parshin.DepthTwoPacket.FirstStep
import RequestProject.Parshin.DepthTwoPacket.Polarization
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model

theorem firstStep_fixed_card (p : Index) : (firstStep p ∩ Uset).card=2 := by
  rw [firstStep_fixed_intersection,u_intersection_card]
  exact u_counts p

theorem quotient_card_arithmetic (p : Index) : (spanSet p).card/(firstStep p).card=8 := by
  rw [span_card,firstStep_card]

theorem fixed_degree_after_first_step (p : Index) (d : ℤ)
    (polarization : 2*2=((firstStep p ∩ Uset).card:ℤ)*d) : d=2 := by
  rw [firstStep_fixed_card] at polarization
  omega

def uTwo : Finset V := Uset.image (fun v => (2:ZMod 4) • v)
theorem uTwo_card : uTwo.card=4 := by decide +kernel
theorem uTwo_subset_U : uTwo ⊆ Uset := by decide +kernel

theorem old_split_first_impossible (p : Index) : ¬ uTwo ⊆ firstStep p := by
  intro h
  have hs : uTwo ⊆ firstStep p ∩ Uset := by
    intro v hv; exact Finset.mem_inter.mpr ⟨h hv,uTwo_subset_U hv⟩
  have hc := Finset.card_le_card hs
  rw [uTwo_card,firstStep_fixed_card] at hc
  omega
end ArithCoh.Parshin.DepthTwoPacket.Model
