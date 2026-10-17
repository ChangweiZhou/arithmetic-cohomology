import RequestProject.Parshin.DepthTwoPacket.Packet
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Model

/-- A module symmetry preserving the distinguished elliptic subgroup and
permuting all compatible tails. Establishing these properties for geometric
Galois/monodromy actions is separate from their formal transport consequence. -/
structure PacketSymmetry where
  linear : V ≃ₗ[ZMod 4] V
  multiplier : ZMod 4
  pairing : ∀ x y, pair (linear x) (linear y)=multiplier*pair x y
  fixed_U : Uset.image linear=Uset
  tails : Equiv.Perm Plane
  tail_image : ∀ b, (tailSet b).image linear=tailSet (tails b)

theorem image_inter_card (s t : Finset V) (e : V ≃ₗ[ZMod 4] V) :
    (s.image e ∩ t.image e).card=(s ∩ t).card := by
  have he : s.image e ∩ t.image e=(s ∩ t).image e := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
      have hh : y=x := e.injective he
      subst y
      exact ⟨x,⟨hx,hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩
  rw [he,Finset.card_image_of_injective _ e.injective]

def transportedFrame (e : PacketSymmetry) {s : Finset V} (f : FreeLagrangian s) :
    FreeLagrangian (s.image e.linear) where
  frame := e.linear.toLinearMap.comp f.frame
  injective := e.linear.injective.comp f.injective
  image_eq := by
    have hh := congrArg (fun t : Finset V => t.image e.linear) f.image_eq
    change (Finset.univ.image f.frame).image e.linear=s.image e.linear at hh
    rw [Finset.image_image] at hh
    exact hh
  isotropic := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [e.pairing,f.isotropic a ha b hb,mul_zero]

theorem packet_preserved (e : PacketSymmetry) {s : Finset V} (h : IntrinsicPacket s) :
    IntrinsicPacket (s.image e.linear) := by
  obtain ⟨⟨f⟩,hu,ht⟩ := h
  refine ⟨⟨transportedFrame e f⟩,?_,?_⟩
  · rw [← e.fixed_U,image_inter_card,hu]
  · intro b
    have hb := e.tail_image (e.tails.symm b)
    simp only [Equiv.apply_symm_apply] at hb
    rw [← hb,image_inter_card]
    exact ht _
end ArithCoh.Parshin.DepthTwoPacket.Model
