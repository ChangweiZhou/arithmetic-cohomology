import RequestProject.Parshin.PrymTriple.Examples
import RequestProject.Parshin.PrymMixed.Minors

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymMixedTriplePairs
open PrymPair PrymBoundary PrymMixed PrymTriple
variable {R : Type*} [CommRing R]
/-- Exactly the four manuscript Prym blocks, using zero-based root labels. -/
def packetSelection : Fin 12 → PacketIndex :=
  ![.inl (⟨(0,1),by decide⟩,0),.inl (⟨(0,1),by decide⟩,1),
    .inl (⟨(0,1),by decide⟩,2),.inr (⟨{0,2,3,4},by decide⟩,0),
    .inr (⟨{0,2,3,4},by decide⟩,1),.inr (⟨{0,2,3,4},by decide⟩,2),
    .inl (⟨(2,5),by decide⟩,0),.inl (⟨(2,5),by decide⟩,1),
    .inl (⟨(2,5),by decide⟩,2),.inr (⟨{0,5,6,7},by decide⟩,0),
    .inr (⟨{0,5,6,7},by decide⟩,1),.inr (⟨{0,5,6,7},by decide⟩,2)]
def selectedColumns : Fin 6 → Fin 12 := ![0,1,2,4,6,5]
def selectedPacketColumns : Fin 6 → PacketIndex := packetSelection ∘ selectedColumns

def rawMinor (a : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R :=
  (fullPacket a).submatrix id selectedPacketColumns

theorem raw_minor_coordinates (a : Fin 8 → R) : rawMinor a =
    jointMatrix (a 0) (a 1) (quartic (a 1) (rootsCubic (a 5) (a 6) (a 7)))
      (quadratic (a 2) (a 5)) := by
  have hg := orderedQuartic_enumeration a ({0,2,3,4}:Label)ᶜ (by decide)
    (![1,5,6,7]) (by decide) (by decide)
  have hm : rawMinor a = jointMatrix (a 0) (a 1)
      (orderedQuartic a ({0,2,3,4}:Label)ᶜ (by decide))
      (quadratic (a 2) (a 5)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hm,hg]
  rfl

theorem raw_minor_determinant (a : Fin 8 → R) :
    (rawMinor a).det = -(a 0-a 5)*(a 0-a 6)*(a 0-a 7)*(a 1-a 2)*(a 1-a 5) := by
  rw [raw_minor_coordinates,joint_determinant,universal_remainder_determinant]
  simp [quartic,rootsCubic,quadratic,remainder0,remainder1]
  ring

def packet (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 12) R :=
  (stablePacket r b originalCluster).submatrix id packetSelection
def stableMinor (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R :=
  (packet r b).submatrix id selectedColumns

theorem selected_weights : ∀ j, weight originalCluster (selectedPacketColumns j)=0 := by
  decide

theorem stable_minor_determinant [IsDomain R] (r : R) (hr : r≠0) (b : Fin 8 → R) :
    (stableMinor r b).det = -(b 1-b 2)*(r^2*b 0-b 5)*(r^2*b 0-b 6)*
      (r^2*b 0-b 7)*(r^2*b 1-b 5) := by
  have h := stable_minor_identity r b originalCluster (by decide) selectedPacketColumns
  have hs : (stablePacket r b originalCluster).submatrix id selectedPacketColumns =
      stableMinor r b := by rfl
  rw [hs,←rawMinor,raw_minor_determinant] at h
  simp only [selected_weights,Finset.sum_const_zero,pow_zero,mul_one] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [h]
  simp [branches,originalCluster]
  ring
end ArithCoh.Parshin.PrymMixedTriplePairs
