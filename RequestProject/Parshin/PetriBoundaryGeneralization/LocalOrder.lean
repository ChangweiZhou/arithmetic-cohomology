import RequestProject.Parshin.PetriWronskianBoundary.BoundaryPacket
import RequestProject.Parshin.PicardDirectDeligneSection.LocalOrder
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriBoundaryGeneralization
open PetriWronskianBoundary PicardDirectDeligneSection
variable {R : Type*} [CommRing R]
/-- Order of the determinant of the actual six-direction formal packet.
Unit frame factors drop out; extended length avoids hidden finite-length
or DVR assumptions. -/
theorem boundary_packet_order (s : R) (O : Matrix (Fin 4) (Fin 4) R)
    (B : Matrix (Fin 4) (Fin 2) R) (a b c : PowerSeries R)
    (hs : s ∈ nonZeroDivisors R) (hO : IsUnit O.det)
    (ha : IsUnit (PowerSeries.coeff 0 a))
    (hw : wronskian b c ∈ nonZeroDivisors R) :
    Ring.ord R (boundaryPacket s O B a b c).det =
      2*Ring.ord R s+Ring.ord R (wronskian b c) := by
  obtain ⟨u,hu⟩ := hO.mul (ha.pow 2)
  rw [boundaryPacket_det]
  have he : s^2*(O.det*(PowerSeries.coeff 0 a)^2*wronskian b c) =
      (u:R)*(s^2*wronskian b c) := by rw [hu]; ring
  rw [he,order_unit_mul,Ring.ord_mul R hw,order_power s hs 2]
  simp
/-- Transfer to a geometric line coefficient is a named equality input;
this theorem does not assert global Petri sheaf realization. -/
theorem petri_line_order_of_packet (j s : R) (O : Matrix (Fin 4) (Fin 4) R)
    (B : Matrix (Fin 4) (Fin 2) R) (a b c : PowerSeries R)
    (hj : j=(boundaryPacket s O B a b c).det)
    (hs : s ∈ nonZeroDivisors R) (hO : IsUnit O.det)
    (ha : IsUnit (PowerSeries.coeff 0 a)) (hw : wronskian b c ∈ nonZeroDivisors R) :
    Ring.ord R j=2*Ring.ord R s+Ring.ord R (wronskian b c) := by
  rw [hj]
  exact boundary_packet_order s O B a b c hs hO ha hw
end ArithCoh.Parshin.PetriBoundaryGeneralization
