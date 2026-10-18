import RequestProject.Parshin.UnitCentre.Content
import Mathlib.RingTheory.Flat.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.UnitCentre
open Polynomial

instance quadraticRing_nontrivial : Nontrivial QuadraticRing := by
  apply AdjoinRoot.nontrivial
  have hd : (X^2-X+1 : ℤ[X]).degree=2 := by compute_degree!
  rw [hd]
  norm_num

abbrev universalPacket := Packet (X:ArithmeticBase) universalRho

theorem universal_packet_rank : Module.finrank ArithmeticBase universalPacket=12 :=
  packet_finrank X universalRho

theorem universal_canonical_content :
    Petri_branch.rowMinorIdeal (canonicalEvaluation (X:ArithmeticBase) universalRho)=⊤ :=
  canonical_full_content X universalRho

theorem universal_quadratic_content :
    Petri_branch.rowMinorIdeal (quadraticEvaluation (X:ArithmeticBase) universalRho)=⊤ :=
  quadratic_full_content X universalRho universal_relation

variable {R : Type*} [CommRing R] [Nontrivial R]
theorem fibre_flat (A r c b : R) : Module.Flat R (Fibre A r c b) := by
  letI : Module.Free R (Fibre A r c b) := Module.Free.of_basis (fibreBasis A r c b)
  infer_instance

theorem packet_flat (A r : R) : Module.Flat R (Packet A r) := by
  letI : Module.Free R (Packet A r) := Module.Free.of_basis (packetBasis A r)
  infer_instance
end ArithCoh.Parshin.UnitCentre
