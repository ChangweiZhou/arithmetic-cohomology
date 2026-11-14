module

public import RequestProject.Jorgenson.Degeneration.PlumbingCentralKernel
public import Mathlib.Topology.Separation.Hausdorff

/-! # The central plumbing fiber is the two-point quotient of the base

For a compact fixed normalization, its actual central-fiber map induces a
homeomorphism from the quotient identifying just the two marked points.
Continuity, surjectivity and the exact equality kernel have all been proved
for the actual quotient total space; no central-fiber identification is an
assumed datum.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The relation identifying exactly the marked pair, with all other points
remaining distinct. Its equivalence laws follow from the proved kernel. -/
def centralNodeSetoid (B : BaseCharts X) : Setoid X where
  r x y := x = y ∨ (x = B.firstMarkedPoint ∧ y = B.secondMarkedPoint) ∨
    (x = B.secondMarkedPoint ∧ y = B.firstMarkedPoint)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun {x y} h => (centralNormalization_eq_iff B y x).mp
      ((centralNormalization_eq_iff B x y).mpr h).symm,
    fun {x y z} hxy hyz => (centralNormalization_eq_iff B x z).mp
      (((centralNormalization_eq_iff B x y).mpr hxy).trans
        ((centralNormalization_eq_iff B y z).mpr hyz))⟩

def centralQuotientMap (B : BaseCharts X) : Quotient (centralNodeSetoid B) → TotalFiber B nodeZero :=
  Quotient.lift (centralNormalization B) (fun x y h => (centralNormalization_eq_iff B x y).mpr h)

theorem centralQuotient_continuous (B : BaseCharts X) : Continuous (centralQuotientMap B) :=
  (centralNormalization_continuous B).quotient_lift
    (fun x y h => (centralNormalization_eq_iff B x y).mpr h)

theorem centralQuotient_bijective (B : BaseCharts X) : Function.Bijective (centralQuotientMap B) := by
  constructor
  · intro p q h
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y => exact Quotient.sound ((centralNormalization_eq_iff B x y).mp h)
  · intro p
    obtain ⟨x, hx⟩ := centralNormalization_surjective B p
    exact ⟨Quotient.mk _ x, hx⟩

/-- The actual global central fiber is the compact normalization with its
two distinct marked points identified. -/
def centralQuotientHomeomorph (B : BaseCharts X) [CompactSpace X] :
    Quotient (centralNodeSetoid B) ≃ₜ TotalFiber B nodeZero :=
  (Equiv.ofBijective (centralQuotientMap B) (centralQuotient_bijective B)).toHomeomorphOfContinuousClosed
    (centralQuotient_continuous B) (centralQuotient_continuous B).isClosedMap

theorem centralQuotientHomeomorph_apply (B : BaseCharts X) [CompactSpace X] (x : X) :
    centralQuotientHomeomorph B (Quotient.mk _ x) = centralNormalization B x := rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
