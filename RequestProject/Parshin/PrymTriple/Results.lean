module
public import RequestProject.Parshin.PrymTriple.Orders
public import RequestProject.Parshin.PrymTriple.Fixed
public import RequestProject.Parshin.PrymTriple.Pivots
public import RequestProject.Parshin.PrymTriple.Target
public import RequestProject.Parshin.PrymTriple.ModelAlgebra
public import RequestProject.Parshin.PrymTriple.Charts
public import RequestProject.Parshin.PrymTriple.Canonical
public import RequestProject.Parshin.PrymTriple.SourceFrames
public import RequestProject.Parshin.PrymTriple.Ideals
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem full_stable_fitting (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) :
    Envelope.minorIdeal (stableFinMatrix r b C)=⊤ :=
  fitting_top_of_surjective _ (every_triple_surjective r hr0 hr b C hC h)

theorem full_raw_fitting (r : R) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) :
    Envelope.minorIdeal (fullFinMatrix (branches r b C))=⊤ :=
  fitting_top_of_surjective _ (every_triple_raw_surjective r b C hC h)

theorem full_orders_zero (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) :
    idealOrder (Envelope.minorIdeal (stableFinMatrix r b C))=0 ∧
      idealOrder (Envelope.minorIdeal (fullFinMatrix (branches r b C)))=0 := by
  rw [full_stable_fitting r hr0 hr b C hC h,full_raw_fitting r b C hC h]
  have he : idealOrder (⊤ : Ideal R)=0 := by
    rw [←Ideal.span_singleton_one,idealOrder_span,addVal_one]
  exact ⟨he,he⟩

end ArithCoh.Parshin.PrymTriple
