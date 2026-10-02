module
public import RequestProject.RelativeCanonical.ConormalBasis
public import RequestProject.RelativeCanonical.RegularSequenceBridge

/-! The conormal basis associated to the actual Mathlib regular sequence. -/
@[expose] public section
noncomputable section
namespace ArithCoh.RelativeCanonical
variable {B : Type*} [CommRing B]

/-- The classes of a regular list are a basis of its genuine conormal module. -/
def listConormalBasis (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) :
    Module.Basis (Fin rs.length) (B ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent := by
  have hreg : RegularEquationFamily rs.length rs.get :=
    regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using h)
  have b := regularConormalBasis rs.get hreg
  have hI : familyIdeal rs.get = Ideal.ofList rs := by
    rw [familyIdeal, ← ofList_ofFn_ideal, List.ofFn_get]
  rw [hI] at b
  exact b

end ArithCoh.RelativeCanonical
