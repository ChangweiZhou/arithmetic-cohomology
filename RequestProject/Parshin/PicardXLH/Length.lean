import RequestProject.Parshin.PicardXLH.Cokernel
import Mathlib.RingTheory.Length
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLH
variable {R : Type*} [CommRing R]

/-- The actual quotient equivalence proves additivity of the two torsion
lengths, including infinite length. The DVR valuation identification is
`LooseEnds.ord_eq_addVal`. -/
theorem petri_cokernel_length (s : R) :
    Module.length R (PetriCoordinates R ⧸ LinearMap.range (petriMul s))=
      2*Module.length R (R ⧸ Ideal.span {s}) := by
  rw [(petriCokernelEquiv s).length_eq]
  change Module.length R (Fin 2→R ⧸ Ideal.span {s})=_
  rw [Module.length_pi_of_fintype]
  simp [two_mul]

end ArithCoh.Parshin.PicardXLH
