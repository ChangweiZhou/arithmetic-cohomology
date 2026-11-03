import RequestProject.Parshin.PetriTraceDuality.ResidueDuality
import RequestProject.Parshin.PetriTraceDuality.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R]

def twoResidueEquiv (c d : Fin 4 → R) :
    (Quartic c × Quartic d) ≃ₗ[R] Module.Dual R (Quartic c × Quartic d) :=
  ((residueEquiv c).prodCongr (residueEquiv d)).trans
    (Module.dualProdDualEquivDual R (Quartic c) (Quartic d))

/-- The fixed rank-twelve product carries the sum of the three perfect
coefficient pairings. No etale or split-fibre hypothesis is required. -/
def packetResidueEquiv (a : R) (l : Rˣ) :
    ThreeFibre a l ≃ₗ[R] Module.Dual R (ThreeFibre a l) :=
  ((twoResidueEquiv (projectionCoefficients a 0 l) (projectionCoefficients a 1 l)).prodCongr
    (residueEquiv (projectionCoefficients a 2 l))).trans
      (Module.dualProdDualEquivDual R (Fibre a 0 l × Fibre a 1 l) (Fibre a 2 l))

theorem packetResidueEquiv_apply (a : R) (l : Rˣ) (u v : ThreeFibre a l) :
    packetResidueEquiv a l u v=
      residue (projectionCoefficients a 0 l) (u.1.1*v.1.1)+
      residue (projectionCoefficients a 1 l) (u.1.2*v.1.2)+
      residue (projectionCoefficients a 2 l) (u.2*v.2) := by
  have h (c : Fin 4 → R) (x y : Quartic c) : residueEquiv c x y=residue c (x*y) := by
    change (residueEquiv c).toLinearMap x y=_
    rw [residueEquiv_eq_pairing,residuePairing_apply]
  simp [packetResidueEquiv,twoResidueEquiv,h]

end ArithCoh.Parshin.PetriTraceDuality
