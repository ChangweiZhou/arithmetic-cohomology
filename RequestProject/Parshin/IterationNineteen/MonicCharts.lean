import RequestProject.Parshin.IterationNineteen.PlaneQuartic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Flat.Basic

set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.IterationNineteen
variable {R : Type*} [CommRing R]

/-- The actual homogeneous equation, regarded as monic in its first
coordinate. Specializing one of y,z to 1 gives an actual affine chart. -/
def quarticInFirst (t y z : R) : R[X] :=
  X^4+C (t*y^2-y*z)*X^2-C (y*z*(y+z))*X+C (y^4+z^4)

theorem quartic_first_eval (t x y z : R) :
    (quarticInFirst t y z).eval x=IterationThirteen.smoothing t x y z := by
  simp [quarticInFirst,IterationThirteen.smoothing,IterationThirteen.node]
  ring

theorem quartic_first_monic (t y z : R) : (quarticInFirst t y z).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4
  · unfold quarticInFirst
    compute_degree!
  · unfold quarticInFirst
    compute_degree!

theorem quartic_first_degree [Nontrivial R] (t y z : R) :
    (quarticInFirst t y z).natDegree=4 := by
  unfold quarticInFirst
  compute_degree!

/-- A basis in the actual principal polynomial quotient, not a claimed
projective/cohomological frame. This yields chart flatness over R[Y,Z]
once y,z are the corresponding coordinate variables. -/
def monicChartBasis (t y z : R) :
    Module.Basis (Fin (quarticInFirst t y z).natDegree) R (AdjoinRoot (quarticInFirst t y z)) :=
  AdjoinRoot.powerBasisAux' (quartic_first_monic t y z)

instance monicChart_free (t y z : R) : Module.Free R (AdjoinRoot (quarticInFirst t y z)) :=
  (quartic_first_monic t y z).free_adjoinRoot
instance monicChart_finite (t y z : R) : Module.Finite R (AdjoinRoot (quarticInFirst t y z)) :=
  (quartic_first_monic t y z).finite_adjoinRoot
instance monicChart_flat (t y z : R) : Module.Flat R (AdjoinRoot (quarticInFirst t y z)) := inferInstance

/-- Exactly four integral coordinates on every such monic chart. -/
def monicFourBasis [Nontrivial R] (t y z : R) :
    Module.Basis (Fin 4) R (AdjoinRoot (quarticInFirst t y z)) :=
  (monicChartBasis t y z).reindex (finCongr (quartic_first_degree t y z))

end ArithCoh.Parshin.IterationNineteen
