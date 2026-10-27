import GateACanonicalActionOriginalInputs
import Iut.SourceFaithful.Algebra.RadicalCoefficientAction

/-! SOURCE ONLY. Bind the delegated generic action to the literal prescribed
original algebraic closure, roots, fields, integer rings and radical ideals.
No native-field substitution, source-line marking or eta witness is supplied. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalAdapter
open GateASourceConstants GateASourceConstTower.Actual ActualNativeTateBase ActualOriginalTateChain
open GateACanonicalActionOriginalInputs
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The original fixed root system, not independently chosen radicals. -/
def originalRadicalSystem : GateAKernels.RadicalAction.RadicalSystem
    (Integers D w) (Ωw D w) (tateParameter D w hw) where
  q0_ne_zero := originalBase_ne_zero D w hw
  r := originalRoots D w htwo hw
  pow_eq := originalRoots_pow D w htwo hw
  compat N M hM hNM := originalRoots_compatible D w htwo hw
    (Nat.pos_of_dvd_of_pos hNM hM) hNM hM

/-- The remote generic field is definitionally the literal source Kfield. -/
theorem originalField_eq (N : ℕ) :
    GateAKernels.RadicalAction.F (Kw D w) (originalRadicalSystem D w htwo hw) N =
      Kfield (Kw D w) (originalRoots D w htwo hw) N := rfl

/-- No transport across a different completed/native integer ring occurs. -/
theorem originalIntegerRing_eq (N : ℕ+) :
    GateAKernels.RadicalAction.O (Kw D w) (originalRadicalSystem D w htwo hw) N =
      (actualTower D w htwo hw).R N := rfl

/-- The retained radical ideal is the actual node ideal. -/
theorem originalRadicalIdeal_eq (N : ℕ+) :
    GateAKernels.RadicalAction.J (Kw D w) (originalRadicalSystem D w htwo hw)
      (maximalIdeal D w) N = (actualTower D w htwo hw).I N := rfl

/-- Canonical scalar structure of the literal integral closure, exposed
through the tower record projection; no new algebra structure is chosen. -/
local instance originalSourceAlgebra (N : ℕ+) :
    Algebra (Integers D w) ((actualTower D w htwo hw).R N) :=
  inferInstanceAs (Algebra (Integers D w)
    (integralClosure (Integers D w)
      (Kfield (Kw D w) (originalRoots D w htwo hw) N)))

/-- The genuine original absolute-Galois automorphism restricts to the SAME
original finite-level integer ring. This is not the previously checked native action. -/
def originalIntegerAction (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    (actualTower D w htwo hw).R N ≃ₐ[Integers D w]
      (actualTower D w htwo hw).R N :=
  GateAKernels.RadicalAction.restrictO (K := Kw D w)
    (originalRadicalSystem D w htwo hw) σ N

/-- The actual source ideal is invariant under the restricted original action. -/
theorem originalIntegerAction_ideal (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    ((actualTower D w htwo hw).I N).map
        (originalIntegerAction D w htwo hw σ N).toRingHom =
      (actualTower D w htwo hw).I N :=
  GateAKernels.RadicalAction.J_map_restrictO
    (originalRadicalSystem D w htwo hw) (maximalIdeal D w) N σ

/-- Original composition law, not a native-Galois law substituted by name. -/
theorem originalIntegerAction_mul (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    originalIntegerAction D w htwo hw (σ*τ) N =
      originalIntegerAction D w htwo hw σ N * originalIntegerAction D w htwo hw τ N :=
  GateAKernels.RadicalAction.restrictO_mul (originalRadicalSystem D w htwo hw) σ τ N

/-- Original identity law. -/
theorem originalIntegerAction_one (N : ℕ+) :
    originalIntegerAction D w htwo hw 1 N = 1 :=
  GateAKernels.RadicalAction.restrictO_one (originalRadicalSystem D w htwo hw) N

end Iut.SourceFaithful.GateACanonicalActionOriginalAdapter
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalRadicalSystem
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalField_eq
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalIntegerRing_eq
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalRadicalIdeal_eq
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalIntegerAction
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalIntegerAction_ideal
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalIntegerAction_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalAdapter.originalIntegerAction_one
