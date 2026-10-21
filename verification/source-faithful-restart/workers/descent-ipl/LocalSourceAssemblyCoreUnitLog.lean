import LocalSourceAssemblyCoreConstantLocalization
import LocalSourceAssemblyNativeLogAnalysis

/-! The SAME global algebraic-constant localization now feeds the ACTUAL
constructed native logarithm on its exact norm-one partial domain. Roots of
domain elements stay in that domain by the real norm power law; their marked
equations give the genuine n-times-log identity. There is no total logarithm
on the global field, no enlarged domain, and no new per-root localization.
This supplies unit/Kummer compatibility, not a whole poly-Lambda inhabitant.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreUnitLog

open NumberField
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoric ActualGaloisUnits
open ActualTautologicalLogFrobenioid LocalSourceAssemblyCoreConstantLocalization
open LocalSourceAssemblyNativeLogAnalysis

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "p" => ActualNonarchPrimeStrip.prime D w
local notation "P" => PadicAlgCl p
local notation "C" => AlgebraicConstants h27 D S

/-- The exact preimage of the ORIGINAL native norm-one subgroup. No global
unit or radical is asserted to be in this partial domain automatically. -/
def UnitLogDomain : Subgroup Cˣ :=
  (unitSubgroup p).comap (unitLocalization h27 D S w)

/-- The actual unquotiented unit arrow, using the SAME forced constant map. -/
def nativeUnitHom : UnitLogDomain h27 D S w →* UnitsBar p where
  toFun u := ⟨unitLocalization h27 D S w u.val, u.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ _ _)

/-- The genuine logarithm on this exact source domain; it remains additive
in multiplication before any field-bearing post-isomorphism. -/
def unitLogMap : Additive (UnitLogDomain h27 D S w) →+
    LogField (nativeLogarithm p) :=
  (tautologicalLogHom (nativeLogarithm p)).comp
    (nativeUnitHom h27 D S w).toAdditive

def unitLogValue (u : UnitLogDomain h27 D S w) :
    LogField (nativeLogarithm p) := unitLogMap h27 D S w (Additive.ofMul u)

/-- A root of an ACTUAL norm-one source element has norm one, DERIVED from
its original marked equation and positivity, not added as a root-domain input. -/
theorem root_mem_domain (n : ℕ) (hn : 0 < n) (a : Cˣ)
    (x : UnitLogDomain h27 D S w) (ha : a ^ n = x.val) :
    a ∈ UnitLogDomain h27 D S w := by
  change ‖((unitLocalization h27 D S w a : Pˣ) : P)‖ = 1
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
  calc
    ‖((unitLocalization h27 D S w a : Pˣ) : P)‖ ^ n =
        ‖((unitLocalization h27 D S w (a ^ n) : Pˣ) : P)‖ := by
      rw [map_pow, Units.val_pow_eq_pow_val, norm_pow]
    _ = 1 := by rw [ha]; exact x.property

def rootInDomain (n : ℕ) (hn : 0 < n) (a : Cˣ)
    (x : UnitLogDomain h27 D S w) (ha : a ^ n = x.val) :
    UnitLogDomain h27 D S w := ⟨a, root_mem_domain h27 D S w n hn a x ha⟩

/-- The SAME root choice satisfies the genuine native n-times-log identity. -/
theorem unitLog_root (n : ℕ) (hn : 0 < n) (a : Cˣ)
    (x : UnitLogDomain h27 D S w) (ha : a ^ n = x.val) :
    n • unitLogValue h27 D S w (rootInDomain h27 D S w n hn a x ha) =
      unitLogValue h27 D S w x := by
  have hp : (rootInDomain h27 D S w n hn a x ha) ^ n = x := Subtype.ext ha
  have h := map_nsmul (unitLogMap h27 D S w) n
    (Additive.ofMul (rootInDomain h27 D S w n hn a x ha))
  change unitLogValue h27 D S w ((rootInDomain h27 D S w n hn a x ha) ^ n) =
    n • unitLogValue h27 D S w (rootInDomain h27 D S w n hn a x ha) at h
  rw [hp] at h
  exact h.symm

theorem unitLog_one : unitLogValue h27 D S w 1 = 0 :=
  (unitLogMap h27 D S w).map_zero

/-- The exact ORIGINAL OWN native torsion kernel, with no quotient surrogate. -/
theorem unitLog_zero_iff (u : UnitLogDomain h27 D S w) :
    unitLogValue h27 D S w u = 0 ↔
      nativeUnitHom h27 D S w u ∈ CommGroup.torsion (UnitsBar p) :=
  tautologicalLog_eq_zero_iff (nativeLogarithm p) (nativeUnitHom h27 D S w u)

end Iut.SourceFaithful.LocalSourceAssemblyCoreUnitLog

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreUnitLog.root_mem_domain
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreUnitLog.unitLog_root
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreUnitLog.unitLog_one
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreUnitLog.unitLog_zero_iff

