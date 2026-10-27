import GateASourceConstTower

/-! SOURCE ONLY. Literal original inputs for the delegated generic coefficient
action theorem. No new roots, field substitutions, actions or eta witnesses. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalInputs
open GateASourceConstants GateASourceConstTower.Actual ActualNativeTateBase ActualOriginalTateChain
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The original source root system, through its originally prescribed 2ell root. -/
abbrev originalRoots : ℕ → Ωw D w :=
  rts (parameter D w htwo hw) (2*D.ℓ) (Ωw D w)

/-- The generic action's base parameter is literally the genuine Tate parameter. -/
theorem originalBase_ne_zero : tateParameter D w hw ≠ 0 := by
  intro hz
  exact (D.tate.S w hw).t.q.ne_zero (congrArg Subtype.val hz)

/-- Exact original root equation; the factor 2ell is retained throughout. -/
theorem originalRoots_pow (N : ℕ) (hN : 0 < N) :
    originalRoots D w htwo hw N ^ N =
      algebraMap (Integers D w) (Ωw D w) (tateParameter D w hw) := by
  change qroot (algebraMap (Integers D w) (Ωw D w) (parameter D w htwo hw))
    (2*D.ℓ) N ^ N = _
  rw [qroot_pow _ _ hN, ← map_pow, parameter_pow D w htwo hw]

/-- The generic all-level maps receive the SAME already-fixed root system. -/
theorem originalRoots_compatible {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) :
    originalRoots D w htwo hw M ^ (M/N) = originalRoots D w htwo hw N :=
  qroot_compat _ _ hN h hM

/-- Literal source ring identification, not a native image asserted equal. -/
theorem originalRing_definition (N : ℕ+) :
    (actualTower D w htwo hw).R N =
      integralClosure (Integers D w) (Kfield (Kw D w) (originalRoots D w htwo hw) N) := rfl

/-- The source ideal is the actual radical extension of the original base ideal. -/
theorem originalIdeal_definition (N : ℕ+) :
    (actualTower D w htwo hw).I N =
      ((maximalIdeal D w).map (algebraMap (Integers D w)
        (integralClosure (Integers D w) (Kfield (Kw D w) (originalRoots D w htwo hw) N)))).radical := rfl

/-- Underlying value of the actual source node parameter, no new root choice. -/
theorem originalPeriod_value (N : ℕ+) :
    GateASourceConstants.val ((actualTower D w htwo hw).q N) = originalRoots D w htwo hw N := rfl
end Iut.SourceFaithful.GateACanonicalActionOriginalInputs
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalInputs.originalBase_ne_zero
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalInputs.originalRoots_pow
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalInputs.originalRoots_compatible
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalInputs.originalRing_definition
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalInputs.originalIdeal_definition
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalInputs.originalPeriod_value
