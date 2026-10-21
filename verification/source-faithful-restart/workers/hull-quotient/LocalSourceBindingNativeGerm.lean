import LocalSourceBindingGermRoot
import ActualThetaNativeEvaluationBinding
import ContinuousKummerTheory.Kummer.Restriction

/-!
# The constructed root germ in the ORIGINAL native Kummer group

The completion and its retained image in the original p-adic algebraic
closure are related by the already fixed completionImageEquiv. Ordinary
Kummer restriction transports the checked local-root specialization to
that SAME native GK, without changing the algebraic closure or selecting
a different field embedding. This is the coefficient-field alignment
needed by the source consumers; no canonical global theta class is supplied.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.LocalSourceBindingNativeGerm

open NumberField Iut.Anabelian KummerTheory TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualLocalFieldRealization
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualThetaNativeEvaluationBinding LocalSourceBindingGermRoot

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

abbrev Native := ActualNonarchPrimeStrip.localField D w
abbrev Closure := PadicAlgCl (ActualNonarchPrimeStrip.prime D w)

local instance padicBaseAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (K h27 D w) := Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- This is the retained original completion-to-image isomorphism. -/
local instance completionNativeAlgebra : Algebra (K h27 D w) (Native h27 D w) :=
  (completionImageEquiv (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom.toAlgebra

local instance completionClosureAlgebra : Algebra (K h27 D w) (Closure h27 D w) :=
  (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra

local instance padicClosureTower :
    IsScalarTower ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w) (Closure h27 D w) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).commutes x |>.symm

local instance nativeClosureTower :
    IsScalarTower (K h27 D w) (Native h27 D w) (Closure h27 D w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance completionIntegral : Algebra.IsIntegral (K h27 D w) (Closure h27 D w) :=
  ⟨fun x => (Algebra.IsIntegral.isIntegral
    (R := ℚ_[ActualNonarchPrimeStrip.prime D w]) x).tower_top⟩

local instance nativeIntegral : Algebra.IsIntegral (Native h27 D w) (Closure h27 D w) :=
  ⟨fun x => (Algebra.IsIntegral.isIntegral
    (R := ℚ_[ActualNonarchPrimeStrip.prime D w]) x).tower_top⟩

local instance completionNormal : Normal (K h27 D w) (Closure h27 D w) :=
  Normal.tower_top_of_normal ℚ_[ActualNonarchPrimeStrip.prime D w]
    (K h27 D w) (Closure h27 D w)

/-- Restriction is on the SAME closure. Its underlying field action is
literally the original native Galois automorphism. -/
theorem nativeRestriction_action (sigma : GK h27 D w) (x : Closure h27 D w) :
    galRestrict (K h27 D w) (Native h27 D w) (Closure h27 D w) (Closure h27 D w)
      sigma x = galoisAction h27 D w sigma x := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, galoisAction] using
    (algebraMap_galRestrict_apply (K := K h27 D w) (L := Native h27 D w)
      (ΩK := Closure h27 D w) (ΩL := Closure h27 D w) sigma x)

/-- Native units are embedded by the original completion realization. -/
theorem nativeCompletionValue_eq (a : (K h27 D w)ˣ) :
    Units.map (algebraMap (K h27 D w) (Native h27 D w) :
      K h27 D w →* Native h27 D w) a = nativeCompletionValue h27 D w a := rfl

/-- Ordinary Kummer representatives are the literal root-action cocycles
used by the original native theta consumers, BEFORE quotienting by
coboundaries. No abstract coefficient identification is selected. -/
theorem nativeKummerFun_eq (N : ℕ) (a : (Native h27 D w)ˣ)
    (r : (Closure h27 D w)ˣ)
    (hr : r^N = ActualNativeKummerTwist.nativeUnit h27 D w a)
    (sigma : GK h27 D w) :
    KummerTheory.kummerFun (n := N) (K := Native h27 D w) r
        (smul_pow_of_pow_eq hr) sigma =
      ActualNativeKummerTwist.kummerValue h27 D w N a r hr sigma := by
  apply Subtype.ext
  rfl

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))

include hb in
/-- Every positive-level Kummer specialization of the SAME constructed
native root germ lies in the literal native GK cohomology, with the SAME
original Gaussian unit, root and label. No theta evaluation is assumed. -/
theorem nativeRootGerm_native_kummer (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) (N : ℕ+) :
    letI : NeZero ((N : ℕ) : K h27 D w) :=
      ⟨Nat.cast_ne_zero.mpr N.ne_zero⟩
    letI : NeZero ((N : ℕ) : Native h27 D w) :=
      ⟨Nat.cast_ne_zero.mpr N.ne_zero⟩
    restriction (K h27 D w) (Native h27 D w) (Closure h27 D w) (Closure h27 D w) N
        (KummerTheory.kummerValue N (K h27 D w) (Closure h27 D w)
          pointEval (nativeRootGerm h27 D htwo w hw hb z tau htau j)) =
      kummer N (Native h27 D w) (Closure h27 D w)
        (nativeCompletionValue h27 D w (z.val^(j^2))) := by
  rw [nativeRootGerm_kummerValue]
  exact restriction_kummer N (z.val^(j^2))

end Iut.SourceFaithful.LocalSourceBindingNativeGerm

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeGerm.nativeRestriction_action
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeGerm.nativeCompletionValue_eq
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeGerm.nativeKummerFun_eq
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeGerm.nativeRootGerm_native_kummer
