import GateANativeThetaEvaluation
import ActualThetaNativeEvaluationBinding

/-!
The actual finite-level theta quotient at a marked point is normalized against the SAME
zero point. Its difference from the raw relative theta value is an explicit Nth power
of original completion units. Rescaling a root by that fixed unit preserves its literal
native GK cocycle, in the original p-adic algebraic closure. No canonical source class
or tempered cover is inferred from this scalar comparison.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaRelative
open NumberField Iut.Anabelian ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationAnalytic GateANativeThetaEvaluation
open ActualThetaNativeEvaluationBinding ActualNativeKummerTwist

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))

include hb in
/-- The actual raw theta value as a unit, with its nonvanishing derived. -/
def rawUnit (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) : (K h27 D w)ˣ :=
  Units.mk0 (rawTheta h27 D w hw (doubleUnit h27 D htwo w z tau j)) (by
    rw [rawTheta_period h27 D htwo w hw hb z tau htau j]
    exact mul_ne_zero (zpow_ne_zero _ z.val.ne_zero)
      (rawTheta_tau_ne_zero h27 D w hw tau htau))

include hb in
/-- The denominator theta value at level N over the original completion. -/
def denominatorUnit (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) : (K h27 D w)ˣ :=
  Units.mk0 ((levelTate h27 D w hw N).thetaOdd (doubleUnit h27 D htwo w z tau j))
    (levelTheta_doubleUnit_ne_zero h27 D htwo w hw hb N z tau htau j)

include hb in
/-- No new choices occur: the finite-level analytic quotient itself is a unit. -/
def quotientUnit (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) : (K h27 D w)ˣ :=
  rawUnit h27 D htwo w hw hb z tau htau j /
    denominatorUnit h27 D htwo w hw hb N z tau htau j ^ (N : ℕ)

include hb in
/-- Exact relative formula with one original zero label for every level. -/
theorem quotient_relative (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    quotientUnit h27 D htwo w hw hb N z tau htau j /
      quotientUnit h27 D htwo w hw hb N z tau htau 0 =
    (rawUnit h27 D htwo w hw hb z tau htau j /
      rawUnit h27 D htwo w hw hb z tau htau 0) *
    (denominatorUnit h27 D htwo w hw hb N z tau htau 0 /
      denominatorUnit h27 D htwo w hw hb N z tau htau j) ^ (N : ℕ) := by
  unfold quotientUnit
  rw [div_div_div_comm, ← div_pow, div_eq_mul_inv, ← inv_pow, inv_div]

include hb in
/-- The numerator comparison is precisely the retained standard normalization. -/
theorem rawUnit_relative (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    ((rawUnit h27 D htwo w hw hb z tau htau j /
      rawUnit h27 D htwo w hw hb z tau htau 0 : (K h27 D w)ˣ) : K h27 D w) =
      normalizedTheta h27 D w hw tau (doubleUnit h27 D htwo w z tau j) := by
  simp [rawUnit, normalizedTheta, doubleUnit]

include hb in
/-- The unit quotient is exactly the existing finite theta quotient F. -/
theorem quotientUnit_val (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    (quotientUnit h27 D htwo w hw hb N z tau htau j : K h27 D w) =
      Algebra.ThetaAutomorphy.F (z.val ^ D.ℓ) (N : ℕ)
        (doubleUnit h27 D htwo w z tau j) := by
  rw [levelQuotient_eq_F h27 D htwo w hw hb N z]
  simp [quotientUnit, rawUnit, denominatorUnit]

include hb in
/-- Literal finite quotient formula at every original label against the same
original zero point, with the exact Nth-power normalizer correction. -/
theorem F_relative (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    Algebra.ThetaAutomorphy.F (z.val ^ D.ℓ) (N : ℕ)
        (doubleUnit h27 D htwo w z tau j) /
      Algebra.ThetaAutomorphy.F (z.val ^ D.ℓ) (N : ℕ)
        (doubleUnit h27 D htwo w z tau 0) =
    normalizedTheta h27 D w hw tau (doubleUnit h27 D htwo w z tau j) *
      (((denominatorUnit h27 D htwo w hw hb N z tau htau 0 /
        denominatorUnit h27 D htwo w hw hb N z tau htau j : (K h27 D w)ˣ) : K h27 D w)
        ^ (N : ℕ)) := by
  rw [← quotientUnit_val h27 D htwo w hw hb N z tau htau j,
    ← quotientUnit_val h27 D htwo w hw hb N z tau htau 0,
    ← Units.val_div_eq_div_val, quotient_relative]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  rw [rawUnit_relative h27 D htwo w hw hb z tau htau j]

local instance originalPadicAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (K h27 D w) := Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- The retained completion-to-native-image-to-closure unit homomorphism. -/
def completionUnits : (K h27 D w)ˣ →*
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ :=
  (Units.map (ActualNonarchPrimeStrip.localField D w).subtype.toMonoidHom).comp
    (Units.map (ActualLocalFieldRealization.completionImageEquiv
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingEquiv.toMonoidHom)

/-- The map is literally the original native Kummer unit embedding. -/
theorem completionUnits_apply (a : (K h27 D w)ˣ) :
    completionUnits h27 D w a = nativeUnit h27 D w (nativeCompletionValue h27 D w a) := rfl

include hb in
/-- Rescale the SAME original root by an explicit fixed completion unit. -/
def correctedRoot (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ) :=
  r * nativeUnit h27 D w (nativeCompletionValue h27 D w
    (denominatorUnit h27 D htwo w hw hb N z tau htau 0 /
      denominatorUnit h27 D htwo w hw hb N z tau htau j))

include hb in
/-- Actual root equation for the common-zero finite quotient, not a new chosen root. -/
theorem correctedRoot_pow (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^(N : ℕ) = nativeUnit h27 D w (nativeCompletionValue h27 D w
      (rawUnit h27 D htwo w hw hb z tau htau j /
        rawUnit h27 D htwo w hw hb z tau htau 0))) :
    correctedRoot h27 D htwo w hw hb N z tau htau j r ^ (N : ℕ) =
      nativeUnit h27 D w (nativeCompletionValue h27 D w
        (quotientUnit h27 D htwo w hw hb N z tau htau j /
          quotientUnit h27 D htwo w hw hb N z tau htau 0)) := by
  rw [correctedRoot, mul_pow, hr]
  let m := completionUnits h27 D w
  change m (rawUnit h27 D htwo w hw hb z tau htau j /
      rawUnit h27 D htwo w hw hb z tau htau 0) *
    (m (denominatorUnit h27 D htwo w hw hb N z tau htau 0 /
      denominatorUnit h27 D htwo w hw hb N z tau htau j)) ^ (N : ℕ) =
    m (quotientUnit h27 D htwo w hw hb N z tau htau j /
      quotientUnit h27 D htwo w hw hb N z tau htau 0)
  rw [← map_pow, ← map_mul]
  exact congrArg m (quotient_relative h27 D htwo w hw hb N z tau htau j).symm

include hb in
/-- Fixed completion-unit rescaling leaves the literal native Kummer cocycle unchanged. -/
theorem correctedRoot_kummerValue (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^(N : ℕ) = nativeUnit h27 D w (nativeCompletionValue h27 D w
      (rawUnit h27 D htwo w hw hb z tau htau j /
        rawUnit h27 D htwo w hw hb z tau htau 0)))
    (sigma : GK h27 D w) :
    kummerValue h27 D w (N : ℕ)
      (nativeCompletionValue h27 D w
        (quotientUnit h27 D htwo w hw hb N z tau htau j /
          quotientUnit h27 D htwo w hw hb N z tau htau 0))
      (correctedRoot h27 D htwo w hw hb N z tau htau j r)
      (correctedRoot_pow h27 D htwo w hw hb N z tau htau j r hr) sigma =
    kummerValue h27 D w (N : ℕ)
      (nativeCompletionValue h27 D w
        (rawUnit h27 D htwo w hw hb z tau htau j /
          rawUnit h27 D htwo w hw hb z tau htau 0)) r hr sigma := by
  apply Subtype.ext
  change Units.map (galoisAction h27 D w sigma).toMonoidHom
      (r * nativeUnit h27 D w _) / (r * nativeUnit h27 D w _) =
    Units.map (galoisAction h27 D w sigma).toMonoidHom r / r
  rw [map_mul, nativeUnit_fixed]
  exact mul_div_mul_right_eq_div _ _ _

include hb in
/-- A coherent input root system is rescaled by the explicit denominator
transition, with no independent levelwise root choices. The fixed transition
is c_N / c_(Nk)^k, exactly the relative theta-normalizer comparison. -/
theorem correctedRoot_transition (N k : ℕ+)
    (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)
    (rN rNk : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : rNk ^ (k : ℕ) = rN) :
    let c := fun M : ℕ+ =>
      denominatorUnit h27 D htwo w hw hb M z tau htau 0 /
        denominatorUnit h27 D htwo w hw hb M z tau htau j
    correctedRoot h27 D htwo w hw hb (N*k) z tau htau j rNk ^ (k : ℕ) *
      nativeUnit h27 D w (nativeCompletionValue h27 D w (c N / c (N*k) ^ (k : ℕ))) =
      correctedRoot h27 D htwo w hw hb N z tau htau j rN := by
  let m := completionUnits h27 D w
  let cN := denominatorUnit h27 D htwo w hw hb N z tau htau 0 /
    denominatorUnit h27 D htwo w hw hb N z tau htau j
  let cNk := denominatorUnit h27 D htwo w hw hb (N*k) z tau htau 0 /
    denominatorUnit h27 D htwo w hw hb (N*k) z tau htau j
  change (rNk * m cNk) ^ (k : ℕ) * m (cN / cNk ^ (k : ℕ)) = rN * m cN
  have hmap : m (cN / cNk ^ (k : ℕ)) = m cN / (m cNk) ^ (k : ℕ) :=
    (map_div m cN (cNk ^ (k : ℕ))).trans
      (congrArg (fun x => m cN / x) (map_pow m cNk (k : ℕ)))
  rw [hmap, mul_pow, hr, mul_assoc, mul_div_cancel]

end Iut.SourceFaithful.GateANativeThetaRelative
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.rawUnit
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.denominatorUnit
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.quotientUnit
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.quotient_relative
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.rawUnit_relative
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.correctedRoot
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.correctedRoot_pow
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.correctedRoot_kummerValue

#print axioms Iut.SourceFaithful.GateANativeThetaRelative.correctedRoot_transition

#print axioms Iut.SourceFaithful.GateANativeThetaRelative.quotientUnit_val
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.F_relative

#print axioms Iut.SourceFaithful.GateANativeThetaRelative.completionUnits
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.completionUnits_apply
#print axioms Iut.SourceFaithful.GateANativeThetaRelative.originalPadicAlgebra
