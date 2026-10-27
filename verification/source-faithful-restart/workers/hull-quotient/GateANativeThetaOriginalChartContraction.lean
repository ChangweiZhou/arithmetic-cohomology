import GateALevelNodeMap

/-! SOURCE ONLY. Actual local contraction of a subdivision chart: the fine
q-annulus chart j maps to the coarse q^N annulus by X=q^j*x,
Y=q^(N-j-1)*y. This is not the power map, a glued model comparison,
a finite cover, or a marked-fibre identification. Only the Noetherian finite
source ring is completed; no full radical ring completeness is introduced. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalChartContraction
open FormalSpectrum
universe u
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (N j : ℕ) (hj : j < N)

local instance targetComplete : IsAdicComplete (annulusIdealOfDefinition R I q)
    (annulusAlgebra R I q) :=
  (annulus_isAdicRing R I q I.fg_of_isNoetherianRing).toIsAdicComplete

/-- Actual restricted-series map into the same fine annulus. -/
def contractionPoly : annulusRing R I →+* annulusAlgebra R I q :=
  RestrictedPowerSeries.evalHom R I 2 (annulusIdealOfDefinition R I q)
    (le_of_eq (annulus_map_eq R I q))
    ![(algebraMap R (annulusAlgebra R I q) q)^j * overlapX R I q,
      (algebraMap R (annulusAlgebra R I q) q)^(N-j-1) * overlapY R I q]

theorem contractionPoly_X :
    contractionPoly R I q N j (annulusX R I) =
      (algebraMap R (annulusAlgebra R I q) q)^j * overlapX R I q := by
  rw [contractionPoly, annulusX, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem contractionPoly_Y :
    contractionPoly R I q N j (annulusY R I) =
      (algebraMap R (annulusAlgebra R I q) q)^(N-j-1) * overlapY R I q := by
  rw [contractionPoly, annulusY, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem contractionPoly_base (a : R) :
    contractionPoly R I q N j (algebraMap R (annulusRing R I) a) =
      algebraMap R (annulusAlgebra R I q) a := by
  rw [← RestrictedPowerSeries.of_C_eq_algebraMap, contractionPoly,
    RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_C]

include hj in
theorem contractionPoly_relation :
    contractionPoly R I q N j (annulusRel R I (q^N)) = 0 := by
  rw [annulusRel, map_sub, map_mul, contractionPoly_X, contractionPoly_Y,
    contractionPoly_base, map_pow]
  have he : j + (N-j-1) + 1 = N := by omega
  have hp : ((algebraMap R (annulusAlgebra R I q) q)^j * overlapX R I q) *
      ((algebraMap R (annulusAlgebra R I q) q)^(N-j-1) * overlapY R I q) =
      (algebraMap R (annulusAlgebra R I q) q)^N := by
    calc
      _ = (algebraMap R (annulusAlgebra R I q) q)^(j+(N-j-1)) *
          (overlapX R I q * overlapY R I q) := by rw [pow_add]; ring
      _ = (algebraMap R (annulusAlgebra R I q) q)^(j+(N-j-1)+1) := by
        rw [AlgebraicGeometry.overlapX_mul_overlapY, pow_succ]
      _ = _ := by rw [he]
  exact sub_eq_zero.mpr hp

/-- Contravariant map from the coarse q^N node to the actual fine q node. -/
def contractionMap : annulusAlgebra R I (q^N) →+* annulusAlgebra R I q :=
  Ideal.Quotient.lift (annulusIdeal R I (q^N)) (contractionPoly R I q N j) (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, contractionPoly_relation R I q N j hj, zero_mul])

theorem contractionMap_X :
    contractionMap R I q N j hj (overlapX R I (q^N)) =
      (algebraMap R (annulusAlgebra R I q) q)^j * overlapX R I q := by
  exact contractionPoly_X R I q N j

theorem contractionMap_Y :
    contractionMap R I q N j hj (overlapY R I (q^N)) =
      (algebraMap R (annulusAlgebra R I q) q)^(N-j-1) * overlapY R I q := by
  exact contractionPoly_Y R I q N j

theorem contractionMap_base (a : R) :
    contractionMap R I q N j hj (algebraMap R (annulusAlgebra R I (q^N)) a) =
      algebraMap R (annulusAlgebra R I q) a := by
  rw [← AlgHom.commutes (annulusMk R I (q^N)) a]
  exact contractionPoly_base R I q N j a

/-- Exact ideal transport, giving adic control in the original finite source. -/
theorem contractionMap_ideal :
    (annulusIdealOfDefinition R I (q^N)).map (contractionMap R I q N j hj) ≤
      annulusIdealOfDefinition R I q := by
  rw [← annulus_map_eq, Ideal.map_map]
  have h : (contractionMap R I q N j hj).comp
      (algebraMap R (annulusAlgebra R I (q^N))) =
      algebraMap R (annulusAlgebra R I q) := RingHom.ext (contractionMap_base R I q N j hj)
  rw [h, annulus_map_eq]

/-- Every ideal power is respected; this does not assert a glued global comparison. -/
theorem contractionMap_ideal_pow (m : ℕ) :
    ((annulusIdealOfDefinition R I (q^N))^m).map (contractionMap R I q N j hj) ≤
      (annulusIdealOfDefinition R I q)^m := by
  rw [Ideal.map_pow]
  exact pow_le_pow_left' (contractionMap_ideal R I q N j hj) m

end Iut.SourceFaithful.GateANativeThetaOriginalChartContraction
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionPoly
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionPoly_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionPoly_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionPoly_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionPoly_relation
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionMap
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionMap_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionMap_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionMap_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionMap_ideal
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartContraction.contractionMap_ideal_pow
