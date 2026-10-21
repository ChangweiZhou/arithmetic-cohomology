import LocalTemperedNativeCoverGenuine
import TemperedFundamentalGroups.Tempered.CoverImage

/-!
# Actual tempered map of the original scheme isogeny cover

Both genuine presentations use the SAME original ambient closure and scalar
map. Consequently the original chosen valuation extension is literally the
same choice, not replaced by a new valuation or an analytic rank-one model.
The finite-etale ring proof and the comparison with the ORIGINAL `pi1MapC`
come from the preceding native-cover file.

UNVERIFIED draft: no result is claimed before its scoped check passes.
-/

noncomputable section
attribute [local instance low] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
open Iut.Anabelian Iut.Anabelian.Genuine
open Iut.SourceFaithful.LocalTemperedNativeCoverGenuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverTempered

variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic] (O : ValuationSubring k)

/-- The existing choice depends only on the unchanged field and scalar map.
In particular no new extending valuation is chosen for the source cover. -/
theorem nativeValuation_same (ell ell' : ℕ)
    (M M' : AddSubgroup E.toAffine.Point) :
    (orbifold E ell M false).V O = (orbifold E ell' M' false).V O := by
  change (TemperedFundamentalGroups.ValuationSubring.exists_comap_eq
    (Ω := Ω E) O).choose =
      (TemperedFundamentalGroups.ValuationSubring.exists_comap_eq (Ω := Ω E) O).choose
  rfl

variable {n ell ell' : ℕ} (hn : 0 < n) (hell : n * ell' = ell)
  {M M' : AddSubgroup E.toAffine.Point} (hM : ∀ P ∈ M, n • P ∈ M')
include hn hell hM

/-- Explicit original algebra dictionaries avoid unfolding the ambient
function-field closure during typeclass search. -/
abbrev nativeAmbientAlgebra (m : ℕ) (T : AddSubgroup E.toAffine.Point) :
    Algebra (galoisData E m T false).R (orbifold E m T false).Ω :=
  inferInstanceAs (Algebra (galoisData E m T false).R (Ω E))

abbrev nativeBaseTower (m : ℕ) (T : AddSubgroup E.toAffine.Point) :
    letI := nativeAmbientAlgebra E m T
    IsScalarTower k (galoisData E m T false).R (orbifold E m T false).Ω := by
  letI := nativeAmbientAlgebra E m T
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

abbrev nativeTowerK :
    letI := nativeAlgebra E hn hell hM
    IsScalarTower k (galoisData E ell' M' false).R
      (galoisData E ell M false).R := by
  letI := native_scheme_subsingleton E ell M
  exact LocalTemperedNativeCoverComparison.inclusionTower
    (galoisData E ell' M' false) (galoisData E ell M false)
    (native_HL_le E hn hell hM)

abbrev nativeTowerAmbient :
    letI := nativeAlgebra E hn hell hM
    IsScalarTower (galoisData E ell' M' false).R
      (galoisData E ell M false).R (Ω E) := by
  letI := native_scheme_subsingleton E ell M
  exact LocalTemperedNativeCoverComparison.inclusionAmbientTower
    (galoisData E ell' M' false) (galoisData E ell M false)
    (native_HL_le E hn hell hM)

def nativeOrbMap :
    letI := nativeAlgebra E hn hell hM
    OrbMap (galoisData E ell' M' false).R (galoisData E ell' M' false).A
      (galoisData E ell M false).R (galoisData E ell M false).A := by
  letI := native_scheme_subsingleton E ell M
  exact LocalTemperedNativeCoverComparison.inclusionOrbMap
    (galoisData E ell' M' false) (galoisData E ell M false)
    (native_HL_le E hn hell hM)

/-- The actual full tempered-cover map, retaining the original point/valuation. -/
def nativeTemperedInclusion :
    (orbifold E ell M false).temperedPi1 O →*
      (orbifold E ell' M' false).temperedPi1 O := by
  letI := nativeAlgebra E hn hell hM
  letI := nativeAmbientAlgebra E ell' M'
  letI := nativeAmbientAlgebra E ell M
  letI := nativeBaseTower E ell' M'
  letI := nativeBaseTower E ell M
  letI := nativeTowerK E hn hell hM
  letI := nativeTowerAmbient E hn hell hM
  exact temperedPi1Map (Ω := Ω E) (nativeOrbMap E hn hell hM)
    ((orbifold E ell' M' false).V O) ((orbifold E ell' M' false).V_comap O)

theorem nativeTemperedInclusion_continuous :
    Continuous (nativeTemperedInclusion E O hn hell hM) := by
  letI := nativeAlgebra E hn hell hM
  letI := nativeAmbientAlgebra E ell' M'
  letI := nativeAmbientAlgebra E ell M
  letI := nativeBaseTower E ell' M'
  letI := nativeBaseTower E ell M
  letI := nativeTowerK E hn hell hM
  letI := nativeTowerAmbient E hn hell hM
  exact continuous_temperedPi1Map (Ω := Ω E) (nativeOrbMap E hn hell hM)
    ((orbifold E ell' M' false).V O) ((orbifold E ell' M' false).V_comap O)

/-- Original finite-etale cover theory proves the open embedding; neither
injectivity nor image/stabilizer compatibility is a new assumption. -/
theorem nativeTemperedInclusion_isOpenEmbedding :
    Topology.IsOpenEmbedding (nativeTemperedInclusion E O hn hell hM) := by
  letI := native_scheme_subsingleton E ell M
  letI := native_scheme_subsingleton E ell' M'
  letI := nativeAlgebra E hn hell hM
  letI := nativeAmbientAlgebra E ell' M'
  letI := nativeAmbientAlgebra E ell M
  letI := nativeBaseTower E ell' M'
  letI := nativeBaseTower E ell M
  letI := nativeTowerK E hn hell hM
  letI := nativeTowerAmbient E hn hell hM
  haveI := nativeRing_finite E hn hell hM
  haveI := nativeRing_etale E hn hell hM
  exact isOpenEmbedding_temperedPi1Map (Ω := Ω E)
    ((orbifold E ell' M' false).V O) ((orbifold E ell' M' false).V_comap O)
    (nativeOrbMap E hn hell hM)

/-- The full tempered map commutes with the SAME original genuine etale map. -/
theorem nativeTemperedInclusion_comparison
    (gamma : (orbifold E ell M false).temperedPi1 O) :
    ((etaleEquiv E ell' M' false).trans (pi1EquivC E ell' M' false))
        ((orbifold E ell' M' false).temperedToEtale O
          (nativeTemperedInclusion E O hn hell hM gamma)) =
      pi1MapC E
        (((etaleEquiv E ell M false).trans (pi1EquivC E ell M false))
          ((orbifold E ell M false).temperedToEtale O gamma)) := by
  letI := native_scheme_subsingleton E ell M
  letI := nativeAlgebra E hn hell hM
  letI := nativeAmbientAlgebra E ell' M'
  letI := nativeAmbientAlgebra E ell M
  letI := nativeBaseTower E ell' M'
  letI := nativeBaseTower E ell M
  letI := nativeTowerK E hn hell hM
  letI := nativeTowerAmbient E hn hell hM
  have h := temperedToEtale_temperedPi1Map (Ω := Ω E)
    (nativeOrbMap E hn hell hM)
    ((orbifold E ell' M' false).V O) ((orbifold E ell' M' false).V_comap O) gamma
  calc
    _ = ((etaleEquiv E ell' M' false).trans (pi1EquivC E ell' M' false))
        (nativeEtaleInclusion E hn hell hM
          ((orbifold E ell M false).temperedToEtale O gamma)) :=
      congrArg ((etaleEquiv E ell' M' false).trans (pi1EquivC E ell' M' false)) h
    _ = _ := nativeEtaleInclusion_comparison E hn hell hM _

end Iut.SourceFaithful.LocalTemperedNativeCoverTempered

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverTempered.nativeValuation_same
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverTempered.nativeTemperedInclusion_continuous
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverTempered.nativeTemperedInclusion_isOpenEmbedding
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverTempered.nativeTemperedInclusion_comparison
