import LocalTemperedNativeCoverComparison
import Iut.Anabelian.Genuine.Homs
import Iut.Anabelian.Genuine.Theory

/-!
# Native comparison for the original isogeny cover

Specialize the same-closure ring comparison to the ORIGINAL genuine
elliptic-curve presentations, with their literal compatible division points.
The quotient representatives are unchanged through all comparison maps.
The cover hypotheses below are exactly the original positive-degree cover
data; no desired comparison equation is a premise.

UNVERIFIED until the scoped single-target check accepts this source.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance low] Classical.propDecidable
open CategoryTheory AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
open Iut.Anabelian Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverGenuine

section Transport
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  {F F' : IntermediateField K Ω} (h : F = F') [IsGalois F Ω] [IsGalois F' Ω]
  {H : Subgroup (Ω ≃ₐ[F] Ω)} {S : Set (Ω ≃ₐ[F] Ω)}
  (hH : IsClosed (H : Set (Ω ≃ₐ[F] Ω)))
  {H' : Subgroup (Ω ≃ₐ[F'] Ω)} {S' : Set (Ω ≃ₐ[F'] Ω)}
  (hH' : IsClosed (H' : Set (Ω ≃ₐ[F'] Ω)))
  (hHH : ∀ sigma, sigma ∈ H ↔ galEquivOfEq h sigma ∈ H')
  (hSS : ∀ sigma, sigma ∈ S ↔ galEquivOfEq h sigma ∈ S')

/-- Equality transport preserves the SAME ambient automorphism representative. -/
theorem equalityTransport_mk (sigma : H) :
    pi1EquivOfEq h hH hH' hHH hSS (QuotientGroup.mk sigma) =
      QuotientGroup.mk
        (⟨galEquivOfEq h sigma.val, (hHH sigma.val).mp sigma.property⟩ : H') := by
  subst h
  have he : ∀ tau : Ω ≃ₐ[F] Ω, galEquivOfEq (rfl : F = F) tau = tau :=
    fun tau => AlgEquiv.ext fun x => galEquivOfEq_apply rfl tau x
  have hgroups : H = H' := Subgroup.ext fun tau => by simpa only [he] using hHH tau
  have hsets : S = S' := Set.ext fun tau => by simpa only [he] using hSS tau
  subst H'
  subst S'
  with_unfolding_all rfl
end Transport

section Native
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]

/-- The actual scheme quotient H/HL of a pm=false presentation is trivial. -/
theorem native_scheme_subsingleton (ell : ℕ) (M : AddSubgroup E.toAffine.Point) :
    Subsingleton (galoisData E ell M false).A := by
  change Subsingleton (((galoisData E ell M false).H) ⧸
    (galoisData E ell M false).H.subgroupOf (galoisData E ell M false).H)
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      apply QuotientGroup.eq.mpr
      exact (a⁻¹ * b).property

/-- Compute the original change-of-base-field comparison on a representative. -/
theorem native_pi1Equiv_mk (ell : ℕ) (M : AddSubgroup E.toAffine.Point)
    (sigma : Hgp E ell M false) :
    pi1Equiv E ell M false (QuotientGroup.mk sigma) =
      QuotientGroup.mk
        (⟨galEquiv E sigma.val, (mem_galoisData_H E sigma.val).mpr sigma.property⟩ :
          (galoisData E ell M false).H) := by
  unfold pi1Equiv
  exact equalityTransport_mk _ _ _ _ _ sigma

/-- The original inverse comparison is the literal ambient Galois action. -/
theorem native_comparison_inv_mk (ell : ℕ) (M : AddSubgroup E.toAffine.Point)
    (sigma : Hgp E ell M false) :
    (etaleEquiv E ell M false).symm (QuotientGroup.mk sigma) =
      (galoisData E ell M false).toEtalePi1
        ⟨galEquiv E sigma.val, (mem_galoisData_H E sigma.val).mpr sigma.property⟩ := by
  change (galoisData E ell M false).equivPi1.symm
    (pi1Equiv E ell M false (QuotientGroup.mk sigma)) = _
  simp only [native_pi1Equiv_mk]
  apply FibreAut.ext
  intro X f
  rfl

variable {n ell ell' : ℕ} (hn : 0 < n) (hell : n * ell' = ell)
  {M M' : AddSubgroup E.toAffine.Point} (hM : ∀ P ∈ M, n • P ∈ M')
include hn hell hM

/-- The original cover gives the actual fixing-subgroup inclusion. -/
theorem native_HL_le :
    (galoisData E ell M false).HL ≤ (galoisData E ell' M' false).HL := by
  intro sigma hsigma
  change galHom E sigma ∈ Hgp E ell M false at hsigma
  change galHom E sigma ∈ Hgp E ell' M' false
  exact Hgp_le E (compatible_divSys_of_charZero E) hn hell hM (by simp) hsigma

/-- The original ring map of the actual cover, with no new coordinate ring. -/
abbrev nativeAlgebra :
    Algebra (galoisData E ell' M' false).R (galoisData E ell M false).R := by
  letI := native_scheme_subsingleton E ell M
  exact LocalTemperedNativeCoverComparison.inclusionAlgebra
    (galoisData E ell' M' false) (galoisData E ell M false)
    (native_HL_le E hn hell hM)

/-- Finiteness of the literal normalization-ring inclusion. -/
theorem nativeRing_finite :
    letI := nativeAlgebra E hn hell hM
    Module.Finite (galoisData E ell' M' false).R (galoisData E ell M false).R := by
  letI := nativeAlgebra E hn hell hM
  exact module_finite_of_charZero (transcendental_xG E) (geom_le_geom E hn hell hM)

/-- The original unramifiedness theorem proves the literal ring extension
etale. No etaleness or covering-point conclusion is a hypothesis. -/
theorem nativeRing_etale :
    letI := nativeAlgebra E hn hell hM
    Algebra.Etale (galoisData E ell' M' false).R (galoisData E ell M false).R := by
  letI := nativeAlgebra E hn hell hM
  haveI := nativeRing_finite E hn hell hM
  haveI : IsDedekindDomain (galoisData E ell' M' false).R :=
    isDedekindDomain_ring (xG E) (transcendental_xG E) (geomField E ell' M')
  haveI : IsDedekindDomain (galoisData E ell M false).R :=
    isDedekindDomain_ring (xG E) (transcendental_xG E) (geomField E ell M)
  haveI : Algebra.IsIntegral (galoisData E ell' M' false).R
      (galoisData E ell M false).R :=
    ⟨ringMap_isIntegral (xG E) (geom_le_geom E hn hell hM)⟩
  haveI : Module.IsTorsionFree (galoisData E ell' M' false).R
      (galoisData E ell M false).R := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact ringMap_injective (xG E) (geom_le_geom E hn hell hM)
  haveI : Algebra.FinitePresentation (galoisData E ell' M' false).R
      (galoisData E ell M false).R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : CharZero (galoisData E ell' M' false).R :=
    charZero_of_injective_algebraMap (algebraMap k (galoisData E ell' M' false).R).injective
  haveI : Algebra.FormallyUnramified (galoisData E ell' M' false).R
      (galoisData E ell M false).R := by
    rw [Algebra.formallyUnramified_iff_forall]
    rintro ⟨q, hq⟩
    by_cases hq0 : q = ⊥
    · subst hq0
      exact Algebra.isUnramifiedAt_bot
    haveI hqmax : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq0 hq
    haveI : CharZero (q.under (galoisData E ell' M' false).R).ResidueField :=
      charZero_of_injective_algebraMap
        (algebraMap k (q.under (galoisData E ell' M' false).R).ResidueField).injective
    exact Ideal.ramificationIdx_eq_one_iff.mp
      (ramificationIdx_geom_eq_one E hn hell hM q hqmax)
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Map on the actual original etale categories, defined by their literal
normalization-ring inclusion. -/
def nativeEtaleInclusion :
    (orbifold E ell M false).etalePi1 →* (orbifold E ell' M' false).etalePi1 := by
  letI := native_scheme_subsingleton E ell M
  exact LocalTemperedNativeCoverComparison.etaleInclusion
    (galoisData E ell' M' false) (galoisData E ell M false)
    (native_HL_le E hn hell hM)

/-- The source and target representatives are the SAME ambient sigma. -/
theorem nativeEtaleInclusion_inv_mk (sigma : Hgp E ell M false) :
    nativeEtaleInclusion E hn hell hM
        ((etaleEquiv E ell M false).symm (QuotientGroup.mk sigma)) =
      (etaleEquiv E ell' M' false).symm
        (QuotientGroup.mk
          (⟨sigma.val, Hgp_le E (compatible_divSys_of_charZero E)
            hn hell hM (by simp) sigma.property⟩ : Hgp E ell' M' false)) := by
  letI := native_scheme_subsingleton E ell M
  rw [native_comparison_inv_mk, native_comparison_inv_mk]
  exact LocalTemperedNativeCoverComparison.etaleInclusion_toEtalePi1
    (galoisData E ell' M' false) (galoisData E ell M false)
    (native_HL_le E hn hell hM)
    ⟨galEquiv E sigma.val, (mem_galoisData_H E sigma.val).mpr sigma.property⟩

/-- The actual native comparison commutes with the ORIGINAL `pi1MapC`.
This is derived on quotient representatives; it is not a compatibility field. -/
theorem nativeEtaleInclusion_comparison (gamma : (orbifold E ell M false).etalePi1) :
    ((etaleEquiv E ell' M' false).trans (pi1EquivC E ell' M' false))
        (nativeEtaleInclusion E hn hell hM gamma) =
      pi1MapC E
        (((etaleEquiv E ell M false).trans (pi1EquivC E ell M false)) gamma) := by
  obtain ⟨q, rfl⟩ := (etaleEquiv E ell M false).symm.surjective gamma
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change pi1EquivC E ell' M' false
      (etaleEquiv E ell' M' false
        (nativeEtaleInclusion E hn hell hM
          ((etaleEquiv E ell M false).symm (QuotientGroup.mk sigma)))) =
    pi1MapC E (pi1EquivC E ell M false
      (etaleEquiv E ell M false
        ((etaleEquiv E ell M false).symm (QuotientGroup.mk sigma))))
  rw [nativeEtaleInclusion_inv_mk, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply, pi1EquivC_mk, pi1EquivC_mk]
  have hH := Hgp_le E (compatible_divSys_of_charZero E) hn hell hM
    (pm := false) (pm' := false) (by simp)
  have hS : SgenC E ell M ⊆ SgenC E ell' M' := by
    simpa only [SgenC_of_charZero] using
      Sgen_subset E (compatible_divSys_of_charZero E) hn hell hM
  have hcov : Hgp E ell M false ≤ Hgp E ell' M' false ∧
      SgenC E ell M ⊆ SgenC E ell' M' := ⟨hH, hS⟩
  simp only [pi1MapC, dif_pos hcov]
  rfl

end Native
end Iut.SourceFaithful.LocalTemperedNativeCoverGenuine

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverGenuine.equalityTransport_mk
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverGenuine.native_comparison_inv_mk
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverGenuine.nativeRing_finite
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverGenuine.nativeRing_etale
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverGenuine.nativeEtaleInclusion_comparison
