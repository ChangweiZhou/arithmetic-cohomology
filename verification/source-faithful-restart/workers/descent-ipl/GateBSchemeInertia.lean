import GateBOriginalMarkedPullback
import Pi1.Orbicurve.EtaleInertia

/-! Ordinary inertia fixes the literal marked scheme pullback. Étaleness is
DERIVED from its checked ramification equations; no inertia premise is assumed. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBSchemeInertia
open AffOrbicurve IntermediateField GateBMarkedSchemePullback

private theorem etale_of_indices_one
    {k Ω : Type u} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    (z : Ω) (ht : Transcendental k z)
    {L N : IntermediateField (K₀ k z) Ω} [FiniteDimensional (K₀ k z) N]
    (h : L ≤ N)
    (he : ∀ (q : Ideal (coordRing k z N)), q.IsMaximal →
      (letI := algRing z h; q.ramificationIdx (coordRing k z L)) = 1) :
    letI := algRing z h; Algebra.Etale (coordRing k z L) (coordRing k z N) := by
  haveI : FiniteDimensional (K₀ k z) L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion h).injective
  haveI := isSeparable_of_charZero L
  haveI := isSeparable_of_charZero N
  haveI := isDedekindDomain_ring z ht L
  haveI := isDedekindDomain_ring z ht N
  letI iR := algRing z h
  letI : SMul (coordRing k z L) (coordRing k z N) := iR.toSMul
  letI : Module (coordRing k z L) (coordRing k z N) := iR.toModule
  haveI := module_finite_of_charZero ht h
  haveI : Algebra.IsIntegral (coordRing k z L) (coordRing k z N) := ⟨ringMap_isIntegral z h⟩
  haveI : Module.IsTorsionFree (coordRing k z L) (coordRing k z N) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact ringMap_injective z h
  haveI : Algebra.FinitePresentation (coordRing k z L) (coordRing k z N) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : CharZero (coordRing k z L) :=
    charZero_of_injective_algebraMap (algebraMap k (coordRing k z L)).injective
  haveI : Algebra.FormallyUnramified (coordRing k z L) (coordRing k z N) := by
    rw [Algebra.formallyUnramified_iff_forall]
    rintro ⟨q, hq⟩
    by_cases hq0 : q = ⊥
    · subst q
      exact Algebra.isUnramifiedAt_bot
    haveI hqmax : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq0 hq
    haveI : CharZero (q.under (coordRing k z L)).ResidueField :=
      charZero_of_injective_algebraMap
        (algebraMap k (q.under (coordRing k z L)).ResidueField).injective
    exact Ideal.ramificationIdx_eq_one_iff.mp (he q hqmax)
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Inertia centered on the same auxiliary chart, fixing the SAME source field,
fixes the literal marked compositum pullback field. -/
theorem schemePullback_inertia
    {k Ω : Type u} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    (z : Ω) [IsGalois (K₀ k z) Ω] (ht : Transcendental k z)
    (A Z : IntermediateField (K₀ k z) Ω)
    [FiniteDimensional (K₀ k z) A] [FiniteDimensional (K₀ k z) Z]
    (mA : Ideal (coordRing k z A) → ℕ) (mZ : Ideal (coordRing k z Z) → ℕ)
    (hone : ∀ q, mA q = 1) (hp : SchemePullback z A Z mA mZ)
    (W : ValuationSubring Ω) (hW : IsCentered k z W) :
    GaloisPi1.inertia (P := K₀ k z) W ∩
      (A.fixingSubgroup : Set (Ω ≃ₐ[K₀ k z] Ω)) ⊆ (Z ⊔ A).fixingSubgroup := by
  obtain ⟨m, _, _, hmone, _, hmA⟩ := hp
  haveI : FiniteDimensional (K₀ k z) ↥(Z ⊔ A) :=
    IntermediateField.finiteDimensional_sup Z A
  have he : ∀ (q : Ideal (coordRing k z (Z ⊔ A))), q.IsMaximal →
      (letI := algRing z (le_sup_right : A ≤ Z ⊔ A);
        q.ramificationIdx (coordRing k z A)) = 1 := by
    intro q hq
    have h := hmA q hq
    rw [hmone q hq, mul_one, hone] at h
    exact h
  have het := etale_of_indices_one z ht (le_sup_right : A ≤ Z ⊔ A) he
  exact (etale_iff_inertia ht (le_sup_right : A ≤ Z ⊔ A)).mp het W hW

end Iut.SourceFaithful.GateBSchemeInertia
#print axioms Iut.SourceFaithful.GateBSchemeInertia.schemePullback_inertia
