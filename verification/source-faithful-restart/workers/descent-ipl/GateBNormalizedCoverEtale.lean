import GateBOriginalCoverNormalization
import Pi1.Orbicurve.Iso

/-! Transport the ORIGINAL cover's étaleness through the constructed marked
normalizations. The coordinate square is the one retained by the original
normalization theorem; no new étaleness premise is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateBNormalizedCoverEtale
open AffOrbicurve IntermediateField

/-- A normalized presentation of an actual orbicurve cover retains its exact
ramification-index times stabilizer identity. -/
theorem normalized_etale
    {k Ω : Type u} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (C X : AffOrbicurve k) (φ : Hom X C)
    (z : Ω) (ht : Transcendental k z) (L : IntermediateField (K₀ k z) Ω)
    (LX : IntermediateField (K₀ k z) Ω)
    [FiniteDimensional (K₀ k z) L] [FiniteDimensional (K₀ k z) LX]
    (hL : L ≤ LX) (ψ : C.A ≃ₐ[k] coordRing k z L)
    (ψX : X.A ≃ₐ[k] coordRing k z LX)
    (hψ : ∀ b, ψX (φ.f (ψ.symm b)) = ringMap z hL b)
    (q : Ideal (coordRing k z LX)) [q.IsMaximal] :
    (letI := algRing z hL; q.ramificationIdx (coordRing k z L)) *
      X.mult (q.comap ψX.toRingHom) =
      C.mult ((q.comap (ringMap z hL)).comap ψ.toRingHom) := by
  letI := isDedekindDomain_ring z ht L
  letI := isDedekindDomain_ring z ht LX
  let p := q.comap ψX.toRingHom
  haveI : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _ ψX.surjective
  have hs : ∀ a, ψX (φ.f a) = ringMap z hL (ψ a) := by
    intro a
    simpa only [AlgEquiv.symm_apply_apply] using hψ (ψ a)
  have hr := ramificationIdx_congr φ.f.toRingHom (ringMap z hL).toRingHom
    ψ.toRingEquiv ψX.toRingEquiv hs (ringMap_injective z hL) p
  have hp : p.comap ψX.symm.toRingHom = q := by
    ext a
    change ψX (ψX.symm a) ∈ q ↔ a ∈ q
    rw [AlgEquiv.apply_symm_apply]
  change p.comap ψX.toRingEquiv.symm.toRingHom = q at hp
  rw [hp] at hr
  have he := φ.etale p inferInstance
  change (letI := φ.f.toRingHom.toAlgebra; p.ramificationIdx C.A) *
    X.mult p = C.mult (p.comap φ.f.toRingHom) at he
  rw [hr] at he
  have hc : p.comap φ.f.toRingHom =
      (q.comap (ringMap z hL)).comap ψ.toRingHom := by
    ext a
    change ψX (φ.f a) ∈ q ↔ ringMap z hL (ψ a) ∈ q
    rw [hs]
  rwa [hc] at he

end Iut.SourceFaithful.GateBNormalizedCoverEtale
#print axioms Iut.SourceFaithful.GateBNormalizedCoverEtale.normalized_etale
