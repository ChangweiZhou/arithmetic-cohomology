import GateBSchemeInertia

/-! Relate ORIGINAL native Galois elements and valuation centers to the SAME
marked source normalization. These relations are derived from actual native
fixed fields and coordinate rings, rather than independently matched actions. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBNativeInertiaBridge
open AffOrbicurve IntermediateField Iut.Anabelian GateBOriginalLocalValues

private theorem realizeValue_mem_field
    {k : Type u} [Field k] [CharZero k] (X : Orbicurve k)
    (a : (Genuine.realize X.E X.level X.M X.pm).A) :
    realizeValue X a ∈ Genuine.coarseField X.E X.level X.M X.pm := by
  classical
  cases X with | @mk E hE l M pm =>
  cases pm <;> exact a.val.property

/-- Every ORIGINAL source prequotient element fixes its actual source coordinates. -/
theorem realizeValue_fixed
    {k : Type u} [Field k] [CharZero k] (X : Orbicurve k)
    (σ : Genuine.Hgp X.E X.level X.M X.pm)
    (a : (Genuine.realize X.E X.level X.M X.pm).A) :
    σ.val (realizeValue X a) = realizeValue X a := by
  classical
  let τ := Genuine.galEquiv X.E σ.val
  have ht : τ ∈ Genuine.fullSub X.E X.level X.M X.pm := by
    change Genuine.galHom X.E (Genuine.galEquiv X.E σ.val) ∈ Genuine.Hgp X.E X.level X.M X.pm
    change (Genuine.galEquiv X.E).symm (Genuine.galEquiv X.E σ.val) ∈ Genuine.Hgp X.E X.level X.M X.pm
    rw [(Genuine.galEquiv X.E).symm_apply_apply]
    exact σ.property
  have hx := realizeValue_mem_field X a
  change realizeValue X a ∈ IntermediateField.fixedField _ at hx
  have hf := (IntermediateField.mem_fixedField_iff (Genuine.fullSub X.E X.level X.M X.pm) _).mp hx τ ht
  simpa only [τ, Genuine.galEquiv_apply] using hf

/-- An ORIGINAL native valuation center contains every actual source coordinate. -/
theorem realizeValue_mem_valuation
    {k : Type u} [Field k] [CharZero k] (X : Orbicurve k)
    (W : ValuationSubring (Genuine.Ω X.E)) (hW : IsCentered k (Genuine.xG X.E) W)
    (a : (Genuine.realize X.E X.level X.M X.pm).A) : realizeValue X a ∈ W := by
  classical
  cases X with | @mk E hE l M pm =>
  cases pm
  · exact toΩ_mem hW (Genuine.geomField E l M) a
  · exact toΩ_mem hW (Genuine.coarseField E l M true) a

/-- Coordinate fixedness extends to the SAME marked normalized field by fractions. -/
theorem marked_field_fixed
    {k Ω A : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] (value : A →ₐ[k] Ω)
    (z : Ω) (L : IntermediateField (K₀ k z) Ω)
    [FiniteDimensional (K₀ k z) L] (ψ : A ≃ₐ[k] coordRing k z L)
    (hψ : ∀ a, ((ψ a : L) : Ω) = value a)
    (σ : Ω ≃+* Ω) (hσ : ∀ a, σ (value a) = value a) :
    ∀ x ∈ L, σ x = x := by
  intro x hx
  haveI := isFractionRing_coordRing z L
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective
    (A := coordRing k z L) (⟨x, hx⟩ : L)
  have hv : ∀ c : coordRing k z L, coordRingVal z c = value (ψ.symm c) := by
    intro c
    have h := hψ (ψ.symm c)
    rw [ψ.apply_symm_apply] at h
    exact h
  have he := congrArg Subtype.val hab
  change coordRingVal z a / coordRingVal z b = x at he
  rw [← he, map_div₀, hv, hv, hσ, hσ]

/-- The SAME auxiliary parameter is regular at EVERY original valuation center;
its membership is derived from the actual normalized source coordinate ring. -/
theorem marked_parameter_mem_valuation
    {k : Type u} [Field k] [CharZero k] (X : Orbicurve k)
    (z : Genuine.Ω X.E) (ht : Transcendental k z)
    (L : IntermediateField (K₀ k z) (Genuine.Ω X.E)) [FiniteDimensional (K₀ k z) L]
    (ψ : (Genuine.realize X.E X.level X.M X.pm).A ≃ₐ[k] coordRing k z L)
    (hψ : ∀ a, ((ψ a : L) : Genuine.Ω X.E) = realizeValue X a)
    (W : ValuationSubring (Genuine.Ω X.E)) (hW : IsCentered k (Genuine.xG X.E) W) : z ∈ W := by
  let b : coordRing k z L :=
    ringMap z (bot_le : (⊥ : IntermediateField (K₀ k z) (Genuine.Ω X.E)) ≤ L)
      (coordRingBotEquiv ht Polynomial.X)
  have hb : coordRingVal z b = z := by
    change ((b : L) : Genuine.Ω X.E) = z
    simp only [b, coe_ringMap, coe_coordRingBotEquiv, Polynomial.aeval_X]
  have hv := hψ (ψ.symm b)
  rw [ψ.apply_symm_apply] at hv
  change coordRingVal z b = realizeValue X (ψ.symm b) at hv
  rw [← hb, hv]
  exact realizeValue_mem_valuation X W hW _

end Iut.SourceFaithful.GateBNativeInertiaBridge
#print axioms Iut.SourceFaithful.GateBNativeInertiaBridge.realizeValue_fixed
#print axioms Iut.SourceFaithful.GateBNativeInertiaBridge.marked_field_fixed
#print axioms Iut.SourceFaithful.GateBNativeInertiaBridge.marked_parameter_mem_valuation
