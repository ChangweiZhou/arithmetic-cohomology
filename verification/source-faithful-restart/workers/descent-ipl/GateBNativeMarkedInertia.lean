import GateBNativeInertiaBridge

/-! Apply the derived marked scheme pullback to ORIGINAL native inertia
generators, preserving every original cover coordinate. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBNativeMarkedInertia
open AffOrbicurve IntermediateField Iut.Anabelian
open GateBOriginalLocalValues GateBOriginalMarkedPullback GateBNativeInertiaBridge
open GateBNormalizedCoreMultiplicity GateBCompletedCoverEtale

private def overParameter
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (z : Ω) (L : IntermediateField (K₀ K z) Ω) (σ : Ω ≃+* Ω)
    (hσ : ∀ x ∈ L, σ x = x) : Ω ≃ₐ[K₀ K z] Ω :=
  { σ with commutes' := fun a => hσ a (L.algebraMap_mem a) }

/-- Every native inertia generator fixes ALL original marked cover values once
the actual marked compositum pullback has been constructed. -/
theorem native_inertia_fixes_marked_field
    {K : Type u} [Field K] [CharZero K] (A : Orbicurve K)
    (z : Genuine.Ω A.E) (ht : Transcendental K z)
    (LA Z : IntermediateField (K₀ K z) (Genuine.Ω A.E))
    [FiniteDimensional (K₀ K z) LA] [FiniteDimensional (K₀ K z) Z]
    (ψA : (Genuine.realize A.E A.level A.M A.pm).A ≃ₐ[K] coordRing K z LA)
    (hAvalue : ∀ a, ((ψA a : LA) : Genuine.Ω A.E) = realizeValue A a)
    (mZ : Ideal (coordRing K z Z) → ℕ)
    (hone : ∀ q, (Genuine.realize A.E A.level A.M A.pm).mult q = 1)
    (hpull : GateBMarkedSchemePullback.SchemePullback z LA Z
      (transportMultiplicity ψA.toRingEquiv (Genuine.realize A.E A.level A.M A.pm).mult) mZ)
    (σ : Genuine.Hgp A.E A.level A.M A.pm)
    (hσ : σ.val ∈ Genuine.Sgen A.E A.level A.M) (x : Genuine.Ω A.E) (hxZ : x ∈ Z) :
    σ.val x = x := by
  classical
  letI : Normal (K₀ K z) (Genuine.Ω A.E) :=
    GateBOriginalLocalNormalClosure.normal_of_marked_source A z LA ψA hAvalue
  haveI : CharZero (K₀ K z) :=
    charZero_of_injective_algebraMap (algebraMap K (K₀ K z)).injective
  letI : IsGalois (K₀ K z) (Genuine.Ω A.E) :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := inferInstance }
  have hfixA : ∀ y ∈ LA, σ.val y = y :=
    marked_field_fixed (realizeValue A) z LA ψA hAvalue σ.val.toRingEquiv
      (realizeValue_fixed A σ)
  let τ := overParameter z LA σ.val.toRingEquiv hfixA
  rcases hσ with ⟨_, W, hc, hx, hi⟩
  have hW : IsCentered K (Genuine.xG A.E) W := ⟨hc, hx⟩
  have hWz : IsCentered K z W :=
    ⟨hc, marked_parameter_mem_valuation A z ht LA ψA hAvalue W hW⟩
  have hτi : τ ∈ GaloisPi1.inertia (P := K₀ K z) W := hi
  have hτA : τ ∈ LA.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff LA τ).mpr hfixA
  have hfixed := GateBSchemeInertia.schemePullback_inertia z ht LA Z
    (transportMultiplicity ψA.toRingEquiv (Genuine.realize A.E A.level A.M A.pm).mult) mZ
    (fun q => hone (q.comap ψA.toRingHom)) hpull W hWz ⟨hτi, hτA⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ τ).mp hfixed _ ((le_sup_left : Z ≤ Z ⊔ LA) hxZ)

end Iut.SourceFaithful.GateBNativeMarkedInertia
#print axioms Iut.SourceFaithful.GateBNativeMarkedInertia.native_inertia_fixes_marked_field
