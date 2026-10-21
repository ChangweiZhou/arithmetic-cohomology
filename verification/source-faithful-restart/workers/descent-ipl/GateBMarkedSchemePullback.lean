import GateBOriginalLocalScheme
import GateBOriginalLocalNormalClosure
import Pi1.Orbicurve.Pullback

/-! Use the marked fields themselves: the pullback field is literally Z ⊔ A,
not a new unmarked presentation. If A is the original scheme source, every
pullback stabilizer is forced to one by the actual étale equation. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBMarkedSchemePullback
open AffOrbicurve IntermediateField

open GateBNormalizedCoreMultiplicity

theorem transported_mult_pos
    {k R : Type u} [Field k] [CommRing R]
    (C : AffOrbicurve k) (e : C.A ≃+* R) (q : Ideal R) (hq : q.IsMaximal) :
    0 < transportMultiplicity e C.mult q :=
  letI := hq
  C.mult_pos _ (Ideal.comap_isMaximal_of_surjective _ e.surjective)

theorem transported_mult_finite
    {k R : Type u} [Field k] [CommRing R]
    (C : AffOrbicurve k) (e : C.A ≃+* R) :
    {q : Ideal R | q.IsMaximal ∧ transportMultiplicity e C.mult q ≠ 1}.Finite := by
  refine (C.finite_mult.image fun p => p.comap e.symm.toRingHom).subset ?_
  rintro q ⟨hq, hne⟩
  refine ⟨q.comap e.toRingHom,
    ⟨Ideal.comap_isMaximal_of_surjective _ e.surjective, hne⟩, ?_⟩
  ext a
  change e (e.symm a) ∈ q ↔ a ∈ q
  rw [e.apply_symm_apply]

/-- Exact compositum pullback output, including its source-scheme condition. -/
def SchemePullback
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (z : Ω)
    (A Z : IntermediateField (K₀ k z) Ω)
    (mA : Ideal (coordRing k z A) → ℕ) (mZ : Ideal (coordRing k z Z) → ℕ) : Prop :=
  ∃ m : Ideal (coordRing k z (Z ⊔ A)) → ℕ,
    (∀ q, q.IsMaximal → 0 < m q) ∧
    {q : Ideal (coordRing k z (Z ⊔ A)) | q.IsMaximal ∧ m q ≠ 1}.Finite ∧
    (∀ q, q.IsMaximal → m q = 1) ∧
    (∀ q : Ideal (coordRing k z (Z ⊔ A)), q.IsMaximal →
      (letI := algRing z (le_sup_left : Z ≤ Z ⊔ A);
        q.ramificationIdx (coordRing k z Z)) * m q = mZ (q.comap (ringMap z le_sup_left))) ∧
    (∀ q : Ideal (coordRing k z (Z ⊔ A)), q.IsMaximal →
      (letI := algRing z (le_sup_right : A ≤ Z ⊔ A);
        q.ramificationIdx (coordRing k z A)) * m q = mA (q.comap (ringMap z le_sup_right)))

/-- Construct the literal marked compositum and derive its ordinary scheme
condition; normality here is instantiated by the checked original-source result. -/
theorem scheme_pullback
    {k Ω : Type u} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    (z : Ω) [Normal (K₀ k z) Ω] (ht : Transcendental k z)
    (B A Z : IntermediateField (K₀ k z) Ω)
    [FiniteDimensional (K₀ k z) B] [FiniteDimensional (K₀ k z) A]
    [FiniteDimensional (K₀ k z) Z]
    (hA : B ≤ A) (hZ : B ≤ Z)
    (mB : Ideal (coordRing k z B) → ℕ)
    (mA : Ideal (coordRing k z A) → ℕ) (mZ : Ideal (coordRing k z Z) → ℕ)
    (hpos : ∀ q, q.IsMaximal → 0 < mB q)
    (hfin : {q : Ideal (coordRing k z B) | q.IsMaximal ∧ mB q ≠ 1}.Finite)
    (hone : ∀ q, mA q = 1)
    (heA : ∀ q : Ideal (coordRing k z A), q.IsMaximal →
      (letI := algRing z hA; q.ramificationIdx (coordRing k z B)) * mA q =
        mB (q.comap (ringMap z hA)))
    (heZ : ∀ q : Ideal (coordRing k z Z), q.IsMaximal →
      (letI := algRing z hZ; q.ramificationIdx (coordRing k z B)) * mZ q =
        mB (q.comap (ringMap z hZ))) :
    SchemePullback z A Z mA mZ := by
  obtain ⟨m, hmpos, hmfin, hmZ, hmA⟩ :=
    exists_pullback_subfield z ht hA hZ mB hpos hfin mA mZ heA heZ
  refine ⟨m, hmpos, hmfin, ?_, hmZ, hmA⟩
  intro q hq
  have he := hmA q hq
  rw [hone] at he
  apply Nat.dvd_one.mp
  exact ⟨_, he.symm.trans (Nat.mul_comm _ _)⟩

end Iut.SourceFaithful.GateBMarkedSchemePullback
#print axioms Iut.SourceFaithful.GateBMarkedSchemePullback.scheme_pullback
