import GateBNormalizedCoreMultiplicity
import GateBNormalizedCoverEtale
import GateBJointCoreNormalization
import Pi1.Orbicurve.Lefschetz

/-! Extend the SAME normalized original cover by constants. Its completed
stabilizer function is constructed with generic contraction order one; the
full étaleness equation is then DERIVED by Lefschetz base change. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBCompletedCoverEtale
open AffOrbicurve IntermediateField GateBNormalizedCoreMultiplicity

section Generic
variable {k K Ω : Type u} [Field k] [Field K] [Field Ω]
  [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  [IsAlgClosed Ω] [CharZero k] (z : Ω)

/-- Literal constants compositum, inside the SAME source closure. -/
def completedField (L : IntermediateField (K₀ k z) Ω) : IntermediateField (K₀ K z) Ω :=
  IntermediateField.adjoin (K₀ K z) (L : Set Ω)

theorem constantsInclusion (L : IntermediateField (K₀ k z) Ω) :
    ∀ x ∈ L, x ∈ completedField (K := K) z L :=
  fun _ hx => IntermediateField.subset_adjoin (K₀ K z) _ hx

theorem coreInclusion (Lg : IntermediateField (K₀ k z) Ω)
    (Ll : IntermediateField (K₀ K z) Ω)
    (hl : Ll = completedField (K := K) z Lg) : ∀ x ∈ Lg, x ∈ Ll := by
  intro x hx
  rw [hl]
  exact constantsInclusion z Lg x hx

/-- The completed cover multiplicity is not evaluated at a global generic
ideal: that branch is ONE, while nongeneric contraction keeps its actual order. -/
def completedMultiplicity (L : IntermediateField (K₀ k z) Ω)
    (m : Ideal (coordRing k z L) → ℕ) :
    Ideal (coordRing K z (completedField (K := K) z L)) → ℕ := fun q =>
  if q.comap (bcMap (constantsInclusion (K := K) z L)) = ⊥ then 1
  else m (q.comap (bcMap (constantsInclusion (K := K) z L)))

/-- Construct the completed cover field and its full ramification/stabilizer
identity over the already constructed completed core. -/
theorem completed_etale
    (ht : Transcendental K z)
    (Lg LX : IntermediateField (K₀ k z) Ω)
    (Ll : IntermediateField (K₀ K z) Ω)
    [FiniteDimensional (K₀ k z) LX]
    (h : Lg ≤ LX) (hl : Ll = completedField (K := K) z Lg)
    (mG : Ideal (coordRing k z Lg) → ℕ)
    (mX : Ideal (coordRing k z LX) → ℕ)
    (mL : Ideal (coordRing K z Ll) → ℕ)
    (hs : StabilizerBaseChange
      (bcMap (coreInclusion z Lg Ll hl)) mG mL)
    (he : ∀ (q : Ideal (coordRing k z LX)), q.IsMaximal →
      (letI := algRing z h; q.ramificationIdx (coordRing k z Lg)) * mX q =
        mG (q.comap (ringMap z h))) :
    ∃ hlocal : Ll ≤ completedField (K := K) z LX,
      ∀ (q : Ideal (coordRing K z (completedField (K := K) z LX))), q.IsMaximal →
        (letI := algRing z hlocal; q.ramificationIdx (coordRing K z Ll)) *
          completedMultiplicity z LX mX q = mL (q.comap (ringMap z hlocal)) := by
  let h1 : ∀ x ∈ Lg, x ∈ Ll := coreInclusion z Lg Ll hl
  have hlocal : Ll ≤ completedField (K := K) z LX := by
    rw [hl]
    exact IntermediateField.adjoin.mono _ _ _ h
  refine ⟨hlocal, ?_⟩
  apply etale_bc ht h hlocal h1 (constantsInclusion (K := K) z LX)
    hl.le (le_refl _)
    (fun q hq hz => (hs q hq).1 hz)
    (fun q hq hz => (hs q hq).2 hz)
    (fun q _ hz => by simp [completedMultiplicity, hz])
    (fun q _ hz => by simp [completedMultiplicity, hz]) he

end Generic
end Iut.SourceFaithful.GateBCompletedCoverEtale
#print axioms Iut.SourceFaithful.GateBCompletedCoverEtale.completed_etale
