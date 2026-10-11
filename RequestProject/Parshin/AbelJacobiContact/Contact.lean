import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Consequences of unit comparison, without assuming a geometric producer. -/
namespace ArithCoh.Parshin.AbelJacobiContact
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
open IsDiscreteValuationRing

theorem unit_channel_order (u h : R) (hu : IsUnit u) :
    addVal R (u * h) = addVal R h := by
  rw [addVal_mul, addVal_eq_zero_iff.mpr hu, zero_add]

/-- All channels sharing a parameter up to units have exactly its order. -/
theorem channel_power_order (u π : R) (hu : IsUnit u)
    (hπ : Irreducible π) (m : ℕ) : addVal R (u * π ^ m) = m := by
  rw [unit_channel_order u _ hu, hπ.addVal_pow]

/-- A finite packet of unit multiples cannot impose a bound on a free parameter. -/
theorem packet_unbounded {ι : Type*} (u : ι → R)
    (hu : ∀ i, IsUnit (u i)) (π : R) (hπ : Irreducible π) (bound : ℕ) :
    ∃ h : R, ∀ i, addVal R (u i * h) = (bound + 1 : ℕ) := by
  exact ⟨π ^ (bound + 1), fun i => channel_power_order (u i) π (hu i) hπ _⟩

end ArithCoh.Parshin.AbelJacobiContact
