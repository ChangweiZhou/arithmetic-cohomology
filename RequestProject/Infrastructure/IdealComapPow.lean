import Mathlib.RingTheory.Ideal.Maps

/-!
# Pulling back powers of an ideal along a ring isomorphism

`comap_pow_of_bijective`: `f⁻¹(I^n) = (f⁻¹ I)^n` for a bijective ring homomorphism `f`.
-/

namespace ArithCoh.Infrastructure

theorem comap_pow_of_bijective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Bijective f) (I : Ideal S) (n : ℕ) :
    (I ^ n).comap f = (I.comap f) ^ n := by
  have h : ∀ J : Ideal S, J.comap f = J.comap (RingEquiv.ofBijective f hf) := fun J => rfl
  rw [h, h, ← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]

end ArithCoh.Infrastructure
