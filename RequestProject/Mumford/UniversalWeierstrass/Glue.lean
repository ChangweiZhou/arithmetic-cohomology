import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Gluing for a cover of an affine scheme by two principal opens

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

Let `z, g ∈ B` with `IsCoprime z g` (that is, `D(z) ∪ D(g) = Spec B`). If an element of
`B[1/z]` and an element of `B[1/g]` have the same image in `B[1/(zg)]`, they are restrictions
of one element of `B`. This is the sheaf condition of `𝒪_{Spec B}` for this cover.

The localisations are given by ring maps together with the properties actually used (a unit
and a surjectivity statement for `B[1/z]` and `B[1/g]`, and `exists_of_eq` for `B[1/(zg)]`). The
lemma then applies to the concrete chart rings of `Charts.lean` without installing global
algebra instances.
-/

namespace ArithCoh.UniversalWeierstrass

variable {B Bz Bg T : Type*} [CommRing B] [CommRing Bz] [CommRing Bg] [CommRing T]

/-- **Gluing for `D(z) ∪ D(g)`.** -/
theorem glue_two (z g : B) (hzg : IsCoprime z g)
    (iz : B →+* Bz) (hz_unit : IsUnit (iz z)) (hz_surj : ∀ v, ∃ (n : ℕ) (b : B), v * iz z ^ n = iz b)
    (ig : B →+* Bg) (hg_unit : IsUnit (ig g)) (hg_surj : ∀ w, ∃ (n : ℕ) (b : B), w * ig g ^ n = ig b)
    (iT : B →+* T) (hT : ∀ a b : B, iT a = iT b → ∃ N : ℕ, (z * g) ^ N * a = (z * g) ^ N * b)
    (jz : Bz →+* T) (hjz : jz.comp iz = iT) (jg : Bg →+* T) (hjg : jg.comp ig = iT)
    (v : Bz) (w : Bg) (hvw : jz v = jg w) :
    ∃ c : B, iz c = v ∧ ig c = w := by
  obtain ⟨n, b1, hv⟩ := hz_surj v
  obtain ⟨m, b2, hw⟩ := hg_surj w
  have hjz' : ∀ b, jz (iz b) = iT b := fun b => congrArg (· b) hjz
  have hjg' : ∀ b, jg (ig b) = iT b := fun b => congrArg (· b) hjg
  have hrel : iT (b1 * g ^ m) = iT (b2 * z ^ n) := by
    rw [map_mul, map_mul, ← hjz' b1, ← hv, ← hjg' b2, ← hw]
    simp only [map_mul, map_pow, hjz', hjg', hvw]
    ring
  obtain ⟨N, hN⟩ := hT _ _ hrel
  obtain ⟨P, Q, hPQ⟩ := (hzg.pow (m := n + N) (n := m + N))
  refine ⟨b1 * P * z ^ N + Q * b2 * g ^ N, ?_, ?_⟩
  · -- in `B[1/z]`: `g^(N+m) b1 = g^N b2 z^n` after cancelling `z^N`
    have h1 : iz (g ^ (N + m) * b1) = iz (g ^ N * b2 * z ^ n) := by
      have : z ^ N * (g ^ (N + m) * b1) = z ^ N * (g ^ N * b2 * z ^ n) := by
        linear_combination hN
      have hu := (hz_unit.pow N).mul_left_inj (b := iz (g ^ (N + m) * b1))
        (c := iz (g ^ N * b2 * z ^ n))
      rw [← map_pow] at hu
      exact (hu.mp (by rw [← map_mul, ← map_mul, mul_comm (g ^ (N + m) * b1), this, mul_comm]))
    have hu := (hz_unit.pow n).mul_left_inj (b := iz (b1 * P * z ^ N + Q * b2 * g ^ N)) (c := v)
    apply hu.mp
    rw [hv, ← map_pow, ← map_mul]
    have : iz ((b1 * P * z ^ N + Q * b2 * g ^ N) * z ^ n) =
        iz (b1 * (P * z ^ (n + N))) + iz Q * iz (g ^ N * b2 * z ^ n) := by
      rw [← map_mul, ← map_add]; congr 1; ring
    rw [this, ← h1, ← map_mul, ← map_add]
    congr 1
    linear_combination b1 * hPQ
  · have h1 : ig (z ^ (N + n) * b2) = ig (z ^ N * b1 * g ^ m) := by
      have : g ^ N * (z ^ (N + n) * b2) = g ^ N * (z ^ N * b1 * g ^ m) := by
        linear_combination hN.symm
      have hu := (hg_unit.pow N).mul_left_inj (b := ig (z ^ (N + n) * b2))
        (c := ig (z ^ N * b1 * g ^ m))
      rw [← map_pow] at hu
      exact (hu.mp (by rw [← map_mul, ← map_mul, mul_comm (z ^ (N + n) * b2), this, mul_comm]))
    have hu := (hg_unit.pow m).mul_left_inj (b := ig (b1 * P * z ^ N + Q * b2 * g ^ N)) (c := w)
    apply hu.mp
    rw [hw, ← map_pow, ← map_mul]
    have : ig ((b1 * P * z ^ N + Q * b2 * g ^ N) * g ^ m) =
        ig P * ig (z ^ N * b1 * g ^ m) + ig (b2 * (Q * g ^ (m + N))) := by
      rw [← map_mul, ← map_add]; congr 1; ring
    rw [this, ← h1, ← map_mul, ← map_add]
    congr 1
    linear_combination b2 * hPQ

end ArithCoh.UniversalWeierstrass
