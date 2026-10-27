import RequestProject.Mumford.UniversalWeierstrass.ZeroSectionIdeal
import RequestProject.Infrastructure.IdealComapPow

/-!
# The chart ideals `I_O^n` are the powers of the Mathlib ideal sheaf of the zero section

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §30 and the committed receipt.

For the ideal sheaf `𝓘 = (σO W).ker` of the zero section (§25) and its powers `𝓘^n` in Mathlib's
semiring `(curve W).IdealSheafData`:
* `zeroSection_ker_pow_UY`: on `D₊Y`, pulled back along `O(D₊Y) ≅ Γ(E_W, D₊Y)`, `𝓘^n` is `I_O^n`.
  This is the ideal of `n·O` used by `nODiv`, `pairingN`, `restrict_generator` and VAR2.
* `zeroSection_ker_pow_UZ`: on `D₊Z`, `𝓘^n = ⊤`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

noncomputable section

namespace ArithCoh.UniversalWeierstrass

variable {k : Type u} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **`𝓘^n` on `D₊Y` is `I_O^n`.** -/
theorem zeroSection_ker_pow_UY (n : ℕ) :
    ((((σO W).ker ^ n).ideal ⟨UY W, isAffineOpen_UY' W⟩).comap
        ((ιY W).appIso ⊤).inv.hom).comap
        (Scheme.ΓSpecIso (CommRingCat.of (YRing W))).inv.hom = IO W ^ n := by
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    ArithCoh.Infrastructure.comap_pow_of_bijective _ (ConcreteCategory.bijective_of_isIso _),
    ArithCoh.Infrastructure.comap_pow_of_bijective _ (ConcreteCategory.bijective_of_isIso _),
    zeroSection_ker_UY]

/-- **`𝓘^n` on `D₊Z` is the unit ideal.** -/
theorem zeroSection_ker_pow_UZ (n : ℕ) :
    ((σO W).ker ^ n).ideal ⟨UZ W, isAffineOpen_UZ' W⟩ = ⊤ := by
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, zeroSection_ker_UZ, Ideal.top_pow]

end ArithCoh.UniversalWeierstrass
