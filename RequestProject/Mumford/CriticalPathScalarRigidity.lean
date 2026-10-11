module

public import RequestProject.Mumford.CriticalPathLocalGlobal
import Lean.Elab.Tactic.Omega

/-!
# CP1/CP2 normalization rigidity for the original rational section

A generic Mumford section cannot be renormalized by an arbitrary nonzero
fraction-field scalar without affecting its local orders. This file proves
the exact coefficient-ideal transformation and the *if and only if*:
once its finite local orders are prescribed, a new scalar normalization
preserves all orders precisely when the scalar's inverse generates the
unit fractional ideal. Thus CP2 can determine CP1 only up to a base unit.

These theorems use the original `GenericLine.coeffIdeal` and `sectionOrd`;
they do not supply a Mumford section, its local geometric orders, or a
canonical choice of base unit. They are not a Mumford-isomorphism axiom.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IsDedekindDomain FractionalIdeal nonZeroDivisors Module

namespace ArithCoh.Mumford.CriticalPath

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

/-- Re-express the *same original lattice* in the frame `c • s`.
The necessary coefficient change is multiplication by `(c⁻¹)`,
not by `(c)`. This sign is essential for the Noether comparison. -/
theorem lineSpan_rescale (J : FractionalIdeal R⁰ K) (s : V)
    (c : K) (hc : c ≠ 0) :
    lineSpan (J : Submodule R K) s =
      lineSpan ((J * spanSingleton R⁰ (c⁻¹) : FractionalIdeal R⁰ K) :
        Submodule R K) (c • s) := by
  calc
    lineSpan (J : Submodule R K) s =
        lineSpan (J : Submodule R K) (c⁻¹ • (c • s)) := by
      simp [smul_smul, inv_mul_cancel₀ hc]
    _ = lineSpan ((J : Submodule R K) * Submodule.span R {c⁻¹})
          (c • s) := lineSpan_smul (J : Submodule R K) c⁻¹ (c • s)
    _ = lineSpan ((J * spanSingleton R⁰ (c⁻¹) : FractionalIdeal R⁰ K) :
          Submodule R K) (c • s) := by
      rw [coe_mul, coe_spanSingleton]

/-- The exact *fractional coefficient ideal* of the original lattice in
its rescaled generic frame. This is not merely equality of Picard classes. -/
theorem coeffIdeal_rescale (J : FractionalIdeal R⁰ K)
    {s : V} (hs : s ≠ 0) (c : K) (hc : c ≠ 0) :
    coeffIdeal K (lineSpan (J : Submodule R K) s) (c • s) =
      J * spanSingleton R⁰ (c⁻¹) := by
  rw [lineSpan_rescale J s c hc]
  exact coeffIdeal_lineSpan _ (smul_ne_zero hc hs)

/-- Rescaling a fixed rational section changes its local order by the
valuation of the scalar (equivalently minus the valuation of `c⁻¹`).
The underlying integral lattice is not changed. -/
theorem sectionOrd_rescale (J : FractionalIdeal R⁰ K) (hJ : J ≠ 0)
    {s : V} (hs : s ≠ 0) (c : K) (hc : c ≠ 0)
    (v : HeightOneSpectrum R) :
    sectionOrd K v (lineSpan (J : Submodule R K) s) (c • s) =
      sectionOrd K v (lineSpan (J : Submodule R K) s) s -
        count K v (spanSingleton R⁰ (c⁻¹)) := by
  have hC : spanSingleton R⁰ (c⁻¹) ≠ 0 :=
    spanSingleton_ne_zero_iff.mpr (inv_ne_zero hc)
  calc
    sectionOrd K v (lineSpan (J : Submodule R K) s) (c • s) =
        -count K v (J * spanSingleton R⁰ (c⁻¹)) := by
      rw [sectionOrd, coeffIdeal_rescale J hs c hc]
    _ = -count K v J - count K v (spanSingleton R⁰ (c⁻¹)) := by
      rw [count_mul K v hJ hC]
      ring
    _ = sectionOrd K v (lineSpan (J : Submodule R K) s) s -
          count K v (spanSingleton R⁰ (c⁻¹)) := by
      rw [sectionOrd_lineSpan v J hs]

/-- Finite orders are invariant under a scalar whose principal
fractional ideal is the unit ideal. -/
theorem sectionOrd_rescale_of_unit_ideal
    (J : FractionalIdeal R⁰ K) (hJ : J ≠ 0)
    {s : V} (hs : s ≠ 0) (c : K) (hc : c ≠ 0)
    (hunit : spanSingleton R⁰ (c⁻¹) = 1)
    (v : HeightOneSpectrum R) :
    sectionOrd K v (lineSpan (J : Submodule R K) s) (c • s) =
      sectionOrd K v (lineSpan (J : Submodule R K) s) s := by
  rw [sectionOrd_rescale J hJ hs c hc v, hunit, count_one, sub_zero]

/-- **Normalization-rigidity theorem.** For the *same* original lattice
and *same* prescribed geometric local orders `δ`, changing the generic
section by `c` preserves every order iff `(c⁻¹) = (1)` as fractional
ideals. This is exactly the base-unit ambiguity that CP1 must resolve;
CP2 alone cannot fix a canonical scalar or its infinite-place norm. -/
theorem prescribed_orders_rescale_iff_unit_ideal
    (J : FractionalIdeal R⁰ K) (hJ : J ≠ 0)
    {s : V} (hs : s ≠ 0) (c : K) (hc : c ≠ 0)
    (δ : HeightOneSpectrum R →₀ ℤ)
    (hOrders : ∀ v : HeightOneSpectrum R,
      sectionOrd K v (lineSpan (J : Submodule R K) s) s = δ v) :
    (∀ v : HeightOneSpectrum R,
      sectionOrd K v (lineSpan (J : Submodule R K) s) (c • s) = δ v) ↔
      spanSingleton R⁰ (c⁻¹) = 1 := by
  have hC : spanSingleton R⁰ (c⁻¹) ≠ 0 :=
    spanSingleton_ne_zero_iff.mpr (inv_ne_zero hc)
  constructor
  · intro hScaled
    apply fractionalIdeal_eq_one_of_count_eq_zero hC
    intro v
    have h := hScaled v
    rw [sectionOrd_rescale J hJ hs c hc v, hOrders v] at h
    omega
  · intro hunit v
    rw [sectionOrd_rescale J hJ hs c hc v, hunit, count_one, sub_zero]
    exact hOrders v

end ArithCoh.Mumford.CriticalPath
