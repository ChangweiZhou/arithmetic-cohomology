module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Weyl's lemma in the plane (T5 sub-plan, step H3)

* `WeylLemmaPlane`: the **isolated research-scale step** of H3, stated precisely. A locally integrable
  `u : ℂ → ℝ` on an open `U` that is weakly harmonic (`∫ u Δφ = 0` for every smooth `φ` with compact
  support in `U`) agrees almost everywhere on `U` with a harmonic function. The classical proof
  mollifies with a radial bump, uses the mean-value property of the smooth mollified functions
  and lets the radius go to zero. Mathlib has the bumps, convolution and the mean-value property
  (`HarmonicOnNhd.circleAverage_eq`), but it has no derivative-of-convolution identity for the
  Laplacian and no weak-harmonic regularity theory.
* `exists_realOfHolomorphic_of_weaklyHarmonic`: under `WeylLemmaPlane`, a weakly harmonic function on
  a disc is a.e. the real part of a holomorphic function (with Mathlib's
  `harmonic_is_realOfHolomorphic`). This is the form in which H4 uses H3.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace ArithCoh.Theta

/-- `u` is weakly harmonic on `U`: `∫ u Δφ = 0` for all smooth `φ` compactly supported in `U`. -/
def WeaklyHarmonicOn (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z, u z * Laplacian.laplacian φ z = 0

/-- **Weyl's lemma in the plane** (isolated step H3 of the Hodge–Weyl sub-plan). -/
def WeylLemmaPlane : Prop :=
  ∀ (U : Set ℂ), IsOpen U → ∀ u : ℂ → ℝ, LocallyIntegrableOn u U → WeaklyHarmonicOn u U →
    ∃ v : ℂ → ℝ, HarmonicOnNhd v U ∧ ∀ᵐ z ∂(volume.restrict U), u z = v z

/-- Under Weyl's lemma, a weakly harmonic function on a disc is a.e. the real part of a
holomorphic function. -/
theorem exists_realOfHolomorphic_of_weaklyHarmonic (hW : WeylLemmaPlane) {c : ℂ} {r : ℝ}
    {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (ball c r)) (hh : WeaklyHarmonicOn u (ball c r)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c r) ∧
      ∀ᵐ z ∂(volume.restrict (ball c r)), u z = (F z).re := by
  obtain ⟨v, hv, hae⟩ := hW (ball c r) isOpen_ball u hu hh
  obtain ⟨F, hF, heq⟩ := harmonic_is_realOfHolomorphic hv
  refine ⟨F, hF, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz hzb
  rw [hz]; exact (heq hzb).symm

end ArithCoh.Theta
