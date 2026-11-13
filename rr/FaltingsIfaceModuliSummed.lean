import FaltingsIfaceModuli

/-! # N12, summed form (the form d8 / N14 actually consume)

`FaltingsModuliBoundaryCoefficientsOne` is the per-place form of N12 as printed on p.416
(`-log ‖s‖_w = δ(X_w) + c` at every infinite place). N14 (`faltingsNoether_delta`) consumes
only d8, which is summed over the infinite places. This file states the summed N12 and proves
that it already gives d8, so the per-place form is needed only for the printed row itself. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField IsDedekindDomain

namespace ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction

/-- **N12, summed form.** One constant `c`; for every `X` of genus `g` a section `s` of the
Mumford line of the canonical λ-lines with `ord_v s = nodeCount v` and
`Σ_w ε_w (-log ‖s‖_w) = Σ_w ε_w (δ(X_w) + c)`. -/
def FaltingsModuliBoundaryCoefficientsOneSummed (g : ℕ) (N : FaltingsModuliNormalization g) :
    Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g →
    ∃ s : K, s ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        faltingsNoetherSectionOrd (faltingsMumfordLine (N.lambdaOmega K X)
          (N.lambdaOmega2 K X)) s v = (faltingsNoetherNodeCount X.C₀ v : ℤ)) ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
          -faltingsNoetherSectionLogNorm (faltingsMumfordLine (N.lambdaOmega K X)
            (N.lambdaOmega2 K X)) s w =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c)

/-- The printed per-place N12 implies the summed form. -/
theorem faltingsModuliBoundaryCoefficientsOneSummed_of_perPlace {g : ℕ}
    (N : FaltingsModuliNormalization g) (h : FaltingsModuliBoundaryCoefficientsOne g N) :
    FaltingsModuliBoundaryCoefficientsOneSummed g N := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun K _ _ X hgen => ?_⟩
  obtain ⟨s, hs, hord, hnorm⟩ := hc K X hgen
  exact ⟨s, hs, hord, Finset.sum_congr rfl fun w _ => by rw [hnorm w]⟩

/-- **Summed N12 ⇒ d8** (same degree hypotheses as
`faltingsModuliInput_of_boundaryCoefficientsOne`). -/
theorem faltingsModuliInput_of_boundaryCoefficientsOneSummed {g : ℕ}
    (N : FaltingsModuliNormalization g) (hg : 2 ≤ g)
    (hN12 : FaltingsModuliBoundaryCoefficientsOneSummed g N)
    (hdeg1 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (N.lambdaOmega K X).degree = faltingsModuliChi N X (N.omegaHat K X))
    (hdeg2 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (N.lambdaOmega2 K X).degree =
        faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X)) :
    FaltingsModuliInput g N := by
  obtain ⟨c, hc⟩ := hN12
  refine ⟨hg, c, ?_⟩
  intro K _ _ X hgen lam1 lam2 mumfordScalar M hlam1 hlam2
  obtain ⟨s, hs, hord, hnorm⟩ := hc K X hgen
  have hsec := faltingsNoether_degree_eq_section
    (faltingsMumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) hs
  rw [faltingsMumfordLine_degree, hdeg1, hdeg2] at hsec
  have hfin : (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      (faltingsNoetherSectionOrd (faltingsMumfordLine (N.lambdaOmega K X)
        (N.lambdaOmega2 K X)) s v : ℝ) * Real.log (faltingsNoetherResidueCard v : ℝ)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v := by
    refine finsum_congr fun v => ?_
    rw [hord v, faltingsNoetherFiniteDelta]
    push_cast
    ring
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        faltingsNoetherSectionLogNorm (faltingsMumfordLine (N.lambdaOmega K X)
          (N.lambdaOmega2 K X)) s w =
      -∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c) := by
    rw [← hnorm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hfin, hinf] at hsec
  have hM := M.infiniteDelta_sum_eq
  rw [hlam1, hlam2] at hM
  have hdef : ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w =
      ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w := rfl
  rw [hdef, hM]
  linarith

end ArithCoh.Faltings.Noether
