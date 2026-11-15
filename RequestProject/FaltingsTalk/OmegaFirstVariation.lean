import RequestProject.FaltingsTalk.OmegaExtremal
import RequestProject.FaltingsTalk.DensityOfPotential

/-! # Faltings talk §2, M3(d): the first variation of `ω²`

Along any family of densities `A'_t` whose potentials are `φ + tψ` near `t = 0`
(`∂∂̄(φ + tψ)/(πi) = ν_t − μ_can`), `t ↦ ω²_{ν_t}` is differentiable at `0` with derivative
`firstVariation ν_0 ψ = 8g Σ_w ε_w ∫ ψ_w (μ_can − ν_0)` (`omegaSq_hasDerivAt`).
This vanishes for every real `ψ` iff `ν_0 = μ_can` at every place
(`firstVariation_eq_zero_iff`, `g ≥ 1`). So `μ_can` is the only critical point.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.Noether
open scoped Topology Classical

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance firstVarTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) := complexRationalPointTopology _ _
local instance firstVarMeasurable (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) := borel _
local instance firstVarBorel (w : InfinitePlace K) :
    BorelSpace (ComplexRationalPoint X.C₀ w.embedding) := ⟨rfl⟩

/-- `8g Σ_w ε_w ∫ ψ_w (μ_can,w − ν_w)`. -/
def firstVariation (A' : ArchDensity X) (ψ : ArchTwist X) : ℝ :=
  8 * (ArakelovOmegaMetric.genus X.C : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
    ((meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
        (ψ w).val).re -
      (meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (A' w) (ψ w).val).re)

/-- `B_w(ψ, φ) = Re ∫ ψ_w ∂∂̄φ_w/(πi)`. -/
abbrev placePairing (ψ φ : ArchTwist X) (w : InfinitePlace K) : ℝ :=
  (∫ p, (ψ w).val p * (canonLF X w (φ w)).val p ∂canonMeasure X w).re

theorem placeEnergy_add_smul (φ ψ : ArchTwist X) (hφ : ∀ w p, ((φ w).val p).im = 0) (t : ℝ)
    (w : InfinitePlace K) :
    placeEnergy X (fun w => φ w + (t : ℂ) • ψ w) w =
      placeEnergy X φ w + 2 * t * placePairing X ψ φ w + t ^ 2 * placeEnergy X ψ w := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure X.C₀ w.embedding X.smooth _
    (faltingsCanonicalP X w) (faltingsCanonicalA X w)
  have hint : ∀ f : ComplexRationalPoint X.C₀ w.embedding → ℂ, Continuous f →
      Integrable f (canonMeasure X w) := fun f hf =>
    complexFibreGlobalAreaMeasure_integrable X.C₀ w.embedding X.smooth _ _ _ f hf
  have hc := complexFibreSmoothScalar_continuous X.C₀ w.embedding X.smooth
  have hsym : (∫ p, (φ w).val p * (canonLF X w (ψ w)).val p ∂canonMeasure X w) =
      ∫ p, (ψ w).val p * (canonLF X w (φ w)).val p ∂canonMeasure X w := by
    rw [complexFibreSmoothScalarFaltingsLaplacian_real_bilinear X.C₀ w.embedding X.smooth
      (faltingsCanonicalP X w) (faltingsCanonicalA X w) (φ w) (ψ w) (hφ w)
      (complexFibreSmoothScalarFaltingsLaplacian_im X.C₀ w.embedding X.smooth _ _ (hφ w))]
    simp_rw [mul_comm]
  have hL : canonLF X w (φ w + (t : ℂ) • ψ w) = canonLF X w (φ w) + (t : ℂ) • canonLF X w (ψ w) := by
    simp only [canonLF]
    rw [complexFibreSmoothScalarFaltingsLaplacian_add, faltingsLaplacian_smul]
  have i1 : Integrable (fun p => (φ w).val p * (canonLF X w (φ w)).val p) (canonMeasure X w) :=
    hint _ ((hc _).mul (hc _))
  have i2 : Integrable (fun p => (φ w).val p * (canonLF X w (ψ w)).val p) (canonMeasure X w) :=
    hint _ ((hc _).mul (hc _))
  have i3 : Integrable (fun p => (ψ w).val p * (canonLF X w (φ w)).val p) (canonMeasure X w) :=
    hint _ ((hc _).mul (hc _))
  have i4 : Integrable (fun p => (ψ w).val p * (canonLF X w (ψ w)).val p) (canonMeasure X w) :=
    hint _ ((hc _).mul (hc _))
  have heq : (fun p => (φ w + (t : ℂ) • ψ w).val p * (canonLF X w (φ w + (t : ℂ) • ψ w)).val p) =
      fun p => ((φ w).val p * (canonLF X w (φ w)).val p +
        (t : ℂ) * ((φ w).val p * (canonLF X w (ψ w)).val p)) +
        ((t : ℂ) * ((ψ w).val p * (canonLF X w (φ w)).val p) +
          ((t : ℂ) ^ 2) * ((ψ w).val p * (canonLF X w (ψ w)).val p)) := by
    funext p
    rw [hL]
    change ((φ w).val p + (t : ℂ) * (ψ w).val p) *
      ((canonLF X w (φ w)).val p + (t : ℂ) * (canonLF X w (ψ w)).val p) = _
    ring
  unfold placeEnergy placePairing dirichletEnergy
  change (∫ p, (φ w + (t : ℂ) • ψ w).val p * (canonLF X w (φ w + (t : ℂ) • ψ w)).val p
    ∂canonMeasure X w).re = _
  have j1 : Integrable (fun p => (φ w).val p * (canonLF X w (φ w)).val p +
      (t : ℂ) * ((φ w).val p * (canonLF X w (ψ w)).val p)) (canonMeasure X w) := i1.add (i2.const_mul _)
  have j2 : Integrable (fun p => (t : ℂ) * ((ψ w).val p * (canonLF X w (φ w)).val p) +
      ((t : ℂ) ^ 2) * ((ψ w).val p * (canonLF X w (ψ w)).val p)) (canonMeasure X w) :=
    (i3.const_mul _).add (i4.const_mul _)
  rw [heq, integral_add j1 j2,
    integral_add i1 (i2.const_mul _), integral_add (i3.const_mul _) (i4.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hsym]
  simp only [Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow]
  change _ = (∫ p, (φ w).val p * (canonLF X w (φ w)).val p ∂canonMeasure X w).re + _ + _
  ring

variable (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
  (hne : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint X.C₀ w.embedding))

include hg hne in
/-- **First variation.** -/
theorem omegaSq_hasDerivAt (A'fam : ℝ → ArchDensity X) (φ ψ : ArchTwist X)
    (hfam : ∀ᶠ (t : ℝ) in 𝓝 0, ArchPoisson X (A'fam t) (fun w => φ w + (t : ℂ) • ψ w)) :
    HasDerivAt (fun t : ℝ => omegaSq X (A'fam t) (fun w => φ w + (t : ℂ) • ψ w))
      (firstVariation X (A'fam 0) ψ) 0 := by
  have h0 : ArchPoisson X (A'fam 0) φ := by
    have := hfam.self_of_nhds
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using this
  have hφr : ∀ w p, ((φ w).val p).im = 0 := fun w => (h0 w).real
  set g4 := 4 * (ArakelovOmegaMetric.genus X.C : ℝ)
  set a := (canonPair X).pair (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) -
    g4 * ∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X φ w
  set b := -g4 * ∑ w : InfinitePlace K, (w.mult : ℝ) * (2 * placePairing X ψ φ w)
  set c := -g4 * ∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X ψ w
  have hQ : HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
    simpa using this
  have hb : b = firstVariation X (A'fam 0) ψ := by
    simp only [b, g4, firstVariation]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := poissonPairing X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
      (A'fam 0 w) (φ w) (ψ w) (h0 w)
    change (∫ p, (ψ w).val p * (canonLF X w (φ w)).val p ∂canonMeasure X w).re = _ at this
    simp only [placePairing, this]
    ring
  rw [← hb]
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [hfam] with t ht
  have hc := omegaSq_change X hg hne (A'fam t) _ ht
  simp_rw [placeEnergy_add_smul X φ ψ hφr t] at hc
  have hs : ∑ w : InfinitePlace K, (w.mult : ℝ) * (placeEnergy X φ w + 2 * t * placePairing X ψ φ w +
      t ^ 2 * placeEnergy X ψ w) = (∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X φ w) +
      (∑ w : InfinitePlace K, (w.mult : ℝ) * (2 * placePairing X ψ φ w)) * t +
      (∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X ψ w) * t ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hs] at hc
  simp only [a, b, c]
  linear_combination hc

include hg hne in
/-- **The only critical point is `μ_can`** (`g ≥ 1`): the first variation at `ν` vanishes in every
direction iff `ν_w = μ_can,w` at every place. -/
theorem firstVariation_eq_zero_iff (hgen : 1 ≤ ArakelovOmegaMetric.genus X.C)
    (A' : ArchDensity X) (φ : ArchTwist X) (hφ : ArchPoisson X A' φ) :
    (∀ ψ : ArchTwist X, firstVariation X A' ψ = 0) ↔
      ∀ (w : InfinitePlace K) (p : ComplexRationalPoint X.C₀ w.embedding),
        densityRatio X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (A' w) p =
        Measure.real (complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth
          (SheafOfModules.unit X.C.X.ringCatSheaf) (faltingsCanonicalP X w) (A' w)) univ := by
  rw [← omegaSq_eq_iff X hg hne hgen A' φ hφ]
  constructor
  · intro h
    have h1 := h φ
    have hc := omegaSq_change X hg hne A' φ hφ
    have hfv : firstVariation X A' φ =
        -8 * (ArakelovOmegaMetric.genus X.C : ℝ) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X φ w := by
      unfold firstVariation
      have ht : ∀ w : InfinitePlace K, (w.mult : ℝ) *
          ((meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
            (φ w).val).re -
          (meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (A' w) (φ w).val).re) =
          -((w.mult : ℝ) * placeEnergy X φ w) := by
        intro w
        rw [placeEnergy, dirichletEnergy_poisson X.C₀ w.embedding X.smooth _ _ (A' w) (φ w) (hφ w)]
        ring
      simp_rw [ht, Finset.sum_neg_distrib]
      ring
    rw [hfv] at h1
    linarith
  · intro heq ψ
    have hc := omegaSq_change X hg hne A' φ hφ
    rw [heq, sub_self] at hc
    unfold firstVariation
    have hz : ∀ w : InfinitePlace K, (meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
        (faltingsCanonicalA X w) (ψ w).val).re -
        (meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (A' w) (ψ w).val).re = 0 := by
      intro w
      have hE : placeEnergy X φ w = 0 := by
        have hnn : ∀ v : InfinitePlace K, 0 ≤ (v.mult : ℝ) * placeEnergy X φ v := fun v =>
          mul_nonneg (by positivity) (dirichletEnergy_nonneg _ _ _ _ _ _ (hφ v).real)
        have hg4 : 0 < 4 * (ArakelovOmegaMetric.genus X.C : ℝ) := by
          have : (1 : ℝ) ≤ ArakelovOmegaMetric.genus X.C := by exact_mod_cast hgen
          linarith
        have hsum : ∑ v : InfinitePlace K, (v.mult : ℝ) * placeEnergy X φ v = 0 :=
          (mul_eq_zero.mp hc.symm).resolve_left (neg_ne_zero.mpr hg4.ne')
        have hw := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn v).mp hsum w (Finset.mem_univ _)
        exact (mul_eq_zero.mp hw).resolve_left
          (Nat.cast_ne_zero.mpr (InfinitePlace.mult_pos (w := w)).ne')
      obtain ⟨c, hc'⟩ := (dirichletEnergy_eq_zero_iff _ _ _ _ _ (X.connected w) _ (hφ w).real).mp hE
      have := poissonPairing X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
        (A' w) (φ w) (ψ w) (hφ w)
      rw [hc', complexFibreSmoothScalarFaltingsLaplacian_constant] at this
      have h0 : (∫ p, (ψ w).val p * (0 : complexFibreSmoothScalarSubmodule X.C₀ w.embedding
          X.smooth).val p ∂canonMeasure X w) = 0 := by
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero, integral_zero]
      change (∫ p, (ψ w).val p * (0 : complexFibreSmoothScalarSubmodule X.C₀ w.embedding
          X.smooth).val p ∂canonMeasure X w).re = _ at this
      rw [h0, Complex.zero_re] at this
      linarith
    simp [hz]

include hg hne in
/-- **Non-vacuity**: for every density `A'` with potential `φ` and every real direction `ψ`, a
family with potentials `φ + tψ` near `0` exists, so `omegaSq_hasDerivAt` applies to it. -/
theorem omegaSq_hasDerivAt_exists (A' : ArchDensity X) (φ ψ : ArchTwist X) (hφ : ArchPoisson X A' φ)
    (hψ : ∀ w p, ((ψ w).val p).im = 0) :
    ∃ A'fam : ℝ → ArchDensity X, ArchPoisson X (A'fam 0) φ ∧
      HasDerivAt (fun t : ℝ => omegaSq X (A'fam t) (fun w => φ w + (t : ℂ) • ψ w))
        (firstVariation X (A'fam 0) ψ) 0 := by
  have hex : ∀ w : InfinitePlace K, ∃ Af : ℝ → ComplexFibreSmoothAreaDensity X.C₀ w.embedding X.smooth
      (SheafOfModules.unit X.C.X.ringCatSheaf), ∀ᶠ (t : ℝ) in 𝓝 0,
        DensityPoisson X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
          (Af t) (φ w + (t : ℂ) • ψ w) := by
    intro w
    haveI := hne w
    obtain ⟨q⟩ := hne w
    have hV := canonMeasure_real_univ X hg w
    refine exists_potential_family X.C₀ w.embedding X.smooth (faltingsCanonicalA X w)
      (faltingsCanonicalP X w) hV (φ w) (ψ w) (hφ w).real (hψ w) fun p => ?_
    rw [(hφ w).eq p, Complex.ofReal_re, hV, inv_one]
    have hr := densityRatio_pos X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (A' w) p
    have hV' := complexFibreGlobalAreaMeasure_real_univ_pos X.C₀ w.embedding X.smooth _
      (faltingsCanonicalP X w) (A' w) q
    have := div_pos hr hV'
    linarith
  choose Af hAf using hex
  have hall : ∀ᶠ (t : ℝ) in 𝓝 0, ArchPoisson X (fun w => Af w t) (fun w => φ w + (t : ℂ) • ψ w) :=
    Filter.eventually_all.mpr hAf
  refine ⟨fun t w => Af w t, ?_, omegaSq_hasDerivAt X hg hne _ φ ψ hall⟩
  have := hall.self_of_nhds
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using this

end ArithCoh.FaltingsTalk
