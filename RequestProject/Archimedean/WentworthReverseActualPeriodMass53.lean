module

public import RequestProject.Archimedean.WentworthReversePeriodBounds424
public import RequestProject.Archimedean.WentworthReverseMassFromBounds53

set_option autoImplicit false

/-!
# W08 (4.24) -> integrated (5.3), using the actual PERIOD matrix

This is an interface with the original genus-g complex period matrix
Omega_t, rather than FOUR unrelated formal real matrix blocks.

The limits of all blocks of (Im Omega_t)^(-1) and their COMMON eventual
bound are proved from block-diagonal Omega_t convergence and the
positive definiteness of Im Omega_±. The moving-domain DCT envelope is
constructed by the existing reverse density lemma.

The only analytic assumptions remaining in this producer are:
* Omega_t converges to diag(Omega_+, Omega_-);
* the holomorphic coefficient vectors converge at a.e. fixed point;
* their norms admit a uniform bound on the retained domain;
* the resulting actual canonical density is measurable;
* the limiting normalized canonical density integrates to 1;
* almost every fixed non-nodal point eventually lies in the domain.

The normalized differential family and these last surface facts are
not constructed here. No hypothesis states the desired (5.3) limit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter MeasureTheory

/-- The genuine inverse-imaginary-period matrix for the plumbed
genus-g surface, retained as one combined matrix until block extraction. -/
def inverseImaginaryPeriod
    {gp gm : ℕ} {τ : Type*} (Omega : τ →
      Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℂ)
    (t : τ) : Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℝ :=
  ((Omega t).map Complex.im)⁻¹

/-- Canonical density at the plus component, calculated directly from
the genus-g inverse imaginary period matrix and the two blocks of
normalized abelian differential coefficients. -/
def canonicalDensityFromPeriods
    (gp gm : ℕ)
    (Q : Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℝ)
    (u : Fin gp → ℂ) (v : Fin gm → ℂ) : ℝ :=
  fourBlockCanonicalDensity gp gm
    (fun i j => Q (Sum.inl i) (Sum.inl j))
    (fun i j => Q (Sum.inl i) (Sum.inr j))
    (fun i j => Q (Sum.inr i) (Sum.inl j))
    (fun i j => Q (Sum.inr i) (Sum.inr j)) u v

/-- Actual genus-g period data (instead of arbitrary 4-block inputs)
and eventually bounded normalized differential coefficients imply the
canonical-mass limit g_+/g over the moving retained component. -/
theorem canonical_mass_from_complex_period_degeneration
    {τ X : Type*} [MeasurableSpace X]
    (F : Filter τ) [F.IsCountablyGenerated]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : τ → Set X)
    (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (Omega : τ → Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℂ)
    (OmegaPlus : Matrix (Fin gp) (Fin gp) ℂ)
    (OmegaMinus : Matrix (Fin gm) (Fin gm) ℂ)
    (u : τ → X → Fin gp → ℂ)
    (v : τ → X → Fin gm → ℂ)
    (u0 : X → Fin gp → ℂ)
    (hPlus : (OmegaPlus.map Complex.im).PosDef)
    (hMinus : (OmegaMinus.map Complex.im).PosDef)
    (hOmega : Tendsto Omega F
      (nhds (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus)))
    (hSMeas : ∀ t, MeasurableSet (S t))
    (hMeas : ∀ᶠ t in F,
      AEStronglyMeasurable
        ((S t).indicator (fun x => canonicalDensityFromPeriods gp gm
          (inverseImaginaryPeriod Omega t) (u t x) (v t x))) μ)
    (hInterior : ∀ᵐ x ∂μ, ∀ᶠ t in F, x ∈ S t)
    (hu : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun t => u t x i) F (nhds (u0 x i)))
    (hv : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun t => v t x i) F (nhds 0))
    (hNorm : (∫ x,
      realHermitianBlock ((OmegaPlus.map Complex.im)⁻¹ : Matrix (Fin gp) (Fin gp) ℝ)
        (u0 x) (u0 x) / (gp : ℝ) ∂μ) = 1)
    (U : ℝ) (hU : 0 ≤ U)
    (huBound : ∀ᶠ t in F, ∀ x, x ∈ S t → ∀ i, ‖u t x i‖ ≤ U)
    (hvBound : ∀ᶠ t in F, ∀ x, x ∈ S t → ∀ i, ‖v t x i‖ ≤ U) :
    Tendsto (fun t => ∫ x in S t,
      canonicalDensityFromPeriods gp gm
        (inverseImaginaryPeriod Omega t) (u t x) (v t x) ∂μ) F
      (nhds ((gp : ℝ) / genusDenom gp gm)) := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ :=
    inverse_imaginary_period_blocks_of_posDef F gp gm
      Omega OmegaPlus OmegaMinus hPlus hMinus hOmega
  obtain ⟨K, hK, hkpp, hkpm, hkmp, hkmm⟩ :=
    inverse_imaginary_period_four_blocks_eventually_bounded
      F gp gm Omega OmegaPlus OmegaMinus hPlus hMinus hOmega
  exact canonical_component_mass_from_424_uniform F μ S gp gm hgp hgm
    (fun t i j => (inverseImaginaryPeriod Omega t)
      (Sum.inl i) (Sum.inl j))
    (fun t i j => (inverseImaginaryPeriod Omega t)
      (Sum.inl i) (Sum.inr j))
    (fun t i j => (inverseImaginaryPeriod Omega t)
      (Sum.inr i) (Sum.inl j))
    (fun t i j => (inverseImaginaryPeriod Omega t)
      (Sum.inr i) (Sum.inr j))
    u v (fun i j => ((OmegaPlus.map Complex.im)⁻¹ : Matrix (Fin gp) (Fin gp) ℝ) i j)
    (fun i j => ((OmegaMinus.map Complex.im)⁻¹ : Matrix (Fin gm) (Fin gm) ℝ) i j)
    u0 K U hK hU hSMeas hMeas hInterior
    hpp hpm hmp hmm hu hv hNorm
    hkpp hkpm hkmp hkmm huBound hvBound

end ArithCoh.Archimedean.WentworthReverse
end
