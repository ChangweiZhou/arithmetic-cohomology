import RequestProject.DRR.Noether.TorsionPresentationLattice

/-! Attach the canonical section order to the literal coordinate map of the
original tensor/dual ideal-presentation determinant. The map is built from
multiplication and dual evaluation, and its range is proved to be the
original inverse ideal. No lattice-image or section-order identity is an input.
The arithmetic metric-degree carrier is not imported. -/

noncomputable section
set_option autoImplicit false
open NumberField IsDedekindDomain FractionalIdeal
open ArithCoh.SerreLambda ArithCoh.Mumford
open scoped nonZeroDivisors
namespace ArithCoh.DRR.Noether
variable {K : Type} [Field K] [NumberField K]

/-- The original presentation determinant identifies with the literal
inverse-ideal lattice used by the canonical generic section. -/
def quotientPresentationCanonicalLatticeEquiv (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    quotientPresentationDetLine I hI ≃ₗ[𝓞 K]
      torsionQuotientDetLattice (K := K) I :=
  (quotientPresentationDetLineEquiv I hI).trans
    (LinearEquiv.ofEq _ _ (quotientIdealUnit_inverse_val I hI))

/-- The actual integral determinant's canonical coordinate in the number field. -/
def quotientPresentationCoordinate (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    quotientPresentationDetLine I hI →ₗ[𝓞 K] K :=
  (torsionQuotientDetLattice (K := K) I).subtype.comp
    (quotientPresentationCanonicalLatticeEquiv I hI).toLinearMap

/-- The attachment does not change the original multiplication/dual-evaluation
coordinate; the only intervening map is equality of the two actual lattices. -/
theorem quotientPresentationCoordinate_apply (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (x : quotientPresentationDetLine I hI) :
    quotientPresentationCoordinate I hI x =
      (quotientPresentationDetLineEquiv I hI x : K) := rfl

/-- The literal integral determinant embeds in its generic coordinate line. -/
theorem quotientPresentationCoordinate_injective (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Function.Injective (quotientPresentationCoordinate I hI) := by
  intro x y h
  apply (quotientPresentationCanonicalLatticeEquiv I hI).injective
  exact Subtype.ext h

/-- The image of the original determinant map is the inverse ideal itself,
not merely an isomorphic module or an equal Picard class. -/
theorem quotientPresentationCoordinate_range (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    LinearMap.range (quotientPresentationCoordinate I hI) =
      torsionQuotientDetLattice (K := K) I := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (quotientPresentationCanonicalLatticeEquiv I hI y).property
  · intro hx
    obtain ⟨y, hy⟩ :=
      (quotientPresentationCanonicalLatticeEquiv I hI).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- The canonical generic section 1 has the actual ideal order relative
to the image of the original integral determinant coordinate map. -/
theorem quotientPresentationCoordinate_sectionOrd (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 K)) :
    sectionOrd K v (LinearMap.range (quotientPresentationCoordinate I hI)) (1 : K) =
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [quotientPresentationCoordinate_range]
  exact torsionQuotientDetSectionOrd I hI v

end ArithCoh.DRR.Noether
