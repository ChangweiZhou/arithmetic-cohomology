module

public import RequestProject.Faltings.Calculus.ClosedImmersionStalkKernel
public import RequestProject.Faltings.Calculus.OriginalVerticalFibreSectionKernel

/-! The original finite horizontal divisor's finite-place fibre kernel
on genuine scheme stalks. This localizes the already checked original
section quotient. The surface vertical ideal comparison and arithmetic
Euler-characteristic increment are separate downstream obligations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of (𝓞 K)))
  (E : RelEffCartierDivisor p)

/-- The actual fibre-stalk kernel is the extension of the original base
residue-point kernel, through the actual section and germ maps. -/
theorem originalVerticalFibreStalk_kernel
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : (E.ι ≫ p).fiber ⟨v.asIdeal, v.isPrime⟩) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    let j := (E.ι ≫ p).fiberι s
    RingHom.ker (j.stalkMap z).hom =
      (RingHom.ker (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
        ((E.D.presheaf.germ ⊤ (j z) (by trivial)).hom.comp (E.ι ≫ p).appTop.hom) := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hs
  letI : IsClosedImmersion ((E.ι ≫ p).fiberι s) := by
    change IsClosedImmersion (pullback.fst (E.ι ≫ p)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  rw [closedImmersion_stalkMap_kernel_of_isAffine,
    originalVerticalFibreSection_kernel p E v, Ideal.map_map]

/-- This is the stalk of the actual fibre scheme, using the actual
surjective closed-immersion stalk map rather than a substitute algebra. -/
def originalVerticalFibreStalkQuotientEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : (E.ι ≫ p).fiber ⟨v.asIdeal, v.isPrime⟩) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    let j := (E.ι ≫ p).fiberι s
    (E.D.presheaf.stalk (j z) ⧸
      (RingHom.ker (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
        ((E.D.presheaf.germ ⊤ (j z) (by trivial)).hom.comp (E.ι ≫ p).appTop.hom)) ≃+*
      ((E.ι ≫ p).fiber s).presheaf.stalk z := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hs
  letI : IsClosedImmersion ((E.ι ≫ p).fiberι s) := by
    change IsClosedImmersion (pullback.fst (E.ι ≫ p)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  exact (Ideal.quotEquivOfEq (originalVerticalFibreStalk_kernel p E v z).symm).trans
    (RingHom.quotientKerEquivOfSurjective (((E.ι ≫ p).fiberι s).stalkMap_surjective z))

/-- The comparison preserves every original stalk element's image. -/
theorem originalVerticalFibreStalkQuotientEquiv_mk
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : (E.ι ≫ p).fiber ⟨v.asIdeal, v.isPrime⟩)
    (a : E.D.presheaf.stalk ((E.ι ≫ p).fiberι ⟨v.asIdeal, v.isPrime⟩ z)) :
    originalVerticalFibreStalkQuotientEquiv p E v z (Ideal.Quotient.mk _ a) =
      (((E.ι ≫ p).fiberι ⟨v.asIdeal, v.isPrime⟩).stalkMap z).hom a := by
  rfl

end ArithCoh.Faltings.Calculus
