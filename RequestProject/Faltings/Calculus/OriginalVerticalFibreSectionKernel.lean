module

public import RequestProject.Faltings.Calculus.AffineClosedPullbackKernel
public import RequestProject.DRR.Divisor.RelativeCartierCore
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! The literal finite-place fibre of the original finite-flat Cartier
scheme has the expected global-section quotient. This removes a supplied
affine fibre-kernel identity. The surface-stalk localization comparison,
local lengths and actual arithmetic Euler-characteristic increment remain
separate downstream obligations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of (𝓞 K)))
  (E : RelEffCartierDivisor p)

/-- No fibre-kernel premise: the actual closed finite-place base change
extends the actual kernel of the base's residue-point immersion. -/
theorem originalVerticalFibreSection_kernel
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    RingHom.ker (((E.ι ≫ p).fiberι s).appTop.hom) =
      (RingHom.ker (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
        (E.ι ≫ p).appTop.hom := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hs
  exact affineClosedPullback_appTop_kernel
    (IsPullback.of_hasPullback (E.ι ≫ p)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))

/-- The quotient equivalence uses the literal original fibre projection,
not a newly chosen finite-algebra model. -/
def originalVerticalFibreSectionQuotientEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    (Γ(E.D, ⊤) ⧸
      (RingHom.ker (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
        (E.ι ≫ p).appTop.hom) ≃+* Γ((E.ι ≫ p).fiber s, ⊤) := by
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
  exact (Ideal.quotEquivOfEq (originalVerticalFibreSection_kernel p E v).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (((E.ι ≫ p).fiberι s).app_surjective ⊤ (isAffineOpen_top E.D)))

/-- The quotient comparison sends each original section to its actual
restriction along the original fibre immersion. -/
theorem originalVerticalFibreSectionQuotientEquiv_mk
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Γ(E.D, ⊤)) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    originalVerticalFibreSectionQuotientEquiv p E v (Ideal.Quotient.mk _ b) =
      ((E.ι ≫ p).fiberι s).appTop.hom b := by
  rfl

end ArithCoh.Faltings.Calculus
