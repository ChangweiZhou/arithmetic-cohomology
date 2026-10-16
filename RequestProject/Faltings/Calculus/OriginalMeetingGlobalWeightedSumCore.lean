module

public import RequestProject.Faltings.Calculus.OriginalMeetingSurfaceResidueDegreeCore
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Global sections of the actual finite meeting scheme decompose into all
of its actual local stalks. The product is a product of localizations, not
of residue fields, so nilpotent intersection multiplicities are preserved.
The base-field linearity is proved for the literal germ map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- All support points are retained; their finiteness comes from the actual
finite section ring and the affine spectrum equivalence. -/
private theorem originalMeeting_points_finite
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) := by
  let W := originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)
  letI : IsFinite (originalHorizontalCartierToBase C E) :=
    originalHorizontalCartierToBase_isFinite C E
  letI : IsAffine W := inferInstance
  letI : Finite Γ(W, ⊤) := originalHorizontalVerticalMeeting_sections_finite C E v
  letI : IsArtinianRing Γ(W, ⊤) := isArtinian_of_finite
  letI : Finite (Spec Γ(W, ⊤)) :=
    inferInstanceAs (Finite (PrimeSpectrum Γ(W, ⊤)))
  exact Finite.of_equiv (Spec Γ(W, ⊤)) W.isoSpec.hom.homeomorph.toEquiv.symm

/-- The literal global germ map is bijective, by the existing nonreduced
product-of-localizations theorem and the actual affine stalk identifications. -/
private theorem originalMeeting_globalGerm_bijective
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let W := originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)
    Function.Bijective (fun s : Γ(W, ⊤) =>
      fun z : W => (W.presheaf.germ ⊤ z (by trivial)).hom s) := by
  let W := originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)
  let R := Γ(W, ⊤)
  letI : IsFinite (originalHorizontalCartierToBase C E) :=
    originalHorizontalCartierToBase_isFinite C E
  letI : IsAffine W := inferInstance
  letI : Finite R := originalHorizontalVerticalMeeting_sections_finite C E v
  letI : IsArtinianRing R := isArtinian_of_finite
  letI : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun I hI =>
    (IsArtinianRing.isPrime_iff_isMaximal I).mp hI
  letI : DiscreteTopology (PrimeSpectrum R) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr
      ⟨inferInstance, inferInstance⟩
  have hU : IsAffineOpen (⊤ : W.Opens) := isAffineOpen_top W
  let topEquiv : W ≃ (⊤ : W.Opens) :=
    { toFun := fun z => ⟨z, by trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let points : W ≃ PrimeSpectrum R :=
    topEquiv.trans hU.isoSpec.hom.homeomorph.toEquiv
  letI (z : W) : Algebra R (W.presheaf.stalk z) :=
    W.presheaf.algebra_section_stalk ⟨z, by trivial⟩
  letI (z : W) : IsLocalization.AtPrime (W.presheaf.stalk z)
      (points z).asIdeal := hU.isLocalization_stalk ⟨z, by trivial⟩
  let first : R ≃ₐ[R] PrimeSpectrum.PiLocalization R :=
    AlgEquiv.ofBijective (Algebra.ofId R (PrimeSpectrum.PiLocalization R))
      PrimeSpectrum.toPiLocalization_bijective
  let reindex : PrimeSpectrum.PiLocalization R ≃ₐ[R]
      (∀ z : W, Localization (points z).asIdeal.primeCompl) :=
    (AlgEquiv.piCongrLeft R
      (fun p : PrimeSpectrum R => Localization p.asIdeal.primeCompl) points).symm
  let stalks : (∀ z : W, Localization (points z).asIdeal.primeCompl) ≃ₐ[R]
      (∀ z : W, W.presheaf.stalk z) :=
    AlgEquiv.piCongrRight fun z =>
      IsLocalization.algEquiv (points z).asIdeal.primeCompl
        (Localization (points z).asIdeal.primeCompl) (W.presheaf.stalk z)
  let equiv : R ≃ₐ[R] (∀ z : W, W.presheaf.stalk z) :=
    first.trans (reindex.trans stalks)
  have hmap (s : R) : equiv s =
      fun z : W => (W.presheaf.germ ⊤ z (by trivial)).hom s := by
    change equiv (algebraMap R R s) = algebraMap R (∀ z : W, W.presheaf.stalk z) s
    exact equiv.commutes s
  have heq : (fun s : R => fun z : W =>
      (W.presheaf.germ ⊤ z (by trivial)).hom s) = equiv :=
    funext fun s => (hmap s).symm
  change Function.Bijective (fun s : R => fun z : W =>
    (W.presheaf.germ ⊤ z (by trivial)).hom s)
  rw [heq]
  exact equiv.bijective

/-- The base-field action on each actual stalk is precisely germ composed
with the actual finite-fibre structure map. -/
private def originalMeeting_sectionsLinearEquivStalks
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let vp := originalFiniteBasePrime v
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField vp
    let W := originalHorizontalVerticalMeetingScheme C E vp
    let π : W ⟶ Spec k :=
      (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
    let ρ := baseHom π
    letI : Algebra k Γ(W, ⊤) := ρ.toAlgebra
    letI (z : W) : Algebra k (W.presheaf.stalk z) :=
      ((W.presheaf.germ ⊤ z (by trivial)).hom.comp ρ).toAlgebra
    Γ(W, ⊤) ≃ₗ[k] (∀ z : W, W.presheaf.stalk z) := by
  let vp := originalFiniteBasePrime v
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField vp
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let π : W ⟶ Spec k :=
    (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
  let ρ := baseHom π
  letI : Algebra k Γ(W, ⊤) := ρ.toAlgebra
  letI (z : W) : Algebra k (W.presheaf.stalk z) :=
    ((W.presheaf.germ ⊤ z (by trivial)).hom.comp ρ).toAlgebra
  let g : Γ(W, ⊤) →ₗ[k] (∀ z : W, W.presheaf.stalk z) :=
    { toFun := fun s z => (W.presheaf.germ ⊤ z (by trivial)).hom s
      map_add' := by
        intro s t
        funext z
        exact (W.presheaf.germ ⊤ z (by trivial)).hom.map_add s t
      map_smul' := by
        intro a s
        funext z
        change (W.presheaf.germ ⊤ z (by trivial)).hom (ρ a * s) =
          (W.presheaf.germ ⊤ z (by trivial)).hom (ρ a) *
            (W.presheaf.germ ⊤ z (by trivial)).hom s
        exact (W.presheaf.germ ⊤ z (by trivial)).hom.map_mul (ρ a) s }
  exact LinearEquiv.ofBijective g (originalMeeting_globalGerm_bijective C E v)

/-- The independent global coordinate-algebra dimension is the sum over all
actual meeting points of the original local intersection lengths weighted
by their original surface residue-field degrees. -/
theorem originalHorizontalVerticalMeeting_sections_finrank_eq_sum_localLength_mul_surfaceResidue_finrank
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let vp := originalFiniteBasePrime v
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField vp
    let W := originalHorizontalVerticalMeetingScheme C E vp
    let π : W ⟶ Spec k :=
      (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
    letI : Algebra k Γ(W, ⊤) := (baseHom π).toAlgebra
    letI : Finite W := by
      letI : IsFinite (originalHorizontalCartierToBase C E) :=
        originalHorizontalCartierToBase_isFinite C E
      letI : IsAffine W := inferInstance
      letI : Finite Γ(W, ⊤) := originalHorizontalVerticalMeeting_sections_finite C E v
      letI : IsArtinianRing Γ(W, ⊤) := isArtinian_of_finite
      letI : Finite (Spec Γ(W, ⊤)) :=
        inferInstanceAs (Finite (PrimeSpectrum Γ(W, ⊤)))
      exact Finite.of_equiv (Spec Γ(W, ⊤)) W.isoSpec.hom.homeomorph.toEquiv.symm
    letI : Fintype W := Fintype.ofFinite W
    (Module.finrank k Γ(W, ⊤) : ℕ∞) =
      ∑ z : W,
        let x := originalHorizontalVerticalMeetingImmersion C E vp z
        letI := originalSurfaceResidueFieldAlgebra C x
        originalHorizontalVertical_localIntersectionLength C E vp z *
          (Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
            (C.X.residueField x) : ℕ∞) := by
  let vp := originalFiniteBasePrime v
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField vp
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let π : W ⟶ Spec k :=
    (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
  letI : Algebra k Γ(W, ⊤) := (baseHom π).toAlgebra
  letI (z : W) : Algebra k (W.presheaf.stalk z) :=
    ((W.presheaf.germ ⊤ z (by trivial)).hom.comp (baseHom π)).toAlgebra
  letI : Finite W := originalMeeting_points_finite C E v
  letI : Fintype W := Fintype.ofFinite W
  letI (z : W) : Finite (W.presheaf.stalk z) :=
    originalHorizontalVerticalMeeting_stalk_finite C E v z
  letI (z : W) : Module.Finite k (W.presheaf.stalk z) := inferInstance
  have hdim : Module.finrank k Γ(W, ⊤) =
      ∑ z : W, Module.finrank k (W.presheaf.stalk z) :=
    (originalMeeting_sectionsLinearEquivStalks C E v).finrank_eq.trans
      (Module.finrank_pi_fintype k)
  calc
    (Module.finrank k Γ(W, ⊤) : ℕ∞) =
        ∑ z : W, (Module.finrank k (W.presheaf.stalk z) : ℕ∞) := by
      rw [hdim, Nat.cast_sum]
    _ = _ := Finset.sum_congr rfl fun z _ =>
      originalHorizontalVerticalMeeting_stalk_finrank_eq_localLength_mul_surfaceResidue_finrank
        C E v z

end ArithCoh.Faltings.Calculus
