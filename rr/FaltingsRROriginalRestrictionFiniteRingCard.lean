import FaltingsRROriginalRestrictionFiniteCard
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Artinian.Ring

/-! The exact global finite-ring receiver for the original
scheme-theoretic intersection. The canonical product is a product of FULL
localizations, not residue fields or the reduced quotient. Thus all mixed-
characteristic and nilpotent thickening multiplicities survive. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The actual canonical full-localization decomposition. -/
def originalRestrictionFiniteRingLocalizationEquiv
    (R : Type*) [CommRing R] [Finite R] :
    R ≃+* (∀ p : PrimeSpectrum R, Localization.AtPrime p.asIdeal) := by
  letI : IsArtinianRing R := isArtinian_of_finite (R := R) (M := R)
  exact RingEquiv.ofBijective (PrimeSpectrum.toPiLocalization R)
    PrimeSpectrum.toPiLocalization_bijective

/-- Each original localization is finite because the canonical localization
map is surjective for an Artinian ring; no coefficient field is selected. -/
theorem originalRestrictionFiniteRingLocalization_finite
    (R : Type*) [CommRing R] [Finite R] (p : PrimeSpectrum R) :
    Finite (Localization.AtPrime p.asIdeal) := by
  letI : IsArtinianRing R := isArtinian_of_finite (R := R) (M := R)
  exact Finite.of_surjective (algebraMap R (Localization.AtPrime p.asIdeal))
    (IsArtinianRing.localization_surjective p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal))

/-- Full localizations followed by their genuine finite-length filtrations. -/
theorem originalRestrictionFiniteRing_card
    (R : Type*) [CommRing R] [Finite R] :
    letI : IsArtinianRing R := isArtinian_of_finite (R := R) (M := R)
    letI : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
    Nat.card R = ∏ p : PrimeSpectrum R,
      Nat.card (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) ^
        (Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal)).toNat := by
  letI : IsArtinianRing R := isArtinian_of_finite (R := R) (M := R)
  letI : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
  change Nat.card R = ∏ p : PrimeSpectrum R,
    Nat.card (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) ^
      (Module.length (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)).toNat
  rw [Nat.card_congr (originalRestrictionFiniteRingLocalizationEquiv R).toEquiv,
    Nat.card_pi]
  apply Finset.prod_congr rfl
  intro p _
  letI : Finite (Localization.AtPrime p.asIdeal) :=
    originalRestrictionFiniteRingLocalization_finite R p
  letI : IsArtinianRing (Localization.AtPrime p.asIdeal) :=
    isArtinian_of_finite
  exact originalRestrictionLocalModule_card
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- The finite term entering the original intersection formula. -/
theorem originalRestrictionFiniteRing_log_card
    (R : Type*) [CommRing R] [Finite R] :
    letI : IsArtinianRing R := isArtinian_of_finite (R := R) (M := R)
    letI : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
    Real.log (Nat.card R : ℝ) = ∑ p : PrimeSpectrum R,
      (Module.length (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)).toNat *
          Real.log (Nat.card (IsLocalRing.ResidueField
            (Localization.AtPrime p.asIdeal)) : ℝ) := by
  letI : IsArtinianRing R := isArtinian_of_finite (R := R) (M := R)
  letI : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
  letI (p : PrimeSpectrum R) : Finite (Localization.AtPrime p.asIdeal) :=
    originalRestrictionFiniteRingLocalization_finite R p
  have hprod : (Nat.card R : ℝ) =
      ∏ p : PrimeSpectrum R, (Nat.card (Localization.AtPrime p.asIdeal) : ℝ) := by
    rw [Nat.card_congr (originalRestrictionFiniteRingLocalizationEquiv R).toEquiv,
      Nat.card_pi, Nat.cast_prod]
  rw [hprod, Real.log_prod (fun p _ => by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (Localization.AtPrime p.asIdeal)).ne')]
  apply Finset.sum_congr rfl
  intro p _
  letI : IsArtinianRing (Localization.AtPrime p.asIdeal) :=
    isArtinian_of_finite
  exact originalRestrictionLocalModule_log_card
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRingLocalizationEquiv
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRingLocalizationEquiv
#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRingLocalization_finite
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRingLocalization_finite
#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRing_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRing_card
#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRing_log_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionFiniteRing_log_card
