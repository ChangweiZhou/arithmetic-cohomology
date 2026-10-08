import RequestProject.Parshin.FermatFieldAdapters.CoprimeRamification
import RequestProject.Parshin.FermatFieldAdapters.HenselComplement

/-! The constructed complementary root and actual DVR ramification producer
are composed for a genuine Fermat point. The point-field identity is derived
from its two coordinates; it is not a prescribed point-field degree. -/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.FermatFieldAdapters
open FermatVojta IsDiscreteValuationRing

variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
  [Module.Finite R S] [Module.IsTorsionFree R S] [IsLocalHom (algebraMap R S)]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R S L] [IsScalarTower R K L]

/-- An actual Fermat lift in the specified root-generated local fraction
field, with its field and ramification invariants all produced. The primitive
realization data contain no companion root, point-field degree, or index value. -/
theorem exists_coprime_fermat_local_lift (pi a : R) (hpi : Irreducible pi) (ha : IsUnit a)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hnunit : IsUnit (n : R))
    (hcoprime : Nat.Coprime n m) (alpha : S)
    (hroot : alpha ^ n = algebraMap R S (a * pi ^ m))
    (hgen : IntermediateField.adjoin K {algebraMap S L alpha} = ⊤) :
    ∃ y : R, ∃ P : AffineFermat L n,
      y ^ n = 1 - a * pi ^ m ∧ IsUnit y ∧
      P.val.1 = algebraMap S L alpha ∧ P.val.2 = algebraMap R L y ∧
      fermatPointField (K := K) P = ⊤ ∧
      coverParameter P = algebraMap R L (a * pi ^ m) ∧
      affineCoordinateOrder (R := R) P = Algebra.adjoin R {algebraMap S L alpha} ∧
      Ideal.ramificationIdx (algebraMap R S)
        (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = n ∧
      Module.finrank K L = n ∧ addVal S alpha = (m : ℕ∞) := by
  obtain ⟨y, hy, hyunit, _⟩ := henselComplement n a pi m hn hnunit hpi hm
  have hrootL : (algebraMap S L alpha) ^ n = algebraMap R L (a * pi ^ m) := by
    rw [←map_pow,hroot,←IsScalarTower.algebraMap_apply R S L]
  let P := fermatPointOfComplement n (a * pi ^ m) y (algebraMap S L alpha) hrootL hy
  have hpfield : fermatPointField (K := K) P = ⊤ := by
    rw [fermatPointOfComplement_pointField n (a * pi ^ m) y (algebraMap S L alpha) hrootL hy]
    exact hgen
  have hinv := coprime_kummer_invariants pi a hpi ha n m hn hcoprime alpha hroot hgen
  exact ⟨y,P,hy,hyunit,rfl,rfl,hpfield,hrootL,
    fermatPointOfComplement_coordinateOrder n (a * pi ^ m) y (algebraMap S L alpha) hrootL hy,
    hinv.1,hinv.2.1,hinv.2.2⟩

end ArithCoh.Parshin.FermatFieldAdapters
