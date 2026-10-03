module

public import RequestProject.SerreLambda.RegularSequenceExactness
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Projective dimension of the actual regular-equation quotient

The bound is obtained from the actual finite free equation complex. Every
successive image is retained in a concrete short exact row; induction starts
at the proved zero image above the last term and ends at the actual quotient.
No perfectness, resolution termination, or projective-dimension bound is an
input assumption.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B] {n : ℕ}

/-- The actual boundary image in degree q of the finite free equation complex. -/
abbrev EquationImage (f : Fin n → B) (q : ℕ) :=
  LinearMap.range (equationDifferential f q)

/-- The row from the next actual image through a finite free term onto the
current actual image. -/
def equationImageRow (f : Fin n → B) (q : ℕ) : ShortComplex (ModuleCat B) :=
  ShortComplex.moduleCatMk (EquationImage f (q + 1)).subtype
    (equationDifferential f q).rangeRestrict (by
      apply LinearMap.ext
      rintro ⟨z, w, rfl⟩
      apply Subtype.ext
      exact equationDifferential_squared f q w)

/-- All intermediate image rows are genuinely short exact, by the proved
positive-degree exactness of the actual equation complex. -/
theorem equationImageRow_shortExact (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) :
    (equationImageRow f q).ShortExact where
  mono_f := ModuleCat.mono_iff_injective _ |>.mpr Subtype.val_injective
  epi_g := ModuleCat.epi_iff_surjective _ |>.mpr
    (equationDifferential f q).surjective_rangeRestrict
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    have hz' : equationDifferential f q z = 0 := congrArg Subtype.val hz
    obtain ⟨w, hw⟩ := equationDifferential_exact f hf q z hz'
    exact ⟨⟨z, w, hw⟩, rfl⟩

/-- The final image is zero because the next term of the actual finite
complex is zero. This is the base case, not a discarded terminal kernel. -/
theorem equationImage_top_subsingleton (f : Fin n → B) :
    Subsingleton (EquationImage f n) := by
  letI := equationTerm_subsingleton B n (n + 1) (Nat.lt_succ_self n)
  have hzero (z : EquationImage f n) : z = 0 := by
    obtain ⟨w, hw⟩ := z.property
    apply Subtype.ext
    change z.val = 0
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact ⟨fun z z' => (hzero z).trans (hzero z').symm⟩

/-- Descending induction through every exact row gives the bound for every
actual boundary image. The remaining number of rows is explicit. -/
theorem equationImage_hasProjectiveDimensionLT (f : Fin n → B)
    (hf : RegularEquationFamily n f) : ∀ k q, q + k = n →
      HasProjectiveDimensionLT (ModuleCat.of B (EquationImage f q)) k := by
  intro k
  induction k with
  | zero =>
    intro q hq
    have hqn : q = n := by omega
    subst q
    letI := equationImage_top_subsingleton f
    exact (ModuleCat.isZero_of_subsingleton _).hasProjectiveDimensionLT_zero
  | succ k ih =>
    intro q hq
    have hnext := ih (q + 1) (by omega)
    have hmiddle : HasProjectiveDimensionLT
        (ModuleCat.of B (EquationTerm B n (q + 1))) (k + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (k + 1) (by omega)
    exact (equationImageRow_shortExact f hf q).hasProjectiveDimensionLT_X₃ k
      hnext hmiddle

/-- The augmentation row retains the actual image and the actual equation
quotient. -/
def equationQuotientRow (f : Fin n → B) : ShortComplex (ModuleCat B) :=
  ShortComplex.moduleCatMk (EquationImage f 0).subtype (equationAugmentation f) (by
    apply LinearMap.ext
    rintro ⟨z, w, rfl⟩
    exact (equationAugmentation_exact f _).mpr ⟨w, rfl⟩)

theorem equationQuotientRow_shortExact (f : Fin n → B) :
    (equationQuotientRow f).ShortExact where
  mono_f := ModuleCat.mono_iff_injective _ |>.mpr Subtype.val_injective
  epi_g := ModuleCat.epi_iff_surjective _ |>.mpr (equationAugmentation_surjective f)
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    obtain ⟨w, hw⟩ := (equationAugmentation_exact f z).mp hz
    exact ⟨⟨z, w, hw⟩, rfl⟩

/-- A regular family of n equations has a quotient of projective dimension
at most n, proved from the constructed finite free resolution. -/
theorem equationQuotient_hasProjectiveDimensionLE (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    HasProjectiveDimensionLE (ModuleCat.of B (B ⧸ Ideal.span (Set.range f))) n := by
  have himage := equationImage_hasProjectiveDimensionLT f hf n 0 (by omega)
  have hmiddle : HasProjectiveDimensionLT (ModuleCat.of B (EquationTerm B n 0)) (n + 1) :=
    hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
  exact (equationQuotientRow_shortExact f).hasProjectiveDimensionLT_X₃ n himage hmiddle

/-- Public list interface: the ideal and regularity are Mathlib's actual
`ofList` and `IsWeaklyRegular`, with no auxiliary perfectness hypothesis. -/
theorem weaklyRegular_quotient_hasProjectiveDimensionLE (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) :
    HasProjectiveDimensionLE (ModuleCat.of B (B ⧸ Ideal.ofList rs)) rs.length := by
  have hI : Ideal.span (Set.range rs.get) = Ideal.ofList rs := by
    rw [← ofList_ofFn_ideal, List.ofFn_get]
  rw [← hI]
  exact equationQuotient_hasProjectiveDimensionLE rs.get
    (regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using h))

end ArithCoh.SerreLambda
