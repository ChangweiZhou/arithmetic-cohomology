import ActualOriginalAllLogDiagramVerticesBundles

/-! Fixed-vertex native whole-field comparison, before any all-log claim.
Every integral finite divisor and real arch metric is realized by an actual
idelic line bundle. Local uniformizers are taken directly from Mathlib's
discrete-valuation API on the SAME adic completions used by the existing
`ArithLineBundle` port (no production `StripLift`/`ArithmeticLineBundle`
chain is imported). The existing comparison retains all native rational
functions and morphisms; no arithmetic region or Theta-link is an input. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateBWholeArithmeticComparison
open CategoryTheory NumberField IsDedekindDomain Iut.Frobenioid Iut.Arakelov
open ActualOriginalAllLogDiagramVerticesArithmetic ActualOriginalAllLogDiagramVerticesBundles
variable (F : Type u) [Field F] [NumberField F]

/-- A uniformizer of the original global place, chosen in `F` itself. -/
def globalUniformizer (w : FinitePlace F) : F :=
  Classical.choose (w.maximalIdeal.valuation_exists_uniformizer F)

theorem globalUniformizer_spec (w : FinitePlace F) :
    w.maximalIdeal.valuation F (globalUniformizer F w) = WithZero.exp (-1 : ℤ) :=
  Classical.choose_spec (w.maximalIdeal.valuation_exists_uniformizer F)

/-- Its image in the actual completion `F_w`. -/
def uniformizer (w : FinitePlace F) : Iut.completionAt F w :=
  (globalUniformizer F w : w.maximalIdeal.adicCompletion F)

theorem uniformizer_valuation (w : FinitePlace F) :
    Valued.v (uniformizer F w) = WithZero.exp (-1 : ℤ) := by
  rw [uniformizer, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    globalUniformizer_spec]

theorem uniformizer_ne_zero (w : FinitePlace F) : uniformizer F w ≠ 0 := by
  intro h
  have hv := uniformizer_valuation F w
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

theorem valuation_uniformizer_zpow (w : FinitePlace F) (n : ℤ) :
    Valued.v (uniformizer F w ^ n) = WithZero.exp (-n) := by
  rw [map_zpow₀, uniformizer_valuation, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

/-- Actual local coordinates, nonzero everywhere and trivial off the original
finite divisor support, with the original arch metric `exp(-d_v)`. -/
def bundleOfDivisor (d : Divisors F) : ArithLineBundle F where
  fin w := uniformizer F w ^ (d.1 w)
  fin_ne_zero w := zpow_ne_zero _ (uniformizer_ne_zero F w)
  finite_fin := by
    apply d.1.support.finite_toSet.subset
    intro w hw
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hw
    simp [h0]
  inf v := Real.exp (-d.2 v)
  inf_pos v := Real.exp_pos _

/-- The native bundle recovers the SAME original integral/metric divisor. -/
theorem bundleDivisor_bundleOfDivisor (d : Divisors F) :
    bundleDivisor F (bundleOfDivisor F d) = d := by
  apply Prod.ext
  · apply Finsupp.ext
    intro w
    change -WithZero.log (Valued.v (uniformizer F w ^ (d.1 w))) = d.1 w
    rw [valuation_uniformizer_zpow, WithZero.log_exp, neg_neg]
  · funext v
    change -Real.log (Real.exp (-d.2 v)) = d.2 v
    rw [Real.log_exp, neg_neg]

/-- The exact previously fully faithful comparison is essentially surjective
on its actual arithmetic category, not on a realified surrogate. -/
theorem comparison_essentially_surjective (A : Arithmetic F) :
    ∃ L : BundlePresentation F, Nonempty ((comparison F).obj L ≅ A) := by
  rcases A with ⟨base, d⟩
  cases base
  refine ⟨bundleOfDivisor F d, ⟨eqToIso ?_⟩⟩
  change (⟨pt, bundleDivisor F (bundleOfDivisor F d)⟩ : Arithmetic F) = ⟨pt, d⟩
  rw [bundleDivisor_bundleOfDivisor]

instance comparison_essSurj : (comparison F).EssSurj :=
  ⟨fun A => comparison_essentially_surjective F A⟩

/-- Hence the fixed-vertex bundle presentation is an equivalence onto the
actual whole-field arithmetic category (fully faithful by the existing port). -/
instance comparison_isEquivalence : (comparison F).IsEquivalence where

end Iut.SourceFaithful.GateBWholeArithmeticComparison
#print axioms Iut.SourceFaithful.GateBWholeArithmeticComparison.bundleDivisor_bundleOfDivisor
#print axioms Iut.SourceFaithful.GateBWholeArithmeticComparison.comparison_essentially_surjective
#print axioms Iut.SourceFaithful.GateBWholeArithmeticComparison.comparison_isEquivalence
