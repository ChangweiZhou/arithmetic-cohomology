import ActualOriginalAllLogDiagramVerticesArithmetic
import Mathlib.CategoryTheory.InducedCategory

/-!
# The additive whole-field presentation on ACTUAL arithmetic line bundles

III3.7(ii),3.10(i),Remark3.10.1(i)-(iv),3.11(i)(c).
Objects retain the native local sections and arch metrics. Morphisms are the
actual arithmetic-Frobenioid morphisms of their integral/metric divisors,
including the WHOLE native rational function, Frobenius degree and zero divisor.
The comparison to the multiplicative divisor presentation is an actual fully
faithful functor, not equality of the two data types. Its source reconstruction/
essential-surjectivity theorem is deliberately not manufactured here.
-/
noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesBundles
open CategoryTheory NumberField Iut.Frobenioid Iut.Arakelov
open ActualOriginalAllLogDiagramVerticesArithmetic
variable (F : Type u) [Field F] [NumberField F]

/-- Keep the actual local line-bundle sections before passing to their orders. -/
def bundleObject (L : ArithLineBundle F) : Arithmetic F := ⟨pt,bundleDivisor F L⟩

/-- Native additive local-ideal/metric presentation; rational functions are retained. -/
abbrev BundlePresentation := InducedCategory (Arithmetic F) (bundleObject F)

/-- Exact local-integer/metric-to-divisor comparison at THIS vertex. -/
def comparison : BundlePresentation F ⥤ Arithmetic F := inducedFunctor (bundleObject F)

instance comparison_full : (comparison F).Full :=
  inferInstanceAs (inducedFunctor (bundleObject F)).Full
instance comparison_faithful : (comparison F).Faithful :=
  inferInstanceAs (inducedFunctor (bundleObject F)).Faithful

/-- Realification of the additive presentation, preserving the true source object. -/
def realify : BundlePresentation F ⥤ GlobalRealified F :=
  comparison F ⋙ ActualOriginalAllLogDiagramVerticesArithmetic.realify F

@[simp] theorem realify_object (L : BundlePresentation F) :
    (realify F).obj L = GlobalRealified.ofBundle L := by
  change (⟨pt,realDivisor F (bundleDivisor F L)⟩ : GlobalRealified F) =
    ⟨pt,Iut.Frobenioid.ArithLineBundle'.toDiv L⟩
  rw [realDivisor_bundle]

variable {F} {K : Type v} [Field K] [NumberField K] [Algebra F K]
variable (chosen : FinitePlace F → FinitePlace K)
variable [chosenOver : ∀ w, Fact (FinitePlace.LiesOver (chosen w) w)]

/-- ALL genuine finite and arch localizations of the actual additive presentation. -/
def localize (w : ActualArchGlobalLocalization.AllPlaces (F := F)) :
    BundlePresentation F ⥤ ActualArchGlobalLocalization.localRealified chosen w :=
  realify F ⋙ ActualArchGlobalLocalization.localization chosen w

/-- The fixed-vertex MOD/mod square, BEFORE any vertical/all-log claim. -/
theorem localization_comparison (w : ActualArchGlobalLocalization.AllPlaces (F := F)) :
    comparison F ⋙ ActualOriginalAllLogDiagramVerticesArithmetic.localize chosen w =
      localize chosen w := rfl

/-- Native functions have not been collapsed to their divisor image. -/
def nativeFunction {L M : BundlePresentation F} (f : L ⟶ M) : Additive Fˣ := f.hom.u

@[simp] theorem nativeFunction_comp {L M N : BundlePresentation F}
    (f : L ⟶ M) (g : M ⟶ N) :
    nativeFunction (f ≫ g) = nativeFunction g + (g.hom.deg : ℕ) • nativeFunction f := rfl
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesBundles
