import ActualOriginalAllLogDiagramVerticesBundles
import Iut.HodgeTheater.StripLift

/-! Fixed-vertex native whole-field comparison, before any all-log claim.
Every integral finite divisor and real arch metric is realized by an actual
idelic line bundle. The existing comparison retains all native rational
functions and morphisms; no arithmetic region or Theta-link is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
namespace Iut.SourceFaithful.GateBWholeArithmeticComparison
open CategoryTheory NumberField Iut.Frobenioid Iut.Arakelov
open ActualOriginalAllLogDiagramVerticesArithmetic ActualOriginalAllLogDiagramVerticesBundles
variable (F : Type u) [Field F] [NumberField F]

def uniformizer (w : FinitePlace F) : (completionAt F w)ˣ :=
  Classical.choose (PAdic.exists_ordHom_eq_one w)

theorem uniformizer_order (w : FinitePlace F) : PAdic.ordZ (uniformizer F w) = 1 := by
  exact congrArg ULift.down (Classical.choose_spec (PAdic.exists_ordHom_eq_one w))

/-- Actual local coordinates, nonzero everywhere and trivial off the original
finite divisor support, with the original arch metric exp(-d_v). -/
def bundleOfDivisor (d : Divisors F) : ArithLineBundle F where
  fin w := (uniformizer F w ^ (d.1 w) : (completionAt F w)ˣ)
  fin_ne_zero w := Units.ne_zero _
  finite_fin := by
    apply d.1.finite_support.subset
    intro w hw
    contrapose! hw
    simp [hw]
  inf v := Real.exp (-d.2 v)
  inf_pos v := Real.exp_pos _

/-- The native bundle recovers the SAME original integral/metric divisor. -/
theorem bundleDivisor_bundleOfDivisor (d : Divisors F) :
    bundleDivisor F (bundleOfDivisor F d) = d := by
  apply Prod.ext
  · apply Finsupp.ext
    intro w
    change PAdic.ordZ (uniformizer F w ^ (d.1 w)) = d.1 w
    rw [PAdic.ordZ_zpow,uniformizer_order,mul_one]
  · funext v
    change -Real.log (Real.exp (-d.2 v)) = d.2 v
    rw [Real.log_exp,neg_neg]

/-- The exact previously fully faithful comparison is essentially surjective
on its actual arithmetic category, not on a realified surrogate. -/
theorem comparison_essentially_surjective (A : Arithmetic F) :
    ∃ L : BundlePresentation F, Nonempty ((comparison F).obj L ≅ A) := by
  rcases A with ⟨base,d⟩
  cases base
  refine ⟨bundleOfDivisor F d, ⟨eqToIso ?_⟩⟩
  change (⟨pt,bundleDivisor F (bundleOfDivisor F d)⟩ : Arithmetic F) = ⟨pt,d⟩
  rw [bundleDivisor_bundleOfDivisor]

end Iut.SourceFaithful.GateBWholeArithmeticComparison
#print axioms Iut.SourceFaithful.GateBWholeArithmeticComparison.bundleDivisor_bundleOfDivisor
#print axioms Iut.SourceFaithful.GateBWholeArithmeticComparison.comparison_essentially_surjective
