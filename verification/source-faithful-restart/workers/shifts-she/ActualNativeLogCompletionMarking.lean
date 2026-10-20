import ActualNativeLogCompletion
import ActualMonoanalyticIsometries

/-!
# The actual principal completion units carry the original fixed marking

The selected completion is embedded in its own genuine local ground field.
Thus each embedded principal unit is fixed BEFORE taking the torsion
quotient. Its native analytic logarithm belongs to the literal source
log-unit lattice, without substituting invariants of an ambient quotient.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.ActualNativeLogCompletionMarking

open NumberField Iut.LocalConstruct
open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualLocalFieldRealization
open ActualNativeLogCompletion ActualMonoanalyticIsometries

universe u
variable {F : Type u} [Field F] [NumberField F]
variable (prime : Nat.Primes) (w : FinitePlace F)
variable [hw : Fact (residueChar w = prime)]
local instance : NormedField (completionAt F w) :=
  Valued.toNormedField (completionAt F w) (WithZero (Multiplicative ℤ))
noncomputable local instance : Algebra ℚ_[prime] (completionAt F w) := padicAlgebra hw.out

/-- Original GK fixes this actual unit, before quotienting by any torsion. -/
theorem completionPrincipalUnit_fixed (a : completionAt F w) (ha : ‖a - 1‖ < 1)
    (σ : GK prime (completionImage prime w)) :
    σ • completionPrincipalUnit prime w a ha = completionPrincipalUnit prime w a ha := by
  apply Subtype.ext
  apply Units.ext
  change σ (completionEmbedding prime w a) = completionEmbedding prime w a
  exact σ.commutes ((completionImageEquiv prime w) a)

/-- The μ-class belongs to the IMAGE of fixed PREQUOTIENT units. -/
theorem completionPrincipalUnit_mem_invariantLattice
    (a : completionAt F w) (ha : ‖a - 1‖ < 1) :
    quotientMap prime (completionPrincipalUnit prime w a ha) ∈
      invariantLattice (completionImage prime w) ⊤ := by
  refine ⟨completionPrincipalUnit prime w a ha, ?_, rfl⟩
  intro σ _
  exact completionPrincipalUnit_fixed prime w a ha σ

/-- The actual checked completion series lands in the original source lattice. -/
theorem completion_padicLog_mem_logUnitLattice (L : NativeLogarithm prime)
    (a : completionAt F w) (ha : ‖a - 1‖ < 1) :
    completionEmbedding prime w (PadicLogVolume.padicLog a) ∈
      logUnitLattice prime L (completionImage prime w) ⊤ := by
  rw [← nativeLog_completion prime w L a ha, mem_logUnitLattice]
  exact completionPrincipalUnit_mem_invariantLattice prime w a ha

end Iut.SourceFaithful.ActualNativeLogCompletionMarking
