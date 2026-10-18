import ActualLocalFieldRealization
import Iut.Concrete.ThetaLocalConstruct.EmbedCompletion

/-!
# The actual local field tower used in the global localization normalization

IUT I Example 3.5(i) specifies a factor 1/[K_v:(F_mod)_w]. This file
constructs that extension of completions from the actual places and proves
its compatibility with both original Q_p scalar structures. The local
degree is the dimension of this genuine field extension, not a free scale.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualCompletionTower

open NumberField Iut.LocalConstruct

universe u v
variable {F : Type u} [Field F] [NumberField F]
variable {L : Type v} [Field L] [NumberField L] [Algebra F L]
variable (prime : Nat.Primes) (w : FinitePlace F) (z : FinitePlace L)
variable [hw : Fact (residueChar w = prime)] [hz : Fact (residueChar z = prime)]
variable [hzw : Fact (FinitePlace.LiesOver z w)]

noncomputable local instance : Algebra ℚ_[prime] (completionAt F w) := padicAlgebra hw.out
noncomputable local instance : Algebra ℚ_[prime] (completionAt L z) := padicAlgebra hz.out

/-- The ACTUAL extension of completions, along the original field inclusion. -/
abbrev completionAlgebra : Algebra (completionAt F w) (completionAt L z) :=
  (embedCompletion hzw.out).toAlgebra

noncomputable local instance : Algebra (completionAt F w) (completionAt L z) :=
  completionAlgebra w z

/-- Compatibility is derived on the dense rational subfield, using continuity
of the actual completion maps; it is not assumed as a diagram equation. -/
theorem padic_commutes (x : ℚ_[prime]) :
    embedCompletion hzw.out (padicEmb hw.out x) = padicEmb hz.out x := by
  have he : (fun r : ℚ_[prime] => embedCompletion hzw.out (padicEmb hw.out r)) =
      fun r : ℚ_[prime] => padicEmb hz.out r := by
    apply Continuous.ext_on (Padic.denseRange_ratCast prime)
      ((continuous_embedCompletion hzw.out).comp (continuous_padicEmb hw.out))
      (continuous_padicEmb hz.out)
    rintro _ ⟨q, rfl⟩
    change embedCompletion hzw.out (padicEmb hw.out (q : ℚ_[prime])) =
      padicEmb hz.out (q : ℚ_[prime])
    rw [padicEmb_ratCast, padicEmb_ratCast]
    change embedCompletion hzw.out (FinitePlace.embedding w.maximalIdeal (q : F)) =
      FinitePlace.embedding z.maximalIdeal (q : L)
    rw [embedCompletion_embedding, map_ratCast]
  exact congrFun he x

instance completionScalarTower :
    IsScalarTower ℚ_[prime] (completionAt F w) (completionAt L z) :=
  IsScalarTower.of_algebraMap_eq (fun x => (padic_commutes prime w z x).symm)

include prime hw hz hzw

theorem completionExtension_finite : Module.Finite (completionAt F w) (completionAt L z) := by
  haveI := finite_padicAlgebra hz.out
  exact Module.Finite.of_restrictScalars_finite ℚ_[prime] (completionAt F w) (completionAt L z)

/-- The native local degree appearing in rho_v, on the actual field tower. -/
def localDegree : ℕ := Module.finrank (completionAt F w) (completionAt L z)

theorem localDegree_pos : 0 < localDegree w z := by
  haveI := completionExtension_finite prime w z
  exact Module.finrank_pos

/-- The degree ratio is proved by the tower law on these SAME scalar actions. -/
theorem localDegree_tower :
    Module.finrank ℚ_[prime] (completionAt L z) =
      Module.finrank ℚ_[prime] (completionAt F w) * localDegree w z := by
  haveI := finite_padicAlgebra hw.out
  haveI := finite_padicAlgebra hz.out
  haveI := completionExtension_finite prime w z
  exact (Module.finrank_mul_finrank ℚ_[prime] (completionAt F w) (completionAt L z)).symm

end Iut.SourceFaithful.ActualCompletionTower
