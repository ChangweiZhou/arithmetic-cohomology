import RequestProject.ProjectiveFiniteness.SerreVanishing
import RequestProject.ProjectiveFiniteness.EventualGlobalGeneration
import RequestProject.TwistGeneration.Regressions

/-! Axiom receipts and regressions for the twist functor, Serre vanishing, and eventual global
generation on `ℙᴺ_R`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNCoh
  ArithCoh.TwistGeneration ArithCoh.ProjectiveFiniteness

namespace ArithCoh.ProjectiveFiniteness.SerreVanishingAudit

variable (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ)

/-- The twist of `O(a)` by `n` is the actual `O(a + n)`. -/
example (a n : ℤ) : PNTwistedModule R N (PNTwist R N a) n ≅ PNTwist R N (a + n) :=
  PNTwistedModule_PNTwist R N a n

/-- Eventual `H¹` vanishing for the canonical twist `O(m)`. -/
example (m : ℤ) : ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
    Subsingleton (HR (pnBase R N) (PNTwistedModule R N (PNTwist R N m) n) 1) :=
  projective_exists_twisted_H1_vanishing R N (PNTwist R N m)

/-- Eventual vanishing in every positive degree for an actual mixed sum `O ⊕ O(-1)`. -/
example : ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ q : ℕ, 0 < q →
    Subsingleton (HR (pnBase R N) (PNTwistedModule R N (Regressions.mixedTwists R N) n) q) :=
  projective_exists_twisted_Hq_vanishing R N (Regressions.mixedTwists R N)

/-- The explicit `H¹` bound for the actual nontrivial kernel of `O ⊕ O(-1) ⟶ O`. -/
example (n : ℤ) (hn : ((resolutionPresentation R N
      (kernel (Regressions.mixedProjection R N)) (N - 1)).degree : ℤ) - N ≤ n) :
    Subsingleton (HR (pnBase R N)
      (PNTwistedModule R N (kernel (Regressions.mixedProjection R N)) n) 1) :=
  projective_twisted_H1_vanishing R N _ hn

/-- Theorems A and B at once for the actual mixed sum `O ⊕ O(-1)`. -/
example : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (∃ (r : ℕ) (s : Fin r → Γ(PNTwistedModule R N (Regressions.mixedTwists R N) (n : ℤ), ⊤)),
      Epi (freeMapOfGlobalSections (PNTwistedModule R N (Regressions.mixedTwists R N) (n : ℤ)) s)) ∧
    Subsingleton (HR (pnBase R N) (PNTwistedModule R N (Regressions.mixedTwists R N) (n : ℤ)) 1) :=
  projective_eventually_globallyGenerated_H1_vanishing R N (Regressions.mixedTwists R N)

end ArithCoh.ProjectiveFiniteness.SerreVanishingAudit

end

#print axioms ArithCoh.ProjectiveFiniteness.app_injective_of_mono
#print axioms ArithCoh.ProjectiveFiniteness.mono_of_app_injective
#print axioms ArithCoh.ProjectiveFiniteness.exists_app_eq_of_shortExact
#print axioms ArithCoh.ProjectiveFiniteness.shortExact_of_sections
#print axioms ArithCoh.ProjectiveFiniteness.moduleChartMap
#print axioms ArithCoh.ProjectiveFiniteness.twistFunctor
#print axioms ArithCoh.ProjectiveFiniteness.twistFunctor_shortExact
#print axioms ArithCoh.ProjectiveFiniteness.chartOfChartIso
#print axioms ArithCoh.ProjectiveFiniteness.PNTwistedModule_PNTwist
#print axioms ArithCoh.ProjectiveFiniteness.twistedTwistSumIso
#print axioms ArithCoh.ProjectiveFiniteness.biproduct_cohomology_subsingleton
#print axioms ArithCoh.ProjectiveFiniteness.pnTwist_Hq_subsingleton
#print axioms ArithCoh.ProjectiveFiniteness.twistedTwistSum_Hq_subsingleton
#print axioms ArithCoh.ProjectiveFiniteness.cohomology_subsingleton_of_kernel_step
#print axioms ArithCoh.ProjectiveFiniteness.twistedKernelIso
#print axioms ArithCoh.ProjectiveFiniteness.twisted_resolution_step
#print axioms ArithCoh.ProjectiveFiniteness.twisted_resolutionKernel_subsingleton
#print axioms ArithCoh.ProjectiveFiniteness.projective_twisted_Hq_vanishing
#print axioms ArithCoh.ProjectiveFiniteness.projective_twisted_H1_vanishing
#print axioms ArithCoh.ProjectiveFiniteness.projective_exists_twisted_H1_vanishing
#print axioms ArithCoh.ProjectiveFiniteness.projective_exists_twisted_Hq_vanishing
#print axioms ArithCoh.ProjectiveFiniteness.projective_eventually_finite_global_generation
#print axioms ArithCoh.ProjectiveFiniteness.projective_eventually_globallyGenerated_H1_vanishing
