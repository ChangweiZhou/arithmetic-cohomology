module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Complex.Basic

/-!
# Literal differentiation on compactly supported smooth chart functions

These spaces consist of actual smooth functions on the complex plane, with
Mathlib's derivative-seminorm and test-function topologies. The derivative is
the real Fréchet derivative. No finite model, global manifold, or geometric
comparison is asserted here.
-/

@[expose] public noncomputable section

open TopologicalSpace SeminormFamily Seminorm Set
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

set_option maxHeartbeats 50000


/-- Actual derivative on smooth functions with fixed compact support. -/
def fixedFDerivLM (K : Compacts ℂ) :
    𝓓_{K}(ℂ, ℂ) →ₗ[ℂ] 𝓓_{K}(ℂ, ℂ →L[ℝ] ℂ) where
  toFun f := .of_support_subset
    (contDiff_infty_iff_fderiv.mp f.contDiff).2
    ((support_fderiv_subset ℝ).trans f.tsupport_subset)
  map_add' f g := by
    apply ContDiffMapSupportedIn.ext
    intro z
    exact fderiv_add
      ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z)
      ((contDiff_infty_iff_fderiv.mp g.contDiff).1 z)
  map_smul' c f := by
    apply ContDiffMapSupportedIn.ext
    intro z
    exact fderiv_const_smul ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z) c


@[simp] theorem fixedFDerivLM_apply (K : Compacts ℂ) (f : 𝓓_{K}(ℂ, ℂ)) (z : ℂ) :
    fixedFDerivLM K f z = fderiv ℝ f z := rfl

/-- The derivative loses one seminorm order, with bound exactly one. -/
theorem seminorm_fixedFDerivLM_le (K : Compacts ℂ) (n : ℕ) (f : 𝓓_{K}(ℂ, ℂ)) :
    ContDiffMapSupportedIn.seminorm ℂ ℂ (ℂ →L[ℝ] ℂ) ⊤ K n (fixedFDerivLM K f) ≤
      ContDiffMapSupportedIn.seminorm ℂ ℂ ℂ ⊤ K (n + 1) f := by
  rw [ContDiffMapSupportedIn.seminorm_le_iff ℂ (apply_nonneg _ _)]
  intro z hz
  change ‖iteratedFDeriv ℝ n (fderiv ℝ f) z‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv]
  exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℂ

/-- Continuity is proved from the actual derivative seminorm estimate. -/
def fixedFDerivCLM (K : Compacts ℂ) :
    𝓓_{K}(ℂ, ℂ) →L[ℂ] 𝓓_{K}(ℂ, ℂ →L[ℝ] ℂ) where
  toLinearMap := fixedFDerivLM K
  cont := by
    refine continuous_from_bounded
      (ContDiffMapSupportedIn.withSeminorms ℂ ℂ ℂ ⊤ K)
      (ContDiffMapSupportedIn.withSeminorms ℂ ℂ (ℂ →L[ℝ] ℂ) ⊤ K)
      _ (fun n ↦ ⟨{n + 1}, 1, fun f ↦ ?_⟩)
    simpa using seminorm_fixedFDerivLM_le K n f

@[simp] theorem fixedFDerivCLM_apply (K : Compacts ℂ) (f : 𝓓_{K}(ℂ, ℂ)) (z : ℂ) :
    fixedFDerivCLM K f z = fderiv ℝ f z := rfl

/-- The literal Fréchet derivative preserves compact support in the same open chart. -/
def testFDeriv (Ω : Opens ℂ) (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ →L[ℝ] ℂ) :=
  ⟨fderiv ℝ f, (contDiff_infty_iff_fderiv.mp f.contDiff).2,
    f.hasCompactSupport.fderiv ℝ,
    (tsupport_fderiv_subset ℝ).trans f.tsupport_subset⟩

@[simp] theorem testFDeriv_apply (Ω : Opens ℂ) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    testFDeriv Ω f z = fderiv ℝ f z := rfl

theorem testFDeriv_ofSupportedIn (Ω : Opens ℂ) (K : Compacts ℂ)
    (hK : (K : Set ℂ) ⊆ Ω) (f : 𝓓_{K}(ℂ, ℂ)) :
    testFDeriv Ω (TestFunction.ofSupportedIn hK f) =
      TestFunction.ofSupportedIn hK (fixedFDerivCLM K f) := by
  apply TestFunction.ext
  intro z
  rfl

/-- Actual derivative as a continuous complex-linear operator on chart test functions. -/
def testFDerivCLM (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ →L[ℝ] ℂ) :=
  TestFunction.mkCLM ℂ (testFDeriv Ω)
    (fun f g ↦ by
      apply TestFunction.ext
      intro z
      exact fderiv_add
        ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z)
        ((contDiff_infty_iff_fderiv.mp g.contDiff).1 z))
    (fun c f ↦ by
      apply TestFunction.ext
      intro z
      exact fderiv_const_smul ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z) c)
    (fun K hK ↦ by
      have h := ((TestFunction.ofSupportedInCLM ℂ hK).comp (fixedFDerivCLM K)).continuous
      exact h.congr (fun f ↦ (testFDeriv_ofSupportedIn Ω K hK f).symm))

@[simp] theorem testFDerivCLM_apply (Ω : Opens ℂ) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    testFDerivCLM Ω f z = fderiv ℝ f z := rfl

end ArithCoh.Archimedean
