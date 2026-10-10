module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Genuine compact chart cutoffs, constructed from a compact subset of the
original open target. This is a fresh reconstruction, not a recovered body. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

theorem exists_chartCompactTargetCutoff {Ω : Opens ℂ} {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ ψ : 𝓓(Ω, ℝ), (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ S, ψ x = 1) := by
  obtain ⟨T, hT, hST, hTΩ⟩ := exists_compact_between hS Ω.isOpen hsub
  obtain ⟨f, hf1, hf0, hf⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, ℂ)) hS.isClosed hST (n := (⊤ : ℕ∞))
  have hsupport : tsupport (f : ℂ → ℝ) ⊆ T := by
    apply closure_minimal _ hT.isClosed
    intro x hx
    by_contra hxt
    exact (Function.mem_support.mp hx) (hf0 x hxt)
  let ψ : 𝓓(Ω, ℝ) :=
    { toFun := f
      contDiff' := f.contMDiff.contDiff
      hasCompactSupport' := hT.of_isClosed_subset (isClosed_tsupport _) hsupport
      tsupport_subset' := hsupport.trans hTΩ }
  exact ⟨ψ, hf, hf1⟩

def chartCompactTargetCutoff (Ω : Opens ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hsub : S ⊆ Ω) : 𝓓(Ω, ℝ) :=
  (exists_chartCompactTargetCutoff hS hsub).choose

theorem chartCompactTargetCutoff_mem_Icc (Ω : Opens ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hsub : S ⊆ Ω) (x : ℂ) :
    chartCompactTargetCutoff Ω S hS hsub x ∈ Icc (0 : ℝ) 1 :=
  (exists_chartCompactTargetCutoff hS hsub).choose_spec.1 x

theorem chartCompactTargetCutoff_norm_le (Ω : Opens ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hsub : S ⊆ Ω) (x : ℂ) :
    ‖chartCompactTargetCutoff Ω S hS hsub x‖ ≤ 1 := by
  have hx := chartCompactTargetCutoff_mem_Icc Ω S hS hsub x
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

theorem chartCompactTargetCutoff_eq_one_nhds (Ω : Opens ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∀ᶠ x in 𝓝ˢ S, chartCompactTargetCutoff Ω S hS hsub x = 1 :=
  (exists_chartCompactTargetCutoff hS hsub).choose_spec.2

theorem chartCompactTargetCutoff_eq_one (Ω : Opens ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hsub : S ⊆ Ω) {x : ℂ} (hx : x ∈ S) :
    chartCompactTargetCutoff Ω S hS hsub x = 1 :=
  (chartCompactTargetCutoff_eq_one_nhds Ω S hS hsub).self_of_nhdsSet x hx

def chartRealCutoffSquare {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun x := ψ x * ψ x
  contDiff' := ψ.contDiff.mul ψ.contDiff
  hasCompactSupport' := ψ.hasCompactSupport.mul_right
  tsupport_subset' := tsupport_mul_subset_left.trans ψ.tsupport_subset

@[simp] theorem chartRealCutoffSquare_apply {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) (x : ℂ) :
    chartRealCutoffSquare ψ x = ψ x * ψ x := rfl

theorem chartRealCutoffSquare_support {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) :
    tsupport (chartRealCutoffSquare ψ) ⊆ tsupport ψ :=
  tsupport_mul_subset_left

end ArithCoh.Archimedean
