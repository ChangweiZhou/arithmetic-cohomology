module

public import RequestProject.Archimedean.ComplexFibreIntegratedResolventHilbertBasis
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicKernel
public import Mathlib.Topology.Algebra.Module.LinearMap

/-! The accepted resolvent eigenbasis is a core for the genuine graph norm.
The Riesz solution S = J* has dense range because the actual graph input J
is injective. Thus finite sums of S applied to eigenvectors are graph-norm
dense. Their derivatives span densely the actual closed Dolbeault range;
the resolvent eigenvalue-one terms vanish and may be removed.
No new elliptic regularity or spectral-completeness assumption is introduced. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedEigenGraphCorePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedWeakSolution C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H

local instance integratedEigenGraphCoreGraphComplex : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)

/-- The actual Riesz solution has dense range in the graph norm. -/
theorem complexFibreIntegratedWeakSolution_range_closure :
    (LinearMap.range (S).toLinearMap).topologicalClosure = ⊤ := by
  have hk : (J).ker = ⊥ := LinearMap.ker_eq_bot.mpr
    (complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H)
  have he := (J).orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top] at he
  exact he.symm

theorem complexFibreIntegratedWeakSolution_denseRange : DenseRange S := by
  change Dense (LinearMap.range (S).toLinearMap : Set G)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (complexFibreIntegratedWeakSolution_range_closure C σ hSmooth L P A H)

/-- The original Hilbert eigenbasis has graph-norm dense Riesz lifts. -/
theorem complexFibreIntegratedResolventBasis_graphCore :
    (Submodule.span ℂ (Set.range (fun i : I => S (B i)))).topologicalClosure = ⊤ := by
  have h := DenseRange.topologicalClosure_map_submodule
    (complexFibreIntegratedWeakSolution_denseRange C σ hSmooth L P A H) (B).dense_span
  simpa only [Submodule.map_span, ← Set.range_comp'] using h

/-- The derivatives of the lifted basis span densely the actual closed range. -/
theorem complexFibreIntegratedResolventBasis_derivative_span_closure :
    (Submodule.span ℂ (Set.range (fun i : I => D (S (B i))))).topologicalClosure =
      LinearMap.range (D).toLinearMap := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨S (B i), rfl⟩
    · exact complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H
  · have h := Submodule.topologicalClosure_map D
      (Submodule.span ℂ (Set.range (fun i : I => S (B i))))
    rw [complexFibreIntegratedResolventBasis_graphCore C σ hSmooth L P A H,
      Submodule.map_top, Submodule.map_span, ← Set.range_comp'] at h
    exact h

/-- The graph derivative of a resolvent eigenvector at one vanishes. -/
theorem complexFibreIntegratedResolventBasis_derivative_zero_of_one
    (i : I) (hi : i.1 = 1) : D (S (B i)) = 0 := by
  apply complexFibreIntegratedWeakSolution_derivative_zero_of_fixed C σ hSmooth L P A H
  have he := Module.End.mem_eigenspace_iff.mp
    (complexFibreIntegratedResolventHilbertBasis_mem C σ hSmooth L P A H i)
  simpa only [hi, one_smul] using he

/-- Removing every zero Laplacian mode leaves a dense derivative span in the
closed range. The index condition is literally resolvent eigenvalue not one. -/
theorem complexFibreIntegratedNonfixedResolventBasis_derivative_span_closure :
    (Submodule.span ℂ (Set.range
      (fun i : {i : I // i.1 ≠ 1} => D (S (B i.val))))).topologicalClosure =
      LinearMap.range (D).toLinearMap := by
  have hs : Submodule.span ℂ (Set.range (fun i : I => D (S (B i)))) =
      Submodule.span ℂ (Set.range (fun i : {i : I // i.1 ≠ 1} => D (S (B i.val)))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change D (S (B i)) ∈ Submodule.span ℂ
        (Set.range (fun j : {j : I // j.1 ≠ 1} => D (S (B j.val))))
      by_cases hi : i.1 = 1
      · rw [complexFibreIntegratedResolventBasis_derivative_zero_of_one C σ hSmooth L P A H i hi]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
  rw [← hs]
  exact complexFibreIntegratedResolventBasis_derivative_span_closure C σ hSmooth L P A H

end ArithCoh.Archimedean
