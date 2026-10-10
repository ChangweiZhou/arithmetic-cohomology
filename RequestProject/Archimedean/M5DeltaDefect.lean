module

public import RequestProject.Archimedean.M5DeligneMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# δ_F as archimedean norm defect (M5, decision A)

Defines δ_F as the archimedean norm defect of the integral Mumford
isomorphism μ : λ^12 ≅ ⟨ω,ω⟩ ⊗ O(Δ), using the L² metric on λ and the
Arakelov metric on the Deligne pairing. No Quillen metric is used
(decision A; full arithmetic RR with Quillen metrics is a long-term track).

A metrized complex line is modeled by the norm of a generator (a positive
real); an isomorphism by the scalar it acts as. The norm defect is
δ_F = −log(‖μ‖ · N_target / N_source), measuring how far μ is from an
isometry. The sign convention is pinned here; the 4g·log(2π) normalization
is pinned once in docs/DRR_PARSHIN_STATUS.md per the roadmap.

That δ_F equals Faltings' δ is a single named input (Faltings 1984;
Moret-Bailly 1989), needed only where consumers use analytic facts about δ_F.

The Mumford isomorphism μ itself is an explicit hypothesis (it is MUM-glob,
proved by the other streams); δ_F is defined from it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical Real
open scoped Topology

namespace ArithCoh.Archimedean

/-- A metrized complex line, modeled by the norm of a generator.

Any Hermitian metric on a 1-dimensional complex vector space is determined
by the (positive) norm of any nonzero vector. -/
structure M5MetrizedLine where
  /-- Norm of the distinguished generator. -/
  genNorm : ℝ
  genNorm_pos : 0 < genNorm

/-- The norm defect of an isomorphism of metrized lines (decision A).

Given metrized lines L₁, L₂ and the scalar μ_scalar by which the Mumford
isomorphism acts (relative to the generators), the defect is
−log(‖μ_scalar‖ · N₂ / N₁). This is −log of the operator norm. -/
def m5NormDefect (L₁ L₂ : M5MetrizedLine) (μ_scalar : ℂ) : ℝ :=
  -Real.log (‖μ_scalar‖ * L₂.genNorm / L₁.genNorm)

/-- The argument of the logarithm is positive (for nonzero μ). -/
theorem m5NormDefect_arg_pos (L₁ L₂ : M5MetrizedLine) (μ_scalar : ℂ)
    (hμ : μ_scalar ≠ 0) :
    0 < ‖μ_scalar‖ * L₂.genNorm / L₁.genNorm := by
  apply div_pos
  · apply mul_pos
    · exact norm_pos_iff.mpr hμ
    · exact L₂.genNorm_pos
  · exact L₁.genNorm_pos

/-- δ_F (decision A): the archimedean norm defect of the Mumford isomorphism.

Takes the metrized lines (λ^12 with L² metric, ⟨ω,ω⟩⊗O(Δ) with Arakelov
metric) and the scalar of the Mumford isomorphism μ; returns δ_F. -/
def m5DeltaF (lam12 target : M5MetrizedLine) (μ_scalar : ℂ) : ℝ :=
  m5NormDefect lam12 target μ_scalar

/-- Unfolding δ_F. -/
theorem m5DeltaF_eq (lam12 target : M5MetrizedLine) (μ_scalar : ℂ) :
    m5DeltaF lam12 target μ_scalar =
      -Real.log (‖μ_scalar‖ * target.genNorm / lam12.genNorm) :=
  rfl

end ArithCoh.Archimedean
