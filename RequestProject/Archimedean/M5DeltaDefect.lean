module

public import RequestProject.Archimedean.M5NormDefectCore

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

/-! Compatibility facade: original public imports above are retained.
Declarations and their proofs are re-exported from the exact core.
Its broad original import closure requires separate facade validation. -/
