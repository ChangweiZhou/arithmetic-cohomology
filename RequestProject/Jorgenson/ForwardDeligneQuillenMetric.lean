module

public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantSpectralNorm
public import RequestProject.Jorgenson.ForwardDeligneQuillenSpectralCore

/-!
# Deligne §1.2: the analytic-torsion metric on det H•(X, V) over X_σ

Deligne defines, on det H•(X,V) = det H⁰ ⊗ (det H¹)⁻¹,

  ⟨ , ⟩_{a.t.} := det'(∂̄*∂̄) · ⟨ , ⟩₀,   det' = ∏ λ_i = exp(-ζ'(0)),

with ⟨ , ⟩₀ the L² metric on H⁰ ≅ ker ∂̄, H¹ ≅ ker ∂̄*. On the actual surface X_σ
(Wentworth infrastructure, line data L, P, A, H) this is `deligneTorsionNorm`,
built from the actual L² determinant norm and the actual zeta determinant of the
degree-one operator DD*, whose nonzero spectrum is that of ∂̄*∂̄
(`ForwardDeligneQuillenSpectralCore`, and the branch's
`complexFibreIntegratedFullOneSpectralZeta`).

Conventions. The branch's `complexFibreIntegratedCohomologySpectralNorm` uses the
inverse-square-root (Quillen/Jorgenson) convention ‖·‖_{L²}·det'^{-1/2}
(Jorgenson's H_Q = |·|²/det Δ); Deligne's is ‖·‖_{L²}·det'^{1/2}. They are dual
and differ by exactly det' (`deligneTorsionNorm_eq_spectralNorm_mul`).
Deligne's pre-Hilbert factor (−1/2πi) dz∧dz̄ = (1/π) dx dy rescales ⟨,⟩₀ by a
constant, whose effect on det' is governed by the constant-rescaling law
(`ForwardJorgensonLemma62Surface`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian ArithCoh.Archimedean

namespace ArithCoh.Jorgenson.DeligneQuillen

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance deligneQuillenPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "l2Norm" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "det1" => complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H
local notation "spectralNorm" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H

/-- Deligne's analytic-torsion norm on det H•(X_σ, V): ‖t‖_{a.t.} = ‖t‖₀ · det'^{1/2}. -/
def deligneTorsionNorm (t : DetH) : ℝ := l2Norm t * Real.sqrt det1

/-- Its square is det'(∂̄*∂̄) times the L² metric, as in Deligne 1.2. -/
theorem deligneTorsionNorm_sq (t : DetH) :
    deligneTorsionNorm C σ hSmooth L P A H t ^ 2 = det1 * l2Norm t ^ 2 := by
  have h := (complexFibreIntegratedFullOneZetaDeterminant_pos C σ hSmooth L P A H).le
  unfold deligneTorsionNorm
  rw [mul_pow, Real.sq_sqrt h]; ring

theorem deligneTorsionNorm_pos {t : DetH} (ht : t ≠ 0) :
    0 < deligneTorsionNorm C σ hSmooth L P A H t :=
  mul_pos (lt_of_le_of_ne
      (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H t)
      (fun hz => ht ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero
        C σ hSmooth L P A H t).mp hz.symm)))
    (Real.sqrt_pos.mpr (complexFibreIntegratedFullOneZetaDeterminant_pos C σ hSmooth L P A H))

theorem deligneTorsionNorm_smul (z : ℂ) (t : DetH) :
    deligneTorsionNorm C σ hSmooth L P A H (z • t) =
      ‖z‖ * deligneTorsionNorm C σ hSmooth L P A H t := by
  unfold deligneTorsionNorm
  rw [complexFibreIntegratedCohomologyDeterminantNorm_smul]; ring

/-- Deligne's and the branch's (Quillen/Jorgenson) conventions differ by det'. -/
theorem deligneTorsionNorm_eq_spectralNorm_mul (t : DetH) :
    deligneTorsionNorm C σ hSmooth L P A H t = spectralNorm t * det1 := by
  have hpos := complexFibreIntegratedFullOneZetaDeterminant_pos C σ hSmooth L P A H
  unfold deligneTorsionNorm complexFibreIntegratedCohomologySpectralNorm
    complexFibreIntegratedCohomologySpectralLogScale
  rw [show -Real.log det1 / 2 = Real.log (Real.sqrt det1)⁻¹ by
      rw [Real.log_inv, Real.log_sqrt hpos.le]; ring,
    Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hpos))]
  have hs := Real.sqrt_pos.mpr hpos
  field_simp
  rw [Real.sq_sqrt hpos.le]

end ArithCoh.Jorgenson.DeligneQuillen
