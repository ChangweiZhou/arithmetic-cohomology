module

public import RequestProject.Archimedean.ScalarLapAsm_Basic

/-!
# Scalar Laplacian assembly — orthonormality lemma (split file 3/3)

`scalarEigfun_orthonormal`: the continuous eigenfunctions are orthonormal as
integrals, transferred from the L² orthonormality of the spectral resolution.

No `sorry`/`admit`/`axiom`: the open analysis is explicit `Prop`-valued
hypotheses, never proof gaps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance asmOrthoPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance asmOrthoPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- Orthonormality of the continuous eigenfunctions (as integrals). -/
theorem scalarEigfun_orthonormal (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) (m n : ℕ) :
    ∫ x, scalarEigfun C σ core reg m x *
         scalarEigfun C σ core reg n x ∂core.vol
      = if m = n then 1 else 0 := by
  have h1 : ∫ x, scalarEigfun C σ core reg m x *
       scalarEigfun C σ core reg n x ∂core.vol
      = ∫ x, ((coreResolution C σ core).eigvec m x : ℝ) *
              ((coreResolution C σ core).eigvec n x : ℝ) ∂core.vol := by
    apply integral_congr_ae
    filter_upwards [scalarEigfun_ae C σ core reg m,
                    scalarEigfun_ae C σ core reg n] with x hm hn
    rw [hm, hn]
  rw [h1, ← lp_inner_eq_integral]
  have hortho := (coreResolution C σ core).orthonormal
  rw [orthonormal_iff_ite] at hortho
  have h := hortho m n
  by_cases hmn : m = n
  · subst hmn
    simp at h ⊢
    exact h
  · simp [hmn] at h ⊢
    exact h

end ArithCoh.Archimedean
