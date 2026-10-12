import RequestProject.Archimedean.ComplexFibreOriginalTwoPointQuotient
import RequestProject.Archimedean.ComplexFibreOriginalFirstJetDeterminant
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Genuine geometric two-point determinant and its diagonal jet limit

Let E_z be the ACTUAL evaluation of the original arithmetic curve's
complex-fibre structure sheaf in one geometric principal chart.

Off the diagonal the quotient Γ(W,O)/(m_z m_w) has two independent
evaluation coordinates, with determinant
  det₂(s,t;z,w) = E_z(s) E_w(t) - E_w(s) E_z(t).

For EVERY w, including w=z, its exact factorization is
  det₂(s,t;z,w) = (w-z) * normalizedDet₂(s,t;z,w),
where normalizedDet₂ uses the ACTUAL divided differences of
the same original section evaluations.

The normalized determinant is analytic at the diagonal and there equals
  E_z(s) D_z(t) - E_z(t) D_z(s),
precisely the independently constructed FIRST-JET determinant.
Therefore det₂/(w-z) has this genuine geometric limit.

Multiplication by an original section u changes the off-diagonal
determinant by E_z(u) E_w(u), and the diagonal first-jet determinant
by E_z(u)^2. This fixes the transition scalar required by a genuine
length-two quotient determinant across point collision, without
assuming any theta, Quillen, RR or original global insertion comparison.

Source only. No Lean compilation or workflow requested.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

local instance originalTwoPointDetSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Original two-point quotient determinant on the actual complex-fibre
structure-sheaf sections. -/
def complexFibreOriginalTwoPointDet
    (z w : ℂ) (s t : ComplexFibreOpenSectionRing C σ W) : ℂ :=
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  E z s * E w t - E w s * E z t

/-- The genuinely regularized two-point determinant, defined using
the divided differences of the ORIGINAL analytic section evaluations.
It remains meaningful at z=w and introduces no chosen free jet. -/
def complexFibreOriginalTwoPointNormalizedDet
    (z w : ℂ) (s t : ComplexFibreOpenSectionRing C σ W) : ℂ :=
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  E z s * dslope (fun x => E x t) z w -
    E z t * dslope (fun x => E x s) z w

/-- Exact all-point factorization, INCLUDING the diagonal. The original
Mathlib divided-difference identity supplies the whole calculation. -/
theorem complexFibreOriginalTwoPointDet_factor
    (z w : ℂ) (s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalTwoPointDet
      C σ hSmooth p W i a hW r z w s t =
      (w - z) * complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t := by
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  have hs : (w - z) * dslope (fun x => E x s) z w =
      E w s - E z s := by
    simpa only [smul_eq_mul] using
      (sub_smul_dslope (fun x => E x s) z w)
  have ht : (w - z) * dslope (fun x => E x t) z w =
      E w t - E z t := by
    simpa only [smul_eq_mul] using
      (sub_smul_dslope (fun x => E x t) z w)
  change E z s * E w t - E w s * E z t =
    (w-z) * (E z s * dslope (fun x => E x t) z w -
      E z t * dslope (fun x => E x s) z w)
  calc
    _ = E z s * (E w t - E z t) -
          E z t * (E w s - E z s) := by ring
    _ = _ := by rw [← ht, ← hs]; ring

/-- For distinct points, the standard two-evaluation determinant divided
by their coordinate separation equals the normalized determinant. -/
theorem complexFibreOriginalTwoPointDet_div_difference
    (z w : ℂ) (s t : ComplexFibreOpenSectionRing C σ W)
    (hw : w ≠ z) :
    complexFibreOriginalTwoPointDet C σ hSmooth p W i a hW r z w s t /
      (w-z) =
    complexFibreOriginalTwoPointNormalizedDet
      C σ hSmooth p W i a hW r z w s t := by
  rw [complexFibreOriginalTwoPointDet_factor]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw)

/-- Precisely ON the diagonal, the normalized original two-point
evaluation determinant IS the actual value/Kaehler-derivative determinant. -/
theorem complexFibreOriginalTwoPointNormalizedDet_diagonal
    (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalTwoPointNormalizedDet
      C σ hSmooth p W i a hW r z z s t =
    complexFibrePrincipalOriginalFirstJetDet
      C σ hSmooth p W i a hW r z hz s t := by
  change
    (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z s) *
       dslope (fun x => complexFibrePrincipalChartEvaluationAlgHom
         C σ hSmooth p W i a hW r x t) z z -
    (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z t) *
       dslope (fun x => complexFibrePrincipalChartEvaluationAlgHom
         C σ hSmooth p W i a hW r x s) z z = _
  simp only [dslope_same]
  rfl

/-- Analyticity of the original normalized determinant in the
second point at the collision; the analytic jets come from the
actual original sections, not an auxiliary holomorphic function. -/
theorem complexFibreOriginalTwoPointNormalizedDet_analyticAt
    (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (s t : ComplexFibreOpenSectionRing C σ W) :
    AnalyticAt ℂ
      (fun w => complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t) z := by
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  have hsf : AnalyticAt ℂ (dslope (fun x => E x s) z) z := by
    obtain ⟨series, hseries⟩ :=
      (complexFibrePrincipalChartEvaluationAlgHom_analytic
        C σ hSmooth p W i a hW r s z hz)
    exact ⟨series.fslope, hseries.has_fpower_series_dslope_fslope⟩
  have htf : AnalyticAt ℂ (dslope (fun x => E x t) z) z := by
    obtain ⟨series, hseries⟩ :=
      (complexFibrePrincipalChartEvaluationAlgHom_analytic
        C σ hSmooth p W i a hW r t z hz)
    exact ⟨series.fslope, hseries.has_fpower_series_dslope_fslope⟩
  change AnalyticAt ℂ
    (fun w => E z s * dslope (fun x => E x t) z w -
      E z t * dslope (fun x => E x s) z w) z
  exact (analyticAt_const.mul htf).sub (analyticAt_const.mul hsf)

/-- The exact normalized determinant of two DISTINCT original
evaluation fibres tends to the ACTUAL first-jet determinant at
collision. This is the geometric divided-difference diagonal limit. -/
theorem complexFibreOriginalTwoPointDet_diagonal_limit
    (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (s t : ComplexFibreOpenSectionRing C σ W) :
    Tendsto
      (fun w => complexFibreOriginalTwoPointDet
        C σ hSmooth p W i a hW r z w s t / (w-z))
      (𝓝[≠] z)
      (𝓝 (complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r z hz s t)) := by
  have hc :=
    (complexFibreOriginalTwoPointNormalizedDet_analyticAt
      C σ hSmooth p W i a hW r z hz s t).continuousAt
  have ht : Tendsto
      (fun w => complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t)
      (𝓝[≠] z)
      (𝓝 (complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r z hz s t)) := by
    simpa only [complexFibreOriginalTwoPointNormalizedDet_diagonal
      C σ hSmooth p W i a hW r z hz s t] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq :
      (fun w => complexFibreOriginalTwoPointDet
        C σ hSmooth p W i a hW r z w s t / (w-z)) =ᶠ[𝓝[≠] z]
      (fun w => complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact complexFibreOriginalTwoPointDet_div_difference
      C σ hSmooth p W i a hW r z w s t (by simpa using hw)
  exact Filter.Tendsto.congr' heq.symm ht

/-- TRUE off-diagonal multiplicative covariance:
both original section arguments multiplied by u change the
two-point quotient determinant by u(z)*u(w). -/
theorem complexFibreOriginalTwoPointDet_mul
    (z w : ℂ)
    (u s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalTwoPointDet
      C σ hSmooth p W i a hW r z w (u*s) (u*t) =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z u *
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w u *
      complexFibreOriginalTwoPointDet
        C σ hSmooth p W i a hW r z w s t := by
  unfold complexFibreOriginalTwoPointDet
  simp only [map_mul]
  ring

/-- The normalized determinant covariance is VALID THROUGH COLLISION.
At z=w the diagonal scalar is u(z)^2, derived from the original
first-jet Leibniz law; away from it, the scalar is u(z)u(w).
No extra diagonal correction is postulated or imported. -/
theorem complexFibreOriginalTwoPointNormalizedDet_mul
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (u s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalTwoPointNormalizedDet
      C σ hSmooth p W i a hW r z w (u*s) (u*t) =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z u *
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w u *
      complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t := by
  by_cases hw : w = z
  · subst w
    rw [complexFibreOriginalTwoPointNormalizedDet_diagonal
      C σ hSmooth p W i a hW r z hz (u*s) (u*t),
      complexFibreOriginalTwoPointNormalizedDet_diagonal
      C σ hSmooth p W i a hW r z hz s t,
      complexFibrePrincipalOriginalFirstJetDet_mul
        C σ hSmooth p W i a hW r z hz u s t]
    ring
  · have ha := complexFibreOriginalTwoPointDet_factor
      C σ hSmooth p W i a hW r z w (u*s) (u*t)
    have hb := complexFibreOriginalTwoPointDet_factor
      C σ hSmooth p W i a hW r z w s t
    have hm := complexFibreOriginalTwoPointDet_mul
      C σ hSmooth p W i a hW r z w u s t
    rw [ha, hb] at hm
    have heq :
        (w-z) * complexFibreOriginalTwoPointNormalizedDet
          C σ hSmooth p W i a hW r z w (u*s) (u*t) =
        (w-z) *
          (complexFibrePrincipalChartEvaluationAlgHom
             C σ hSmooth p W i a hW r z u *
           complexFibrePrincipalChartEvaluationAlgHom
             C σ hSmooth p W i a hW r w u *
           complexFibreOriginalTwoPointNormalizedDet
             C σ hSmooth p W i a hW r z w s t) := by
      calc
        _ =
          complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r z u *
          complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r w u *
          ((w-z) * complexFibreOriginalTwoPointNormalizedDet
            C σ hSmooth p W i a hW r z w s t) := hm
        _ = _ := by ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr hw) heq

end ArithCoh.Archimedean
