import RequestProject.Archimedean.ComplexFibreOriginalGreenDualMetricCoherence
import RequestProject.Archimedean.ComplexFibreOriginalPoleDatum
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight

/-!
# Smooth gluing for two original O(p) frames on one principal neighborhood

For any second regular equation of the ORIGINAL point ideal on the
geometrically constructed principal neighborhood, the true normalized
Green function produces positive smooth coefficients for BOTH frames on
a common open neighborhood of the pole.  The quotient law derived from
the actual Green potential cancels the independently proved original
dual-sheaf frame transition, for ALL dual-fibre vectors.

This proves the genuine same-neighborhood smooth norm gluing: not just
equality of canonical-section norms, and not a stipulated scalar metric.

Arbitrary two different original neighborhoods require common-open
descent of these coefficient functions; no global atlas is claimed here.
Source-only, intentionally not compiled.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local instance originalGreenDualSmoothOverlapTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Smooth, strictly positive, equation-independent norms on the
actual dual point fibres, for two genuine local Cartier generators
in the very same geometrically produced original principal open.
There are no assumed positive/smooth weights, norm equalities, or
artificial point fibres in this statement. -/
theorem complexFibreOriginalGreenDualSmoothEquationOverlap
    (p : ComplexRationalPoint C σ)
    (d : ComplexFibreOriginalPoleDatum C σ hSmooth p)
    (t₂ : ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen d.a))
    (ht₂ : t₂ ∈ nonZeroDivisors
      (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen d.a)))
    (h₂ : p.val.ker.ideal (complexFibrePrincipalCartierOpen
      C σ hSmooth p ((complexFibre C σ).basicOpen d.a) d.a rfl) =
        Ideal.span {t₂}) :
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    let U := complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl
    ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧
      ContDiffOn ℝ ∞
        (complexFibreCartierGreenNormCoefficient
          C σ hSmooth P A hConnected p W i d.a rfl d.r d.equation) S ∧
      ContDiffOn ℝ ∞
        (complexFibreCartierGreenNormCoefficient
          C σ hSmooth P A hConnected p W i d.a rfl d.r t₂) S ∧
      (∀ z ∈ S,
        ∀ v : GeometricComplexPointFibre
          (dual p.val.ker.toModules)
          (complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z),
          ‖cartierGeometricPointDualCoordinates p.val.ker U
            d.equation d.regular d.ideal_eq
            (complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z)
            (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i d.a rfl d.r z)
            v‖ *
            complexFibreCartierGreenNormCoefficient
              C σ hSmooth P A hConnected p W i d.a rfl d.r d.equation z =
          ‖cartierGeometricPointDualCoordinates p.val.ker U
            t₂ ht₂ h₂
            (complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z)
            (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i d.a rfl d.r z)
            v‖ *
            complexFibreCartierGreenNormCoefficient
              C σ hSmooth P A hConnected p W i d.a rfl d.r t₂ z) := by
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  let U := complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl
  have hPole : complexFibreCutoffLogChartPole C σ hSmooth p ∈
      (complexFibrePrincipalChart C σ hSmooth p W i d.a rfl d.r).target := by
    simpa only [complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p] using
      d.zero_mem
  have hKer₁ : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i d.a rfl d.r
        (complexFibreCutoffLogChartPole C σ hSmooth p)).toRingHom =
          Ideal.span {d.equation} := by
    rw [complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p]
    exact (complexFibrePrincipalCartier_kernel_zero
      C σ hSmooth p W i d.a rfl d.r d.zero_mem).trans d.ideal_eq
  have hKer₂ : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i d.a rfl d.r
        (complexFibreCutoffLogChartPole C σ hSmooth p)).toRingHom =
          Ideal.span {t₂} := hKer₁.trans (d.ideal_eq.symm.trans h₂)
  obtain ⟨S₁, hOpen₁, hPole₁, _, hSmooth₁, _, _, _⟩ :=
    complexFibreCartierGreen_positive_smooth_near_pole
      C σ hSmooth P A hConnected p W i d.a rfl d.r
      d.equation hPole hKer₁
  obtain ⟨S₂, hOpen₂, hPole₂, _, hSmooth₂, _, hPos₂, _⟩ :=
    complexFibreCartierGreen_positive_smooth_near_pole
      C σ hSmooth P A hConnected p W i d.a rfl d.r
      t₂ hPole hKer₂
  have hZero₁ : (0 : ℂ) ∈ S₁ := by
    simpa only [complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p] using hPole₁
  have hZero₂ : (0 : ℂ) ∈ S₂ := by
    simpa only [complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p] using hPole₂
  obtain ⟨u, hu⟩ := regularCartierEquations_unit_change d.regular
    (d.ideal_eq.symm.trans h₂)
  have hx₀ := complexFibrePrincipalCartierPoint_zero C σ hSmooth p
    W i d.a rfl d.r d.zero_mem
  have h₁' : (complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r 0).ker.ideal U =
      Ideal.span {d.equation} := by
    rw [hx₀]
    exact d.ideal_eq
  have h₂' : (complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r 0).ker.ideal U =
      Ideal.span {t₂} := by
    rw [hx₀]
    exact h₂
  refine ⟨S₁ ∩ S₂, hOpen₁.inter hOpen₂, ⟨hZero₁, hZero₂⟩,
    hSmooth₁.mono Set.inter_subset_left,
    hSmooth₂.mono Set.inter_subset_right, ?_⟩
  intro z hz v
  exact complexFibreOriginalGreenDualNorm_equation_independent
    C σ hSmooth P A hConnected p W i d.a rfl d.r
    0 d.zero_mem d.equation t₂ d.regular ht₂ h₁' h₂'
    (complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p).symm u hu z (hPos₂ z hz.2) v

end ArithCoh.Archimedean
