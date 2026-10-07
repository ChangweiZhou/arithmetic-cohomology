module

public import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault

/-!
# Coefficients of actual target-restricted `(0,1)` sections

SOURCE-ONLY CANDIDATE. This file has not been elaborated or audited.

Evaluation at the tangent vector `1` determines every actual anti-complex-linear
one-form on the complex tangent line. The resulting coefficient families are
defined only on actual chart targets. Their smooth representatives exist, and
their transition factor is derived from the actual holomorphic transition.
No independently supplied cocycle or topology on the section space is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- Every anti-complex-linear real one-form on the complex tangent line is
its value at `1` times the literal coordinate form `dbarz`. -/
theorem realAntilinear_eq_form01 (form : ℂ →L[ℝ] ℂ)
    (hform : ∀ a v : ℂ, form (a * v) = star a * form v) :
    form = form01 (form 1) := by
  ext1 v
  change form v = form 1 * star v
  calc
    form v = star v * form 1 := by simpa only [mul_one] using hform v 1
    _ = form 1 * star v := mul_comm _ _

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Scalar coefficient data only on actual chart targets. -/
abbrev ComplexFibreChartTargetCoefficientFamily
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ p : ComplexRationalPoint C σ,
    {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target} → ℂ

/-- Coefficient extraction from the already constructed actual `(0,1)` section
space. Its codomain is an ambient family space; theorems below derive the
smoothness and actual transition conditions satisfied by its image. -/
def complexFibre01Coefficient
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreCoherentSmooth01Submodule C σ hSmooth) →ₗ[ℂ]
      (ComplexFibreChartTargetCoefficientFamily C σ hSmooth) where
  toFun form := fun p z => form.val p z 1
  map_add' := by
    intro form other
    rfl
  map_smul' := by
    intro a form
    rfl

/-- Coefficient extraction loses no one-form information at any actual chart
point: reconstruction uses the literal coordinate one-form. -/
theorem complexFibre01Coefficient_reconstruct
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    letI := complexRationalPointTopology C σ
    ∀ p (z : {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target}),
      form.val p z = form01 (complexFibre01Coefficient C σ hSmooth form p z) := by
  letI := complexRationalPointTopology C σ
  intro p z
  exact realAntilinear_eq_form01 (form.val p z) (form.property.2.1 p z)

/-- The global coefficient map is injective. This is a description of the
existing section space, rather than a replacement by arbitrary scalar data. -/
theorem complexFibre01Coefficient_injective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Function.Injective (complexFibre01Coefficient C σ hSmooth) := by
  letI := complexRationalPointTopology C σ
  intro form other h
  apply Subtype.ext
  funext p z
  rw [complexFibre01Coefficient_reconstruct C σ hSmooth form p z,
    complexFibre01Coefficient_reconstruct C σ hSmooth other p z]
  exact congrArg form01 (congrFun (congrFun h p) z)

/-- Every extracted target coefficient has an ambient smooth representative.
Off-target values occur only in this existential witness. -/
theorem complexFibre01Coefficient_exists_smoothRepresentative
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    ∃ a : ℂ → ℂ,
      ContDiffOn ℝ ∞ a (complexFibreGlobalChartAt C σ hSmooth p).target ∧
        ∀ z : {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target},
          a z.val = complexFibre01Coefficient C σ hSmooth form p z := by
  letI := complexRationalPointTopology C σ
  rcases form.property.1 p with ⟨F, hF, hFform⟩
  refine ⟨fun z => F z 1, hF.clm_apply contDiffOn_const, ?_⟩
  intro z
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) (hFform z)

/-- The conjugate derivative factor is forced by the section's actual
pullback equality and the proved holomorphicity of the actual transition. -/
theorem complexFibre01Coefficient_overlap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φ := complexFibreGlobalChartAt C σ hSmooth
    let T := (φ p).symm.trans (φ q)
    ∀ hz : z ∈ T.source,
      complexFibre01Coefficient C σ hSmooth form p ⟨z, hz.1⟩ =
        complexFibre01Coefficient C σ hSmooth form q
          ⟨T z, (φ q).map_source hz.2⟩ * star (deriv T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φ := complexFibreGlobalChartAt C σ hSmooth
  let T := (φ p).symm.trans (φ q)
  intro hz
  have hT := complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth p q z hz
  change form.val p ⟨z, hz.1⟩ 1 =
    form.val q ⟨T z, (φ q).map_source hz.2⟩ 1 * star (deriv T z)
  rw [form.property.2.2 p q z hz]
  change form.val q ⟨T z, (φ q).map_source hz.2⟩ ((fderiv ℝ T z) 1) = _
  rw [hT.complexToReal_fderiv.fderiv]
  change form.val q ⟨T z, (φ q).map_source hz.2⟩ (deriv T z * 1) = _
  rw [form.property.2.1 q ⟨T z, (φ q).map_source hz.2⟩ (deriv T z) 1]
  exact mul_comm _ _

/-- Extracting the coefficient of the checked global Dolbeault map returns
the actual local Wirtinger derivative of the scalar representative. -/
theorem complexFibre01Coefficient_globalDbar
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target,
      complexFibre01Coefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) p ⟨z, hz⟩ =
          localDbar (complexFibreScalarInChart C σ hSmooth f.val p) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  change localDbar (complexFibreScalarInChart C σ hSmooth f.val p) z * star (1 : ℂ) = _
  simp

end ArithCoh.Archimedean
