module

public import RequestProject.Archimedean.ComplexFibreLineFrameCoefficients
public import RequestProject.Archimedean.ChartFrameDbarCovariance
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth line-valued descent on the actual frame-subordinate chart cover

The degree-zero and degree-one carriers are dependent families defined only
on the genuine chart targets. Smoothness is existence of an ambient function
smooth on that target and restricting to the family. Off-target values are
therefore witnesses in propositions, never extra section data.
For locally rank-one `L`, the already proved
`complexFibreLineFrameChart_sources_cover` makes these charts a cover of all
genuine complex points; none of the algebraic operations below needs to choose
one particular covering frame at each point.

Descent uses the constructed algebraic frame coefficient on the full overlap.
Degree-one values are actual continuous real-linear anti-complex one-forms,
with weighted pullback by the actual coordinate derivative. No differential
relation is imposed on degree-zero input. This module supplies algebraic
complex vector spaces; it does not construct a topology or identify sheaf
cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- Degree-zero coefficient data only on the actual frame-chart targets. -/
abbrev ComplexFibreLineTargetScalarFamily : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ i : ComplexFibreLineFrameChartIndex C σ L,
    {z : ℂ // z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target} → ℂ

/-- Actual continuous real-linear one-form data on the same chart targets. -/
abbrev ComplexFibreLineTargetFormFamily : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ i : ComplexFibreLineFrameChartIndex C σ L,
    {z : ℂ // z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target} → (ℂ →L[ℝ] ℂ)

/-- Smooth degree-zero line coefficients with the genuine frame descent law. -/
def complexFibreSmoothLineZeroSubmodule :
    Submodule ℂ (ComplexFibreLineTargetScalarFamily C σ hSmooth L) := by
  letI := complexRationalPointTopology C σ
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  refine
    { carrier := {f |
        (∀ i, ∃ F : ℂ → ℂ,
          ContDiffOn ℝ ∞ F (φ i).target ∧
            ∀ z : {z : ℂ // z ∈ (φ i).target}, F z.val = f i z) ∧
        (∀ i j z (hz : z ∈ ((φ i).symm.trans (φ j)).source),
          f i ⟨z, hz.1⟩ =
            g i j z * f j ⟨((φ i).symm.trans (φ j)) z, (φ j).map_source hz.2⟩)}
      zero_mem' := by
        refine ⟨?_, ?_⟩
        · intro i
          exact ⟨0, contDiffOn_const, fun _ => rfl⟩
        · intro i j z hz
          exact (mul_zero _).symm
      add_mem' := by
        intro f other hf hother
        refine ⟨?_, ?_⟩
        · intro i
          rcases hf.1 i with ⟨F, hF, hFf⟩
          rcases hother.1 i with ⟨G, hG, hGother⟩
          refine ⟨F + G, hF.add hG, ?_⟩
          intro z
          change F z.val + G z.val = f i z + other i z
          rw [hFf z, hGother z]
        · intro i j z hz
          change f i ⟨z, hz.1⟩ + other i ⟨z, hz.1⟩ = _
          rw [hf.2 i j z hz, hother.2 i j z hz]
          exact (mul_add _ _ _).symm
      smul_mem' := by
        intro a f hf
        refine ⟨?_, ?_⟩
        · intro i
          rcases hf.1 i with ⟨F, hF, hFf⟩
          refine ⟨a • F, hF.const_smul a, ?_⟩
          intro z
          change a * F z.val = a * f i z
          rw [hFf z]
        · intro i j z hz
          change a * f i ⟨z, hz.1⟩ = g i j z *
            (a * f j ⟨((φ i).symm.trans (φ j)) z, (φ j).map_source hz.2⟩)
          rw [hf.2 i j z hz]
          exact mul_left_comm _ _ _ }

/-- Smooth anti-complex one-forms with actual frame-weighted pullback descent. -/
def complexFibreSmoothLineOneSubmodule :
    Submodule ℂ (ComplexFibreLineTargetFormFamily C σ hSmooth L) := by
  letI := complexRationalPointTopology C σ
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  refine
    { carrier := {form |
        (∀ i, ∃ F : ℂ → (ℂ →L[ℝ] ℂ),
          ContDiffOn ℝ ∞ F (φ i).target ∧
            ∀ z : {z : ℂ // z ∈ (φ i).target}, F z.val = form i z) ∧
        (∀ i z a v, form i z (a * v) = star a * form i z v) ∧
        (∀ i j z (hz : z ∈ ((φ i).symm.trans (φ j)).source),
          form i ⟨z, hz.1⟩ = g i j z •
            (form j ⟨((φ i).symm.trans (φ j)) z, (φ j).map_source hz.2⟩).comp
              (fderiv ℝ ((φ i).symm.trans (φ j)) z))}
      zero_mem' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          exact ⟨0, contDiffOn_const, fun _ => rfl⟩
        · intro i z a v
          simp
        · intro i j z hz
          ext1 v
          change (0 : ℂ) = g i j z * 0
          exact (mul_zero _).symm
      add_mem' := by
        intro form other hform hother
        rcases hform with ⟨hforms, hforma, hformc⟩
        rcases hother with ⟨hothers, hothera, hotherc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          rcases hforms i with ⟨F, hF, hFform⟩
          rcases hothers i with ⟨G, hG, hGother⟩
          refine ⟨F + G, hF.add hG, ?_⟩
          intro z
          change F z.val + G z.val = form i z + other i z
          rw [hFform z, hGother z]
        · intro i z a v
          change form i z (a * v) + other i z (a * v) =
            star a * (form i z v + other i z v)
          rw [hforma i z a v, hothera i z a v, mul_add]
        · intro i j z hz
          simpa only [Pi.add_apply, ContinuousLinearMap.add_comp, smul_add] using
            congrArg₂ (fun (A B : ℂ →L[ℝ] ℂ) => A + B)
              (hformc i j z hz) (hotherc i j z hz)
      smul_mem' := by
        intro a form hform
        rcases hform with ⟨hforms, hforma, hformc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          rcases hforms i with ⟨F, hF, hFform⟩
          refine ⟨a • F, hF.const_smul a, ?_⟩
          intro z
          change a • F z.val = a • form i z
          rw [hFform z]
        · intro i z b v
          change a * form i z (b * v) = star b * (a * form i z v)
          rw [hforma i z b v]
          exact mul_left_comm a (star b) (form i z v)
        · intro i j z hz
          change a • form i ⟨z, hz.1⟩ = _
          rw [hformc i j z hz]
          simp only [Pi.smul_apply, ContinuousLinearMap.smul_comp]
          exact smul_comm _ _ _ }

/-- A chosen representative belongs to the input section and is only required
to be smooth on its actual target. No linearity of this choice is assumed. -/
def complexFibreLineZeroRepresentative
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) : ℂ → ℂ :=
  Classical.choose (f.property.1 i)

/-- Exact smoothness and restriction specification of the chosen representative. -/
theorem complexFibreLineZeroRepresentative_spec
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    ContDiffOn ℝ ∞ (complexFibreLineZeroRepresentative C σ hSmooth L f i)
        (complexFibreLineFrameChart C σ hSmooth L i).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target},
        complexFibreLineZeroRepresentative C σ hSmooth L f i z.val = f.val i z := by
  letI := complexRationalPointTopology C σ
  exact Classical.choose_spec (f.property.1 i)

end ArithCoh.Archimedean
