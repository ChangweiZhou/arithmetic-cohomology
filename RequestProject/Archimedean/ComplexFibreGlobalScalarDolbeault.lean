module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeault

/-!
# A global scalar Dolbeault map into coherent smooth chart sections

The source is the complex submodule of genuinely global real smooth scalar
functions for the existing complex-fibre topology and actual chart selection.
The target is a complex submodule of dependent families defined only on the
actual chart targets. Its members are smooth, anti-complex-linear one-forms
whose overlap equality is literal pullback by the actual transition derivative.

Smoothness means existence of an ambient representative smooth on the chart
target and equal there to the dependent family. Such representatives occur only
in a proposition; their off-target values are not part of the section data.
The Dolbeault constructor supplies the literal local forms as representatives
and proves every target condition from global scalar smoothness.

This is an algebraic complex-linear map between explicit section spaces. No
topology on these spaces, continuous global operator, intrinsic cotangent
bundle, line-bundle-valued differential, current complex, or determinant is
constructed here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Real-smooth global scalar functions form a complex submodule. The topology
and charted space are exactly the existing ones, without a manifold premise. -/
def complexFibreSmoothScalarSubmodule
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Submodule ℂ (ComplexRationalPoint C σ → ℂ) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  refine
    { carrier := {f | ContMDiff (modelWithCornersSelf ℝ ℂ)
        (modelWithCornersSelf ℝ ℂ) ∞ f}
      zero_mem' := by
        intro p
        refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
          (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨continuousAt_const, ?_⟩
        change ContDiffWithinAt ℝ ∞ (fun _ : ℂ => (0 : ℂ))
          (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p)
        exact contDiffWithinAt_const
      add_mem' := by
        intro f g hf hg p
        have hf' := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
          (I' := modelWithCornersSelf ℝ ℂ)).mp (hf p)
        have hg' := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
          (I' := modelWithCornersSelf ℝ ℂ)).mp (hg p)
        refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
          (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hf'.1.add hg'.1, ?_⟩
        have hF : ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f p)
            (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p) := hf'.2
        have hG : ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth g p)
            (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p) := hg'.2
        change ContDiffWithinAt ℝ ∞
          (complexFibreScalarInChart C σ hSmooth f p + complexFibreScalarInChart C σ hSmooth g p)
          (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p)
        exact hF.add hG
      smul_mem' := by
        intro a f hf p
        have hf' := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
          (I' := modelWithCornersSelf ℝ ℂ)).mp (hf p)
        refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
          (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hf'.1.const_smul a, ?_⟩
        have hF : ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f p)
            (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p) := hf'.2
        change ContDiffWithinAt ℝ ∞ (a • complexFibreScalarInChart C σ hSmooth f p)
          (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p)
        exact hF.const_smul a }

/-- The ambient section data have values only on actual chart targets. -/
abbrev ComplexFibreChartTargetFormFamily
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ p : ComplexRationalPoint C σ,
    {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target} → (ℂ →L[ℝ] ℂ)

/-- Coherent smooth `(0,1)` chart sections. Smooth representatives are witnesses
in a proposition, anti-linearity is required for every complex tangent scalar,
and coherence uses the derivative of the actual transition on its full source. -/
def complexFibreCoherentSmooth01Submodule
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Submodule ℂ (ComplexFibreChartTargetFormFamily C σ hSmooth) := by
  letI := complexRationalPointTopology C σ
  let φ := complexFibreGlobalChartAt C σ hSmooth
  refine
    { carrier := {form |
        (∀ p, ∃ F : ℂ → (ℂ →L[ℝ] ℂ),
          ContDiffOn ℝ ∞ F (φ p).target ∧
            ∀ z : {z : ℂ // z ∈ (φ p).target}, F z.val = form p z) ∧
        (∀ p z a v, form p z (a * v) = star a * form p z v) ∧
        (∀ p q z (hz : z ∈ ((φ p).symm.trans (φ q)).source),
          form p ⟨z, hz.1⟩ =
            (form q ⟨((φ p).symm.trans (φ q)) z, (φ q).map_source hz.2⟩).comp
              (fderiv ℝ ((φ p).symm.trans (φ q)) z))}
      zero_mem' := by
        refine ⟨?_, ?_, ?_⟩
        · intro p
          exact ⟨0, contDiffOn_const, fun _ => rfl⟩
        · intro p z a v
          simp
        · intro p q z hz
          simp
      add_mem' := by
        intro form other hform hother
        rcases hform with ⟨hforms, hforma, hformc⟩
        rcases hother with ⟨hothers, hothera, hotherc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro p
          rcases hforms p with ⟨F, hF, hFform⟩
          rcases hothers p with ⟨G, hG, hGother⟩
          refine ⟨F + G, hF.add hG, ?_⟩
          intro z
          change F z.val + G z.val = form p z + other p z
          rw [hFform z, hGother z]
        · intro p z a v
          change form p z (a * v) + other p z (a * v) = star a * (form p z v + other p z v)
          rw [hforma p z a v, hothera p z a v, mul_add]
        · intro p q z hz
          simpa only [Pi.add_apply, ContinuousLinearMap.add_comp] using
            congrArg₂ (fun (A B : ℂ →L[ℝ] ℂ) => A + B) (hformc p q z hz) (hotherc p q z hz)
      smul_mem' := by
        intro a form hform
        rcases hform with ⟨hforms, hforma, hformc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro p
          rcases hforms p with ⟨F, hF, hFform⟩
          refine ⟨a • F, hF.const_smul a, ?_⟩
          intro z
          change a • F z.val = a • form p z
          rw [hFform z]
        · intro p z b v
          change a * form p z (b * v) = star b * (a * form p z v)
          rw [hforma p z b v]
          exact mul_left_comm a (star b) (form p z v)
        · intro p q z hz
          simpa only [Pi.smul_apply, ContinuousLinearMap.smul_comp] using
            congrArg (fun A : ℂ →L[ℝ] ℂ => a • A) (hformc p q z hz) }

/-- The genuine scalar Dolbeault operator as a complex-linear map from global
real-smooth scalar functions to coherent smooth target-restricted chart forms.
The constructor proves smoothness, anti-linearity, and actual pullback coherence. -/
def complexFibreGlobalScalarDbar
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreSmoothScalarSubmodule C σ hSmooth) →ₗ[ℂ]
      (complexFibreCoherentSmooth01Submodule C σ hSmooth) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  refine
    { toFun := fun f => by
        refine ⟨fun p z => complexFibreScalarDbarForm C σ hSmooth f.val p z.val, ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · intro p
          exact ⟨complexFibreScalarDbarForm C σ hSmooth f.val p,
            complexFibreScalarDbarForm_contDiffOn C σ hSmooth f.val p f.property,
            fun _ => rfl⟩
        · intro p z a v
          change localDbar (complexFibreScalarInChart C σ hSmooth f.val p) z.val * star (a * v) =
            star a * (localDbar (complexFibreScalarInChart C σ hSmooth f.val p) z.val * star v)
          rw [star_mul']
          exact mul_left_comm _ _ _
        · intro p q z hz
          exact complexFibreScalarDbarForm_smooth_overlap C σ hSmooth f.val p q z f.property hz
      map_add' := by
        intro f g
        apply Subtype.ext
        funext p z
        exact complexFibreScalarDbarForm_add C σ hSmooth f.val g.val p z.val
          f.property g.property z.property
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext p z
        exact complexFibreScalarDbarForm_const_smul C σ hSmooth a f.val p z.val
          f.property z.property }

/-- Evaluation of the bundled global map is the literal previously constructed
form of the scalar representative, at each point of each actual chart target. -/
theorem complexFibreGlobalScalarDbar_apply
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target,
      (complexFibreGlobalScalarDbar C σ hSmooth f).val p ⟨z, hz⟩ =
        complexFibreScalarDbarForm C σ hSmooth f.val p z := by
  letI := complexRationalPointTopology C σ
  intro hz
  rfl

end ArithCoh.Archimedean

