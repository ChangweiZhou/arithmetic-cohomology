module

public import RequestProject.Archimedean.ComplexFibreGlobalLineDbar
public import RequestProject.Archimedean.ChartDbarKernel

/-!
# The kernel of the actual line-valued Dolbeault map

For the smooth line coefficients on the actual frame-subordinate chart cover,
vanishing of the constructed global differential is equivalent to complex
analyticity of every local coefficient. The proof uses the explicit local
derivative and the Cauchy--Riemann theorem. It does not assume holomorphicity
from the outset or impose an independent derivative descent law.

The characterization is independent of the ambient representatives. An
intrinsic analytic coefficient condition gives a submodule literally equal
to the kernel of the actual differential. This is an identification of
degree-zero spaces only; no sheaf-cohomology comparison is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- The global map is zero precisely when all its literal local forms vanish
on the actual chart targets. -/
theorem complexFibreGlobalLineDbar_eq_zero_iff_localDbarForm
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L) :
    letI := complexRationalPointTopology C σ
    complexFibreGlobalLineDbar C σ hSmooth L f = 0 ↔
      ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
        localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z = 0 := by
  letI := complexRationalPointTopology C σ
  constructor
  · intro h i z hz
    calc
      localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z =
          (complexFibreGlobalLineDbar C σ hSmooth L f).val i ⟨z, hz⟩ :=
        (complexFibreGlobalLineDbar_apply C σ hSmooth L f i z hz).symm
      _ = 0 := by rw [h]; rfl
  · intro h
    apply Subtype.ext
    funext i z
    exact h i z.val z.property

/-- The actual global dbar kernel consists exactly of coefficients that are
complex differentiable on every open chart target. -/
theorem complexFibreGlobalLineDbar_eq_zero_iff_differentiableOn
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L) :
    letI := complexRationalPointTopology C σ
    complexFibreGlobalLineDbar C σ hSmooth L f = 0 ↔
      ∀ i, DifferentiableOn ℂ (complexFibreLineZeroRepresentative C σ hSmooth L f i)
        (complexFibreLineFrameChart C σ hSmooth L i).target := by
  letI := complexRationalPointTopology C σ
  rw [complexFibreGlobalLineDbar_eq_zero_iff_localDbarForm]
  exact forall_congr' fun i => localDbarForm_eq_zero_on_iff_differentiableOn
    (complexFibreLineFrameChart C σ hSmooth L i).open_target
    ((complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).1.differentiableOn
      (by simp))

/-- Holomorphicity follows from the zero actual derivative, using smoothness
already belonging to the input section and the open chart targets. -/
theorem complexFibreGlobalLineDbar_eq_zero_iff_analyticOnNhd
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L) :
    letI := complexRationalPointTopology C σ
    complexFibreGlobalLineDbar C σ hSmooth L f = 0 ↔
      ∀ i, AnalyticOnNhd ℂ (complexFibreLineZeroRepresentative C σ hSmooth L f i)
        (complexFibreLineFrameChart C σ hSmooth L i).target := by
  letI := complexRationalPointTopology C σ
  rw [complexFibreGlobalLineDbar_eq_zero_iff_differentiableOn]
  exact forall_congr' fun i =>
    (Complex.analyticOnNhd_iff_differentiableOn
      (complexFibreLineFrameChart C σ hSmooth L i).open_target).symm

/-- Any ambient representatives of the same actual target coefficients give
the same holomorphic-kernel criterion. No extra smoothness assumption on these
representatives is needed, since equality is on an open target. -/
theorem complexFibreGlobalLineDbar_eq_zero_iff_analyticOnNhd_of_representatives
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (F : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ) :
    letI := complexRationalPointTopology C σ
    (∀ i (z : {z : ℂ // z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target}),
      F i z.val = f.val i z) →
    (complexFibreGlobalLineDbar C σ hSmooth L f = 0 ↔
      ∀ i, AnalyticOnNhd ℂ (F i) (complexFibreLineFrameChart C σ hSmooth L i).target) := by
  letI := complexRationalPointTopology C σ
  intro hF
  rw [complexFibreGlobalLineDbar_eq_zero_iff_analyticOnNhd]
  apply forall_congr'
  intro i
  apply analyticOnNhd_congr (complexFibreLineFrameChart C σ hSmooth L i).open_target
  intro z hz
  exact ((complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2 ⟨z, hz⟩).trans
    (hF i ⟨z, hz⟩).symm

/-- Intrinsic holomorphicity of the actual target-valued coefficient family:
every chart coefficient has an analytic representative on that chart target. -/
def ComplexFibreLineZeroHolomorphic
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L) : Prop := by
  letI := complexRationalPointTopology C σ
  exact ∀ i, ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F (complexFibreLineFrameChart C σ hSmooth L i).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target},
        F z.val = f.val i z

/-- The representative-free analytic coefficient condition is precisely the
kernel condition for the constructed global line-valued differential. -/
theorem complexFibreGlobalLineDbar_eq_zero_iff_holomorphic
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L) :
    complexFibreGlobalLineDbar C σ hSmooth L f = 0 ↔
      ComplexFibreLineZeroHolomorphic C σ hSmooth L f := by
  letI := complexRationalPointTopology C σ
  rw [complexFibreGlobalLineDbar_eq_zero_iff_analyticOnNhd]
  constructor
  · intro h i
    exact ⟨complexFibreLineZeroRepresentative C σ hSmooth L f i, h i,
      (complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2⟩
  · intro h i
    rcases h i with ⟨F, hFa, hFf⟩
    apply AnalyticOnNhd.congr (complexFibreLineFrameChart C σ hSmooth L i).open_target hFa
    intro z hz
    exact (hFf ⟨z, hz⟩).trans
      ((complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2 ⟨z, hz⟩).symm

/-- The subspace whose carrier is actual holomorphic target coefficients. Its
closure under the vector-space operations follows from the proved criterion. -/
def complexFibreHolomorphicLineZeroSubmodule :
    Submodule ℂ (complexFibreSmoothLineZeroSubmodule C σ hSmooth L) where
  carrier := {f | ComplexFibreLineZeroHolomorphic C σ hSmooth L f}
  zero_mem' := (complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L 0).mp
    (map_zero _)
  add_mem' := by
    intro f g hf hg
    apply (complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L (f + g)).mp
    exact (LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)).add_mem
      ((complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L f).mpr hf)
      ((complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L g).mpr hg)
  smul_mem' := by
    intro a f hf
    apply (complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L (a • f)).mp
    exact (LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)).smul_mem a
      ((complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L f).mpr hf)

/-- Literal equality between the intrinsic analytic coefficient subspace and
the kernel of the actual line-valued dbar map. -/
theorem complexFibreHolomorphicLineZeroSubmodule_eq_ker :
    complexFibreHolomorphicLineZeroSubmodule C σ hSmooth L =
      LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L) := by
  ext f
  exact (complexFibreGlobalLineDbar_eq_zero_iff_holomorphic C σ hSmooth L f).symm

end ArithCoh.Archimedean
