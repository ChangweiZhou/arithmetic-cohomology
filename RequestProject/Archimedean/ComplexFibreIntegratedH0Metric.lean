module

public import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarSmoothRegularity
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicKernel

/-! The actual H0 metric uses the integrated pairing with both A and H.
The previously constructed smooth-kernel injection is surjective by the
published weak-to-smooth regularity theorem. Its metric comparison reuses
the original L2 embedding. The older M5HodgeMetric has no area-density A
argument and is not identified with this metric here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedH0MetricPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "OpenKer" => LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L ⊤)
local notation "GlobalKer" => LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)
local notation "Graph" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "Harm" => complexFibreIntegratedHarmonicKernel C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "M" => complexFibreSmoothKernelToIntegratedKernel C σ hSmooth L P A H
local notation "EnergyEquiv" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H
local notation "Embedding" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "FormEmbedding" => complexFibreSmoothFormToL2 C σ hSmooth L P H
local notation "Pairing" => complexFibreIntegratedLinePairing C σ hSmooth L P A H

/- Cache the inherited structures at their actual subtype carriers. In
particular, the codomain of M is written as a linear-map kernel upstream,
so resolving Inner directly from M otherwise normalizes the full graph. -/
local instance integratedH0MetricGraphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph

local instance integratedH0MetricHarmonicInnerProductSpace :
    InnerProductSpace ℂ (LinearMap.ker (D).toLinearMap) :=
  Submodule.innerProductSpace (LinearMap.ker (D).toLinearMap)

/-- Surjectivity of the existing smooth-kernel map follows from genuine
regularity of the original graph, with the zero smooth form as derivative. -/
theorem complexFibreSmoothKernelToIntegratedKernel_surjective :
    Function.Surjective M := by
  intro g
  obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_exists_smooth_input
    C σ hSmooth L P A H g.val 0 (by
      simpa only [map_zero] using g.property)
  let gs := complexFibreSmoothToIntegratedGraph C σ hSmooth L P A H s
  have hgs : gs = g.val := by
    apply complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H
    change Embedding ((EnergyEquiv).symm s) = J g.val
    exact hs
  have hd : FormEmbedding (complexFibreOpenLineDbar C σ hSmooth L ⊤ s) = 0 := by
    change D gs = 0
    rw [hgs]
    exact g.property
  have hs0 : complexFibreOpenLineDbar C σ hSmooth L ⊤ s = 0 := by
    apply complexFibreSmoothFormToL2_injective C σ hSmooth L P H
    simpa only [map_zero] using hd
  refine ⟨⟨s, hs0⟩, ?_⟩
  apply Subtype.ext
  exact hgs

/-- The underlying map is precisely the previously constructed smooth injection. -/
def complexFibreSmoothKernelEquivIntegratedHarmonic : OpenKer ≃ₗ[ℂ] Harm :=
  LinearEquiv.ofBijective M
    ⟨complexFibreSmoothKernelToIntegratedKernel_injective C σ hSmooth L P A H,
      complexFibreSmoothKernelToIntegratedKernel_surjective C σ hSmooth L P A H⟩

/-- Exact preservation of the original A H pairing, without introducing a new
pairing-isometry theorem for arbitrary sections. -/
theorem complexFibreSmoothKernelToIntegratedKernel_inner (f g : OpenKer) :
    ⟪(M f : Harm), (M g : Harm)⟫_ℂ = Pairing f.val g.val := by
  change ⟪(M f).val, (M g).val⟫_ℂ = Pairing f.val g.val
  rw [complexFibreIntegratedWeakGraph_inner C σ hSmooth L P A H]
  have hf : D (M f).val = 0 := (M f).property
  rw [hf, inner_zero_left, add_zero]
  change ⟪Embedding ((EnergyEquiv).symm f.val),
    Embedding ((EnergyEquiv).symm g.val)⟫_ℂ = Pairing f.val g.val
  rw [complexFibreLineL2Embedding_inner C σ hSmooth L P A H,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The existing global-to-top-open kernel map is also surjective. -/
theorem complexFibreGlobalKernelToOpenKernel_surjective :
    Function.Surjective (complexFibreGlobalKernelToOpenKernel C σ hSmooth L) := by
  intro s
  let f := complexFibreOpenLineZeroTopEquiv C σ hSmooth L s.val
  have hf : complexFibreGlobalLineDbar C σ hSmooth L f = 0 := by
    have he := congrArg (fun T => T s.val) (complexFibreOpenLineDbar_top C σ hSmooth L)
    change complexFibreOpenLineOneTopEquiv C σ hSmooth L
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ s.val) =
      complexFibreGlobalLineDbar C σ hSmooth L f at he
    rw [show complexFibreOpenLineDbar C σ hSmooth L ⊤ s.val = 0 from s.property] at he
    have hz : (complexFibreOpenLineOneTopEquiv C σ hSmooth L)
        (0 : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) =
        (0 : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :=
      map_zero (complexFibreOpenLineOneTopEquiv C σ hSmooth L).toLinearMap
    exact he.symm.trans hz
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  exact (complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm_apply_apply s.val

def complexFibreGlobalKernelEquivOpenKernel : GlobalKer ≃ₗ[ℂ] OpenKer :=
  LinearEquiv.ofBijective (complexFibreGlobalKernelToOpenKernel C σ hSmooth L)
    ⟨complexFibreGlobalKernelToOpenKernel_injective C σ hSmooth L,
      complexFibreGlobalKernelToOpenKernel_surjective C σ hSmooth L⟩

/-- The original degree-zero Dolbeault cohomology, with its integrated metric
choices retained in the type. This is not the old metric carrier lacking A. -/
def ComplexFibreIntegratedH0
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (_A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (_H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : Type :=
  (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0

local notation "H0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H

instance complexFibreIntegratedH0AddCommGroup : AddCommGroup H0 :=
  inferInstanceAs (AddCommGroup ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0))

instance complexFibreIntegratedH0Module : Module ℂ H0 :=
  inferInstanceAs (Module ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0))

/-- The existing H0 comparison followed by the existing global/open descent map. -/
def complexFibreIntegratedH0EquivSmoothKernel : H0 ≃ₗ[ℂ] OpenKer :=
  (complexFibreLineDolbeaultH0IsoKernel C σ hSmooth L).toLinearEquiv.trans
    (complexFibreGlobalKernelEquivOpenKernel C σ hSmooth L)

local notation "H0Smooth" => complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P A H

/-- Retain the already proved complex-linear comparison with intrinsic
holomorphic sheaf H0. The metric remains the explicit integrated H0 metric. -/
def complexFibreIntegratedH0EquivSheafH0 : H0 ≃ₗ[ℂ]
    (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ :=
  complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L

/-- Pull back the already proved integrated pairing along the genuine H0
representative map. No new positivity or metric-comparison premise occurs. -/
def complexFibreIntegratedH0Core : InnerProductSpace.Core ℂ H0 where
  inner u v := Pairing ((H0Smooth) u).val ((H0Smooth) v).val
  conj_inner_symm u v :=
    (complexFibreIntegratedLineInnerProductCore C σ hSmooth L P A H).conj_inner_symm _ _
  re_inner_nonneg u :=
    (complexFibreIntegratedLineInnerProductCore C σ hSmooth L P A H).re_inner_nonneg _
  add_left u v w := by
    simpa only [map_add, Submodule.coe_add] using
      (complexFibreIntegratedLineInnerProductCore C σ hSmooth L P A H).add_left
        ((H0Smooth) u).val ((H0Smooth) v).val ((H0Smooth) w).val
  smul_left u v c := by
    simpa only [map_smul, Submodule.coe_smul] using
      (complexFibreIntegratedLineInnerProductCore C σ hSmooth L P A H).smul_left
        ((H0Smooth) u).val ((H0Smooth) v).val c
  definite u hu := by
    have hs : ((H0Smooth) u).val = 0 :=
      (complexFibreIntegratedLineInnerProductCore C σ hSmooth L P A H).definite _ hu
    apply (H0Smooth).injective
    apply Subtype.ext
    simpa only [map_zero, Submodule.coe_zero] using hs

instance complexFibreIntegratedH0NormedAddCommGroup : NormedAddCommGroup H0 :=
  (complexFibreIntegratedH0Core C σ hSmooth L P A H).toNormedAddCommGroup

instance complexFibreIntegratedH0InnerProductSpace : InnerProductSpace ℂ H0 :=
  InnerProductSpace.ofCore { complexFibreIntegratedH0Core C σ hSmooth L P A H with }

theorem complexFibreIntegratedH0_inner (u v : H0) :
    ⟪u, v⟫_ℂ = Pairing ((H0Smooth) u).val ((H0Smooth) v).val := rfl

theorem complexFibreIntegratedH0_norm_sq (u : H0) :
    ‖u‖ ^ 2 = complexFibreIntegratedScalarEnergy C σ hSmooth L P A H
      ((H0Smooth) u).val := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreIntegratedH0_inner,
    complexFibreIntegratedLinePairing_self]
  rfl

def complexFibreIntegratedH0LinearEquivHarmonic : H0 ≃ₗ[ℂ] Harm :=
  (H0Smooth).trans (complexFibreSmoothKernelEquivIntegratedHarmonic C σ hSmooth L P A H)

/-- Full H0/harmonic isometry for the genuine integrated A H metric. -/
def complexFibreIntegratedH0IsometryHarmonic : H0 ≃ₗᵢ[ℂ] Harm where
  toLinearEquiv := complexFibreIntegratedH0LinearEquivHarmonic C σ hSmooth L P A H
  norm_map' u := by
    let e := complexFibreIntegratedH0LinearEquivHarmonic C σ hSmooth L P A H
    have hs : ‖e u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        complexFibreIntegratedH0_inner]
      change (⟪(M ((H0Smooth) u) : Harm), (M ((H0Smooth) u) : Harm)⟫_ℂ).re = _
      rw [complexFibreSmoothKernelToIntegratedKernel_inner C σ hSmooth L P A H
        ((H0Smooth) u) ((H0Smooth) u)]
      rfl
    change ‖e u‖ = ‖u‖
    nlinarith [norm_nonneg (e u), norm_nonneg u]

/-- The completed input is exactly the old isometric embedding of the actual
smooth representative of the cohomology class. -/
theorem complexFibreIntegratedH0IsometryHarmonic_input (u : H0) :
    J (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H u).val =
      Embedding ((EnergyEquiv).symm ((H0Smooth) u).val) := rfl

theorem complexFibreIntegratedH0IsometryHarmonic_inner (u v : H0) :
    ⟪complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H u,
      complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H v⟫_ℂ =
      Pairing ((H0Smooth) u).val ((H0Smooth) v).val := by
  change ⟪(M ((H0Smooth) u) : Harm), (M ((H0Smooth) v) : Harm)⟫_ℂ = _
  exact complexFibreSmoothKernelToIntegratedKernel_inner C σ hSmooth L P A H
    ((H0Smooth) u) ((H0Smooth) v)

theorem complexFibreIntegratedH0IsometryHarmonic_injective :
    Function.Injective (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H) :=
  (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H).injective

/-- The same actual H0 metric also identifies isometrically with the genuine
resolvent eigenspace at one. -/
def complexFibreIntegratedH0IsometryResolventOne : H0 ≃ₗᵢ[ℂ]
    complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H (1 : ℂ) :=
  (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H).trans
    (complexFibreIntegratedHarmonicKernelEquivResolventOne C σ hSmooth L P A H)

end ArithCoh.Archimedean
