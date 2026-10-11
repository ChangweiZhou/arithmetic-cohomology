module

public import RequestProject.Archimedean.ComplexFibreDolbeaultFiniteH1
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOneMetric

/-! The original Dolbeault and intrinsic holomorphic-sheaf H1 carry the metric
of the actual weak L2 quotient. The established smooth/weak and Dolbeault/sheaf
comparisons supply all maps and bijectivity. The harmonic inner product induces
precisely that quotient norm by the proved quotient/harmonic isometry.
The choices P, A and H remain in the metric carriers. In particular this does
not identify the degree-zero metric with the older M5 pairing lacking A. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedH1MetricPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "Q" => ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H

local notation "Graph" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H

/- Cache the inherited structures at the actual graph and kernel carriers,
so inner-product synthesis does not normalize the full adjoint construction. -/
local instance integratedH1MetricGraphModule : Module ℂ Graph :=
  Submodule.module Graph

local instance integratedH1MetricHarmonicModule :
    Module ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.module (LinearMap.ker (Dstar).toLinearMap)

local instance integratedH1MetricHarmonicSMul : SMul ℂ Harm :=
  (integratedH1MetricHarmonicModule C σ hSmooth L P A H).toSMul

local instance integratedH1MetricGraphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph

local instance integratedH1MetricHarmonicInnerProductSpace :
    InnerProductSpace ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.innerProductSpace (LinearMap.ker (Dstar).toLinearMap)

def integratedH1MetricHarmonicCore : InnerProductSpace.Core ℂ Harm :=
  InnerProductSpace.toCore (𝕜 := ℂ) (E := Harm)
    (c := integratedH1MetricHarmonicInnerProductSpace C σ hSmooth L P A H)

local notation "HarmCore" => integratedH1MetricHarmonicCore C σ hSmooth L P A H

/-- Original degree-one Dolbeault homology with the integrated metric choices
retained in its type, so distinct choices do not compete for norm instances. -/
def ComplexFibreIntegratedH1
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (_A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (_H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : Type :=
  (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1

local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H

instance complexFibreIntegratedH1AddCommGroup : AddCommGroup H1 :=
  inferInstanceAs (AddCommGroup ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1))

instance complexFibreIntegratedH1Module : Module ℂ H1 :=
  inferInstanceAs (Module ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1))

/-- This is exactly the published comparison with the genuine weak quotient. -/
def complexFibreIntegratedH1EquivWeak : H1 ≃ₗ[ℂ] Q :=
  complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H

local notation "eW" => complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H

/-- Harmonic representatives use the existing smooth/weak comparison followed
by the existing weak-quotient/harmonic comparison. -/
def complexFibreIntegratedH1LinearEquivHarmonic : H1 ≃ₗ[ℂ] Harm :=
  (eW).trans (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H)

local notation "eH" => complexFibreIntegratedH1LinearEquivHarmonic C σ hSmooth L P A H

/-- The harmonic inner product on original Dolbeault H1. Its norm is proved
below to equal the original weak quotient norm. -/
def complexFibreIntegratedH1Core : InnerProductSpace.Core ℂ H1 where
  inner u v := ⟪eH u, eH v⟫_ℂ
  conj_inner_symm u v :=
    (HarmCore).conj_inner_symm _ _
  re_inner_nonneg u :=
    (HarmCore).re_inner_nonneg _
  add_left u v w := by
    simpa only [map_add] using
      (HarmCore).add_left (eH u) (eH v) (eH w)
  smul_left u v c := by
    simpa only [map_smul] using
      (HarmCore).smul_left (eH u) (eH v) c
  definite u hu := by
    have he : eH u = 0 :=
      (HarmCore).definite _ hu
    exact (eH).injective (he.trans (eH).map_zero.symm)

instance complexFibreIntegratedH1NormedAddCommGroup : NormedAddCommGroup H1 :=
  (complexFibreIntegratedH1Core C σ hSmooth L P A H).toNormedAddCommGroup

instance complexFibreIntegratedH1InnerProductSpace : InnerProductSpace ℂ H1 :=
  InnerProductSpace.ofCore { complexFibreIntegratedH1Core C σ hSmooth L P A H with }

theorem complexFibreIntegratedH1_inner (u v : H1) :
    ⟪u, v⟫_ℂ = ⟪eH u, eH v⟫_ℂ := rfl

/-- Full harmonic isometry for original Dolbeault H1. -/
def complexFibreIntegratedH1IsometryHarmonic : H1 ≃ₗᵢ[ℂ] Harm where
  toLinearEquiv := eH
  norm_map' u := by
    have hs : ‖eH u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        complexFibreIntegratedH1_inner]
    nlinarith [norm_nonneg (eH u), norm_nonneg u]

/-- The new H1 norm is exactly the standard norm of the actual weak quotient,
whose equality with the harmonic norm was proved independently. -/
theorem complexFibreIntegratedH1_norm_eq_weak (u : H1) :
    ‖u‖ = ‖eW u‖ := by
  calc
    ‖u‖ = ‖eH u‖ :=
      ((complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H).norm_map u).symm
    _ = ‖eW u‖ :=
      complexFibreIntegratedWeakL2H1EquivHarmonicOne_norm C σ hSmooth L P A H (eW u)

/-- The original Dolbeault-to-weak map, now with its proved metric relation. -/
def complexFibreIntegratedH1IsometryWeak : H1 ≃ₗᵢ[ℂ] Q :=
  { eW with
    norm_map' := fun u => (complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A H u).symm }

@[simp] theorem complexFibreIntegratedH1IsometryWeak_toLinearEquiv :
    (complexFibreIntegratedH1IsometryWeak C σ hSmooth L P A H).toLinearEquiv =
      complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H := rfl

instance complexFibreIntegratedH1FiniteDimensional : FiniteDimensional ℂ H1 :=
  complexFibreLineDolbeaultH1_finiteDimensional C σ hSmooth L P A H

/-- The degree used by the actual top exterior power agrees with the harmonic degree. -/
theorem complexFibreIntegratedH1_finrank_eq_harmonic :
    Module.finrank ℂ H1 = Module.finrank ℂ Harm := (eH).finrank_eq

/-- Retain the genuine intrinsic sheaf cohomology, with its independently
constructed scalar action, and record the metric choices in the carrier. -/
def ComplexFibreIntegratedSheafH1
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (_A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (_H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (_hL : LocallyRankOne L) : Type :=
  (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤

variable (hL : LocallyRankOne L)

local notation "SheafH1" => ComplexFibreIntegratedSheafH1 C σ hSmooth L P A H hL

instance complexFibreIntegratedSheafH1AddCommGroup : AddCommGroup SheafH1 :=
  inferInstanceAs
    (AddCommGroup ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤))

instance complexFibreIntegratedSheafH1Module : Module ℂ SheafH1 :=
  inferInstanceAs (Module ℂ ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤))

/-- This is the already proved Dolbeault/sheaf equivalence, on the metric carriers. -/
def complexFibreIntegratedH1EquivSheafH1 : H1 ≃ₗ[ℂ] SheafH1 :=
  complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL

local notation "eS" => complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL
local notation "H1Core" => complexFibreIntegratedH1Core C σ hSmooth L P A H

/-- The sheaf H1 metric is inherited along the actual Dolbeault comparison. -/
def complexFibreIntegratedSheafH1Core : InnerProductSpace.Core ℂ SheafH1 where
  inner u v := ⟪(eS).symm u, (eS).symm v⟫_ℂ
  conj_inner_symm u v :=
    (H1Core).conj_inner_symm _ _
  re_inner_nonneg u :=
    (H1Core).re_inner_nonneg _
  add_left u v w := by
    simpa only [map_add] using
      (H1Core).add_left
        ((eS).symm u) ((eS).symm v) ((eS).symm w)
  smul_left u v c := by
    simpa only [map_smul] using
      (H1Core).smul_left
        ((eS).symm u) ((eS).symm v) c
  definite u hu := by
    have he : (eS).symm u = 0 :=
      (H1Core).definite _ hu
    exact (eS).symm.injective (he.trans (eS).symm.map_zero.symm)

instance complexFibreIntegratedSheafH1NormedAddCommGroup : NormedAddCommGroup SheafH1 :=
  (complexFibreIntegratedSheafH1Core C σ hSmooth L P A H hL).toNormedAddCommGroup

instance complexFibreIntegratedSheafH1InnerProductSpace : InnerProductSpace ℂ SheafH1 :=
  InnerProductSpace.ofCore { complexFibreIntegratedSheafH1Core C σ hSmooth L P A H hL with }

theorem complexFibreIntegratedSheafH1_inner (u v : SheafH1) :
    ⟪u, v⟫_ℂ = ⟪(eS).symm u, (eS).symm v⟫_ℂ := rfl

/-- The actual Dolbeault/sheaf map preserves the inherited metric. -/
def complexFibreIntegratedH1IsometrySheafH1 : H1 ≃ₗᵢ[ℂ] SheafH1 where
  toLinearEquiv := eS
  norm_map' u := by
    have hs : ‖eS u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        complexFibreIntegratedSheafH1_inner, (eS).symm_apply_apply]
    nlinarith [norm_nonneg (eS u), norm_nonneg u]

/-- Intrinsic sheaf H1 with its actual inherited L2 metric is isometric to
the established adjoint-kernel harmonic model. -/
def complexFibreIntegratedSheafH1IsometryHarmonic : SheafH1 ≃ₗᵢ[ℂ] Harm :=
  (complexFibreIntegratedH1IsometrySheafH1 C σ hSmooth L P A H hL).symm.trans
    (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H)

/-- Forgetting metrics recovers the published sheaf/harmonic comparison. -/
@[simp] theorem complexFibreIntegratedSheafH1IsometryHarmonic_toLinearEquiv :
    (complexFibreIntegratedSheafH1IsometryHarmonic C σ hSmooth L P A H hL).toLinearEquiv =
      complexFibreHolomorphicSheafH1HarmonicEquiv C σ hSmooth L P A H hL := rfl

theorem complexFibreIntegratedSheafH1_norm_eq_weak (u : SheafH1) :
    ‖u‖ = ‖eW ((eS).symm u)‖ := by
  calc
    ‖u‖ = ‖(eS).symm u‖ :=
      ((complexFibreIntegratedH1IsometrySheafH1 C σ hSmooth L P A H hL).symm.norm_map u).symm
    _ = ‖eW ((eS).symm u)‖ :=
      complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A H ((eS).symm u)

instance complexFibreIntegratedSheafH1FiniteDimensional : FiniteDimensional ℂ SheafH1 :=
  complexFibreHolomorphicLineSheafH1_finiteDimensional C σ hSmooth L P A H hL

end ArithCoh.Archimedean
