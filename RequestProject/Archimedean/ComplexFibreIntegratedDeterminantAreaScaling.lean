module

public import RequestProject.Archimedean.ComplexFibreIntegratedCohomologyDeterminant
public import RequestProject.Archimedean.ComplexFibreIntegratedH0AreaScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedH1AreaScaling
public import RequestProject.FiniteHermitian.DeterminantHomothety

/-! Canonical constant-area transport on the actual cohomology determinant.

Both degreewise maps preserve the original Dolbeault classes. Their existing
exterior/tensor/dual determinant map therefore acts on det H0 tensor (det H1)
dual. The actual H0 homothety and actual H1 isometry give its L2 norm factor.
No cohomology metric compatibility, basis, or determinant isometry is supplied.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean

/- Keep the degree equalities explicit: geometric finranks should not be
identified by unfolding the concrete cohomology and metric constructions. -/
def areaDetLineDegreeEquiv {n m n' m' : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hn : n = n') (hm : m = m') :
    DetLine n m V W ≃ₗ[ℂ] DetLine n' m' V W := by
  subst n'
  subst m'
  exact LinearEquiv.refl ℂ _

def areaDetLineMapOfDegrees {n m n' m' : ℕ} {V0 V1 W0 W1 : Type*}
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1]
    (hn : n = n') (hm : m = m') (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1) :
    DetLine n m V0 V1 ≃ₗ[ℂ] DetLine n' m' W0 W1 :=
  (detLineMap e0 e1).trans (areaDetLineDegreeEquiv hn hm)

private theorem areaDetLineMapOfDegrees_norm
    {n m n' m' : ℕ} {V0 V1 W0 W1 : Type*}
    [NormedAddCommGroup V0] [InnerProductSpace ℂ V0]
    [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
    [NormedAddCommGroup W0] [InnerProductSpace ℂ W0]
    [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]
    (hn : n = n') (hm : m = m')
    (b : OrthonormalBasis (Fin n) ℂ V0) (d : OrthonormalBasis (Fin m) ℂ V1)
    (b' : OrthonormalBasis (Fin n') ℂ W0) (d' : OrthonormalBasis (Fin m') ℂ W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (u0 : V0 ≃ₗᵢ[ℂ] W0) (u1 : V1 ≃ₗᵢ[ℂ] W1)
    (a : ℂ) (h : ∀ x, e0 x = a • u0 x) (t : DetLine n m V0 V1) :
    detLineNorm b' d' (areaDetLineMapOfDegrees hn hm e0 u1.toLinearEquiv t) =
      ‖a‖ ^ n * detLineNorm b d t := by
  subst n'
  subst m'
  simpa only [areaDetLineMapOfDegrees, areaDetLineDegreeEquiv,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply] using
    (detLineNorm_detLineMap_homothety b d b' d' e0 u0 u1 a h t)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDeterminantAreaScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "Ac" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "DetA" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "DetAc" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P Ac H
local notation "n0" => Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H)
local notation "N0" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "Nc" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P Ac H

theorem integratedAreaH0_finrank_eq :
    n0 = Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P Ac H) :=
  (complexFibreIntegratedH0AreaScaleEquiv C σ hSmooth L P A H c hc).finrank_eq

theorem integratedAreaH1_finrank_eq :
    Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H) =
      Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P Ac H) :=
  (complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A Ac H).finrank_eq

/-- The canonical class-preserving exterior/dual map, with the proved degree
identifications carried explicitly instead of reducing geometric finranks. -/
def complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv : DetA ≃ₗ[ℂ] DetAc :=
  areaDetLineMapOfDegrees
    (integratedAreaH0_finrank_eq C σ hSmooth L P A H c hc)
    (integratedAreaH1_finrank_eq C σ hSmooth L P A H c hc)
    (complexFibreIntegratedH0AreaScaleEquiv C σ hSmooth L P A H c hc)
    (complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A Ac H)

local notation "e" => complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv
  C σ hSmooth L P A H c hc

/-- The canonical L2 determinant norm has the exact factor (sqrt c)^h0.
The contravariant degree-one factor contributes one by its proved isometry. -/
theorem complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv_norm (t : DetA) :
    Nc (e t) = (Real.sqrt c) ^ n0 * N0 t := by
  have h := areaDetLineMapOfDegrees_norm
    (integratedAreaH0_finrank_eq C σ hSmooth L P A H c hc)
    (integratedAreaH1_finrank_eq C σ hSmooth L P A H c hc)
    (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A H)
    (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A H)
    (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P Ac H)
    (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P Ac H)
    (complexFibreIntegratedH0AreaScaleEquiv C σ hSmooth L P A H c hc)
    (complexFibreIntegratedH0AreaScaleUnitary C σ hSmooth L P A H c hc)
    (complexFibreIntegratedH1AreaIsometry C σ hSmooth L P A Ac H)
    (Real.sqrt c : ℂ)
    (complexFibreIntegratedH0AreaScaleEquiv_eq_sqrt_smul C σ hSmooth L P A H c hc) t
  simpa only [complexFibreIntegratedCohomologyDeterminantNorm,
    complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv,
    complexFibreIntegratedH1AreaIsometry_toLinearEquiv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c)] using h

theorem complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv_norm_ratio
    {t : DetA} (ht : t ≠ 0) :
    Nc (e t) / N0 t = (Real.sqrt c) ^ n0 := by
  have hn : N0 t ≠ 0 := fun hz => ht
    ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero C σ hSmooth L P A H t).mp hz)
  rw [complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv_norm,
    mul_div_cancel_right₀ _ hn]

end ArithCoh.Archimedean
