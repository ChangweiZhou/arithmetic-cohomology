module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealSubmodule
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealPair
public import Mathlib.Analysis.InnerProductSpace.Continuous

set_option autoImplicit false

/-!
# Single-valuedness of the ACTUAL original geometric exterior DtN relation

This proves the missing geometric operator uniqueness WITHOUT inserting a
maximum-principle hypothesis or assuming pointwise vanishing of the local
gradient from a zero global energy integral.

The decisive argument uses only facts already proved about the ORIGINAL
punctured compact complex fibre:

1. The genuine geometric boundary/normal relation is REAL linear, even
   when different smooth representatives have different inner radii.
2. Its pairing is nonnegative by the ORIGINAL compact exterior Green
   energy identity.
3. Its boundary-value domain is dense in the ORIGINAL closed real-valued
   Haar-L² boundary space, proved from true harmonic exterior
   realizations and original Fourier boundary tests.
4. Its normal values are themselves in that real Haar-L² subspace.

If (0,n) were a nonzero vertical relation element, adding arbitrary
real multiples of it to every relation pair would force
Re⟨v,n⟩=0 for every boundary value v in the domain. Density and
continuity then force Re⟨n,n⟩=‖n‖²=0 and hence n=0.

This is the standard positivity+dense-domain vertical-kernel argument,
now instantiated for the ACTUAL geometric exterior DtN relation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricExteriorDtNUniqueTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- A zero boundary value cannot carry a nonzero ORIGINAL geometric
exterior normal. Its proof uses the REAL-linear original relation,
its original Green positivity, and DENSITY of its real Haar boundary
domain. It does not assume a global exterior harmonic uniqueness
theorem or injectivity of an abstract Fourier operator. -/
theorem complexFibreActualExteriorRealDtNRelation_vertical_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : H)
    (hn : ((0 : H), n) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj) :
    n = 0 := by
  let S := complexFibreActualExteriorRealDtNSubmodule
    C σ hSmooth P A j b hBj
  have hnReal : n ∈ realBoundarySubspace :=
    (complexFibreActualExteriorRealDtNRelation_components_real
      C σ hSmooth P A j b hBj (0, n) hn).2
  have hOrth :
      ∀ v : H,
        (∃ m : H, (v, m) ∈
          complexFibreActualExteriorRealDtNRelation
            C σ hSmooth P A j b hBj) →
        (inner ℂ v n).re = 0 := by
    intro v hv
    obtain ⟨m, hm⟩ := hv
    have hPair (t : ℝ) :
        (v, m + t • n) ∈
          complexFibreActualExteriorRealDtNRelation
            C σ hSmooth P A j b hBj := by
      have hp := S.add_mem hm (S.smul_mem t hn)
      change (v, m) + t • ((0 : H), n) ∈
        complexFibreActualExteriorRealDtNRelation
          C σ hSmooth P A j b hBj at hp
      simpa only [Prod.fst_add, Prod.snd_add,
        Prod.fst_smul, Prod.snd_smul, smul_zero, add_zero] using hp
    let α : ℝ := (inner ℂ v m).re
    let β : ℝ := (inner ℂ v n).re
    have hPositive (t : ℝ) : 0 ≤ α + t * β := by
      have hp := complexFibreActualExteriorRealDtNRelation_nonneg
        C σ hSmooth P A j b hBj (v, m + t • n) (hPair t)
      change 0 ≤ (inner ℂ v (m + t • n)).re at hp
      simpa only [α, β, inner_add_right, Complex.add_re,
        Complex.real_smul, inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using hp
    by_contra hb
    have h := hPositive (-(α + 1) / β)
    have heq : α + (-(α + 1) / β) * β = -1 := by
      field_simp [hb]
      ring
    rw [heq] at h
    linarith
  have hContinuous : Continuous (fun v : H => (inner ℂ v n).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have hClosed : IsClosed {v : H | (inner ℂ v n).re = 0} :=
    isClosed_eq hContinuous continuous_const
  have hSubset :
      {v : H | ∃ m : H,
        (v, m) ∈ complexFibreActualExteriorRealDtNRelation
          C σ hSmooth P A j b hBj} ⊆
        {v : H | (inner ℂ v n).re = 0} := by
    intro v hv
    exact hOrth v hv
  have hClosure := closure_minimal hSubset hClosed
  rw [complexFibreActualExteriorRealDtNRelation_domain_dense
    C σ hSmooth P A j b hBj] at hClosure
  have hSelf : (inner ℂ n n).re = 0 := hClosure hnReal
  have hNormSq : ‖n‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hSelf
  have hNorm : ‖n‖ = 0 := by
    nlinarith [norm_nonneg n]
  exact norm_eq_zero.mp hNorm

/-- The original exterior REAL geometric Dirichlet-to-Neumann relation
is SINGLE-VALUED: two globally smooth harmonic exteriors with the
SAME real Haar boundary value have the SAME radius-scaled outward
geometric normal, even if their harmonicity starts at different
inner radii. No single-valuedness premise or abstract DtN is used. -/
theorem complexFibreActualExteriorRealDtNRelation_single_valued
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v n₁ n₂ : H)
    (h₁ : (v, n₁) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj)
    (h₂ : (v, n₂) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj) :
    n₁ = n₂ := by
  have hdiff :=
    (complexFibreActualExteriorRealDtNSubmodule
      C σ hSmooth P A j b hBj).sub_mem h₁ h₂
  change (v - v, n₁ - n₂) ∈
    complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj at hdiff
  have hz : ((0 : H), n₁ - n₂) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
    simpa only [sub_self] using hdiff
  exact sub_eq_zero.mp
    (complexFibreActualExteriorRealDtNRelation_vertical_zero
      C σ hSmooth P A j b hBj (n₁ - n₂) hz)

end ArithCoh.Archimedean
end
