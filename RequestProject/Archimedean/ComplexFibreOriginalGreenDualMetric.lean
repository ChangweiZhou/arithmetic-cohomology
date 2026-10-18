import RequestProject.Archimedean.ComplexFibreOriginalPoleDatum
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight
import RequestProject.RelativeCanonical.CartierGeometricPointDualGreenMetric

/-!
# Global Green function on the original O(p) point fibres, locally at p

The source of the coefficient is the *constructed global normalized Green
function*, via its original logarithmic regular part.  The underlying
modules are the genuine pullbacks of O(-p) and O(p) = dual O(-p);
the O(p) section is the original ideal inclusion.  This connects the
previously independent constructions and proves smooth compatibility with
the canonical section on an actual open neighborhood of the pole.

This file does not assert a global smooth line-bundle metric.  Extending the
local coefficient to all chart overlaps and proving determinant/theta descent
are separate obligations.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance originalGreenDualPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance originalGreenDualSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The old pole-fibre Hermitian construction, now with its regular part
actually obtained from the global mean-zero Green potential. -/
def complexFibreOriginalGreenPoleHermitian
    (p : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre p.val.ker.toModules p.val) :=
  complexFibreOriginalPoleHermitianFromCurve C σ hSmooth p
    (complexFibreCartierGreenRegularPartInChart
      C σ hSmooth P A hConnected p)

/-- The genuine global Green coefficient on the principal refinement
produced from the original point, including its positive value at the pole. -/
def complexFibreOriginalGreenPointCoefficient
    (p : ComplexRationalPoint C σ) : ℂ → ℝ :=
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected p
    W ((complexFibre C σ).basicOpen_le d.a) d.a rfl d.r d.equation

/-- The canonical dual-section scalar length in original Cartier coordinates.
A subsequent theorem identifies this expression with the actual dual-fibre
Hermitian norm, rather than using it as the definition of the section. -/
def complexFibreOriginalGreenCanonicalSectionScalarNorm
    (p : ComplexRationalPoint C σ) (z : ℂ) : ℝ :=
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  ‖complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i d.a rfl d.r
    z d.equation‖ *
    complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z

/-- The original ideal pole fibre has the exact Green regular-part norm;
the regular part is no longer a free function R. -/
theorem complexFibreOriginalGreenPoleHermitian_norm
    (p : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre p.val.ker.toModules p.val) :
    let d := complexFibreOriginalPoleDatum C σ hSmooth p
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    letI := complexFibreOriginalGreenPoleHermitian C σ hSmooth P A hConnected p
    letI : NormedAddCommGroup (GeometricComplexPointFibre p.val.ker.toModules p.val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖cartierGeometricPointCoordinates p.val.ker
      (complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl)
      d.equation d.regular d.ideal_eq p.val
      (complexFibreOriginalPole_principal_range C σ hSmooth p W i
        d.a rfl d.r d.zero_mem) v‖ /
      complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p 0 := by
  simpa only [complexFibreOriginalGreenPoleHermitian,
    complexFibreOriginalGreenPointCoefficient,
    complexFibreCartierGreenNormCoefficient,
    complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p] using
      (complexFibreOriginalPoleHermitianFromCurve_norm C σ hSmooth p
        (complexFibreCartierGreenRegularPartInChart
          C σ hSmooth P A hConnected p) v)

/-- The actual O(p) dual-pullback fibre at the original principal-chart
point, with the reciprocal of the original Green ideal metric. -/
def complexFibreOriginalGreenDualPointCore
    (p : ComplexRationalPoint C σ) (z : ℂ)
    (hH : 0 < complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (dual p.val.ker.toModules)
        (let d := complexFibreOriginalPoleDatum C σ hSmooth p
         complexFibrePrincipalCartierPoint C σ hSmooth p
           ((complexFibre C σ).basicOpen d.a)
           ((complexFibre C σ).basicOpen_le d.a) d.a rfl d.r z)) :=
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  cartierGeometricPointDualHermitianCore p.val.ker
    (complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl)
    d.equation d.regular d.ideal_eq
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z)
    (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i d.a rfl d.r z)
    (complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z) hH

set_option maxHeartbeats 1000000 in
/-- The norm of the *actual original canonical O(p) section*, not a chosen
coordinate vector, is the exact global-Green local expression. -/
theorem complexFibreOriginalGreenDualPointCore_canonicalSection_norm
    (p : ComplexRationalPoint C σ) (z : ℂ)
    (hH : 0 < complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z) :
    let d := complexFibreOriginalPoleDatum C σ hSmooth p
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    let x := complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z
    let U := complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl
    letI := complexFibreOriginalGreenDualPointCore C σ hSmooth P A hConnected p z hH
    letI : NormedAddCommGroup (GeometricComplexPointFibre (dual p.val.ker.toModules) x) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierCanonicalDualPoint p.val.ker x‖ =
      complexFibreOriginalGreenCanonicalSectionScalarNorm
        C σ hSmooth P A hConnected p z := by
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  let x := complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z
  let U := complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl
  let hp := complexFibrePrincipalCartierPoint_range C σ hSmooth p W i d.a rfl d.r z
  have hn := cartierGeometricPointCanonicalSection_norm p.val.ker U
    d.equation d.regular d.ideal_eq x hp
    (complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z) hH
  have he := complexFibrePrincipalCartierPoint_evaluation C σ hSmooth p W i
    d.a rfl d.r z d.equation
  rw [he] at hn
  simpa only [complexFibreOriginalGreenDualPointCore,
    complexFibreOriginalGreenCanonicalSectionScalarNorm] using hn

/-- A genuine neighborhood of the original pole has positive smooth Green
weights, and the actual canonical-section scalar norm is the restriction of
the original global multiplicative Green function. -/
theorem complexFibreOriginalGreenCanonicalSection_smooth_near_pole
    (p : ComplexRationalPoint C σ) :
    ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧
      ContDiffOn ℝ ∞
        (complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p) S ∧
      (∀ z ∈ S, 0 <
        complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z) ∧
      (∀ z ∈ S,
        complexFibreOriginalGreenCanonicalSectionScalarNorm C σ hSmooth P A hConnected p z =
        let d := complexFibreOriginalPoleDatum C σ hSmooth p
        complexFibreCartierGreenInPrincipalChart C σ hSmooth P A hConnected p
          ((complexFibre C σ).basicOpen d.a)
          ((complexFibre C σ).basicOpen_le d.a) d.a rfl d.r z) := by
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  let E := complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i d.a rfl d.r
  let H := complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected p
    W i d.a rfl d.r d.equation
  let G := complexFibreCartierGreenInPrincipalChart C σ hSmooth P A hConnected p
    W i d.a rfl d.r
  have hz : complexFibreCutoffLogChartPole C σ hSmooth p =
      (0 : ℂ) := complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth p
  have hpole : complexFibreCutoffLogChartPole C σ hSmooth p ∈
      (complexFibrePrincipalChart C σ hSmooth p W i d.a rfl d.r).target := by
    simpa only [hz] using d.zero_mem
  have hker : RingHom.ker
      (E (complexFibreCutoffLogChartPole C σ hSmooth p)).toRingHom =
      Ideal.span {d.equation} := by
    rw [hz]
    exact (complexFibrePrincipalCartier_kernel_zero C σ hSmooth p
      W i d.a rfl d.r d.zero_mem).trans d.ideal_eq
  obtain ⟨S₀, ho₀, hzero₀, _, hHs, _, hPos, _⟩ :=
    complexFibreCartierGreen_positive_smooth_near_pole C σ hSmooth P A
      hConnected p W i d.a rfl d.r d.equation hpole hker
  have hzeroS₀ : (0 : ℂ) ∈ S₀ := by simpa only [hz] using hzero₀
  have hG : G =ᶠ[𝓝 (0 : ℂ)] fun z => ‖E z d.equation‖ * H z := by
    simpa only [hz] using
      (complexFibreCartierGreen_section_eventuallyEq
        C σ hSmooth P A hConnected p W i d.a rfl d.r
        d.equation hpole hker)
  have hN : {z : ℂ | G z = ‖E z d.equation‖ * H z} ∩ S₀ ∈ 𝓝 (0 : ℂ) :=
    inter_mem hG (ho₀.mem_nhds hzeroS₀)
  obtain ⟨S, hS, ho, hzero⟩ := mem_nhds_iff.mp hN
  have hsub : S ⊆ S₀ := fun z hsz => (hS hsz).2
  refine ⟨S, ho, hzero, ?_, ?_, ?_⟩
  · exact hHs.mono hsub
  · intro z hzS
    exact hPos z (hsub hzS)
  · intro z hzS
    change ‖E z d.equation‖ * H z = G z
    exact (hS hzS).1.symm

end ArithCoh.Archimedean
