import FaltingsRRHorizontalResidueChartChoice
import FaltingsRRHorizontalTraceScalarArchimedean
import FaltingsRRHorizontalUnitPointReadback
import FaltingsRRHorizontalResidueGreenSymmetry

/-! N5 of FRR_ARCH_HALF_PLAN (Phase A1): the residue frame norm QW and the
Archimedean identity for the trace scalar c′,

    ‖σ c′‖ · V⁻² = QW · QB,

with
* c′ = `frrTraceScalar C E` (= `originalSupportedResidueTraceScalar` at the fixed chart),
* QB = `actualRRRestrictionUnitFrameNorm C₀ E σ` (unchanged),
* V = `actualRRUnitOrderedGreenFactor … (primeHorizontalOrderedPoints C₀ E σ)` (unchanged),
* QW = √det of the Gram matrix of the native DW basis in Codex's native residue
  point core (`actualHorizontalResiduePointGreenCore`), summed over the support.
  The Gram matrix is ordering-free (a sum over the support index). -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance frameNormGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance frameNormGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance frameNormGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
attribute [local instance] coordinateAlgebra

section OnePlace
variable (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance frameNormTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

section Chart
variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Gram matrix of the native DW basis in the native residue point core,
summed over the whole support (no ordering). -/
def actualRRHorizontalResidueNativeGram :
    Matrix (Fin (actualHorizontalResidueH0DetData C E).rank)
      (Fin (actualHorizontalResidueH0DetData C E).rank) ℂ :=
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  fun j l => ∑ i : actualHorizontalResidueSupportIndex C E σ,
    (actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i).inner
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i
        ((actualHorizontalResidueH0DetData C E).basis j))
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i
        ((actualHorizontalResidueH0DetData C E).basis l))

/-- The native residue frame norm QW at a chart. -/
def actualRRHorizontalResidueNativeFrameNorm : ℝ :=
  Real.sqrt (actualRRHorizontalResidueNativeGram C E σ hSmooth P A hConnected
    k V hV hj ha).det.re

/-- Codex's ordered native Gram (in the c′ residue order) is a simultaneous
reindexing of the ordering-free Gram. -/
theorem actualHorizontalResidueNativePointGram_eq_reindex {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (idx : Fin (actualHorizontalResidueH0DetData C E).rank ≃ Fin n) :
    actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected k V hV hj ha e
        (fun j => (actualHorizontalResidueH0DetData C E).basis (idx.symm j)) =
      (actualRRHorizontalResidueNativeGram C E σ hSmooth P A hConnected k V hV hj ha).reindex
        idx idx := by
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  ext j l
  simp only [actualHorizontalResidueNativePointGram, Matrix.reindex_apply, Matrix.submatrix_apply,
    actualRRHorizontalResidueNativeGram]
  exact e.sum_comp (fun i =>
    (actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i).inner
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i
        ((actualHorizontalResidueH0DetData C E).basis (idx.symm j)))
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i
        ((actualHorizontalResidueH0DetData C E).basis (idx.symm l))))

/-- QW is the determinant volume of Codex's native Gram in every ordering. -/
theorem actualRRHorizontalResidueNativeFrameNorm_eq_sqrt {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (idx : Fin (actualHorizontalResidueH0DetData C E).rank ≃ Fin n) :
    actualRRHorizontalResidueNativeFrameNorm C E σ hSmooth P A hConnected k V hV hj ha =
      Real.sqrt (actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected
        k V hV hj ha e (fun j => (actualHorizontalResidueH0DetData C E).basis (idx.symm j))).det.re := by
  rw [actualHorizontalResidueNativePointGram_eq_reindex, Matrix.det_reindex_self]
  rfl

variable [IsIntegral C.X]

/-- The Archimedean identity at an arbitrary chart:
‖σ c′‖ · V⁻² = QW · QB. -/
theorem actualRRHorizontalResidue_metric_chart :
    ‖σ (originalSupportedResidueTraceScalar C E k V hV hj ha)‖ *
        (actualRRUnitOrderedGreenFactor C₀ σ hSmooth P A hConnected
          (primeHorizontalOrderedPoints C₀ E σ))⁻¹ ^ 2 =
      actualRRHorizontalResidueNativeFrameNorm C E σ hSmooth P A hConnected k V hV hj ha *
        actualRRRestrictionUnitFrameNorm C₀ E σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨e, h⟩ := originalSupportedResidueTraceScalar_native_gram_volume C E σ hSmooth P A
    hConnected k V hV hj ha
  rw [← actualRRRestrictionUnitFrameNorm_eq_embedding_det C E σ e,
    ← actualRRHorizontalResidueNativeFrameNorm_eq_sqrt C E σ hSmooth P A hConnected k V hV hj ha e,
    actualHorizontalResidueOtherGreenProduct_prod_equiv_eq_unitFactor C E σ hSmooth P A hConnected e]
    at h
  rw [← h, mul_comm]

end Chart

/-- QW at the fixed residue chart of E. -/
def frrResidueFrameNorm : ℝ :=
  actualRRHorizontalResidueNativeFrameNorm C E σ hSmooth P A hConnected
    (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
    (frrResidueChart C E).hj (frrResidueChart C E).ha

variable [IsIntegral C.X]

/-- **hmetric′** (one place): ‖σ c′‖ · V⁻² = QW · QB, for the fixed chart. -/
theorem actualRRHorizontalResidue_metric :
    ‖σ (frrTraceScalar C E)‖ *
        (actualRRUnitOrderedGreenFactor C₀ σ hSmooth P A hConnected
          (primeHorizontalOrderedPoints C₀ E σ))⁻¹ ^ 2 =
      frrResidueFrameNorm C E σ hSmooth P A hConnected *
        actualRRRestrictionUnitFrameNorm C₀ E σ :=
  actualRRHorizontalResidue_metric_chart C E σ hSmooth P A hConnected _ _ _ _ _

end OnePlace

end ArithCoh.Faltings.RiemannRochConstruction
