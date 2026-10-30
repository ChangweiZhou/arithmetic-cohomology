import FaltingsRRActualResidueNativePointGram
import FaltingsRRHorizontalSupportedTraceAdapter

/-! N2 of FRR_ARCH_HALF_PLAN (Phase A1): point factorization and native Gram
volume for the trace scalar c′ = `originalSupportedResidueTraceScalar`, in the
basis of OUR DB (`originalSupportedUnitDetData`).

* c′ is literally Codex's `actualHorizontalNativeResidueTraceScalar` (rfl).
* σ c′ = det(τ_{e a}(r k)) · det(native residue point matrix), for a produced
  ordering e of the support (Codex `…_support_factorization`).
* ‖det(τ_{e a}(r k))‖ · √det G_native(e) = ‖σ c′‖ · ∏_a OtherG(e a)
  (Codex `actualHorizontalResidueNativePointGram_volume`). -/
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
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance traceArchGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance traceArchTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- c′ is literally Codex's native residue trace scalar. -/
theorem originalSupportedResidueTraceScalar_eq_native :
    originalSupportedResidueTraceScalar C E k V hV hj ha =
      actualHorizontalNativeResidueTraceScalar C E k V hV hj ha := rfl

/-- The residue-basis index transport used by c′. -/
abbrev frrResidueIndexEquiv :
    Fin (actualHorizontalResidueH0DetData C E).rank ≃
      Fin (originalSupportedUnitDetData C₀ E).rank :=
  ((actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)).indexEquiv
    ((originalSupportedUnitDetData C₀ E).basis.map (actualHorizontalUnitH0GenericEquiv C E))

/-- Point factorization of σ c′ through the produced support points, in OUR
DB basis and the native DW basis. -/
theorem originalSupportedResidueTraceScalar_point_factorization :
    letI : Algebra K ℂ := σ.toAlgebra
    ∃ e : Fin (originalSupportedUnitDetData C₀ E).rank ≃ actualHorizontalResidueSupportIndex C E σ,
      σ (originalSupportedResidueTraceScalar C E k V hV hj ha) =
        Matrix.det (fun a i => actualHorizontalResidueSupportEmbedding C E σ (e a)
          (actualHorizontalUnitH0GenericEquiv C E ((originalSupportedUnitDetData C₀ E).basis i))) *
        (actualHorizontalResidueNativePointMatrix C E σ k V hV hj ha e
          (fun j => (actualHorizontalResidueH0DetData C E).basis
            ((frrResidueIndexEquiv C E k V hV hj ha).symm j))).det := by
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨e, h⟩ := actualHorizontalNativeResidueTraceScalar_support_factorization C E k V hV hj ha σ
  refine ⟨e, ?_⟩
  rw [originalSupportedResidueTraceScalar_eq_native, h]
  congr 1
  · congr 1
    funext a j
    simp only [actualHorizontalResidueNativePointMatrix]
    rw [actualHorizontalResidueH0PointGenericLinear_eq]
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply]
    rfl

/-- Native Gram volume of c′: for the produced ordering e of the support,
‖det(τ_{e a}(r k))‖ · √det G_native = ‖σ c′‖ · ∏_a OtherG(e a). -/
theorem originalSupportedResidueTraceScalar_native_gram_volume :
    letI : Algebra K ℂ := σ.toAlgebra
    ∃ e : Fin (originalSupportedUnitDetData C₀ E).rank ≃ actualHorizontalResidueSupportIndex C E σ,
      ‖Matrix.det (fun a i => actualHorizontalResidueSupportEmbedding C E σ (e a)
          (actualHorizontalUnitH0GenericEquiv C E ((originalSupportedUnitDetData C₀ E).basis i)))‖ *
        Real.sqrt (actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected
          k V hV hj ha e (fun j => (actualHorizontalResidueH0DetData C E).basis
            ((frrResidueIndexEquiv C E k V hV hj ha).symm j))).det.re =
      ‖σ (originalSupportedResidueTraceScalar C E k V hV hj ha)‖ *
        ∏ a : Fin (originalSupportedUnitDetData C₀ E).rank,
          actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨e, h⟩ := originalSupportedResidueTraceScalar_point_factorization C E σ k V hV hj ha
  refine ⟨e, ?_⟩
  rw [actualHorizontalResidueNativePointGram_volume, h, norm_mul, mul_assoc]

end ArithCoh.Faltings.RiemannRochConstruction
