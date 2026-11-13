import FaltingsRRActualResidueSupportedUnit

/-! Minimal finite trace/norm product on the LITERAL original supported
pullback-unit native determinant. Canonical unit-carrier scalar retained.
Immediate consumer: original negative-Cartier insertion in intrinsic FRR. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.DRR ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance supportedTraceGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

omit [IsIntegral E.D] in
/-- Literal ORIGINAL native supported-unit determinant in actual generic coordinates. -/
theorem actualHorizontalSupportedUnitH0DetData_coordinates :
    detIdeal ((actualHorizontalSupportedUnitH0DetData C E).basis.map
      (actualHorizontalSupportedUnitH0GenericEquiv C E))
      (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule =
      ((actualHorizontalSupportedUnitH0DetData C E).lattice : Submodule (𝓞 K) K) := by
  rw [← actualHorizontalSupportedUnitH0GenericEquiv_canLattice C E,
    detIdeal_map_basis,← (actualHorizontalSupportedUnitH0DetData C E).lattice_eq]

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- The scalar is the determinant of ACTUAL finite trace in the SAME native
unit/residue H0 bases. The basis-index equivalence is produced,not assumed. -/
def actualHorizontalSupportedResidueTraceScalar : K := by
  let r := (actualHorizontalSupportedUnitH0DetData C E).basis.map
    (actualHorizontalSupportedUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let T : L ≃ₗ[K] Module.Dual K L :=
    (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
  exact determinantScalar s r.dualBasis T

/-- The minimal global product uses literal native DB and DW,not Pic classes
or independently supplied dual lattices. -/
theorem actualHorizontalSupportedResidueTraceScalar_product :
    Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha} *
      (((actualHorizontalSupportedUnitH0DetData C E).lattice : Submodule (𝓞 K) K) *
       ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K)) = 1 := by
  let r := (actualHorizontalSupportedUnitH0DetData C E).basis.map
    (actualHorizontalSupportedUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  have h := actualHorizontalResidueH0Image_globalTraceProduct C E k V hV hj ha r s
  change Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha} *
    (detIdeal r (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule *
      detIdeal s (actualHorizontalResidueH0Image C E k V hV hj ha)) = 1 at h
  rw [show detIdeal s (actualHorizontalResidueH0Image C E k V hV hj ha) =
      ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K) by
    rw [show s = sw.reindex (sw.indexEquiv r) from rfl,detIdeal_reindex]
    exact actualHorizontalResidueH0DetData_coordinates C E k V hV hj ha,
    actualHorizontalSupportedUnitH0DetData_coordinates C E] at h
  exact h

/-- Nonvanishing belongs to the actual trace equivalence determinant. -/
theorem actualHorizontalSupportedResidueTraceScalar_ne_zero :
    actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha ≠ 0 := by
  unfold actualHorizontalSupportedResidueTraceScalar
  exact determinantScalar_ne_zero _ _ _

/-- SAME native lattice product in identical fractional ideal coordinates. -/
theorem actualHorizontalSupportedResidueTraceScalar_fractional :
    FractionalIdeal.spanSingleton (𝓞 K)⁰
      (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha) *
      ((ActualRR.fractionalCoordinates (actualHorizontalSupportedUnitH0DetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K) *
       (ActualRR.fractionalCoordinates (actualHorizontalResidueH0DetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul,FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_one,ActualRR.fractionalCoordinates_submodule]
  exact actualHorizontalSupportedResidueTraceScalar_product C E k V hV hj ha

/-- Actual native DB/DW finite norm and the SAME trace scalar product. -/
theorem actualHorizontalSupportedResidueTraceScalar_normProduct :
    (∏ w : InfinitePlace K,
      ‖w.embedding (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult) *
      ((FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (actualHorizontalSupportedUnitH0DetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
       (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (actualHorizontalResidueH0DetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) = 1 := by
  have h := congrArg (fun I : FractionalIdeal (𝓞 K)⁰ K => (FractionalIdeal.absNorm I : ℝ))
    (actualHorizontalSupportedResidueTraceScalar_fractional C E k V hV hj ha)
  have hc : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)) : ℝ) =
      ∏ w : InfinitePlace K,
        ‖w.embedding (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton,← mixedEmbedding.norm_eq_norm,
      mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply,InfinitePlace.norm_embedding_eq]
  simpa only [map_mul,map_one,Rat.cast_mul,Rat.cast_one,hc] using h

end ArithCoh.Faltings.RiemannRochConstruction
