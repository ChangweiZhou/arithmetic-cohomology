import FaltingsRRActualResidueGlobalTraceProduct
import RequestProject.Faltings.ActualArithmeticChiFinite
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Tactic.Linarith

/-! Actual native DB/DW and trace-coordinate scalar for the minimal finite
product formula. Immediate consumer: same-map Archimedean residue comparison
and intrinsic arithmetic-surface Faltings--RR,without global derived duality. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.DRR ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance nativeTraceProductGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

variable (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- The scalar is the determinant of ACTUAL finite trace in the SAME native
unit/residue H0 bases. The basis-index equivalence is produced,not assumed. -/
def actualHorizontalNativeResidueTraceScalar : K := by
  let r := (actualHorizontalUnitH0DetData C E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let T : L ≃ₗ[K] Module.Dual K L :=
    (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
  exact determinantScalar s r.dualBasis T

/-- The minimal global product uses literal native DB and DW,not Pic classes
or independently supplied dual lattices. -/
theorem actualHorizontalNativeResidueTraceScalar_product :
    Submodule.span (𝓞 K) {actualHorizontalNativeResidueTraceScalar C E k V hV hj ha} *
      (((actualHorizontalUnitH0DetData C E).lattice : Submodule (𝓞 K) K) *
       ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K)) = 1 := by
  let r := (actualHorizontalUnitH0DetData C E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  have h := actualHorizontalResidueH0Image_globalTraceProduct C E k V hV hj ha r s
  change Submodule.span (𝓞 K) {actualHorizontalNativeResidueTraceScalar C E k V hV hj ha} *
    (detIdeal r (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule *
      detIdeal s (actualHorizontalResidueH0Image C E k V hV hj ha)) = 1 at h
  rw [show detIdeal s (actualHorizontalResidueH0Image C E k V hV hj ha) =
      ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K) by
    rw [show s = sw.reindex (sw.indexEquiv r) from rfl,detIdeal_reindex]
    exact actualHorizontalResidueH0DetData_coordinates C E k V hV hj ha,
    actualHorizontalUnitH0DetData_coordinates C E] at h
  exact h

/-- Nonvanishing belongs to the actual trace equivalence determinant. -/
theorem actualHorizontalNativeResidueTraceScalar_ne_zero :
    actualHorizontalNativeResidueTraceScalar C E k V hV hj ha ≠ 0 := by
  unfold actualHorizontalNativeResidueTraceScalar
  exact determinantScalar_ne_zero _ _ _

/-- SAME native lattice product in identical fractional ideal coordinates. -/
theorem actualHorizontalNativeResidueTraceScalar_fractional :
    FractionalIdeal.spanSingleton (𝓞 K)⁰
      (actualHorizontalNativeResidueTraceScalar C E k V hV hj ha) *
      ((ActualRR.fractionalCoordinates (actualHorizontalUnitH0DetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K) *
       (ActualRR.fractionalCoordinates (actualHorizontalResidueH0DetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul,FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_one,ActualRR.fractionalCoordinates_submodule]
  exact actualHorizontalNativeResidueTraceScalar_product C E k V hV hj ha

/-- Actual native DB/DW finite norm and the SAME trace scalar product. -/
theorem actualHorizontalNativeResidueTraceScalar_normProduct :
    (∏ w : InfinitePlace K,
      ‖w.embedding (actualHorizontalNativeResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult) *
      ((FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (actualHorizontalUnitH0DetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
       (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (actualHorizontalResidueH0DetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) = 1 := by
  have h := congrArg (fun I : FractionalIdeal (𝓞 K)⁰ K => (FractionalIdeal.absNorm I : ℝ))
    (actualHorizontalNativeResidueTraceScalar_fractional C E k V hV hj ha)
  have hc : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (actualHorizontalNativeResidueTraceScalar C E k V hV hj ha)) : ℝ) =
      ∏ w : InfinitePlace K,
        ‖w.embedding (actualHorizontalNativeResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton,← mixedEmbedding.norm_eq_norm,
      mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply,InfinitePlace.norm_embedding_eq]
  simpa only [map_mul,map_one,Rat.cast_mul,Rat.cast_one,hc] using h

end ArithCoh.Faltings.RiemannRochConstruction
