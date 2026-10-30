import FaltingsRRActualResidueNativePointGram
import FaltingsRRActualResidueNativeFiniteLog

/-! Actual native finite + Archimedean supported-term determinant degree.
The SAME produced trace determinant cancels by the number-field product
formula. Remaining off-diagonal Green interaction is explicit. The canonical
omegaAdj/Cartier tensor metric attachment is a separate final consumer;no
Serre-scalar replacement or generic H0/H1 model of curve RΓ is used. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR
open ArithCoh.Archimedean
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance arithmeticResidueDegreeTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ∀ w : InfinitePlace K,ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K,ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,PreconnectedSpace
    (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Original native DB/DW finite determinant norms plus TRUE point-core
Archimedean determinant norms equal precisely the actual OTHER-support
Green interaction. All support orders/native bases are produced. -/
def actualHorizontalNativeResidueArithmeticDeterminantDegree := by
  classical
  let DB := (actualHorizontalSupportedUnitH0DetData C E).lattice
  let DW := (actualHorizontalResidueH0DetData C E).lattice
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let bw := (actualHorizontalResidueH0DetData C E).basis
  let rb := b.map (actualHorizontalSupportedUnitH0GenericEquiv C E)
  let sw := bw.map (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let idx := sw.indexEquiv rb
  let finiteTerm :=
    Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
    Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
  have result : ∃ orders : ∀ w : InfinitePlace K,
      Fin (actualHorizontalSupportedUnitH0DetData C E).rank ≃ actualHorizontalResidueSupportIndex C E w.embedding,
    finiteTerm +
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log ‖Matrix.det (fun a j => actualHorizontalSupportedUnitH0PointGenericLinear C E w.embedding
          (orders w a) (b j))‖ +
        Real.log (Real.sqrt (actualHorizontalResidueNativePointGram C E w.embedding hSmooth (P w) (A w)
          (hConnected w) k V hV hj ha (orders w) (fun j => bw (idx.symm j))).det.re))) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank,
          Real.log (actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
            (hConnected w) (orders w a)) := by
    choose orders he using (fun w : InfinitePlace K =>
      actualHorizontalSupportedResidueTraceScalar_native_gram_volume C E w.embedding hSmooth (P w) (A w)
        (hConnected w) k V hV hj ha)
    refine ⟨orders,?_⟩
    have hlog (w : InfinitePlace K) :
        Real.log ‖Matrix.det (fun a j => actualHorizontalSupportedUnitH0PointGenericLinear C E w.embedding
          (orders w a) (b j))‖ +
        Real.log (Real.sqrt (actualHorizontalResidueNativePointGram C E w.embedding hSmooth (P w) (A w)
          (hConnected w) k V hV hj ha (orders w) (fun j => bw (idx.symm j))).det.re) =
        Real.log ‖w.embedding (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ +
        ∑ a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank,
          Real.log (actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
            (hConnected w) (orders w a)) := by
      have hg (a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank) :=
        actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w)
          (hConnected w) (orders w a)
      have hgp : 0 < ∏ a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank,
          actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
            (hConnected w) (orders w a) := Finset.prod_pos (fun a _ => hg a)
      have hc : ‖w.embedding (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr
          (actualHorizontalSupportedResidueTraceScalar_ne_zero C E k V hV hj ha))
      have hm := mul_ne_zero_iff.mp ((he w).symm ▸ mul_ne_zero hc (ne_of_gt hgp))
      have hl := congrArg Real.log (he w)
      rw [Real.log_mul hm.1 hm.2,Real.log_mul hc (ne_of_gt hgp),
        Real.log_prod (fun a _ => ne_of_gt (hg a))] at hl
      exact hl
    calc
      _ = finiteTerm + ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (Real.log ‖w.embedding (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ +
            ∑ a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank,
              Real.log (actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
                (hConnected w) (orders w a))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro w _
        rw [hlog w]
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        have hf := actualHorizontalSupportedResidueTraceScalar_logNormProduct C E k V hV hj ha
        change finiteTerm = _ at hf
        rw [hf]
        ring
  exact result
end ArithCoh.Faltings.RiemannRochConstruction
