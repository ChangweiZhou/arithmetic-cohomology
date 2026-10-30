import FaltingsRRActualResidueNativePointTrace

/-! Actual finite logarithmic half of intrinsic horizontal adjunction.
Immediate consumer: original horizontal constant and canonical-line degree.
Only the produced SAME trace scalar/native lattices occur;the historical
uncompiled Serre adjunction scalar is not imported or identified by assertion. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.SerreLambda ArithCoh.DRR
open scoped nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
local notation "DB" => (actualHorizontalSupportedUnitH0DetData C E).lattice
local notation "DW" => (actualHorizontalResidueH0DetData C E).lattice
local notation "c" => actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha

/-- Required finite logarithmic product,with exact actual trace determinant,
original supported-unit DB and literal omegaAdj(E)|E DW. -/
theorem actualHorizontalSupportedResidueTraceScalar_logNormProduct :
    Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
      Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
    -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ‖w.embedding c‖) := by
  have hB : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DB)))
  have hW : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DW)))
  have hc (w : InfinitePlace K) : ‖w.embedding c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr
      (actualHorizontalSupportedResidueTraceScalar_ne_zero C E k V hV hj ha))
  have h := congrArg Real.log (actualHorizontalSupportedResidueTraceScalar_normProduct C E k V hV hj ha)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hc w)))
    (mul_ne_zero hB hW), Real.log_mul hB hW,
    Real.log_prod (fun w _ => pow_ne_zero _ (hc w)), Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith only [h]
/-- Logarithmic scalar half uses ACTUAL original point/J maps;no Green
regularization,metric covariance or old Serre-scalar identification is inferred. -/
def actualHorizontalSupportedResidueTraceScalar_actual_point_log_factorization
    (σ : K →+* ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let r := b.map (actualHorizontalSupportedUnitH0GenericEquiv C E)
  let bw := (actualHorizontalResidueH0DetData C E).basis
  let sw := bw.map (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let idx := sw.indexEquiv r
  have result : ∃ e : Fin (actualHorizontalSupportedUnitH0DetData C E).rank ≃
      actualHorizontalResidueSupportIndex C E σ,
      Real.log ‖σ c‖ =
        Real.log ‖Matrix.det (fun a j =>
          actualHorizontalSupportedUnitH0PointGenericLinear C E σ (e a) (b j))‖ +
        Real.log ‖Matrix.det (fun a j =>
          actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ (e a)
            (bw (idx.symm j)))‖ := by
    obtain ⟨e,he⟩ := actualHorizontalSupportedResidueTraceScalar_actual_point_factorization
      C E σ k V hV hj ha
    refine ⟨e,?_⟩
    let U := fun a j => actualHorizontalSupportedUnitH0PointGenericLinear C E σ (e a) (b j)
    let W := fun a j => actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ (e a)
      (bw (idx.symm j))
    have he' : σ c = Matrix.det U * Matrix.det W := he
    have hc : σ c ≠ 0 := (map_ne_zero σ).mpr
      (actualHorizontalSupportedResidueTraceScalar_ne_zero C E k V hV hj ha)
    have hmul : Matrix.det U * Matrix.det W ≠ 0 := he' ▸ hc
    have hn := mul_ne_zero_iff.mp hmul
    change Real.log ‖σ c‖ = Real.log ‖Matrix.det U‖ + Real.log ‖Matrix.det W‖
    rw [he',norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hn.1) (norm_ne_zero_iff.mpr hn.2)]
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
