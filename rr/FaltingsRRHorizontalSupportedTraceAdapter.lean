import FaltingsRRActualResidueSupportedNormProduct
import FaltingsRRHorizontalAdjunctionFiniteLog

/-! Adapter: the finite half (F) of the direct adjunction, in the notation of
`FaltingsRRHorizontalAdjunctionProductFormula`.

* `DB = (originalSupportedUnitDetData C₀ E).lattice` is DEFINITIONALLY Codex's
  `actualHorizontalUnitH0DetData C E` (same carrier H⁰(E, O_E), same
  `ofBasis (canBasis …).reindex (Fintype.equivFin _)` recipe).
* `DW = originalAdjunctionDualQuotientDet C E` is DEFINITIONALLY Codex's
  `actualHorizontalResidueH0DetData C E` (`actualHorizontalResidueLine` unfolds to
  `arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier`).
* `originalSupportedResidueTraceScalar` is the determinant of the actual finite
  trace form in the native bases of OUR `DB` and of `DW` (Codex's recipe for
  `actualHorizontalSupportedResidueTraceScalar`, with the unit-carrier basis in
  place of Codex's pullback-unit carrier basis).
* (F): `span{c′} · DB · DW = 1`, its norm and log-norm forms, from Codex's
  sorry-free `actualHorizontalResidueH0Image_globalTraceProduct`.
* Comparison with our pairing scalar `c = originalAdjunctionCanonicalScalar`:
  `span{c} = span{c′}`, i.e. `c = u • c′` for a unit `u` of `𝓞 K`, and the
  Archimedean norm products of `c` and `c′` agree. Per-place norms may differ
  by the unit `u`; that is NOT proved equal here. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

omit [NumberField K] in
private theorem supportedTraceAdapter_span_mul (x y : K) :
    Submodule.span (𝓞 K) {x} * Submodule.span (𝓞 K) {y} = Submodule.span (𝓞 K) {x * y} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

/-- Our DW is literally Codex's native residue H0 determinant lattice. -/
theorem originalAdjunctionDualQuotientDet_eq_actualResidue :
    originalAdjunctionDualQuotientDet C E = (actualHorizontalResidueH0DetData C E).lattice :=
  rfl

/-- Our DB data is literally Codex's native unit H0 determinant data. -/
theorem originalSupportedUnitDetData_eq_actualUnit :
    originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E =
      actualHorizontalUnitH0DetData C E :=
  rfl

/-- Our DB is literally Codex's native unit H0 determinant lattice. -/
theorem originalSupportedUnitDetData_lattice_eq_actualUnit :
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice =
      (actualHorizontalUnitH0DetData C E).lattice :=
  rfl

variable [IsIntegral E.D]

local instance supportedTraceAdapterGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- c′: determinant of the ACTUAL finite trace form, in the native basis of
our DB (through Codex's unit generic map) and the native residue basis of DW. -/
def originalSupportedResidueTraceScalar : K := by
  let r := (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let T : L ≃ₗ[K] Module.Dual K L :=
    (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
  exact determinantScalar s r.dualBasis T

theorem originalSupportedResidueTraceScalar_ne_zero :
    originalSupportedResidueTraceScalar C E k V hV hj ha ≠ 0 := by
  unfold originalSupportedResidueTraceScalar
  exact determinantScalar_ne_zero _ _ _

/-- (F) in our notation: span{c′} · DB · DW = 1. -/
theorem originalSupportedResidueTraceScalar_product :
    Submodule.span (𝓞 K) {originalSupportedResidueTraceScalar C E k V hV hj ha} *
      (((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
          Submodule (𝓞 K) K) *
        (originalAdjunctionDualQuotientDet C E : Submodule (𝓞 K) K)) = 1 := by
  let r := (actualHorizontalUnitH0DetData C E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  have h := actualHorizontalResidueH0Image_globalTraceProduct C E k V hV hj ha r s
  change Submodule.span (𝓞 K) {originalSupportedResidueTraceScalar C E k V hV hj ha} *
    (detIdeal r (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule *
      detIdeal s (actualHorizontalResidueH0Image C E k V hV hj ha)) = 1 at h
  rw [show detIdeal s (actualHorizontalResidueH0Image C E k V hV hj ha) =
      ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K) by
    rw [show s = sw.reindex (sw.indexEquiv r) from rfl, detIdeal_reindex]
    exact actualHorizontalResidueH0DetData_coordinates C E k V hV hj ha,
    actualHorizontalUnitH0DetData_coordinates C E] at h
  exact h

/-- (F) through the fractional coordinate map used by the product formula. -/
theorem originalSupportedResidueTraceScalar_fractional :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (originalSupportedResidueTraceScalar C E k V hV hj ha) *
      ((ActualRR.fractionalCoordinates
          (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) *
        (ActualRR.fractionalCoordinates (originalAdjunctionDualQuotientDet C E) :
          FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_one, ActualRR.fractionalCoordinates_submodule]
  exact originalSupportedResidueTraceScalar_product C E k V hV hj ha

/-- (F), norm form: ∏_w ‖σ_w c′‖^{m_w} · N(DB) · N(DW) = 1. -/
theorem originalSupportedResidueTraceScalar_normProduct :
    (∏ w : InfinitePlace K,
      ‖w.embedding (originalSupportedResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult) *
      ((FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
          (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
          (originalAdjunctionDualQuotientDet C E) : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) = 1 := by
  have h := congrArg (fun I : FractionalIdeal (𝓞 K)⁰ K => (FractionalIdeal.absNorm I : ℝ))
    (originalSupportedResidueTraceScalar_fractional C E k V hV hj ha)
  have hc : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (originalSupportedResidueTraceScalar C E k V hV hj ha)) : ℝ) =
      ∏ w : InfinitePlace K,
        ‖w.embedding (originalSupportedResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm,
      mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply, InfinitePlace.norm_embedding_eq]
  simpa only [map_mul, map_one, Rat.cast_mul, Rat.cast_one, hc] using h

/-- (F), log-norm form: the exact shape of
`originalAdjunctionCanonicalScalar_logNormProduct` (used as `hfinite` in
`actualRRHorizontalConstant_canonical_restriction`), with c′ in place of c. -/
theorem originalSupportedResidueTraceScalar_logNormProduct :
    Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
      Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalAdjunctionDualQuotientDet C E) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
    -(∑ w : InfinitePlace K, (w.mult : ℝ) *
      Real.log ‖w.embedding (originalSupportedResidueTraceScalar C E k V hV hj ha)‖) := by
  have hB : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates
        (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice)))
  have hW : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalAdjunctionDualQuotientDet C E) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates (originalAdjunctionDualQuotientDet C E))))
  have hc (w : InfinitePlace K) :
      ‖w.embedding (originalSupportedResidueTraceScalar C E k V hV hj ha)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr
      (originalSupportedResidueTraceScalar_ne_zero C E k V hV hj ha))
  have h := congrArg Real.log (originalSupportedResidueTraceScalar_normProduct C E k V hV hj ha)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hc w)))
    (mul_ne_zero hB hW), Real.log_mul hB hW,
    Real.log_prod (fun w _ => pow_ne_zero _ (hc w)), Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith only [h]

/-- Codex's own (F), `actualHorizontalSupportedResidueTraceScalar_product`, is on
its pullback-unit carrier DB′. Transported to OUR DB through Codex's computed
unit-carrier determinant d (`span{d} · DB′ = DB`): span{c′_Codex · d⁻¹} · DB · DW = 1. -/
theorem actualHorizontalSupportedResidueTraceScalar_product_originalDB :
    Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha *
        (actualHorizontalSupportedUnitDetScalar C E)⁻¹} *
      (((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
          Submodule (𝓞 K) K) *
        (originalAdjunctionDualQuotientDet C E : Submodule (𝓞 K) K)) = 1 := by
  have h := actualHorizontalSupportedResidueTraceScalar_product C E k V hV hj ha
  have hd := actualHorizontalSupportedUnitDetScalar_product C E
  have hd0 := actualHorizontalSupportedUnitDetScalar_ne_zero C E
  have hinv : Submodule.span (𝓞 K) {(actualHorizontalSupportedUnitDetScalar C E)⁻¹} *
      Submodule.span (𝓞 K) {actualHorizontalSupportedUnitDetScalar C E} = 1 := by
    rw [supportedTraceAdapter_span_mul, inv_mul_cancel₀ hd0,
      ← Submodule.one_eq_span]
  change Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha *
      (actualHorizontalSupportedUnitDetScalar C E)⁻¹} *
    (((actualHorizontalUnitH0DetData C E).lattice : Submodule (𝓞 K) K) *
      ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K)) = 1
  rw [← hd, ← supportedTraceAdapter_span_mul]
  calc _ = Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha} *
        (Submodule.span (𝓞 K) {(actualHorizontalSupportedUnitDetScalar C E)⁻¹} *
          Submodule.span (𝓞 K) {actualHorizontalSupportedUnitDetScalar C E}) *
        (((actualHorizontalSupportedUnitH0DetData C E).lattice : Submodule (𝓞 K) K) *
          ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K)) := by
        simp only [mul_assoc]
    _ = 1 := by rw [hinv, mul_one, h]

/-- c′ (our-DB basis) and Codex's c′ · d⁻¹ generate the same 𝓞 K-submodule. -/
theorem originalSupportedResidueTraceScalar_span_eq_codex :
    Submodule.span (𝓞 K) {originalSupportedResidueTraceScalar C E k V hV hj ha} =
      Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha *
        (actualHorizontalSupportedUnitDetScalar C E)⁻¹} := by
  have h1 := originalSupportedResidueTraceScalar_product C E k V hV hj ha
  have h2 := actualHorizontalSupportedResidueTraceScalar_product_originalDB C E k V hV hj ha
  set X := (((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
      Submodule (𝓞 K) K) * (originalAdjunctionDualQuotientDet C E : Submodule (𝓞 K) K))
  set a := Submodule.span (𝓞 K) {originalSupportedResidueTraceScalar C E k V hV hj ha}
  set b := Submodule.span (𝓞 K) {actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha *
        (actualHorizontalSupportedUnitDetScalar C E)⁻¹}
  calc a = a * (b * X) := by rw [h2, mul_one]
    _ = b * (a * X) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
    _ = b := by rw [h1, mul_one]

variable (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))

/-- Our pairing scalar c and the trace scalar c′ generate the SAME fractional
ideal (both invert DB · DW). -/
theorem originalAdjunctionCanonicalScalar_spanSingleton_eq_trace :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (originalAdjunctionCanonicalScalar C E hO) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰
        (originalSupportedResidueTraceScalar C E k V hV hj ha) := by
  have h1 := originalAdjunctionCanonicalScalar_fractional C E hO
  have h2 := originalSupportedResidueTraceScalar_fractional C E k V hV hj ha
  have hX : ((ActualRR.fractionalCoordinates
          (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) *
        (ActualRR.fractionalCoordinates (originalAdjunctionDualQuotientDet C E) :
          FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  exact mul_right_cancel₀ hX (h1.trans h2.symm)

/-- Hence c = u • c′ for a global unit u of 𝓞 K. -/
theorem originalAdjunctionCanonicalScalar_eq_unit_smul_trace :
    ∃ u : (𝓞 K)ˣ, u • originalAdjunctionCanonicalScalar C E hO =
      originalSupportedResidueTraceScalar C E k V hV hj ha :=
  (FractionalIdeal.spanSingleton_eq_spanSingleton).mp
    (originalAdjunctionCanonicalScalar_spanSingleton_eq_trace C E k V hV hj ha hO)

/-- The Archimedean norm products of c and c′ agree (finite data only). -/
theorem originalAdjunctionCanonicalScalar_normProduct_eq_trace :
    (∏ w : InfinitePlace K, ‖w.embedding (originalAdjunctionCanonicalScalar C E hO)‖ ^ w.mult) =
      ∏ w : InfinitePlace K,
        ‖w.embedding (originalSupportedResidueTraceScalar C E k V hV hj ha)‖ ^ w.mult := by
  have h1 := originalAdjunctionCanonicalScalar_normProduct C E hO
  have h2 := originalSupportedResidueTraceScalar_normProduct C E k V hV hj ha
  have hB : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates
        (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice)))
  have hW : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalAdjunctionDualQuotientDet C E) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates (originalAdjunctionDualQuotientDet C E))))
  exact mul_right_cancel₀ (mul_ne_zero hB hW) (h1.trans h2.symm)

#print axioms originalSupportedResidueTraceScalar_logNormProduct
#print axioms actualHorizontalSupportedResidueTraceScalar_product_originalDB
#print axioms originalSupportedResidueTraceScalar_span_eq_codex
#print axioms originalAdjunctionCanonicalScalar_eq_unit_smul_trace
#print axioms originalAdjunctionCanonicalScalar_normProduct_eq_trace
end ArithCoh.Faltings.RiemannRochConstruction
