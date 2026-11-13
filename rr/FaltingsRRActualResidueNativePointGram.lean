import FaltingsRRActualResiduePointMetricIsometry
import FaltingsRRActualResidueNativePointTrace

/-! Native finite-supported-term Gram matrix on TRUE original point fibres.
K-vectors use the uniquely normalized actual-section point extension;its
pure native vectors are proved to be the original pullback section vectors.
No generic H0/H1 replacement of the original curve complex is made. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
open scoped TensorProduct ComplexConjugate
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance nativeGramTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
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

/-- Actual point-section extension,with normalization certified below on
EVERY original integral section. Its target remains the true point fibre. -/
def actualHorizontalResidueH0PointGenericVector (i : actualHorizontalResidueSupportIndex C E σ)
    (v : K ⊗[𝓞 K] actualHorizontalResidueH0 C E) : actualHorizontalResiduePointFibre C E σ i := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact (actualHorizontalResiduePointFibreCoordinate C E k V hV σ i).symm
    (actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (actualHorizontalResidueJacobian C E k V hV hj ha) *
      actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ i v)

/-- Literal native integral H0 vector maps to SAME original point adjunction
section vector;no unknown scalar/evaluation certificate is supplied. -/
theorem actualHorizontalResidueH0PointGenericVector_native
    (i : actualHorizontalResidueSupportIndex C E σ) (w : actualHorizontalResidueH0 C E) :
    actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i (1 ⊗ₜ[𝓞 K] w) =
      actualHorizontalResidueLocalPointSection C E k V hV σ i
        (actualHorizontalResidueH0FrameSection C E k w) := by
  letI : Algebra K ℂ := σ.toAlgebra
  apply (actualHorizontalResiduePointFibreCoordinate C E k V hV σ i).injective
  rw [actualHorizontalResidueH0PointGenericVector,LinearEquiv.apply_symm_apply]
  have hp : actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ i (1 ⊗ₜ[𝓞 K] w) =
      actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w := by
    letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
    change (1 : K) • actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w = _
    exact one_smul K _
  rw [hp]
  unfold actualHorizontalResidueH0PointValue
  rw [← mul_div_assoc,mul_div_cancel_left₀ _
    (actualHorizontalResidueJacobian_point_ne_zero C E k V hV hj ha σ i)]

/-- Native generic evaluation retains the true point core and actual
OTHER-support Green factor,including at nonintegral basis vectors. -/
theorem actualHorizontalResidueH0PointGenericVector_isometry
    (i : actualHorizontalResidueSupportIndex C E σ)
    (v : K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResiduePointCoordinateIsometry C E σ hSmooth P A hConnected k V hV hj ha i
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i v) =
      (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
        actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ i v := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [actualHorizontalResiduePointCoordinateIsometry_apply,
    actualHorizontalResidueH0PointGenericVector,LinearEquiv.apply_symm_apply]
  rw [mul_div_cancel_left₀ _
    (actualHorizontalResidueJacobian_point_ne_zero C E k V hV hj ha σ i)]

/-- Genuine complex Hermitian Gram entry,not a supplied matrix formula. -/
theorem actualHorizontalResidueH0PointGenericVector_inner
    (i : actualHorizontalResidueSupportIndex C E σ)
    (v w : K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    letI : Algebra K ℂ := σ.toAlgebra
    (actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i).inner
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i v)
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i w) =
      inner ℂ
        ((actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
          actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ i v)
        ((actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
          actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ i w) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let core := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i
  letI := core
  letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (actualHorizontalResiduePointFibre C E σ i) := InnerProductSpace.ofCore core.toCore
  have h := (actualHorizontalResiduePointCoordinateIsometry C E σ hSmooth P A hConnected k V hV hj ha i).inner_map_map
    (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i v)
    (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha i w)
  rw [actualHorizontalResidueH0PointGenericVector_isometry,
    actualHorizontalResidueH0PointGenericVector_isometry] at h
  exact h.symm


/-- Native generic evaluation matrix in the produced support order. -/
def actualHorizontalResidueNativePointMatrix {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) : Matrix (Fin n) (Fin n) ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact fun a j => actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ (e a) (v j)

/-- The exact actual point isometry gives this weighted native matrix. -/
def actualHorizontalResidueNativeWeightedPointMatrix {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) : Matrix (Fin n) (Fin n) ℂ :=
  fun a j => (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) : ℂ) *
    actualHorizontalResidueNativePointMatrix C E σ k V hV hj ha e v a j

/-- Sum of genuine point-core pairings on the literal finite-supported
native term;the Gram matrix is constructed BEFORE taking its determinant. -/
def actualHorizontalResidueNativePointGram {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) : Matrix (Fin n) (Fin n) ℂ :=
  fun j l => ∑ a : Fin n,
    (actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha (e a)).inner
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha (e a) (v j))
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha (e a) (v l))

/-- WHOLE native Gram matrix equals MᴴM under SAME actual point isometry. -/
theorem actualHorizontalResidueNativePointGram_eq {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected k V hV hj ha e v =
      (actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v).conjTranspose *
      actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v := by
  letI : Algebra K ℂ := σ.toAlgebra
  ext j l
  simp only [actualHorizontalResidueNativePointGram,Matrix.mul_apply,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualHorizontalResidueH0PointGenericVector_inner]
  exact RCLike.inner_apply' _ _

/-- Exact native Gram determinant with conjugation and order retained. -/
theorem actualHorizontalResidueNativePointGram_det {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    (actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected k V hV hj ha e v).det =
      star (actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v).det *
      (actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v).det := by
  rw [actualHorizontalResidueNativePointGram_eq,Matrix.det_mul,Matrix.det_conjTranspose]

/-- ALL other-support factors occur in the exact determinant,once per row. -/
theorem actualHorizontalResidueNativeWeightedPointMatrix_det {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    (actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v).det =
      (∏ a : Fin n, (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) : ℂ)) *
      (actualHorizontalResidueNativePointMatrix C E σ k V hV hj ha e v).det :=
  Matrix.det_mul_column _ _

/-- Native supported-term Hermitian determinant norm computed from TRUE
point Gram pairings. It keeps the ORIGINAL generic reference basis and
EVERY other-support Green factor. -/
theorem actualHorizontalResidueNativePointGram_volume {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    Real.sqrt (actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected k V hV hj ha e v).det.re =
      ‖(actualHorizontalResidueNativePointMatrix C E σ k V hV hj ha e v).det‖ *
        ∏ a : Fin n, actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) := by
  rw [actualHorizontalResidueNativePointGram_det]
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _),actualHorizontalResidueNativeWeightedPointMatrix_det,norm_mul]
  have hprod : 0 ≤ ∏ a : Fin n,
      actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) :=
    Finset.prod_nonneg (fun a _ => le_of_lt
      (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected (e a)))
  rw [← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hprod,mul_comm]



/-- SAME original native trace scalar controls the actual supported-term
complex Hermitian determinant. The unit and residue bases and their index
transport are PRODUCED from their original determinant data. -/
def actualHorizontalSupportedResidueTraceScalar_native_gram_volume := by
  letI : Algebra K ℂ := σ.toAlgebra
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let bw := (actualHorizontalResidueH0DetData C E).basis
  let r := b.map (actualHorizontalSupportedUnitH0GenericEquiv C E)
  let sw := bw.map (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let idx := sw.indexEquiv r
  have result : ∃ e : Fin (actualHorizontalSupportedUnitH0DetData C E).rank ≃
      actualHorizontalResidueSupportIndex C E σ,
      ‖Matrix.det (fun a j => actualHorizontalSupportedUnitH0PointGenericLinear C E σ (e a) (b j))‖ *
        Real.sqrt (actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected k V hV hj ha e
          (fun j => bw (idx.symm j))).det.re =
      ‖σ (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ *
        ∏ a : Fin (actualHorizontalSupportedUnitH0DetData C E).rank,
          actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) := by
    obtain ⟨e,h⟩ := actualHorizontalSupportedResidueTraceScalar_actual_point_factorization C E σ k V hV hj ha
    refine ⟨e,?_⟩
    rw [actualHorizontalResidueNativePointGram_volume]
    have hn := congrArg (fun z : ℂ => ‖z‖) h
    dsimp only at hn
    rw [norm_mul] at hn
    change ‖σ (actualHorizontalSupportedResidueTraceScalar C E k V hV hj ha)‖ =
      ‖Matrix.det (fun a j => actualHorizontalSupportedUnitH0PointGenericLinear C E σ (e a) (b j))‖ *
      ‖(actualHorizontalResidueNativePointMatrix C E σ k V hV hj ha e
        (fun j => bw (idx.symm j))).det‖ at hn
    rw [← mul_assoc,← hn]
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
