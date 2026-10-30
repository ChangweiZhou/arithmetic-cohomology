import FaltingsRRHorizontalTraceAdjunctionFrame

/-! Phase A3, determinant step of `ActualRRTraceAdjunctionFrameIdentity`.

The datum frame norm is `‖det M‖`, with `M a k = c (π a) (ev (π a) (b k)) / w (π a)`,
and the residue frame norm QW is `‖det N‖ · ∏ OtherG` with
`N a k = L (π a) (DB k)` (native generic evaluation at the fixed chart).
If at every support point `j` the row of `M` is the row of `N` times a scalar
`λ j` with `‖λ j‖ = OtherG j · exp (ρ j)`, then `log ‖det M‖ − log QW = Σ_j ρ j`.

This file proves exactly that algebraic reduction (generic in the coordinate
datum `c, w` and the exponents `ρ`), and its instance at the datum of the
frame identity: `actualRRTraceAdjunctionFrameIdentity_of_pointFactor`. -/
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
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier
local notation "hS" => arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf E.ι) E.cartier
local instance frameDetGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance frameDetGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance frameDetGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
attribute [local instance] coordinateAlgebra

section OnePlace
variable (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance frameDetTopology :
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
  (c : ∀ j : actualHorizontalResidueSupportIndex C E σ,
    GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve σ
        (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier))
      (primeHorizontalOriginalPoint C.toProjectiveFlatRelativeCurve E σ j).val ≃ₗ[ℂ] ℂ)
  (w : actualHorizontalResidueSupportIndex C E σ → ℝ) (hw : ∀ j, 0 < w j)
  (ρ : actualHorizontalResidueSupportIndex C E σ → ℝ)

/-- The per-point factor condition: the datum row at the support point `j`
is the native generic-evaluation row times a scalar of norm `OtherG j · exp (ρ j)`. -/
def ActualRRTraceFrameRowFactor (j : actualHorizontalResidueSupportIndex C E σ) : Prop :=
  letI : Algebra K ℂ := σ.toAlgebra
  ∃ l : ℂ, ‖l‖ = actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected j *
      Real.exp (ρ j) ∧
    ∀ m : Fin (actualHorizontalResidueH0DetData C E).rank,
      c j (actualRRRestrictionPointEvaluation C₀ E σ S j
          (originalSupportedCanonicalPointBasis C₀ E S hS σ m)) / (w j : ℂ) =
        l * actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ j
          ((actualHorizontalResidueH0DetData C E).basis m)

/-- **Determinant step.** Row factors at every support point give
`log ‖det M‖ − log QW = Σ_j ρ j`. -/
theorem actualRRTraceFrame_log_of_rowFactor
    (hrow : ∀ j, ActualRRTraceFrameRowFactor C E σ hSmooth P A hConnected k V hV hj ha c w ρ j) :
    Real.log ‖(actualRRSupportFrameMetricMatrix C₀ E σ S hS c w hw).det‖ -
        Real.log (actualRRHorizontalResidueNativeFrameNorm C E σ hSmooth P A hConnected
          k V hV hj ha) =
      (letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
      ∑ j : actualHorizontalResidueSupportIndex C E σ, ρ j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  choose l hl hrowEq using hrow
  let π : Fin (actualHorizontalResidueH0DetData C E).rank ≃
      actualHorizontalResidueSupportIndex C E σ :=
    actualRRSupportFramePointIndex C₀ E σ S hS c w hw
  let Nm := actualHorizontalResidueNativePointMatrix C E σ k V hV hj ha π
    (fun m => (actualHorizontalResidueH0DetData C E).basis m)
  have hM : actualRRSupportFrameMetricMatrix C₀ E σ S hS c w hw =
      Matrix.of (fun a m => l (π a) * Nm a m) := by
    ext a m
    rw [actualRRSupportFrameMetricMatrix_apply, Matrix.of_apply]
    exact hrowEq (π a) m
  have hdetM : (actualRRSupportFrameMetricMatrix C₀ E σ S hS c w hw).det =
      (∏ a, l (π a)) * Nm.det := by
    rw [hM]
    exact Matrix.det_mul_column (fun a => l (π a)) Nm
  have hne := actualRRSupportFrameMetricMatrix_det_ne_zero C₀ E σ S hS c w hw
  rw [hdetM] at hne
  have hNne : Nm.det ≠ 0 := right_ne_zero_of_mul hne
  have hQW : actualRRHorizontalResidueNativeFrameNorm C E σ hSmooth P A hConnected k V hV hj ha =
      ‖Nm.det‖ * ∏ a, actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (π a) := by
    rw [actualRRHorizontalResidueNativeFrameNorm_eq_sqrt C E σ hSmooth P A hConnected k V hV hj ha π
      (Equiv.refl _)]
    exact actualHorizontalResidueNativePointGram_volume C E σ hSmooth P A hConnected k V hV hj ha π _
  have hG : ∀ a, 0 < actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (π a) :=
    fun a => actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected (π a)
  rw [hdetM, hQW, norm_mul, norm_prod, Real.log_mul (by
      rw [Finset.prod_ne_zero_iff]; intro a _; rw [hl]
      exact (mul_pos (hG a) (Real.exp_pos _)).ne') (norm_ne_zero_iff.mpr hNne),
    Real.log_mul (norm_ne_zero_iff.mpr hNne)
      (Finset.prod_ne_zero_iff.mpr (fun a _ => (hG a).ne')),
    Real.log_prod (fun a _ => by rw [hl]; exact (mul_pos (hG a) (Real.exp_pos _)).ne'),
    Real.log_prod (fun a _ => (hG a).ne')]
  have hterm : ∀ a, Real.log ‖l (π a)‖ =
      Real.log (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (π a)) +
        ρ (π a) := by
    intro a
    rw [hl, Real.log_mul (hG a).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [hterm, Finset.sum_add_distrib]
  rw [show (∑ j : actualHorizontalResidueSupportIndex C E σ, ρ j) = ∑ a, ρ (π a) from
    (Equiv.sum_comp π ρ).symm]
  ring

end OnePlace

end ArithCoh.Faltings.RiemannRochConstruction

/-! ### Instance at the frame identity -/
set_option quotPrecheck false
open CategoryTheory NumberField Module
open ArithCoh.DRR ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators nonZeroDivisors
local macro "frameDetLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "frameDetGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
variable (omega_rel : ((frameDetLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (frameDetLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (p : ((frameDetLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (frameDetLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (frameDetLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "hS" => arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Lω" => (frameDetLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (frameDetLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "Pp" => (frameDetLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (frameDetLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "T" => sheafTensor Lω Pp
local notation "e" => actualRRHorizontalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega
local notation "dω" => fun (w : InfinitePlace K) => (frameDetGreen% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
    omega_rel.1 omega_rel.1.support.toList
local notation "dP" => fun (w : InfinitePlace K) => (frameDetGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p
local notation "dT" => fun (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) => (frameDetGreen% actualRRTensorPointGreenDatum)
  C₀ w.embedding Lω Pp hLω hPp q (dω w q) (dP w q)
local notation "dScale" => fun (w : InfinitePlace K) => actualRRDatumExpScale C₀ T w.embedding (omega_rel.2 w) (dT w)
local notation "dS" => fun (w : InfinitePlace K) => actualRRDatumPullback C₀ e w.embedding (dScale w)

attribute [local instance] coordinateAlgebra
local instance frameDetGenericField' : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance frameDetGenericFinite' : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E

/-- The row-factor condition at the support point `j` over `w`, for the datum
metric of the frame identity and the fixed residue chart, with exponent the
pointwise ω-ratio. -/
def ActualRRTraceFramePointFactor (w : InfinitePlace K)
    (j : actualHorizontalResidueSupportIndex C E w.embedding) : Prop :=
  ActualRRTraceFrameRowFactor C E w.embedding hSmooth (P w) (A w) (hConnected w)
    (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
    (frrResidueChart C E).hj (frrResidueChart C E).ha
    (fun j => (frameDetGreen% ActualRRPointGreenDatum.coordinate)
      ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
    (fun j => (frameDetGreen% ActualRRPointGreenDatum.coefficient)
      ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
    (fun j => actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w j) j

/-- **Frame identity from row factors.** -/
theorem actualRRTraceAdjunctionFrameIdentity_of_pointFactor (w : InfinitePlace K)
    (hrow : ∀ j, ActualRRTraceFramePointFactor C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w j) :
    ActualRRTraceAdjunctionFrameIdentity C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w := by
  unfold ActualRRTraceAdjunctionFrameIdentity actualRRDatumRestrictionFrameNorm frrResidueFrameNorm
  exact actualRRTraceFrame_log_of_rowFactor C E w.embedding hSmooth (P w) (A w) (hConnected w)
    (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
    (frrResidueChart C E).hj (frrResidueChart C E).ha
    (fun j => (frameDetGreen% ActualRRPointGreenDatum.coordinate)
      ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
    (fun j => (frameDetGreen% ActualRRPointGreenDatum.coefficient)
      ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
    (fun j => (frameDetGreen% ActualRRPointGreenDatum.coefficient_pos)
      ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
    (fun j => actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w j) hrow

end ArithCoh.Faltings.RiemannRochConstruction
