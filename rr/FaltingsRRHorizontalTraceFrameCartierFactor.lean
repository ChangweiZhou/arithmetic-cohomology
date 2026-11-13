import FaltingsRRHorizontalTraceFrameAssembly
import FaltingsRRActualCanonicalSupportedPointCore
import FaltingsRRActualSupportedOriginalGreenCoefficient
import FaltingsRRActualCartierGreenMetricCovariance
import FaltingsRRActualCanonicalResidueMetric
import FaltingsRRHorizontalResidueGreenSymmetry
import FaltingsRRHorizontalTraceFrameCartierFactorGreen

/-! Phase A3, (R3): the O(E) factor of `ActualRRTraceFramePointNorm`.

At a support point `i` over `w` the two point metrics on O(E) are
* ours: `actualRRPrimePositivePointGreenDatum` (coordinate forced by the original
  O(-E) ⊗ O(E) evaluation, coefficient `(coef · OtherG_ordered)⁻¹`), and
* Codex's: `CanonicalCartierTensor.canonicalInversePointCore … H` on the original
  inverse-Cartier line at the Codex support point `pa`, with the chart
  `supportAdjunctionChart` at the fixed residue chart, `W = C.embedding⁻¹ D.V`,
  and `H = exp ρ / ‖δ‖ · OtherG`.

`ActualRRTraceFrameCartierFactor w i` states that they agree under the point map of
`actualRRHorizontalInverseFixedPositiveIso`. This file proves:
* (c) `actualRRCartierFactor_otherGreen_eq`: the ordered and indexed other-point
  Green products agree (a reindexing);
* `actualRRCartierFactor_coefficient`: the dP coefficient at the support point;
* `actualRRCartierFactor_positive_dual`: the positive coordinate is dual to the
  negative one under the original evaluation;
* `actualRRTraceFrameCartierFactor_of_unit`: the factor statement from its value at
  the single Codex unit vector. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open scoped Classical BigOperators TensorProduct
local macro "cfLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfResMetric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualCanonicalResidueMetric
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "dCoord" => (cfGreen% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (cfGreen% ActualRRPointGreenDatum.coefficient)
local notation "dCoeffPos" => (cfGreen% ActualRRPointGreenDatum.coefficient_pos)
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Generic linear algebra -/
namespace TraceFrameCartierFactor

/-- Two "weighted coordinate" norms which agree at one nonzero vector agree
everywhere. -/
theorem weighted_eq_of_one {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℂ F₁]
    [AddCommGroup F₂] [Module ℂ F₂] (φ : F₂ ≃ₗ[ℂ] F₁) (c₁ : F₁ ≃ₗ[ℂ] ℂ) (c₂ : F₂ ≃ₗ[ℂ] ℂ)
    (H₁ H₂ : ℝ) (t₀ : F₂) (ht₀ : c₂ t₀ = 1) (h : ‖c₁ (φ t₀)‖ / H₁ = ‖c₂ t₀‖ * H₂)
    (t : F₂) : ‖c₁ (φ t)‖ / H₁ = ‖c₂ t‖ * H₂ := by
  have ht : t = c₂ t • t₀ := by
    apply c₂.injective
    rw [map_smul, ht₀, smul_eq_mul, mul_one]
  rw [ht, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    mul_div_assoc, h, ht₀, norm_one]
  ring

end TraceFrameCartierFactor

open TraceFrameCartierFactor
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
  (p : ((cfLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (cfLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (cfLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "Pp" => (cfLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "PB" => fun (w : InfinitePlace K) =>
  Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "dP" => fun (w : InfinitePlace K) => (cfGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p
local notation "q[" w "," j "]" => (cfOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp (InfinitePlace.embedding w) j
attribute [local instance] coordinateAlgebra
local instance cfGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance cfGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance cfGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

variable (w : InfinitePlace K)

/-! ### (c) The ordered and the indexed other-point Green products -/

/-- The ordered point at `j` is the original point at the matching index. -/
theorem actualRRCartierFactor_ordered_point
    (k : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length) :
    letI : Algebra K ℂ := w.embedding.toAlgebra
    letI : Fintype (actualHorizontalResidueSupportIndex C E w.embedding) := Fintype.ofFinite _
    q[w,k] = actualHorizontalResidueSupportPoint C E w.embedding
      ((Fintype.equivFin (actualHorizontalResidueSupportIndex C E w.embedding)).symm
        (Fin.cast (by simp only [primeHorizontalOrderedPoints, List.length_ofFn]) k)) := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  letI : Fintype (actualHorizontalResidueSupportIndex C E w.embedding) := Fintype.ofFinite _
  change (primeHorizontalOrderedPoints C₀ E w.embedding).get k = _
  simp only [primeHorizontalOrderedPoints, List.get_eq_getElem, List.getElem_ofFn]
  rfl

/-- **(c)** Our ordered other-point Green product at `j` is Codex's indexed one at
`i`, whenever the two support points agree. -/
theorem actualRRCartierFactor_otherGreen_eq
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length)
    (i : actualHorizontalResidueSupportIndex C E w.embedding)
    (h : q[w,j] = actualHorizontalResidueSupportPoint C E w.embedding i) :
    (cfFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
        (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (hSmooth := hSmooth) (P := P w) (A := A w)
        (hConnected := hConnected w) j =
      actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
        (hConnected w) i := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  letI : Fintype (actualHorizontalResidueSupportIndex C E w.embedding) := Fintype.ofFinite _
  rw [actualHorizontalResidueOtherGreenProduct_eq_ite C E w.embedding hSmooth (P w) (A w)
    (hConnected w) i]
  rw [cfFibre% actualRRHorizontalAffine_otherOriginalGreenProduct.eq_1]
  let e : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length ≃
      actualHorizontalResidueSupportIndex C E w.embedding :=
    (finCongr (by simp only [primeHorizontalOrderedPoints, List.length_ofFn])).trans
      (Fintype.equivFin (actualHorizontalResidueSupportIndex C E w.embedding)).symm
  refine Fintype.prod_equiv e _ _ (fun k => ?_)
  have hk : q[w,k] = actualHorizontalResidueSupportPoint C E w.embedding (e k) :=
    actualRRCartierFactor_ordered_point C hregular hdim p hp w k
  rw [hk, h]

/-! ### The dP datum at a support point -/

/-- The dP coefficient at the support point `i`, read at an ordered index `j`
of the same point. -/
theorem actualRRCartierFactor_coefficient
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length)
    (i : actualHorizontalResidueSupportIndex C E w.embedding)
    (h : q[w,j] = primeHorizontalOriginalPoint C₀ E w.embedding i) :
    dCoeff ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i)) =
      ((cfPoint% actualRRHorizontalPointOriginalGreenCoefficient)
          (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
          (hConnected := hConnected w) *
        actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
          (hConnected w) i)⁻¹ := by
  rw [← h, (cfResMetric% actualRRPositiveCoefficient_at_support) C₀ hregular hdim hSmooth w
    (P w) (A w) (hConnected w) p hp j,
    actualRRCartierFactor_otherGreen_eq C hregular hdim hSmooth P A hConnected p hp w j i h]

/-! ### Codex's inverse-Cartier point metric at the support point -/
section Codex
variable (i : actualHorizontalResidueSupportIndex C
  ((cfLines% actualRRHorizontalCartier) C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding)

/-- The actual adjunction chart at the support point (fixed residue chart). -/
def actualRRCartierFactorChart :=
  CanonicalSupportedPointCore.supportAdjunctionChart C E w.embedding hSmooth (frrResidueChart C E).k
    (frrResidueChart C E).V (frrResidueChart C E).hj (frrResidueChart C E).ha i

/-- The actual principal section at the support point. -/
def actualRRCartierFactorPrincipal :=
  CanonicalSupportedPointCore.supportPrincipalSection C E w.embedding hSmooth (frrResidueChart C E).k
    (frrResidueChart C E).V (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha i

local notation "D" => actualRRCartierFactorChart C hregular hdim hSmooth p hp w i
local notation "g" => actualRRCartierFactorPrincipal C hregular hdim hSmooth p hp w i
local notation "Ug" => (complexFibre C₀ (InfinitePlace.embedding w)).basicOpen g

theorem actualRRCartierFactorPrincipal_spec :
    (actualHorizontalResidueSupportPoint C E w.embedding i).val default ∈ Ug ∧
    Ug ≤ (D).dom ∧
    Ug ≤ cotangentFrameDom C₀ w.embedding hSmooth (actualHorizontalResidueSupportPoint C E w.embedding i) :=
  CanonicalSupportedPointCore.supportPrincipalSection_spec C E w.embedding hSmooth (frrResidueChart C E).k
    (frrResidueChart C E).V (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha i

/-- Codex's lift of the support point to the principal open. -/
def actualRRCartierFactorLift :=
  NativeGreenScalar.nativeSupportLift C E w.embedding i Ug
    (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).1

local notation "q₀" => actualRRCartierFactorLift C hregular hdim hSmooth p hp w i

/-- Codex's arithmetic support point `pa`. -/
def actualRRCartierFactorPa : Spec (CommRingCat.of ℂ) ⟶ C.X :=
  ((q₀).val ≫ (Ug).ι) ≫ complexFibreι C₀ w.embedding

local notation "pa" => actualRRCartierFactorPa C hregular hdim hSmooth p hp w i

theorem actualRRCartierFactorPa_eq :
    pa = (primeHorizontalOriginalPoint C₀ E w.embedding i).val ≫ complexFibreι C₀ w.embedding := by
  have h := congrArg Subtype.val (complexRationalPointLift_inclusion C₀ w.embedding Ug
    (actualHorizontalResidueSupportPoint C E w.embedding i)
    (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).1)
  change (q₀).val ≫ (Ug).ι = (actualHorizontalResidueSupportPoint C E w.embedding i).val at h
  change ((q₀).val ≫ (Ug).ι) ≫ complexFibreι C₀ w.embedding = _
  rw [h]
  rfl

/-- `W = C.embedding⁻¹ D.V`. -/
def actualRRCartierFactorOpen : C.X.Opens := C.embedding ⁻¹ᵁ (D).V

local notation "W" => actualRRCartierFactorOpen C hregular hdim hSmooth p hp w i

theorem actualRRCartierFactorOpen_frame :
    W ≤ actualResidueFrameOpen C E ((D).j, (D).a, (frrResidueChart C E).k.2.2) :=
  CanonicalSupportedPointCore.supportAdjunctionChart_frame C E w.embedding hSmooth (frrResidueChart C E).k
    (frrResidueChart C E).V (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha i

theorem actualRRCartierFactorOpen_cartier :
    W ≤ lineInverseCover (immersionIdealSheaf (E).ι) (E).cartier (frrResidueChart C E).k.2.2 :=
  (actualRRCartierFactorOpen_frame C hregular hdim hSmooth p hp w i).trans inf_le_right

theorem actualRRCartierFactorPa_range : Set.range pa ⊆ (W : Set C.X) := by
  rintro _ ⟨y, rfl⟩
  exact ((complexFibre C₀ w.embedding).basicOpen_le g) (((q₀).val y).property)

/-- The lift of `pa` to `W`. -/
def actualRRCartierFactorPW : Spec (CommRingCat.of ℂ) ⟶ (W).toScheme :=
  IsOpenImmersion.lift (W).ι pa (by simpa using actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w i)

theorem actualRRCartierFactorPW_fac :
    actualRRCartierFactorPW C hregular hdim hSmooth p hp w i ≫ (W).ι = pa :=
  IsOpenImmersion.lift_fac _ _ _

/-- Codex's ambient lift of the original Cartier frame. -/
def actualRRCartierFactorAmbient :=
  CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E w.embedding hSmooth D
    (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i)

/-- δ: the point value of the differential of the Cartier frame lift. -/
def actualRRCartierFactorDelta : ℂ :=
  originalPointEvaluation (complexFibreMap C₀ w.embedding) Ug q₀
    (((cotangentFrame C₀ w.embedding hSmooth (actualHorizontalResidueSupportPoint C E w.embedding i)).mono
        (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).2.2).e Ug le_rfl
      (originalDifferential C w.embedding hSmooth D g
        (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).2.1
        (actualRRCartierFactorAmbient C hregular hdim hSmooth p hp w i)))

theorem actualRRCartierFactorDelta_ne_zero :
    actualRRCartierFactorDelta C hregular hdim hSmooth p hp w i ≠ 0 :=
  actualPoint_differential_ne_zero C w.embedding hSmooth D g
    (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).2.1
    (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).2.2 q₀
    (actualRRCartierFactorAmbient C hregular hdim hSmooth p hp w i)
    (SupportedOriginalTensorMetric.actualSupportedCartierJacobian_ne_zero C E w.embedding hSmooth i D
      (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_frame C hregular hdim hSmooth p hp w i) g
      (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).1
      (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).2.1)

/-- Codex's weight `H = exp ρ / ‖δ‖ · OtherG`. -/
def actualRRCartierFactorH : ℝ :=
  Real.exp (OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E w.embedding hSmooth i
      (P w) (A w) (hConnected w)) /
    ‖actualRRCartierFactorDelta C hregular hdim hSmooth p hp w i‖ *
    actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w) (hConnected w) i

theorem actualRRCartierFactorH_pos : 0 < actualRRCartierFactorH C hregular hdim hSmooth P A hConnected p hp w i :=
  mul_pos (div_pos (Real.exp_pos _)
      (norm_pos_iff.mpr (actualRRCartierFactorDelta_ne_zero C hregular hdim hSmooth p hp w i)))
    (actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w) (hConnected w) i)

/-- Codex's point coordinate (the canonical dual coordinate of the Cartier frame). -/
def actualRRCartierFactorCoordinate :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf (E).ι) (E).cartier) pa ≃ₗ[ℂ] ℂ :=
  CanonicalCartierTensor.canonicalInversePointCoordinate C E pa W
    (actualRRCartierFactorPW C hregular hdim hSmooth p hp w i)
    (actualRRCartierFactorPW_fac C hregular hdim hSmooth p hp w i)
    (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i)

/-- Codex's Hermitian core `cG`. -/
def actualRRCartierFactorCore :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf (E).ι) (E).cartier) pa) :=
  CanonicalCartierTensor.canonicalInversePointCore C E pa W
    (actualRRCartierFactorPW C hregular hdim hSmooth p hp w i)
    (actualRRCartierFactorPW_fac C hregular hdim hSmooth p hp w i)
    (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i)
    (actualRRCartierFactorH C hregular hdim hSmooth P A hConnected p hp w i)
    (actualRRCartierFactorH_pos C hregular hdim hSmooth P A hConnected p hp w i)

theorem actualRRCartierFactorCore_norm
    (t : GeometricComplexPointFibre (lineInverse (immersionIdealSheaf (E).ι) (E).cartier) pa) :
    coreNorm (actualRRCartierFactorCore C hregular hdim hSmooth P A hConnected p hp w i) t =
      ‖actualRRCartierFactorCoordinate C hregular hdim hSmooth p hp w i t‖ *
        actualRRCartierFactorH C hregular hdim hSmooth P A hConnected p hp w i :=
  CanonicalCartierTensor.canonicalInversePointCore_norm C E pa W
    (actualRRCartierFactorPW C hregular hdim hSmooth p hp w i)
    (actualRRCartierFactorPW_fac C hregular hdim hSmooth p hp w i)
    (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i)
    (actualRRCartierFactorH C hregular hdim hSmooth P A hConnected p hp w i)
    (actualRRCartierFactorH_pos C hregular hdim hSmooth P A hConnected p hp w i) t

/-- The Codex unit vector `t₀` (dual of the Cartier frame), of coordinate one. -/
def actualRRCartierFactorUnit :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf (E).ι) (E).cartier) pa :=
  CanonicalCartierTensor.canonicalInversePointUnit C E pa W
    (actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w i)
    (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i)

theorem actualRRCartierFactorCoordinate_unit :
    actualRRCartierFactorCoordinate C hregular hdim hSmooth p hp w i
      (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i) = 1 :=
  CanonicalCartierTensor.canonicalInversePointCoordinate_unit C E pa W _ _ _ _ _

/-- The point map of `f = actualRRHorizontalInverseFixedPositiveIso`, from Codex's
inverse-Cartier fibre at `pa` to our fibre of `PB Pp` at the support point. -/
def actualRRCartierFactorPointMap :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf (E).ι) (E).cartier) pa ≃ₗ[ℂ]
      GeometricComplexPointFibre (((PB) w).obj Pp) (primeHorizontalOriginalPoint C₀ E w.embedding i).val :=
  ((Γp).mapIso ((Scheme.Modules.pullback pa).mapIso
      (actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp) ≪≫
    (Scheme.Modules.pullbackCongr (actualRRCartierFactorPa_eq C hregular hdim hSmooth p hp w i)).app Pp ≪≫
    (Scheme.Modules.pullbackComp (primeHorizontalOriginalPoint C₀ E w.embedding i).val
      (complexFibreι C₀ w.embedding)).symm.app Pp)).toLinearEquiv

/-- **(R3)** The two point metrics on O(E) agree:
`‖(f t)(q)‖_dP = ‖t(pa)‖_cG` for every vector `t` of Codex's fibre. -/
def ActualRRTraceFrameCartierFactor : Prop :=
  ∀ t : GeometricComplexPointFibre (lineInverse (immersionIdealSheaf (E).ι) (E).cartier) pa,
    ‖dCoord ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i))
        (actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i t)‖ /
      dCoeff ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i)) =
    ‖actualRRCartierFactorCoordinate C hregular hdim hSmooth p hp w i t‖ *
      actualRRCartierFactorH C hregular hdim hSmooth P A hConnected p hp w i

/-- The factor statement follows from its value at the single Codex unit `t₀`. -/
theorem actualRRTraceFrameCartierFactor_of_unit
    (h : ‖dCoord ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i))
        (actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i
          (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i))‖ /
      dCoeff ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i)) =
        actualRRCartierFactorH C hregular hdim hSmooth P A hConnected p hp w i) :
    ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w i := by
  intro t
  refine weighted_eq_of_one _ _ _ _ _ _
    (actualRRCartierFactorCoordinate_unit C hregular hdim hSmooth p hp w i) ?_ t
  rw [actualRRCartierFactorCoordinate_unit, norm_one, one_mul]
  exact h

/-- The remaining R3 core, with the other-point Green products cancelled: at an
ordered index `j` of the support point, `‖(f t₀)(q)‖_coord · coef_ours = exp ρ/‖δ‖`. -/
theorem actualRRTraceFrameCartierFactor_of_unit_coefficient
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length)
    (hj : q[w,j] = primeHorizontalOriginalPoint C₀ E w.embedding i)
    (h : ‖dCoord ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i))
        (actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i
          (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i))‖ *
      (cfPoint% actualRRHorizontalPointOriginalGreenCoefficient)
          (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
          (hConnected := hConnected w) =
        Real.exp (OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E w.embedding hSmooth i
          (P w) (A w) (hConnected w)) /
        ‖actualRRCartierFactorDelta C hregular hdim hSmooth p hp w i‖) :
    ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w i := by
  apply actualRRTraceFrameCartierFactor_of_unit
  rw [actualRRCartierFactor_coefficient C hregular hdim hSmooth P A hConnected p hp w j i hj,
    div_inv_eq_mul, ← mul_assoc, h]
  rfl

/-- The fibre restriction of Codex's ambient Cartier lift, on the principal open. -/
def actualRRCartierFactorFibreFrame : Γ(complexFibre C₀ w.embedding, Ug) :=
  ambientToFibre C w.embedding (D).V
    ((actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).2.1.trans
      ((D).dom_le.trans ((complexFibre C₀ w.embedding).basicOpen_le (D).g)))
    (actualRRCartierFactorAmbient C hregular hdim hSmooth p hp w i)

local notation "GD[" k "]" => (cfPoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := k) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w)

/-- **(R3), reduction to the local factor.** Write Codex's fibre Cartier frame as
`s = λ · t'` near the support point, with `t'` our frozen Green equation. If the
dP coordinate of `f t₀` has norm `‖λ(c)‖⁻¹`, the two point metrics agree. -/
theorem actualRRTraceFrameCartierFactor_of_localFactor
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length)
    (hj : q[w,j] = primeHorizontalOriginalPoint C₀ E w.embedding i)
    (W₁ : (complexFibre C₀ w.embedding).Opens)
    (h₁' : W₁ ≤ (complexFibre C₀ w.embedding).basicOpen (GD[j]).1)
    (h₁U : W₁ ≤ Ug)
    (hc₁ : (actualHorizontalResidueSupportPoint C E w.embedding i).val default ∈ W₁)
    (l : Γ(complexFibre C₀ w.embedding, W₁))
    (hs : affineSectionRestriction h₁U (actualRRCartierFactorFibreFrame C hregular hdim hSmooth p hp w i) =
      l * affineSectionRestriction h₁' (GD[j]).2.2.1)
    (hnorm : ‖dCoord ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i))
        (actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i
          (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i))‖ *
      ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C₀ w.embedding)
        (complexRationalPointLift C₀ w.embedding W₁
          (actualHorizontalResidueSupportPoint C E w.embedding i) hc₁) l‖ = 1) :
    ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w i := by
  have spec := actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i
  have hUa : IsAffineOpen Ug :=
    (fibreOpen_isAffine C w.embedding (D).V (D).hV).basicOpen g
  have hG := TraceFrameCartierGreen.coefficient_div_eq_cotangent_of_eq C₀ w.embedding hSmooth
    (P w) (A w) (hConnected w) (actualHorizontalResidueSupportPoint C E w.embedding i) (q[w,j]) hj
    spec.2.2 hUa ((complexFibre C₀ w.embedding).basicOpen_le (GD[j]).1) (GD[j]).1 rfl (GD[j]).2.1
    ((complexFibreChosenChart C₀ w.embedding hSmooth (q[w,j])).isAffineOpen.basicOpen (GD[j]).1)
    h₁' h₁U hc₁ (GD[j]).2.2.1 (actualRRCartierFactorFibreFrame C hregular hdim hSmooth p hp w i) l hs
    (GD[j]).2.2.2.2.1
  apply actualRRTraceFrameCartierFactor_of_unit_coefficient C hregular hdim hSmooth P A hConnected
    p hp w i j hj
  set x := ‖dCoord ((dP w) (primeHorizontalOriginalPoint C₀ E w.embedding i))
        (actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i
          (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i))‖ with hx
  set y := ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C₀ w.embedding)
        (complexRationalPointLift C₀ w.embedding W₁
          (actualHorizontalResidueSupportPoint C E w.embedding i) hc₁) l‖ with hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnorm
    exact zero_ne_one hnorm
  have hxy : x = y⁻¹ := eq_inv_of_mul_eq_one_left hnorm
  rw [hxy, inv_mul_eq_div]
  exact hG

end Codex

end ArithCoh.Faltings.RiemannRochConstruction
