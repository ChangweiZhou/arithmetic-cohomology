import FaltingsRRHorizontalTraceFrameCartierFactor
import FaltingsRRHorizontalTraceFramePointTensor
import FaltingsRRActualCanonicalSupportedNativeComparison

/-! Phase A3, the per-point norm comparison `ActualRRTraceFramePointNorm`.

At the support point `j` over `w`, with Codex's chart `supportAdjunctionChart` at
the fixed residue chart and `W = C.embedding⁻¹ D.V`, let `v` be the native
(E-then-point) value of `s ⊗ t`, where `s` is the raw ω frame section and `t`
the inverse-Cartier frame unit on `W`.

* Native side (`actualRRTracePoint_native`): `‖v‖_native = ‖s(p)‖_cF · ‖t(pa)‖_cG`
  (`actualCanonicalSupportedPointCore_native`, `actualSupportedResiduePointIso_section`,
  `actualCartierTensorPointNormProduct`); in particular `v ≠ 0`.
* Datum side (`actualRRTracePoint_datum`): our coordinate of the carrier image of
  `v` is `cω(eOmega⁻¹ s) · cP(f t)`.
* ω factor (`actualRRTracePoint_omega`): the line-ratio lemma and the refinement
  of the original ω point core.
* O(E) factor (`actualRRTracePoint_cartier`): exactly the (R3) statement
  `ActualRRTraceFrameCartierFactor`.

Main results: `actualRRTraceFramePointNorm_of_cartierFactor` and
`actualFaltingsRiemannRoch_of_cartierFactors`. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open scoped Classical BigOperators TensorProduct
local macro "pnLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pnGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pnRawSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualGlobalOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawSection)
local macro "pnPointNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualGlobalOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.pointNorm)
local macro "pnOmegaCore%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualGlobalOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.omegaPointCore)
local macro "pnWeightPos%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualGlobalCartierFactorTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorUnitWeight_pos)
elab "pnUnfoldProductAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `FaltingsRRActualGlobalCartierTensorPointNormProduct
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct.actualProductStatement) id
local notation "dCoord" => (pnGreen% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (pnGreen% ActualRRPointGreenDatum.coefficient)
namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFramePointNorms
attribute [local irreducible] omegaAdjKaehlerIso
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
  (omega_rel : ((pnLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (pnLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (p : ((pnLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (pnLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (pnLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Linv" => lineInverse (immersionIdealSheaf (E).ι) (E).cartier
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "Lω" => (pnLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (pnLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "Pp" => (pnLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (pnLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "T" => sheafTensor Lω Pp
local notation "fI" => actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp
local notation "e" => actualRRHorizontalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega
local notation "dω" => fun (w : InfinitePlace K) => (pnGreen% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
    omega_rel.1 omega_rel.1.support.toList
local notation "dP" => fun (w : InfinitePlace K) => (pnGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p
local notation "dT" => fun (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) => (pnGreen% actualRRTensorPointGreenDatum)
  C₀ w.embedding Lω Pp hLω hPp q (dω w q) (dP w q)
local notation "dScale" => fun (w : InfinitePlace K) => actualRRDatumExpScale C₀ T w.embedding (omega_rel.2 w) (dT w)
local notation "dS" => fun (w : InfinitePlace K) => actualRRDatumPullback C₀ e w.embedding (dScale w)
local notation "PB" => fun (w : InfinitePlace K) => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "ηι" => fun (w : InfinitePlace K) =>
  (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit
attribute [local instance] coordinateAlgebra
local instance pnGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance pnGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E

variable (w : InfinitePlace K)
  (j : actualHorizontalResidueSupportIndex C
    ((pnLines% actualRRHorizontalCartier) C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding)
local notation "D" => actualRRCartierFactorChart C hregular hdim hSmooth p hp w j
local notation "g" => actualRRCartierFactorPrincipal C hregular hdim hSmooth p hp w j
local notation "Ug" => (complexFibre C₀ (InfinitePlace.embedding w)).basicOpen g
local notation "q₀" => actualRRCartierFactorLift C hregular hdim hSmooth p hp w j
local notation "pa" => actualRRCartierFactorPa C hregular hdim hSmooth p hp w j
local notation "W" => actualRRCartierFactorOpen C hregular hdim hSmooth p hp w j
local notation "pE" => actualHorizontalResidueDivisorPoint C E w.embedding j
local notation "xq" => primeHorizontalOriginalPoint C₀ E w.embedding j
local notation "ιw" => complexFibreι C₀ w.embedding

/-- The ω factor section: the raw adjunction frame section on `W`. -/
def actualRRTracePointOmegaSection : Γ(omegaAdj C, W) :=
  pnRawSection% ((serreChartCoordinates
      (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) (D).j).mono inf_le_left)
    ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C (D).a)).mono inf_le_right) W
    (le_inf (C.embedding.preimage_mono (D).hj) (C.embedding.preimage_mono (D).ha))

/-- The inverse-Cartier factor section: the frame unit on `W`. -/
def actualRRTracePointInverseSection : Γ(Linv, W) :=
  ((((CanonicalCartierTensor.inverseCoordinates C E (frrResidueChart C E).k.2.2).mono
    (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w j)).e W le_rfl).symm 1)

/-- The tensor section on `W`. -/
def actualRRTracePointSection : Γ(S, W) :=
  sheafTensorSection (omegaAdj C) Linv W
    (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j ⊗ₜ[Γ(C.X, W)]
      actualRRTracePointInverseSection C hregular hdim hSmooth p hp w j)

theorem actualRRTracePoint_square :
    pE ≫ (E).ι = pa :=
  NativeGreenScalar.nativeSupportSquare C E w.embedding j Ug
    (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w j).1

theorem actualRRTracePoint_range :
    Set.range pE ⊆ (((E).ι ⁻¹ᵁ W : (E).D.Opens) : Set (E).D) := by
  rintro _ ⟨y, rfl⟩
  change (pE ≫ (E).ι) y ∈ (W : Set C.X)
  rw [actualRRTracePoint_square C hregular hdim hSmooth p hp w j]
  exact actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w j ⟨y, rfl⟩

/-- The native vector: the point value of the tensor section, E-then-point. -/
def actualRRTracePointVector : actualHorizontalResiduePointFibre C E w.embedding j :=
  geometricComplexPointSection ((Scheme.Modules.pullback (E).ι).obj S) pE ((E).ι ⁻¹ᵁ W)
    (actualRRTracePoint_range C hregular hdim hSmooth p hp w j)
    (((Scheme.Modules.pullbackPushforwardAdjunction (E).ι).unit.app S).app W
      (actualRRTracePointSection C hregular hdim hSmooth p hp w j))

local notation "ρ" => OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E w.embedding hSmooth j
  (P w) (A w) (hConnected w)
local notation "OG" => actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
  (hConnected w) j

/-- Codex's ω point core `cF` at the Codex point `q₀ ≫ Ug.ι`. -/
def actualRRTracePointOmegaCore :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre (complexLine C₀ w.embedding (omegaAdj C))
      ((q₀).val ≫ (Ug).ι)) :=
  pnOmegaCore% ((q₀).val ≫ (Ug).ι) (omegaAdjKaehlerIso C w.embedding hSmooth) Ug (q₀).val rfl
    ((cotangentFrame C₀ w.embedding hSmooth (actualHorizontalResidueSupportPoint C E w.embedding j)).mono
      (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w j).2.2) ρ

theorem actualRRTracePoint_rangeU : Set.range ((q₀).val ≫ (Ug).ι) ⊆ ((Ug : (complexFibre C₀ w.embedding).Opens) :
    Set (complexFibre C₀ w.embedding)) := by
  rintro _ ⟨y, rfl⟩; exact ((q₀).val y).property

/-- The ω factor point value at the Codex point. -/
def actualRRTracePointOmegaValue :
    GeometricComplexPointFibre (complexLine C₀ w.embedding (omegaAdj C)) ((q₀).val ≫ (Ug).ι) :=
  geometricComplexPointSection (complexLine C₀ w.embedding (omegaAdj C)) ((q₀).val ≫ (Ug).ι) Ug
    (actualRRTracePoint_rangeU C hregular hdim hSmooth p hp w j)
    (pulledSection (complexFibreι C₀ w.embedding) (omegaAdj C) W Ug
      ((complexFibre C₀ w.embedding).basicOpen_le g)
      (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j))

theorem coreNorm_eq_pointNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (o : InnerProductSpace.Core ℂ V) (v : V) : coreNorm o v = pnPointNorm% o v := rfl

local notation "hspecN" => actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w j
local notation "hJN" => SupportedOriginalTensorMetric.actualSupportedCartierJacobian_ne_zero C E w.embedding hSmooth j D
      (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_frame C hregular hdim hSmooth p hp w j) g
      (hspecN).1 (hspecN).2.1
local notation "FC" => FactorTensorPointMetric.actualFactorTensorPointCore C E w.embedding hSmooth D g
        (hspecN).2.1 (hspecN).2.2 q₀ (frrResidueChart C E).k.2.2
        (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w j) (hJN) ρ OG
        (actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w) (hConnected w) j)

set_option maxHeartbeats 1000000 in
theorem actualRRTracePoint_native_iso :
    coreNorm (actualHorizontalResiduePointGreenCore C E w.embedding hSmooth (P w) (A w) (hConnected w)
        (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
        (frrResidueChart C E).hj (frrResidueChart C E).ha j)
      (actualRRTracePointVector C hregular hdim hSmooth p hp w j) =
    pnPointNorm% (FC)
      (NativeCanonicalTensorPoint.actualSupportedResiduePointIso C E w.embedding hSmooth D g q₀ pE
        (actualRRTracePoint_square C hregular hdim hSmooth p hp w j)
        (actualRRTracePointVector C hregular hdim hSmooth p hp w j)) := by
  rw [← CanonicalSupportedPointCore.actualCanonicalSupportedPointCore_native C E w.embedding hSmooth
    (P w) (A w) (hConnected w) (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
    (frrResidueChart C E).hj (frrResidueChart C E).ha j]
  have e1 : CanonicalSupportedPointCore.actualCanonicalSupportedPointCore C E w.embedding hSmooth
      (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
      (frrResidueChart C E).hj (frrResidueChart C E).ha j (P w) (A w) (hConnected w) =
    NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore C E w.embedding hSmooth D g
      (hspecN).2.1 (hspecN).2.2 q₀ pE (actualRRTracePoint_square C hregular hdim hSmooth p hp w j)
      (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w j) (hJN) ρ OG
      (actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w) (hConnected w) j) := rfl
  rw [e1, coreNorm_eq_pointNorm]
  exact NativeCanonicalTensorPoint.actualSupportedResiduePointIso_norm C E w.embedding hSmooth D g
      (hspecN).2.1 (hspecN).2.2 q₀ pE (actualRRTracePoint_square C hregular hdim hSmooth p hp w j)
      (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w j) (hJN) ρ OG
      (actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w) (hConnected w) j) _

set_option maxHeartbeats 1000000 in
theorem actualRRTracePoint_native_section :
    NativeCanonicalTensorPoint.actualSupportedResiduePointIso C E w.embedding hSmooth D g q₀ pE
        (actualRRTracePoint_square C hregular hdim hSmooth p hp w j)
        (actualRRTracePointVector C hregular hdim hSmooth p hp w j) =
    geometricComplexPointSection S pa W (actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w j)
      (actualRRTracePointSection C hregular hdim hSmooth p hp w j) :=
  NativeCanonicalTensorPoint.actualSupportedResiduePointIso_section C E w.embedding hSmooth D g q₀ pE
    (actualRRTracePoint_square C hregular hdim hSmooth p hp w j) W
    (actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w j)
    (actualRRTracePointSection C hregular hdim hSmooth p hp w j)

set_option maxHeartbeats 1000000 in
theorem actualRRTracePoint_native_product :
    pnPointNorm% (FC) (geometricComplexPointSection S pa W
      (actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w j)
      (actualRRTracePointSection C hregular hdim hSmooth p hp w j)) =
    pnPointNorm% (actualRRTracePointOmegaCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRTracePointOmegaValue C hregular hdim hSmooth p hp w j) *
      pnPointNorm% (actualRRCartierFactorCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w j) := by
  have hprod := CanonicalTensorMetricProduct.actualCartierTensorPointNormProduct C E w.embedding hSmooth D g
    (hspecN).2.1 (hspecN).2.2 q₀ (frrResidueChart C E).k.2.2
    (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w j) (hJN) ρ OG
    (actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w) (hConnected w) j)
  pnUnfoldProductAt hprod
  exact hprod (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j)
    (actualRRTracePointInverseSection C hregular hdim hSmooth p hp w j)

/-- **Native side.** -/
theorem actualRRTracePoint_native :
    coreNorm (actualHorizontalResiduePointGreenCore C E w.embedding hSmooth (P w) (A w) (hConnected w)
        (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
        (frrResidueChart C E).hj (frrResidueChart C E).ha j)
      (actualRRTracePointVector C hregular hdim hSmooth p hp w j) =
    pnPointNorm% (actualRRTracePointOmegaCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRTracePointOmegaValue C hregular hdim hSmooth p hp w j) *
      pnPointNorm% (actualRRCartierFactorCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w j) := by
  rw [actualRRTracePoint_native_iso, actualRRTracePoint_native_section, actualRRTracePoint_native_product]

theorem actualRRTracePoint_rangeX : Set.range (xq).val ⊆
    (((ιw) ⁻¹ᵁ W : (complexFibre C₀ w.embedding).Opens) : Set (complexFibre C₀ w.embedding)) := by
  rintro _ ⟨y, rfl⟩
  have h := actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w j ⟨y, rfl⟩
  rw [actualRRCartierFactorPa_eq C hregular hdim hSmooth p hp w j] at h
  exact h

/-- **Carrier step.** -/
theorem actualRRTracePoint_carrier :
    actualRRTraceFrameCarrier C E w.embedding j (actualRRTracePointVector C hregular hdim hSmooth p hp w j) =
      geometricComplexPointSection (((PB) w).obj S) (xq).val ((ιw) ⁻¹ᵁ W)
        (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
        (((ηι) w).app S |>.app W (actualRRTracePointSection C hregular hdim hSmooth p hp w j)) := by
  rw [actualRRTraceFrameCarrier_apply]
  exact carrier_section (E).ι (ιw) S pE (xq).val
    (actualHorizontalResidueDivisorPoint_arithmetic C E w.embedding j).symm W
    (actualRRTracePoint_range C hregular hdim hSmooth p hp w j)
    (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j) _

/-- The ω point value in our datum. -/
def actualRRTracePointOmegaDatumValue :
    GeometricComplexPointFibre (((PB) w).obj Lω) (xq).val :=
  geometricComplexPointSection (((PB) w).obj Lω) (xq).val ((ιw) ⁻¹ᵁ W)
    (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
    (((ηι) w).app Lω |>.app W (eOmega.inv.app W (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j)))

/-- The O(E) point value in our datum. -/
def actualRRTracePointPositiveDatumValue :
    GeometricComplexPointFibre (((PB) w).obj Pp) (xq).val :=
  geometricComplexPointSection (((PB) w).obj Pp) (xq).val ((ιw) ⁻¹ᵁ W)
    (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
    (((ηι) w).app Pp |>.app W ((fI).hom.app W (actualRRTracePointInverseSection C hregular hdim hSmooth p hp w j)))

set_option maxHeartbeats 1000000 in
/-- **Datum side.** -/
theorem actualRRTracePoint_datum :
    dCoord ((dS w) (xq)) (actualRRTraceFrameCarrier C E w.embedding j
        (actualRRTracePointVector C hregular hdim hSmooth p hp w j)) =
      dCoord ((dω w) (xq)) (actualRRTracePointOmegaDatumValue C hregular hdim hSmooth omega_rel eOmega p hp w j) *
      dCoord ((dP w) (xq)) (actualRRTracePointPositiveDatumValue C hregular hdim hSmooth p hp w j) := by
  rw [actualRRTracePoint_carrier]
  exact receiver_tensorIso_pointSection (ιw) (xq).val hLω hPp eOmega.symm (fI)
    (dCoord ((dω w) (xq))) (dCoord ((dP w) (xq))) W
    (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
    (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j)
    (actualRRTracePointInverseSection C hregular hdim hSmooth p hp w j)

theorem actualRRTracePoint_coefficient :
    dCoeff ((dS w) (xq)) =
      (Real.exp (omega_rel.2 w) * dCoeff ((dω w) (xq))) * dCoeff ((dP w) (xq)) := by
  change Real.exp (omega_rel.2 w) * (dCoeff ((dω w) (xq)) * dCoeff ((dP w) (xq))) = _
  ring

theorem actualRRTracePoint_lift :
    (q₀).val ≫ (Ug).ι = (actualHorizontalResidueSupportPoint C E w.embedding j).val :=
  congrArg Subtype.val (complexRationalPointLift_inclusion C₀ w.embedding Ug
    (actualHorizontalResidueSupportPoint C E w.embedding j)
    (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w j).1)

set_option maxHeartbeats 1000000 in
/-- **ω factor.** -/
theorem actualRRTracePoint_omega :
    ‖dCoord ((dω w) (xq)) (actualRRTracePointOmegaDatumValue C hregular hdim hSmooth omega_rel eOmega p hp w j)‖ /
        (Real.exp (omega_rel.2 w) * dCoeff ((dω w) (xq))) =
      Real.exp (actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
          omega_rel eOmega p hp w j) *
        pnPointNorm% (actualRRTracePointOmegaCore C hregular hdim hSmooth P A hConnected p hp w j)
          (actualRRTracePointOmegaValue C hregular hdim hSmooth p hp w j) := by
  have hH : 0 < Real.exp (omega_rel.2 w) * dCoeff ((dω w) (xq)) :=
    mul_pos (Real.exp_pos _) ((pnGreen% ActualRRPointGreenDatum.coefficient_pos) ((dω w) (xq)))
  let eq : GeometricComplexPointFibre (((PB) w).obj Lω) (xq).val ≃ₗ[ℂ]
      GeometricComplexPointFibre (complexLine C₀ w.embedding (omegaAdj C)) (xq).val :=
    ((Γp).mapIso ((Scheme.Modules.pullback (xq).val).mapIso (((PB) w).mapIso eOmega))).toLinearEquiv
  let o := OriginalOmegaPointMetric.actualOriginalOmegaPointCore C E w.embedding hSmooth j
    (P w) (A w) (hConnected w)
  rw [coreNorm_line_ratio (dCoord ((dω w) (xq))) eq o _ hH]
  have hr : actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w j =
      Real.log (coreNorm (geometricFibreWeightedHermitianCore (((PB) w).obj Lω) (xq).val
        (dCoord ((dω w) (xq))) _ hH) ((dCoord ((dω w) (xq))).symm 1)) -
      Real.log (coreNorm o (eq ((dCoord ((dω w) (xq))).symm 1))) := rfl
  rw [hr, coreNorm_weighted]
  congr 1
  have h1 : eq (actualRRTracePointOmegaDatumValue C hregular hdim hSmooth omega_rel eOmega p hp w j) =
      geometricComplexPointSection (((PB) w).obj (omegaAdj C)) (xq).val ((ιw) ⁻¹ᵁ W)
        (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
        (((ηι) w).app (omegaAdj C) |>.app W (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j)) :=
    pointIso_inv_section (ιw) (xq).val eOmega W _ _
  refine (congrArg (coreNorm o) h1).trans ?_
  have hrU : Set.range (actualHorizontalResidueSupportPoint C E w.embedding j).val ⊆
      ((Ug : (complexFibre C₀ w.embedding).Opens) : Set (complexFibre C₀ w.embedding)) := by
    rw [← actualRRTracePoint_lift C hregular hdim hSmooth p hp w j]
    exact actualRRTracePoint_rangeU C hregular hdim hSmooth p hp w j
  have hspec := actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w j
  have h2 := OriginalOmegaPointMetric.actualOriginalOmegaPointCore_refinement C E w.embedding hSmooth j
    (P w) (A w) (hConnected w) Ug hspec.2.2 (q₀).val
    (actualRRTracePoint_lift C hregular hdim hSmooth p hp w j) hrU
  refine (congrArg (fun c => coreNorm c (geometricComplexPointSection (((PB) w).obj (omegaAdj C))
    (actualHorizontalResidueSupportPoint C E w.embedding j).val ((ιw) ⁻¹ᵁ W)
        (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
        (((ηι) w).app (omegaAdj C) |>.app W (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j))))
    h2.symm).trans ?_
  refine (omegaCore_pointCongr (omegaAdjKaehlerIso C w.embedding hSmooth) Ug
    ((cotangentFrame C₀ w.embedding hSmooth (actualHorizontalResidueSupportPoint C E w.embedding j)).mono
      hspec.2.2) _ (Real.exp_pos _) (actualRRTracePoint_lift C hregular hdim hSmooth p hp w j).symm (q₀).val
    (actualRRTracePoint_lift C hregular hdim hSmooth p hp w j) rfl ((ιw) ⁻¹ᵁ W)
    (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
    (fun _ hy => (complexFibre C₀ w.embedding).basicOpen_le g
      (actualRRTracePoint_rangeU C hregular hdim hSmooth p hp w j hy)) _).trans ?_
  have h3 := geometricComplexPointSection_restrict (complexLine C₀ w.embedding (omegaAdj C))
    ((q₀).val ≫ (Ug).ι) ((ιw) ⁻¹ᵁ W) Ug ((complexFibre C₀ w.embedding).basicOpen_le g)
    (actualRRTracePoint_rangeU C hregular hdim hSmooth p hp w j)
    (((ηι) w).app (omegaAdj C) |>.app W (actualRRTracePointOmegaSection C hregular hdim hSmooth p hp w j))
  exact (congrArg (pnPointNorm% (actualRRTracePointOmegaCore C hregular hdim hSmooth P A hConnected p hp w j))
    h3).symm

/-- **O(E) factor**, from the (R3) statement. -/
theorem actualRRTracePoint_cartier
    (hCF : ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w j) :
    ‖dCoord ((dP w) (xq)) (actualRRTracePointPositiveDatumValue C hregular hdim hSmooth p hp w j)‖ /
        dCoeff ((dP w) (xq)) =
      pnPointNorm% (actualRRCartierFactorCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w j) := by
  have h := hCF (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w j)
  have hpm : actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w j
      (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w j) =
      actualRRTracePointPositiveDatumValue C hregular hdim hSmooth p hp w j :=
    pointMap_iso_section (ιw) (fI) pa (xq).val (actualRRCartierFactorPa_eq C hregular hdim hSmooth p hp w j)
      W (actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w j)
      (actualRRTracePoint_rangeX C hregular hdim hSmooth p hp w j)
      (actualRRTracePointInverseSection C hregular hdim hSmooth p hp w j)
  rw [hpm] at h
  rw [h]
  exact (actualRRCartierFactorCore_norm C hregular hdim hSmooth P A hConnected p hp w j _).symm

theorem actualRRTracePoint_coreNorm_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (o : InnerProductSpace.Core ℂ V) : coreNorm o 0 = 0 := by
  have h := TraceFramePointNorms.coreNorm_smul o 0 0
  rwa [zero_smul, norm_zero, zero_mul] at h

set_option maxHeartbeats 1000000 in
/-- **The per-point norm comparison from the (R3) O(E) factor.** -/
theorem actualRRTraceFramePointNorm_of_cartierFactor
    (hCF : ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w j) :
    ActualRRTraceFramePointNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp w j := by
  have hnat := actualRRTracePoint_native C hregular hdim hSmooth P A hConnected p hp w j
  have hspec := actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w j
  have hJ := SupportedOriginalTensorMetric.actualSupportedCartierJacobian_ne_zero C E w.embedding hSmooth j D
      (frrResidueChart C E).k.2.2 (actualRRCartierFactorOpen_frame C hregular hdim hSmooth p hp w j) g
      hspec.1 hspec.2.1
  have hpos : 0 < pnPointNorm% (actualRRTracePointOmegaCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRTracePointOmegaValue C hregular hdim hSmooth p hp w j) *
      pnPointNorm% (actualRRCartierFactorCore C hregular hdim hSmooth P A hConnected p hp w j)
        (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w j) :=
    pnWeightPos% C E w.embedding hSmooth D g hspec.2.1 hspec.2.2 q₀ (frrResidueChart C E).k.2.2
      (actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w j) hJ ρ OG
      (actualHorizontalResidueOtherGreenProduct_pos C E w.embedding hSmooth (P w) (A w) (hConnected w) j)
  refine ⟨actualRRTracePointVector C hregular hdim hSmooth p hp w j, ?_, ?_⟩
  · intro h0
    rw [h0, actualRRTracePoint_coreNorm_zero] at hnat
    linarith
  · have hO := actualRRTracePoint_omega C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp w j
    have hC := actualRRTracePoint_cartier C hregular hdim hSmooth P A hConnected p hp w j hCF
    have hR : coreNorm (actualHorizontalResiduePointGreenCore C E w.embedding hSmooth (P w) (A w) (hConnected w)
        (frrResidueChart C E).k (frrResidueChart C E).V (frrResidueChart C E).hV
        (frrResidueChart C E).hj (frrResidueChart C E).ha j)
        (actualRRTracePointVector C hregular hdim hSmooth p hp w j) =
      ‖actualHorizontalResiduePointFibreCoordinate C E (frrResidueChart C E).k
            (frrResidueChart C E).V (frrResidueChart C E).hV w.embedding j
            (actualRRTracePointVector C hregular hdim hSmooth p hp w j) /
          actualHorizontalResidueOpenPointEvaluation C E w.embedding j
            (((E).ι ≫ C.embedding) ⁻¹ᵁ (frrResidueChart C E).V.1)
            (actualHorizontalResidueJacobian C E (frrResidueChart C E).k (frrResidueChart C E).V
              (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha)‖ * OG := by
      rw [actualHorizontalResiduePointGreenCore, coreNorm_weighted, norm_div, div_div_eq_mul_div]
      ring
    rw [actualRRTracePoint_datum, actualRRTracePoint_coefficient, norm_mul, ← hR, hnat,
      mul_div_mul_comm, hO, hC]
    ring

end ArithCoh.Faltings.RiemannRochConstruction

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

/-- The (R3) O(E) factor at every horizontal prime, place and support point. -/
def ActualRRTraceFrameCartierFactors
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding)) : Prop :=
  ∀ (p : ((pnLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
    (hp : (C.f p.1).asIdeal = ⊥) (w : InfinitePlace K)
    (j : actualHorizontalResidueSupportIndex C
      ((pnLines% actualRRHorizontalCartier) C₀ hregular hdim p hp) w.embedding),
    ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w j

/-- All per-point norm comparisons from the (R3) O(E) factors. -/
theorem actualRRTraceFramePointNorms_of_cartierFactors
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
    (omega_rel : ((pnLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
    (eOmega : (pnLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
      omega_rel ≅ omegaAdj C)
    (hCF : ActualRRTraceFrameCartierFactors C hregular hdim hSmooth P A hConnected) :
    ActualRRTraceFramePointNorms C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
  fun p hp w j => actualRRTraceFramePointNorm_of_cartierFactor C hregular hdim hSmooth P A hConnected
    omega_rel eOmega p hp w j (hCF p hp w j)

variable
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding
      (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((pnLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (pnLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (σ : K →+* ℂ)
  (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))
local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

include σ in
/-- **Line-bundle Faltings–Riemann–Roch from the (R3) O(E) factors.** -/
theorem actualFaltingsRiemannRoch_of_cartierFactors
    (hCF : ActualRRTraceFrameCartierFactors C hregular hdim hSmooth P A hCon)
    (D : (pnLines% actualRRDivisor) C₀) :
    χ' D = ((I').pair D D -
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
        omega_rel eOmega D) / 2 + χ' 0 :=
  actualFaltingsRiemannRoch_of_pointNorms C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos
    omega_rel eOmega σ hGI
    (actualRRTraceFramePointNorms_of_cartierFactors C hregular hdim hSmooth P A hCon omega_rel eOmega hCF) D

end ArithCoh.Faltings.RiemannRochConstruction
