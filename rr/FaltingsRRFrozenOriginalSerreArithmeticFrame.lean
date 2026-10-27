import FaltingsRRActualFrozenSerreInverseEvaluation
import FaltingsRRActualFrozenIdealStalkPoint
import FaltingsRRFrozenOriginalSerreAffinePoint
import FaltingsRRFrozenOriginalSerreExtBaseChange
import RequestProject.SerreLambda.ArithmeticSerreTargetCoordinates
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitCore

/-! SOURCE ONLY / UNCOMPILED. The actual arithmetic Serre target frame
versus the SAME original normal/omega frame and frozen inverse Green factor.
The coefficient is the original identity source map in the two existing
frames. No point vector or scalar is selected by trace. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
local macro "frozenConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "rowCoordinateCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW


local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW
local notation "l" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j


open CategoryTheory.Abelian ArithCoh.Faltings.RRExtraEquation
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "m" => IsLocalRing.maximalIdeal B
local notation "hl" => actualRRFrozenPointLinearFamily_regular C hregular hdim w p hp j
local notation "hlI" => actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j
local notation "hF[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_regular
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "hFI[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_ideal
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW


open CategoryTheory.Limits
local notation "R" => (Xσ).presheaf.stalk xj
local notation "ρ" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (ρ).toAlgebra
local notation "Res" => ModuleCat.restrictScalars ρ
local notation "J" => RingHom.ker ρ
local notation "hf" => actualRRFrozenOriginalStalkEquationsAt_regular
  C hregular hdim w p hp j k hk
local notation "hfJ" => actualRRFrozenOriginalStalkEquationsAt_ideal
  C hregular hdim w p hp j k hk
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local notation "hS" => actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j
variable (hW : IsAffineOpen W)
local notation "T" => cartierRow F
local notation "hT" => cartierRow_shortExact F hF[hW]


open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.OriginalAdjunctionTensorCover
local notation "i₀" => (frozenConeData% originalPointChart) C E w.embedding j₀
local notation "V" => originalTensorCover C (k,i₀)
local notation "qπ" => (q[j]).val ≫ complexFibreι C₀ w.embedding
local notation "N" => arithmeticNormalDeterminant C
local notation "O" => arithmeticAmbientCanonical C
local notation "ω" => omegaAdj C
local notation "Iinv" => lineInverse (immersionIdealSheaf (E).ι) (E).cartier
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Fibre[" M "]" => GeometricComplexPointFibre (complexLine C₀ w.embedding M) (q[j]).val


open Opposite TopologicalSpace
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.H1BaseChange
local macro "arithScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "arithTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenSerreTensorTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "arithFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenSerrePointFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "arithPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRFrozenOriginalSerreAffinePoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "Q" => Scheme.Modules.pullback (q[j]).val
local notation "VA" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk
local notation "CA" => C.embedding ⁻¹ᵁ VA
local notation "hCA" => arithPoint% frozenAffineTargetPoint_mem C hregular hdim w p hp j k hk
local notation "eOm" => arithFrame% frozenSerreOmegaAuxiliaryCoordinate C hregular hdim w p hp j
local notation "eIn" => arithFrame% frozenSerreInverseAuxiliaryCoordinate C hregular hdim w p hp j

/-- The same canonical pi-then-point pullback, for one specified factor. -/
private def frozenArithmeticFactorPoint (M : C.X.Modules)
    (U : C.X.Opens) (hU : ⊤ ≤ qπ ⁻¹ᵁ U) (a : Γ(M,U)) : Fibre[M] :=
  (((Scheme.Modules.pullbackComp (q[j]).val (complexFibreι C₀ w.embedding)).inv.app M).app ⊤)
    (canonicalPullbackSection qπ M U hU a)

/-- The original composition unit, not an extra point comparison. -/
private theorem frozenArithmeticFactorPoint_comp (M : C.X.Modules)
    (U : C.X.Opens) (hU : ⊤ ≤ qπ ⁻¹ᵁ U) (a : Γ(M,U)) :
    frozenArithmeticFactorPoint C hregular hdim w p hp j M U hU a =
      canonicalPullbackSection (q[j]).val ((PB).obj M)
        ((complexFibreι C₀ w.embedding) ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (complexFibreι C₀ w.embedding)).unit.app M).app U a) := by
  have h := congrArg (fun f => (f).app U a)
    (originalPullbackComp_unit (q[j]).val (complexFibreι C₀ w.embedding) M)
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf
      ((Scheme.Modules.pullbackComp (q[j]).val (complexFibreι C₀ w.embedding)).inv.app M)).naturality
        (homOfLE hU).op)
      (((Scheme.Modules.pullbackPushforwardAdjunction qπ).unit.app M).app U a)
  simpa only [frozenArithmeticFactorPoint,canonicalPullbackSection,
    Scheme.Modules.Hom.comp_app,ModuleCat.comp_apply,
    Scheme.Modules.pushforward_map_app,Scheme.Modules.pushforwardComp_hom_app_app,
    ModuleCat.id_apply] using hn.trans (congrArg
      ((((Q).obj ((PB).obj M)).presheaf.map (homOfLE hU).op)) h)

/-- Original pure tensor section under precisely the existing arithmetic
point tensor comparison. All auxiliary scalar frames cancel. -/
private theorem frozenArithmeticFactorPoint_tensor (M N' : C.X.Modules)
    (hM : LocallyRankOne M) (hN : LocallyRankOne N')
    (eM : Fibre[M] ≃ₗ[ℂ] ℂ) (eN : Fibre[N'] ≃ₗ[ℂ] ℂ)
    (U : C.X.Opens) (hU : ⊤ ≤ qπ ⁻¹ᵁ U) (a : Γ(M,U)) (b : Γ(N',U)) :
    (greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
      C₀ w.embedding (q[j]) M N' hM hN eM eN
      (frozenArithmeticFactorPoint C hregular hdim w p hp j
        (sheafTensor M N') U hU (sheafTensorSection M N' U (a ⊗ₜ[Γ(C.X,U)] b))) =
    frozenArithmeticFactorPoint C hregular hdim w p hp j M U hU a ⊗ₜ[ℂ]
      frozenArithmeticFactorPoint C hregular hdim w p hp j N' U hU b := by
  rw [frozenArithmeticFactorPoint_comp, frozenArithmeticFactorPoint_comp,
    frozenArithmeticFactorPoint_comp]
  have hπ := arithTensor% frozenLineTensor_unit (complexFibreι C₀ w.embedding)
    M N' hM hN U a b
  have hq := arithTensor% frozenLineTensor_unit (q[j]).val
    ((PB).obj M) ((PB).obj N')
    (pullback_locallyRankOne _ _ hM) (pullback_locallyRankOne _ _ hN)
    ((complexFibreι C₀ w.embedding) ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit.app M).app U a)
    (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit.app N').app U b)
  simp only [greenResidueTensor% actualRRArithmeticTensorFibreEquiv,
    canonicalPullbackSection, arithScalar% actualRRLiteralTensorPointCoordinates_receiver,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rw [← app_moduleRes, pullbackUnit_naturality, hπ,
    ← app_moduleRes, hq, arithTensor% frozenTensorSection_restrict,
    specGammaTensorIso_section]
  simp only [TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply,
    TensorProduct.lid_tmul,TensorProduct.lid_symm_apply,TensorProduct.tmul_smul,
    smul_eq_mul,one_mul]

/-- The actual arithmetic inverse-line section of coefficient one in the
original Serre frame, then its genuine point pullback. -/
def actualRRFrozenArithmeticInversePoint : Fibre[Iinv] :=
  frozenArithmeticFactorPoint C hregular hdim w p hp j Iinv CA hCA
    (((serreTargetInverseCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1)

/-- The normal/ambient factors in the refined Serre neighbourhood are the
restrictions of the ORIGINAL k/i0 factors used by OmegaPoint. -/
private theorem frozenArithmeticOmegaPoint :
    frozenArithmeticFactorPoint C hregular hdim w p hp j ω CA hCA
      (sheafTensorSection N O CA
        ((((serreTargetNormalCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1) ⊗ₜ[Γ(C.X,CA)]
          (((serreTargetAmbientCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1))) =
    actualRRFrozenSerreOriginalOmegaPoint C hregular hdim w p hp j k hk := by
  have hAV : CA ≤ V := by
    intro z hz
    exact ⟨(d).equations hz,(d).omega hz⟩
  have hn := ModuleTrivialOn.symm_res (normalCoordinates C (k,i₀)) V CA le_rfl hAV 1
  have ho := ModuleTrivialOn.symm_res (ambientCoordinates C (k,i₀)) V CA le_rfl hAV 1
  have hi := actualRRFrozenOriginalSerreAffineFrame_index C hregular hdim w p hp j k hk
  simp only [map_one] at hn ho
  change frozenArithmeticFactorPoint C hregular hdim w p hp j ω CA hCA _ = _
  rw [show ((serreTargetNormalCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1 =
      moduleRes N hAV (((normalCoordinates C (k,i₀)).e V le_rfl).symm 1) by
        simpa only [hi,serreTargetNormalCoordinates,normalCoordinates,serreChartCoordinates,
          ModuleTrivialOn.mono] using hn.symm]
  rw [show ((serreTargetAmbientCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1 =
      moduleRes O hAV (((ambientCoordinates C (k,i₀)).e V le_rfl).symm 1) by
        simpa only [hi,serreTargetAmbientCoordinates,serreTargetAmbientFrame,
          ambientCoordinates,ModuleTrivialOn.mono] using ho.symm]
  rw [← arithTensor% frozenTensorSection_restrict]
  unfold frozenArithmeticFactorPoint actualRRFrozenSerreOriginalOmegaPoint
  congr 1
  exact geometricComplexPointSection_restrict ω qπ V CA hAV
    (by rintro z ⟨u,rfl⟩; exact hCA (by trivial)) _

/-- Complete actual three-factor frame decomposition. No frozen source
coefficient has yet been substituted in this equation. -/
theorem actualRRFrozenOriginalSerreAffinePointFrame_tensor :
    (greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
      C₀ w.embedding (q[j]) ω Iinv (omegaAdj_locallyRankOne C)
      (lineInverse_locallyRankOne I (E).cartier) eOm eIn
      (actualRRFrozenOriginalSerreAffinePointFrame C hregular hdim w p hp j k hk) =
    actualRRFrozenSerreOriginalOmegaPoint C hregular hdim w p hp j k hk ⊗ₜ[ℂ]
      actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk := by
  have htr := serreTargetTripleSection_generators C I (E).cartier (d).index CA (d).preimage_le
    (((serreTargetCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1)
  rw [LinearEquiv.apply_symm_apply] at htr
  change _ (frozenArithmeticFactorPoint C hregular hdim w p hp j SI CA hCA _) = _
  rw [← htr,serreTargetTripleSection,frozenArithmeticFactorPoint_tensor,
    frozenArithmeticOmegaPoint]
  rfl

local macro "arithStalk%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualAmbientStalkCoefficientComparison
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "arithBase%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRFrozenOriginalSerreBaseChange
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "sR" => (Xσ).fromSpecStalk xj
local notation "εR" => Scheme.stalkClosedPointTo (q[j]).val
local notation "rR" => Spec.map εR
local notation "ΓR" => moduleSpecΓFunctor (R := R)
local notation "PBs" => Scheme.Modules.pullback sR
local notation "Jp" => (q[j]).val.ker
local notation "εB" => (Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)).hom
local notation "δM" => actualRRFrozenOriginalSerreSourceBaseChange C hregular hdim w p hp j k hk
local notation "eA" => actualRRFrozenTransportedArithmeticSourceFrame C hregular hdim w p hp j k hk
local notation "eGreen" => actualRRFrozenCorrectionSourceFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "ψ" => actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk
local notation "GI" => arithmeticSerrePushforward C₀ I (E).cartier
local notation "U₀" => (frozenConeData% originalPointArithmeticChart) C E w.embedding j₀
local notation "ι₀" => (frozenConeData% originalPointAffineScalar) C E w.embedding j₀
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j

/-- Canonical scalar of the actual old-curve quotient at the SAME point. -/
def actualRRFrozenSerreSourcePointScalar : B ⧸ J →+* ℂ :=
  (εR).hom.comp ((ρ).quotientKerEquivOfSurjective ((iσ).stalkMap_surjective xj)).toRingHom

/-- Exact Data36 source coefficients, before any arithmetic or Green frame,
now in genuine curve-stalk pullback sections. -/
private def frozenArithmeticSourceStalkIso :
    (S).X₁ ≅ (Res).obj ((ΓR).obj ((PBs).obj ((PB).obj I))) := by
  simpa only [frozenConeData% originalPointAmbientStalk,
    frozenConeData% originalAmbientPoint,frozenConeData% originalPoint,
    actualRRFrozenOriginalPointIndex_point,Scheme.Hom.comp_apply] using
    (frozenConeData% originalPointStalkGeometricSectionsIso) C E w.embedding j₀ GI ≪≫
      ArithCoh.Faltings.RRPointOriginalApplication.originalPointStalkCoefficientComparison
        C E w.embedding j₀ I (E).cartier

/-- The original coefficient's genuine point image. Both source scalars
and both curve pullbacks are actual maps, not a frame-defined replacement. -/
def actualRRFrozenSerreSourcePoint (z : (S).X₁) : Fibre[I] :=
  actualRRFrozenStalkPointTransport C hregular hdim w p hp j ((PB).obj I)
    (canonicalPullbackSection rR ((PBs).obj ((PB).obj I)) ⊤ (by simp)
      ((frozenArithmeticSourceStalkIso C hregular hdim w p hp j).hom z))

private theorem frozenArithmeticSourcePoint_add (z z' : (S).X₁) :
    actualRRFrozenSerreSourcePoint C hregular hdim w p hp j (z+z') =
      actualRRFrozenSerreSourcePoint C hregular hdim w p hp j z +
      actualRRFrozenSerreSourcePoint C hregular hdim w p hp j z' := by
  simp only [actualRRFrozenSerreSourcePoint,map_add,canonicalPullbackSection_add]

private theorem frozenArithmeticSourcePoint_smul (a : B) (z : (S).X₁) :
    actualRRFrozenSerreSourcePoint C hregular hdim w p hp j (a • z) =
      εB a • actualRRFrozenSerreSourcePoint C hregular hdim w p hp j z := by
  have hpoint := ConcreteCategory.congr_hom
    (Scheme.stalkClosedPointTo_comp (q[j]).val iσ) a
  have hscalar : canonicalSectionScalarMap rR ⊤ (by simp)
      ((Scheme.ΓSpecIso R).inv (ρ a)) = εB a := by
    change ((rR).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
      ((Scheme.ΓSpecIso R).inv (ρ a)) = εB a
    rw [Scheme.ΓSpecIso_naturality]
    simpa only [CommRingCat.comp_apply,Iso.inv_hom_id_apply] using hpoint
  have hs := (canonicalPullbackSectionLinear rR ((PBs).obj ((PB).obj I)) ⊤
    (by simp)).hom.map_smul ((Scheme.ΓSpecIso R).inv (ρ a))
      ((frozenArithmeticSourceStalkIso C hregular hdim w p hp j).hom z)
  rw [hscalar] at hs
  unfold actualRRFrozenSerreSourcePoint
  rw [map_smul]
  change actualRRFrozenStalkPointTransport C hregular hdim w p hp j ((PB).obj I)
      (canonicalPullbackSection rR ((PBs).obj ((PB).obj I)) ⊤ (by simp)
        ((ρ a) • ((frozenArithmeticSourceStalkIso C hregular hdim w p hp j).hom z))) = _
  rw [Scheme.Modules.smul_Spec_def]
  simpa only [canonicalPullbackSectionLinear,ModuleCat.ofHom_hom,
    (Spec R).presheaf.map_id,ModuleCat.id_apply,map_smul] using
      congrArg (actualRRFrozenStalkPointTransport C hregular hdim w p hp j ((PB).obj I)) hs

/-- Literal section-unit application on original U0-generators. The ambient
pushout and the curve pullback retain the same original section throughout. -/
private theorem frozenArithmeticSourcePoint_original (v : Γ(GI,U₀)) :
    actualRRFrozenSerreSourcePoint C hregular hdim w p hp j
      ((1:B) ⊗ₜ[_ ,θ] ((1:((frozenConeData% originalPointAffineRing) C)) ⊗ₜ[_,ι₀] v)) =
    frozenArithmeticFactorPoint C hregular hdim w p hp j I
      (C.embedding ⁻¹ᵁ U₀)
      (by
        simpa only [frozenConeData% originalPointArithmetic,
          frozenConeData% originalPoint,actualRRFrozenOriginalPointIndex_point,
          Scheme.Hom.comp_apply] using
            (frozenConeData% originalPointArithmetic_mem) C E w.embedding j₀)
      (ArithCoh.ClosedImmersion.sectionsEquiv C.embedding I U₀ v) := by
  have hpush := ArithCoh.Faltings.RRPointOriginalApplication.originalPointStalkCoefficientComparison_one_tmul
    C E w.embedding j₀ I (E).cartier
      (ArithCoh.ClosedImmersion.sectionsEquiv C.embedding I U₀ v)
  have hunit := (frozenConeData% originalPointStalkGeometricSectionsIso_one_tmul)
    C E w.embedding j₀ GI v
  unfold actualRRFrozenSerreSourcePoint frozenArithmeticSourceStalkIso
  simp only [Iso.trans_hom,Functor.mapIso_hom,ModuleCat.comp_apply]
  rw [hunit]
  have hpush' :
      (ArithCoh.Faltings.RRPointOriginalApplication.originalPointStalkCoefficientComparison
        C E w.embedding j₀ I (E).cartier).hom
        (affinePullbackSectionsUnit
          (CommRingCat.ofHom ((frozenConeData% originalPointCombinedStalkScalar) C E w.embedding j₀))
          ((GI).restrict ((frozenConeData% originalPointArithmeticChartAffine) C E w.embedding j₀).fromSpec)
          ((affineOpenSectionsIso GI U₀
            ((frozenConeData% originalPointArithmeticChartAffine) C E w.embedding j₀)).inv v)) =
      ((arithStalk% originalPointCurveStalkSectionsTensorIso) C E w.embedding j₀ I (E).cartier).hom
        ((1:R) ⊗ₜ (ArithCoh.ClosedImmersion.sectionsEquiv C.embedding I U₀ v)) := by
    simpa only [arithStalk% originalPointAmbientStalkSectionsTensorIso,
      Iso.trans_hom,Functor.mapIso_hom,ModuleCat.comp_apply,
      ModuleCat.ExtendScalars.map_tmul,affinePullbackSectionsIso_one_tmul]
      using hpush
  rw [hpush']
  simp only [arithStalk% originalPointCurveStalkSectionsTensorIso,
    Iso.trans_hom,Functor.mapIso_hom,ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul]
  rw [affinePullbackSectionsIso_one_tmul,
    affinePullbackSectionsUnit_eq_unitTop,affineOpenSectionsIso_inv_unitTop]
  simp only [actualRRFrozenStalkPointTransport,
    arithStalk% originalPointCurveStalkRestrictionIso,
    Iso.toLinearEquiv_apply,Iso.trans_hom,Iso.symm_hom,
    Functor.mapIso_hom,Functor.map_comp,Scheme.Modules.Hom.comp_app,
    ModuleCat.comp_apply]
  rw [unitTop_natural,iso_inv_hom_app]
  rw [← unitTop_comp_full,iso_inv_hom_app,unitTop_congr]
  rw [← unitTop_comp_full,unitTop_congr,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  exact (frozenArithmeticFactorPoint_comp C hregular hdim w p hp j I _ _ _).symm

/-- Original inverse evaluation on an arbitrary original local section,
with the literal arithmetic inverse-unit section in its second argument. -/
private theorem frozenArithmeticInversePoint_section_evaluation (z : Γ(I,CA)) :
    actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j
      (frozenArithmeticFactorPoint C hregular hdim w p hp j I CA hCA z ⊗ₜ[ℂ]
       actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk) =
    canonicalSectionScalarMap qπ CA hCA
      ((lineInverseOriginalCoordinates I (E).cartier (d).index.2.2).e CA (d).line z) := by
  have ht := frozenArithmeticFactorPoint_tensor C hregular hdim w p hp j
    I Iinv (E).cartier (lineInverse_locallyRankOne I (E).cartier)
    (dI[q[j]]).coordinate eIn CA hCA z
    (((serreTargetInverseCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1)
  rw [actualRRFrozenArithmeticInversePoint,← ht]
  simp only [actualRRFrozenSerreInversePointEvaluation,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,Iso.toLinearEquiv_apply]
  have hn := pullbackUnit_naturality qπ (lineInverseEvaluation I (E).cartier).hom CA
    (sheafTensorSection I Iinv CA
      (z ⊗ₜ[Γ(C.X,CA)]
        (((serreTargetInverseCoordinates C I (E).cartier (d).index).e CA (d).preimage_le).symm 1)))
  rw [lineInverseEvaluation_section,lineInverseSectionPairing_coordinates] at hn
  simp only [serreTargetInverseCoordinates,serreChartCoordinates,ModuleTrivialOn.mono,
    LinearEquiv.apply_symm_apply,mul_one] at hn
  unfold frozenArithmeticFactorPoint canonicalPullbackSection
  rw [← (Scheme.Modules.pullbackComp (q[j]).val (complexFibreι C₀ w.embedding)).inv.naturality]
  rw [← app_moduleRes,hn]
  change geometricComplexUnitFibreIso.hom _ = _
  rw [geometricComplexUnitFibreIso_hom_apply]
  rfl
private theorem frozenSerreSourcePointScalar_mk (a : B) :
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
      (Ideal.Quotient.mk J a) = εB a := by
  rw [actualRRFrozenSerreSourcePointScalar,RingHom.comp_apply,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (q[j]).val iσ) a

/-- Original quotient coefficient evaluated at the actual point; the two
routes are the genuine embedding/projection/germ square. -/
private theorem frozenSerreAffineQuotient_point
    (a : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,VA) ⧸
      RingHom.ker (C.embedding.app VA).hom) :
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
      (affineQuotientCoeffMap ψ (RingHom.ker (C.embedding.app VA).hom) J
        (actualRRFrozenOriginalSerreAffineStalkMap_ideal_le_comap
          C hregular hdim w p hp j k hk) a) =
    canonicalSectionScalarMap qπ CA hCA
      (affineQuotientEquiv (C.embedding.app VA) (C.embedding.app_surjective VA (d).affine) a) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [affineQuotientCoeffMap_mk,frozenSerreSourcePointScalar_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  change (Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)).hom
    ((actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk) a) = _
  rw [actualRRFrozenOriginalSerreAffineStalkMap_eq_section_germ,
    RingHom.comp_apply]
  have h := congrArg (fun z => z.appLE VA ⊤
      (by simpa only [Scheme.Hom.comp_preimage] using hCA) a)
    (show (q[j]).val ≫ iσ ≫ complexProjectiveAmbientProjection C₀ w.embedding =
      qπ ≫ C.embedding by
        rw [complexFibreProjectiveEmbedding_projection,Category.assoc])
  have h' := congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom z) h
  simpa only [canonicalSectionScalarMap,Scheme.Hom.comp_appLE,
    Scheme.germ_stalkClosedPointTo,CommRingCat.comp_apply,Scheme.Hom.app_eq_appLE,
    Category.assoc] using h' 

private theorem frozenArithmeticCoordinate_original (v : Γ(GI,U₀)) :
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
      ((eA).hom ((1:B) ⊗ₜ[_,θ]
        ((1:((frozenConeData% originalPointAffineRing) C)) ⊗ₜ[_,ι₀] v))) =
    canonicalSectionScalarMap qπ CA hCA
      ((lineInverseOriginalCoordinates I (E).cartier (d).index.2.2).e CA (d).line
        (ArithCoh.ClosedImmersion.sectionsEquiv C.embedding I VA
          ((GI).presheaf.map (homOfLE
            (actualRRFrozenOriginalSerreAffineOpen_le_originalChart
              C hregular hdim w p hp j k hk)).op v))) := by
  have hr := actualRRFrozenOriginalSerreSectionsBaseChange_restrict
    C hregular hdim w p hp j k hk GI v
  rw [← hr]
  simp only [actualRRFrozenTransportedArithmeticSourceFrame,
    actualRRFrozenOriginalSerreSourceBaseChange,Iso.trans_hom,Iso.symm_hom,
    ModuleCat.comp_apply,Iso.hom_inv_id_apply,ModuleCat.ExtendScalars.map_tmul]
  rw [equationQuotientBaseChangeAtIdeal_one_tmul,
    frozenSerreAffineQuotient_point,sourceLineCoefficientFrame_apply,
    RingEquiv.apply_symm_apply]
  rfl

/-- Evaluation of the arithmetic inverse point on EVERY original source
coefficient equals its actual transported arithmetic coordinate at the point.
The proof uses U0 pure tensors, δM's original restriction identity and the
literal lineInverseSectionPairing. It is not extrapolation from one unit. -/
theorem actualRRFrozenArithmeticInversePoint_source_evaluation (z : (S).X₁) :
    actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRFrozenSerreSourcePoint C hregular hdim w p hp j z ⊗ₜ[ℂ]
       actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk) =
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j ((eA).hom z) := by
  have hunit (v : Γ(GI,U₀)) :
      actualRRFrozenSerreInversePointEvaluation
        C hregular hdim hSmooth w P A hConnected p hp j
        (actualRRFrozenSerreSourcePoint C hregular hdim w p hp j
          ((1:B) ⊗ₜ[_,θ] ((1:((frozenConeData% originalPointAffineRing) C)) ⊗ₜ[_,ι₀] v)) ⊗ₜ[ℂ]
          actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk) =
      actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
        ((eA).hom ((1:B) ⊗ₜ[_,θ]
          ((1:((frozenConeData% originalPointAffineRing) C)) ⊗ₜ[_,ι₀] v))) := by
    rw [frozenArithmeticSourcePoint_original,frozenArithmeticCoordinate_original]
    have hres := geometricComplexPointSection_restrict I qπ
      (C.embedding ⁻¹ᵁ U₀) CA
      (C.embedding.preimage_mono (actualRRFrozenOriginalSerreAffineOpen_le_originalChart
        C hregular hdim w p hp j k hk))
      (by rintro x ⟨u,rfl⟩; exact hCA (by trivial))
      (ArithCoh.ClosedImmersion.sectionsEquiv C.embedding I U₀ v)
    have hres' := congrArg (fun x =>
      (((Scheme.Modules.pullbackComp (q[j]).val (complexFibreι C₀ w.embedding)).inv.app I).app ⊤) x) hres
    rw [← hres']
    exact frozenArithmeticInversePoint_section_evaluation C hregular hdim hSmooth
      w P A hConnected p hp j k hk _
  induction z using TensorProduct.induction_on with
  | zero => simp only [actualRRFrozenSerreSourcePoint,map_zero,canonicalPullbackSection,map_zero,
      TensorProduct.zero_tmul]
  | add z z' hz hz' =>
      simp only [frozenArithmeticSourcePoint_add,TensorProduct.add_tmul,map_add,hz,hz']
  | tmul b z =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero,actualRRFrozenSerreSourcePoint,
          map_zero,canonicalPullbackSection,TensorProduct.zero_tmul]
      | add x y hx hy =>
          simp only [TensorProduct.tmul_add,frozenArithmeticSourcePoint_add,
            TensorProduct.add_tmul,map_add,hx,hy]
      | tmul a v =>
          have ht : b ⊗ₜ[_,θ] (a ⊗ₜ[_,ι₀] v) =
              (b * θ a) • ((1:B) ⊗ₜ[_,θ]
                ((1:((frozenConeData% originalPointAffineRing) C)) ⊗ₜ[_,ι₀] v)) := by
            simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,
              Algebra.smul_def,mul_one,one_mul]
          rw [ht,frozenArithmeticSourcePoint_smul,TensorProduct.smul_tmul',map_smul,hunit,
            map_smul,Algebra.smul_def,Ideal.Quotient.algebraMap_eq,map_mul,
            frozenSerreSourcePointScalar_mk]
          rfl
local macro "arithRow%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenCartierRowCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "arithCartier%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenCartierFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "arithSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSelectedAmbientCoefficient
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "eS" => actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso
  C hregular hdim hSmooth w P A hConnected p hp j
local notation "eFrozen" => actualRRFrozenCartierIdealPullbackFrame
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
local notation "eU" => arithCartier% frozenCartierSpecUnitIso C hregular hdim w p hp j

/-- Coefficient readback of the actual Spec(stalk) frame at the point, for
EVERY stalk-pullback section. It is the original unit square for Spec.map εR. -/
private theorem frozenGreenStalkPoint_coordinate
    (z : (ΓR).obj ((PBs).obj (Jp).toModules)) :
    actualRRFrozenSerreIdealStalkPointFrame
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
      (actualRRFrozenStalkPointTransport C hregular hdim w p hp j (Jp).toModules
        (canonicalPullbackSection rR ((PBs).obj (Jp).toModules) ⊤ (by simp) z)) =
      (εR).hom ((eU).hom (((ΓR).map (eFrozen).hom) z)) := by
  have hn := pullbackUnit_naturality rR (eFrozen).hom ⊤ z
  have hu := congrArg (fun f => (f).app ⊤ (((ΓR).map (eFrozen).hom) z))
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (rR).toRingCatSheafHom)
  have hscalar := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality εR)
    (((ΓR).map (eFrozen).hom) z)
  simp only [actualRRFrozenSerreIdealStalkPointFrame,
    actualRRFrozenStalkPointTransport,Iso.toLinearEquiv_apply,Iso.trans_hom,
    Functor.mapIso_hom,Functor.map_comp,ModuleCat.comp_apply,
    Iso.hom_inv_id_apply,Iso.inv_hom_id_apply,
    canonicalPullbackSection,Scheme.Hom.preimage_top,homOfLE_refl,
    Functor.map_id,ModuleCat.id_apply] at *
  rw [hn]
  change geometricComplexUnitFibreIso.hom
    ((pullbackUnitIso rR).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction rR).unit.app
        (SheafOfModules.unit (Spec R).ringCatSheaf)).app ⊤
          (((ΓR).map (eFrozen).hom) z))) = _
  rw [show (pullbackUnitIso rR).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction rR).unit.app
        (SheafOfModules.unit (Spec R).ringCatSheaf)).app ⊤
          (((ΓR).map (eFrozen).hom) z)) = (rR).appTop (((ΓR).map (eFrozen).hom) z) from hu]
  simpa only [geometricComplexUnitFibreIso_hom_apply,
    arithCartier% frozenCartierSpecUnitIso,CommRingCat.comp_apply] using hscalar

/-- eGreen inverse(1) is sent to the genuine pulled-back frozen ideal
point, not merely to a vector with the same scalar inclusion. -/
theorem actualRRFrozenSerreSourcePoint_green :
    actualRRFrozenSerreSourcePoint C hregular hdim w p hp j ((eGreen).inv 1) =
    actualRRFrozenSerreIdealPointGenerator
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW := by
  have hcoeff : (actualRRFrozenCartierIdealCoefficientFrame
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW).hom
        ((eGreen).inv 1) = 1 := by
    have h := arithRow% frozenCartierOldFrame_quotient
      C hregular hdim w p hp j k hk (1 : B ⧸ J)
    simpa only [actualRRFrozenCorrectionSourceFrame,
      actualRRFrozenCartierFirstEquationFrame,Iso.trans_inv,Iso.symm_inv,
      ModuleCat.comp_apply,Iso.inv_hom_id_apply,map_one] using h
  have hcoeff' : (eU).hom
      (((ΓR).map (eFrozen).hom)
        (((ΓR).map (eS).hom)
          ((frozenArithmeticSourceStalkIso C hregular hdim w p hp j).hom
            ((eGreen).inv 1)))) = 1 := by
    simpa only [actualRRFrozenCartierIdealCoefficientFrame,
      actualRRCanonicalSelectedAmbientIdealCoefficientIso,
      arithSelected% actualRRSelectedIdealAtOriginalPoint,
      actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso,
      actualRRCanonicalSelectedArithmeticIdealStalkModuleIso,
      frozenArithmeticSourceStalkIso,Iso.trans_hom,Functor.mapIso_hom,
      Functor.map_comp,ModuleCat.comp_apply,
      actualRRFrozenOriginalPointIndex_point] using hcoeff
  apply (actualRRCanonicalSelectedArithmeticIdealPointEquiv
    C hregular hdim hSmooth w P A hConnected p hp j).injective
  apply (actualRRFrozenSerreIdealStalkPointFrame
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW).injective
  simp only [actualRRFrozenSerreIdealPointGenerator,LinearEquiv.apply_symm_apply]
  unfold actualRRFrozenSerreSourcePoint
  rw [← actualRRFrozenSelectedIdealStalkPoint_natural]
  have hn := pullbackUnit_naturality rR (eS).hom ⊤
    ((frozenArithmeticSourceStalkIso C hregular hdim w p hp j).hom ((eGreen).inv 1))
  simp only [canonicalPullbackSection,Scheme.Hom.preimage_top,
    homOfLE_refl,Functor.map_id,ModuleCat.id_apply] at hn ⊢
  rw [hn]
  change actualRRFrozenSerreIdealStalkPointFrame
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
      (actualRRFrozenStalkPointTransport C hregular hdim w p hp j (Jp).toModules
        (canonicalPullbackSection rR ((PBs).obj (Jp).toModules) ⊤ (by simp)
          (((ΓR).map (eS).hom)
            ((frozenArithmeticSourceStalkIso C hregular hdim w p hp j).hom ((eGreen).inv 1))))) = 1
  rw [frozenGreenStalkPoint_coordinate,hcoeff',map_one]

/-- The actual arithmetic inverse frame evaluates on the SAME frozen
ideal generator to exactly the original framedSourceScalar. -/
theorem actualRRFrozenArithmeticInversePoint_green_evaluation :
    actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRFrozenSerreIdealPointGenerator
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW ⊗ₜ[ℂ]
       actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk) =
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
      (actualRRFrozenArithmeticToGreenSourceScalar
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) := by
  rw [← actualRRFrozenSerreSourcePoint_green,
    actualRRFrozenArithmeticInversePoint_source_evaluation]
  rfl

/-- Rank one is used only for cancellation of this specific nonzero
original ideal vector under an already fixed evaluation isomorphism. -/
theorem actualRRFrozenArithmeticInversePoint_eq_sourceScalar :
    actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk =
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
      (actualRRFrozenArithmeticToGreenSourceScalar
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) •
      actualRRFrozenSerreInverseIdealPoint
        C hregular hdim hSmooth w P A hConnected p hp j := by
  let x := actualRRFrozenSerreIdealPointGenerator
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
  let a := actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
    (actualRRFrozenArithmeticToGreenSourceScalar
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)
  have ht : x ⊗ₜ[ℂ] actualRRFrozenArithmeticInversePoint C hregular hdim w p hp j k hk =
      x ⊗ₜ[ℂ] (a • actualRRFrozenSerreInverseIdealPoint
        C hregular hdim hSmooth w P A hConnected p hp j) := by
    apply (actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j).injective
    rw [actualRRFrozenArithmeticInversePoint_green_evaluation,
      TensorProduct.tmul_smul,map_smul,
      actualRRFrozenSerreIdealPointGenerator_inverse_evaluation,smul_eq_mul,mul_one]
  have hx : (dI[q[j]]).coordinate x = 1 := by
    rw [actualRRFrozenSerreIdealPointGenerator_eq_green]
    exact (dI[q[j]]).coordinate.apply_symm_apply 1
  have h := congrArg (fun z => TensorProduct.lid ℂ Fibre[Iinv]
    (TensorProduct.map (dI[q[j]]).coordinate.toLinearMap (LinearMap.id : Fibre[Iinv] →ₗ[ℂ] Fibre[Iinv]) z)) ht
  simpa only [TensorProduct.map_tmul,LinearMap.id_apply,hx,
    TensorProduct.lid_tmul,one_smul] using h

/-- Final genuine arithmetic-frame equation. Its scalar is the actual
identity source-map discrepancy already used by accepted framed Ext
naturality. The Green inverse was fixed by original evaluation, not trace. -/
theorem actualRRFrozenOriginalSerreAffinePointFrame_eq_green :
    actualRRFrozenOriginalSerreAffinePointFrame C hregular hdim w p hp j k hk =
    actualRRFrozenSerreSourcePointScalar C hregular hdim w p hp j
      (actualRRFrozenArithmeticToGreenSourceScalar
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) •
      actualRRFrozenSerreOriginalPointFrame
        C hregular hdim hSmooth w P A hConnected p hp j k hk := by
  apply ((greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding (q[j]) ω Iinv (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne I (E).cartier) eOm eIn).injective
  rw [actualRRFrozenOriginalSerreAffinePointFrame_tensor,
    actualRRFrozenArithmeticInversePoint_eq_sourceScalar]
  simp only [actualRRFrozenSerreOriginalPointFrame,map_smul,
    LinearEquiv.apply_symm_apply,TensorProduct.tmul_smul]

end ArithCoh.Faltings.RiemannRochConstruction
