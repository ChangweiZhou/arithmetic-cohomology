import FaltingsRRFrozenOriginalSerreArithmeticFrame
import FaltingsRROriginalCommonTargetAffineRestriction
import FaltingsRRFrozenOriginalSerreExtBaseChange
import FaltingsRRActualFrozenCartierRowBoundary
import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRRFrozenOriginalSerreBaseChange
import FaltingsRRFrozenOriginalSerreAffinePoint
import RequestProject.SerreLambda.FramedEquationExtBaseChange
import RequestProject.SerreLambda.FramedExtSourceNaturality
import FaltingsRRActualCanonicalGreenResidueVector
import RequestProject.Archimedean.OriginalAdjunctionTensorCover
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! PRIVATE SOURCE ONLY, UNCOMPILED. Normalization of the ORIGINAL common S6 target at the actual point. All scalar maps are actual geometric point maps; no trace value or target isometry is supplied. -/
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



open ArithCoh.Projective ArithCoh.RelativeCanonical.ExtEquationChange
local macro "frozenRow%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenCartierRowCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk
local notation "hVK" => actualRRFrozenOriginalSerreAffineOpen_le_originalAtlas C hregular hdim w p hp j k hk
local notation "ψ" => actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk
local notation "hψ" => actualRRFrozenOriginalSerreAffineStalkMap_flat C hregular hdim w p hp j k hk
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "JV" => RingHom.ker (C.embedding.app V).hom
local notation "fV" => atlasEquationFamilyOn C.regularImmersion k hVK
local notation "hfV" => atlasEquationFamilyOn_regular C.regularImmersion k (d).affine hVK
local notation "hfVI" => atlasEquationFamilyOn_ideal C.regularImmersion k (d).affine hVK
local notation "hfVB" => actualRRFrozenOriginalSerreAffineStalkMap_equations_ideal
  C hregular hdim w p hp j k hk
local notation "hIJ" => actualRRFrozenOriginalSerreAffineStalkMap_ideal_le_comap
  C hregular hdim w p hp j k hk
local notation "FB" => ModuleCat.extendScalars ψ
local notation "δM" => actualRRFrozenOriginalSerreSourceBaseChange C hregular hdim w p hp j k hk
local notation "δW" => actualRRFrozenOriginalSerreOmegaBaseChange C hregular hdim w p hp j k hk
local notation "eM" => sourceLineCoefficientFrame C.embedding (immersionIdealSheaf (E).ι)
  (lineInverseOriginalFrame (immersionIdealSheaf (E).ι) (E).cartier (d).index.2.2)
  V (d).affine (d).line
local notation "eW" => omegaCoefficientFrame (𝓞 K) C.dimension V (d).index.2.1 (d).omega
local notation "eQ" => equationQuotientBaseChangeAtIdeal ψ JV J hψ fV hfVI hfVB
local notation "eG" => actualRRFrozenCorrectionSourceFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "ExtV" => Ext
  (ModuleCat.of Γ(P₀,V) Γ((Scheme.Modules.pushforward C.embedding).obj
    (immersionIdealSheaf (E).ι),V))
  (ModuleCat.of Γ(P₀,V) Γ(omegaPN (𝓞 K) C.dimension,V)) C.codimension


open CategoryTheory.Limits HomologicalComplex
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
local macro "affinePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRFrozenOriginalSerreAffinePoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "I" => immersionIdealSheaf (E).ι
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "Fibre" => GeometricComplexPointFibre (complexLine C₀ w.embedding SI) (q[j]).val
local notation "qπ" => (q[j]).val ≫ complexFibreι C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "εB" => (Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)).hom
local notation "εR" => (Scheme.stalkClosedPointTo (q[j]).val).hom
local notation "εJ" => (εR).comp
  ((ρ).quotientKerEquivOfSurjective ((iσ).stalkMap_surjective xj)).toRingHom
local notation "VC" => C.embedding ⁻¹ᵁ V
local notation "ev" => actualRRFrozenFramePointEvaluation
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "sAG" => actualRRFrozenArithmeticToGreenSourceScalar
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

/-- The coefficient map of the actual ambient point is the composite
of the original projection/germ and the stalk residue-field map. -/
private theorem frozenCommonRefinedPoint_scalar (a : Γ(P₀,V)) :
    εB (ψ a) = canonicalSectionScalarMap qπ VC
      ((affinePoint% frozenAffineTargetPoint_mem) C hregular hdim w p hp j k hk)
        (C.embedding.app V a) := by
  rw [actualRRFrozenOriginalSerreAffineStalkMap_eq_section_germ]
  have hg := Scheme.germ_stalkClosedPointTo ((q[j]).val ≫ iσ) (πσ ⁻¹ᵁ V)
    (actualRRFrozenOriginalSerreAffineOpen_projection_mem C hregular hdim w p hp j k hk)
  have hga := congrArg (fun f => f ((πσ).app V a)) hg
  simp only [CommRingCat.hom_comp,ConcreteCategory.comp_apply] at hga
  rw [hga]
  unfold canonicalSectionScalarMap
  have hc := complexFibreProjectiveEmbedding_projection C₀ w.embedding
  simp only [← Scheme.Hom.comp_app,Scheme.Hom.appLE,Category.assoc,
    Scheme.Hom.comp_assoc,hc]

/-- Same quotient scalar before and after the actual arithmetic base change. -/
private theorem frozenCommonRefinedPoint_quotient (a : Γ(P₀,V) ⧸ JV) :
    εJ (affineQuotientCoeffMap ψ JV J hIJ a) =
      canonicalSectionScalarMap qπ VC
        ((affinePoint% frozenAffineTargetPoint_mem) C hregular hdim w p hp j k hk)
          (affineQuotientEquiv (C.embedding.app V)
            (C.embedding.app_surjective V (d).affine) a) := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [affineQuotientCoeffMap_mk]
  change εR ((ρ).quotientKerEquivOfSurjective ((iσ).stalkMap_surjective xj)
    (Ideal.Quotient.mk J (ψ b))) = _
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  rw [show affineQuotientEquiv (C.embedding.app V)
      (C.embedding.app_surjective V (d).affine) (Ideal.Quotient.mk JV b) =
      C.embedding.app V b from
        RingHom.quotientKerEquivOfSurjective_apply_mk
          (C.embedding.app_surjective V (d).affine) b]
  have he := congrArg (fun f => f (ψ b))
    (congrArg CommRingCat.Hom.hom (Scheme.stalkClosedPointTo_comp (q[j]).val iσ))
  exact he.symm.trans (frozenCommonRefinedPoint_scalar C hregular hdim w p hp j k hk b)

/-- Existing signed framed Ext base change evaluated at the actual point.
The only extra factor is the computed identity-source frame coefficient. -/
theorem originalCartierCommonFramePointEvaluation_basechange (x : ExtV) :
    ev (extOfBaseChangeIsos ψ hψ δM δW C.codimension x) =
      εJ sAG * actualRRFrozenOriginalSerreAffinePointCoordinate
        C hregular hdim w p hp j k hk x := by
  unfold actualRRFrozenFramePointEvaluation
  rw [frozenRow% frozenCartierOldFrame_quotient,
    actualRRFrozenArithmeticExtCoordinate_green]
  change εJ (sAG * affineQuotientCoeffMap ψ JV J hIJ _) = _
  rw [map_mul,frozenCommonRefinedPoint_quotient]
  rfl

/-- The original framed point reconstruction is a B-linear map for the
actual ambient point scalar. This is not a selected normalization. -/
def originalCartierFrozenSerreExtPointMap :
    ModuleCat.of B (Ext (S).X₁ (ModuleCat.of B B) C.codimension) ⟶
      (ModuleCat.restrictScalars εB).obj Fibre :=
  ModuleCat.ofHom {
    toFun := actualRRFrozenSerreExtPoint
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
    map_add' := by
      intro x y
      dsimp only [actualRRFrozenSerreExtPoint,actualRRFrozenFramePointEvaluation,
        framedEquationExtCoordinate]
      simp only [map_add,add_smul]
    map_smul' := by
      intro b x
      change ev (b • x) • _ = εB b • (ev x • _)
      rw [actualRRFrozenFramePointEvaluation_smul,mul_smul] }



local notation "i₀" => (frozenConeData% originalPointChart) C E w.embedding j₀
local notation "V₀" => ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i₀
local notation "R₀" => Γ(P₀,V₀)
local notation "Tₐ" => (frozenConeData% originalPointAffineRing) C
local notation "ι₀" => (frozenConeData% originalPointAffineScalar) C E w.embedding j₀
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I (E).cartier
local instance : (GO).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O (locallyRankOne_unit C.X)
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "DU" => ((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj DU
local notation "dual[" n "]" => commonTwistDualSheafTerm (𝓞 K) C.dimension GI GO ιI n
local instance : Algebra R₀ Tₐ := (ι₀).toAlgebra
local instance : Algebra Tₐ B := (θ).toAlgebra
private instance : PreservesFiniteLimits FT :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((frozenConeData% originalPointAffineScalar_flat) C E w.embedding j₀)
private instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((frozenConeData% originalPointStalkScalar_flat) C E w.embedding j₀)

/-- The original target and the original signed Ext reconstruction agree
on the SAME geometric closed class. The computed source-frame scalar
occurs once in each expression and cancels by ordinary scalar algebra. -/
theorem originalCartierCommonStalkTargetPoint_closed_cycle
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    originalCartierCommonStalkTargetPoint C hregular hdim w p hp j
      (originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz) =
    actualRRFrozenSerreExtPoint
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
      (originalCartierCommonStalkExt C hregular hdim w p hp j
        (originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz)) := by
  rw [originalCartierCommonStalkTargetPoint_extended_cycle
    C hregular hdim w p hp j k hk,
    actualRRFrozenOriginalSerreAffinePointSection_common]
  simp only [actualRRFrozenOriginalSerreAffineFrame_pointChart]
  rw [originalCartierCommonStalkExt_restricted_class
    C hregular hdim w p hp j k hk]
  unfold actualRRFrozenSerreExtPoint
  rw [originalCartierCommonFramePointEvaluation_basechange,
    actualRRFrozenOriginalSerreAffinePointFrame_eq_green
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW]
  rw [smul_smul,mul_comm]

/-- Equality of the actual two B-linear maps. Surjectivity of the ordinary
homology projection and the two scalar-extension adjunctions suffice:
there is no hypothesis that an arbitrary class is a single pure tensor. -/
theorem originalCartierCommonStalkTargetPoint_map :
    originalCartierCommonStalkTargetPoint C hregular hdim w p hp j =
    ModuleCat.ofHom (originalCartierCommonStalkExt C hregular hdim w p hp j).toLinearMap ≫
      originalCartierFrozenSerreExtPointMap
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW := by
  let e := ((DU).sc C.codimension).mapHomologyIso (FT ⋙ FS)
  apply (cancel_epi e.inv).mp
  apply ModuleCat.ExtendScalars.hom_ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  obtain ⟨v,hv⟩ := (ModuleCat.epi_iff_surjective ((DU).homologyπ C.codimension)).mp
    inferInstance x
  let z := ((DU).sc C.codimension).moduleCatCyclesIso.hom v
  have hx : originalCartierCommonSectionCycleClass C hregular hdim w p hp j z.1 z.2 = x := by
    unfold originalCartierCommonSectionCycleClass
    change (DU).homologyπ C.codimension
      (((DU).sc C.codimension).moduleCatCyclesIso.inv
        (((DU).sc C.codimension).moduleCatCyclesIso.hom v)) = x
    rw [Iso.hom_inv_id_apply,hv]
  change originalCartierCommonStalkTargetPoint C hregular hdim w p hp j
      (e.inv ((1:B) ⊗ₜ[Tₐ] ((1:Tₐ) ⊗ₜ[R₀] x))) =
    actualRRFrozenSerreExtPoint
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
      (originalCartierCommonStalkExt C hregular hdim w p hp j
        (e.inv ((1:B) ⊗ₜ[Tₐ] ((1:Tₐ) ⊗ₜ[R₀] x))))
  rw [← hx]
  exact originalCartierCommonStalkTargetPoint_closed_cycle
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW z.1 z.2

/-- The exact receiver consumed by the original Cartier cone quotient.
Neither side is defined by this identity or by a prescribed trace value. -/
theorem originalCartierCommonStalkTargetPoint_ext
    (ξ : Ext (S).X₁ (ModuleCat.of B B) C.codimension) :
    originalCartierCommonStalkTargetPoint C hregular hdim w p hp j
      ((originalCartierCommonStalkExt C hregular hdim w p hp j).symm ξ) =
    actualRRFrozenSerreExtPoint
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ := by
  rw [originalCartierCommonStalkTargetPoint_map]
  change actualRRFrozenSerreExtPoint
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
      ((originalCartierCommonStalkExt C hregular hdim w p hp j)
        ((originalCartierCommonStalkExt C hregular hdim w p hp j).symm ξ)) = _
  rw [LinearEquiv.apply_symm_apply]

end ArithCoh.Faltings.RiemannRochConstruction
