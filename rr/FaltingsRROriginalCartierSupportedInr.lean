import FaltingsRROriginalCartierSupportedPoint
import FaltingsRROriginalCartierSignedCommonClass
import RequestProject.SerreLambda.S3BSerreTruncationEvaluation
import FaltingsRROriginalCommonTargetNormalization
import FaltingsRROriginalCartierLocalizedQuotientSquare
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement
import Mathlib.Algebra.Homology.SingleHomology
import FaltingsRROriginalCartierStalkHomCoordinates
import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRROriginalCommonDualExtCoordinate
import FaltingsRRActualAmbientStalkCoefficientComparison
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import RequestProject.SerreLambda.CommonTwistDualAffineComparison
import RequestProject.SerreLambda.AffineLineCoefficientFrames
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! PRIVATE SOURCE ONLY / UNCOMPILED. The original truncated common dual
projection, actual quotient and original point receiver. No new point square,
trace normalization or insertion isometry is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra


open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
local notation "I" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "GS" => (Scheme.Modules.pushforward C.embedding).obj SI
local notation "qπ" => (qj).val ≫ complexFibreι C₀ w.embedding
local notation "qA" => qπ ≫ C.embedding
local notation "Fibre" => GeometricComplexPointFibre (complexLine C₀ w.embedding SI) (qj).val
local notation "εB" => (Scheme.stalkClosedPointTo ((qj).val ≫ iσ)).hom
local notation "εT" => (εB).comp θ
local notation "ε₀" => (εT).comp ι₀
local notation "RS" => ModuleCat.restrictScalars εB
local notation "RT" => ModuleCat.restrictScalars θ
local notation "R₀F" => ModuleCat.restrictScalars ι₀


local macro "commonPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCommonStalkTargetPoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "QS" => restrictQuot (E).ι SI
local notation "GQS" => (Scheme.Modules.pushforward C.embedding).obj QS
local notation "gS" => (insertionSequence (E).ι SI).g
local notation "Dσ" => arithmeticComplexSupport C₀ w.embedding E
local notation "fσ" => arithmeticComplexSupportFirst C₀ w.embedding E
local notation "iEσ" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "rE" => actualRRRestrictionSupportPoint C₀ E w.embedding j₀
local notation "gE" => rE ≫ fσ
local notation "CU" => C.embedding ⁻¹ᵁ V₀
local notation "EU" => (E).ι ⁻¹ᵁ CU
local notation "PSI" => (Scheme.Modules.pullback (E).ι).obj SI
local notation "G" => Ev ⋙ FT ⋙ FS
local notation "GZ" => (G).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "c" => (C.codimension : ℤ)
local instance : PreservesFiniteLimits FT :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointAffineScalar_flat) C E w.embedding j₀)
local instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointStalkScalar_flat) C E w.embedding j₀)
local notation "AS" => originalCartierDualAmbientRow C (E).ι (E).cartier (locallyRankOne_unit C.X)
local notation "SS" => originalCartierDualSingleRow C (E).ι (E).cartier (locallyRankOne_unit C.X)


local notation "J₁" => arithmeticCommonTwistSerreTruncation C I O (E).cartier
  (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
local notation "j₁ι" => arithmeticCommonTwistSerreTruncationι C I O (E).cartier
  (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
local notation "p₁" => arithmeticCommonTwistSerreToSingle C I O (E).cartier
  (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
local notation "hTarget" => arithmeticCommonTwistDualHomologyIso C I O (E).cartier
  (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
local notation "DQH" => actualRRFrozenCorrectionDualQ C hregular hdim w p hp j
local notation "dR" => actualRRFrozenCorrectionDualArrow C hregular hdim w p hp j
local notation "eQ" => (serreMapExtendIso G DQ) ≪≫
  originalCartierCommonStalkHomIsoZ C hregular hdim w p hp j
local notation "localQ" => originalCartierLocalizedHomConeQuotient C hregular hdim w p hp j
local notation "toNat" => serreMapExtendHomologyIso G DQ C.codimension
local notation "topCycle" => (DQ).liftCycles (serreNatTruncationTop DQ C.codimension)
  (C.codimension+1) (CochainComplex.next ℕ C.codimension)
  (serreNatTruncationTop_comp DQ C.codimension ((DQ).d C.codimension (C.codimension+1)) rfl)

/-- The one-way comparison for the actual composite evaluation/flat extension
is the composite of the already fixed comparisons. This does not assert that
section evaluation is exact. -/
private theorem cartierCommonComparison_composite :
    serreEvaluationHomologyComparison G ((DQ).sc C.codimension) =
      (((((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ).sc C.codimension).
        mapHomologyIso (FT ⋙ FS)).hom ≫
          (FT ⋙ FS).map (serreEvaluationHomologyComparison Ev ((DQ).sc C.codimension)) := by
  let S := (DQ).sc C.codimension
  let F := FT ⋙ FS
  let Se := S.map Ev
  let h := Se.homologyData.left
  have hπ : (Se.map F).homologyπ ≫ (Se.mapHomologyIso F).hom =
      (serreEvaluationCyclesIso F Se).hom ≫ F.map Se.homologyπ := by
    rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (S := Se) h F]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
      ShortComplex.LeftHomologyData.map_π, ← F.map_comp,
      ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
    have hc : (h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv =
        (serreEvaluationCyclesIso F Se).hom := by
      apply (cancel_mono (F.map Se.iCycles)).mp
      simp only [Category.assoc, ← F.map_comp,
        ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles,
        ShortComplex.LeftHomologyData.map_i,
        ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
        serreEvaluationCyclesIso_hom_i]
    simpa only [F.map_comp,Category.assoc] using
      congrArg (fun a => a ≫ F.map Se.homologyπ) hc
  have hc : (serreEvaluationCyclesIso G S).hom =
      (serreEvaluationCyclesIso F Se).hom ≫
        F.map (serreEvaluationCyclesIso Ev S).hom := by
    apply (cancel_mono ((G).map S.iCycles)).mp
    simp only [Functor.comp_map,Category.assoc,← F.map_comp,
      serreEvaluationCyclesIso_hom_i]
  apply (cancel_epi ((S.map G).homologyπ)).mp
  rw [serreEvaluationHomologyComparison_projection,← Category.assoc,hπ,
    Category.assoc,← F.map_comp,serreEvaluationHomologyComparison_projection,
    F.map_comp,← Category.assoc,← hc]

/-- The independently fixed original target-point map has this exact
one-way comparison presentation. -/
private theorem cartierCommonPoint_composite :
    originalCartierCommonStalkTargetPoint C hregular hdim w p hp j =
      serreEvaluationHomologyComparison G ((DQ).sc C.codimension) ≫
        (G).map (hTarget).hom ≫
          originalCartierCommonTargetStalkPointSections C hregular hdim w p hp j := by
  rw [cartierCommonComparison_composite]
  simp only [originalCartierCommonStalkTargetPoint,
    commonPoint% frozenCommonTargetAffineHomology,Functor.map_comp,
    Functor.comp_map,Category.assoc]

/-- The inclusion into the original extended common row and its top
projection carry exactly the SAME original cycle. -/
@[reassoc] private theorem cartierCommonTruncation_cycles :
    cyclesMap ((GZ).map j₁ι) c ≫ (serreMapExtendCyclesIso G DQ C.codimension).hom ≫
      (serreEvaluationCyclesIso G ((DQ).sc C.codimension)).hom =
    (serreEvaluationCyclesIso G ((J₁).sc c)).hom ≫
      (G).map ((J₁).iCycles c ≫ topCycle) := by
  apply (cancel_mono ((G).map ((DQ).iCycles C.codimension))).mp
  simp only [Category.assoc,serreEvaluationCyclesIso_hom_i,
    serreMapExtendCyclesIso_hom_iCycles,cyclesMap_i_assoc,
    Functor.mapHomologicalComplex_map_f,← (G).map_comp,liftCycles_i,
    serreNatTruncationTop,serreNatTruncationι,
    arithmeticCommonTwistSerreTruncationι,
    arithmeticCommonTwistSerreTruncation,arithmeticCommonTwistDualComplex]
  rw [(G).map_comp,← Category.assoc,serreEvaluationCyclesIso_hom_i_assoc]

/-- The accepted original top-homology projection, evaluated without an
exactness hypothesis, agrees with the actual extended-row inclusion. -/
private theorem cartierCommonTruncation_homology :
    homologyMap ((GZ).map p₁) c ≫
      serreEvaluationHomologyComparison G ((SS).X₂.sc c) ≫
        (G).map (singleObjHomologySelfIso (ComplexShape.up ℤ) c (AS).X₂).hom =
    homologyMap ((GZ).map j₁ι) c ≫ (toNat).hom ≫
      serreEvaluationHomologyComparison G ((DQ).sc C.codimension) ≫ (G).map (hTarget).hom := by
  apply (cancel_epi (((GZ).obj J₁).homologyπ c)).mp
  have hn := serreEvaluationHomologyComparison_naturality G
    ((shortComplexFunctor _ (ComplexShape.up ℤ) c).map p₁)
  rw [Category.assoc,hn,serreEvaluationHomologyComparison_projection_assoc]
  simp only [← (G).map_comp,Category.assoc]
  have hp₁ : (J₁).homologyπ c ≫ homologyMap p₁ c ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) c (AS).X₂).hom =
      (J₁).iCycles c ≫ topCycle ≫ (DQ).homologyπ C.codimension ≫ (hTarget).hom := by
    rw [homologyπ_naturality_assoc,homologyπ_singleObjHomologySelfIso_hom]
    simp only [singleObjCyclesSelfIso_hom,Category.assoc,cyclesMap_i_assoc,
      arithmeticCommonTwistSerreToSingle,HomologicalComplex.comp_f,
      single_map_f_self,Iso.inv_hom_id_assoc,
      serreNatTruncationToHomology_f_top_assoc]
  rw [hp₁]
  rw [homologyπ_naturality_assoc,serreMapExtendHomologyIso_projection_assoc,
    serreEvaluationHomologyComparison_projection_assoc,
    cartierCommonTruncation_cycles_assoc]
  simp only [(G).map_comp,Category.assoc]

/-- The genuine supported quotient section is restriction of the original
SI section; single-row homology and evaluation retain this same arrow. -/
private theorem cartierSupportedSingle_restriction :
    homologyMap ((GZ).map (SS).g) c ≫
      originalCartierLocalizedSupportedPoint C hregular hdim w p hp j =
    serreEvaluationHomologyComparison G ((SS).X₂.sc c) ≫
      (G).map (singleObjHomologySelfIso (ComplexShape.up ℤ) c (AS).X₂).hom ≫
        originalCartierCommonTargetStalkPointSections C hregular hdim w p hp j := by
  unfold originalCartierLocalizedSupportedPoint
  rw [← Category.assoc,serreEvaluationHomologyComparison_naturality,
    Category.assoc,← (G).map_comp]
  change _ ≫ (G).map (homologyMap ((single _ (ComplexShape.up ℤ) c).map (AS).g) c ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) c (AS).X₃).hom) ≫ _ = _
  rw [singleObjHomologySelfIso_hom_naturality,(G).map_comp,Category.assoc,
    originalCartierSupportedStalkPointSections_restriction]

/-- The original integer/natural Hom coordinates cancel exactly, before
any Ext generator or residue is mentioned. -/
@[reassoc] private theorem cartierCommonCoordinates_cancel :
    homologyMap (eQ).hom c ≫
      originalCartierCommonHomologyToStalk C hregular hdim w p hp j = (toNat).hom := by
  simp only [Iso.trans_hom,homologyMap_comp,originalCartierCommonHomologyToStalk,
    originalCartierCommonStalkHomIsoZ,Category.assoc,
    extendHomologyIso_hom_naturality,homologyMapIso_hom,
    Iso.hom_inv_id_assoc,serreMapExtendHomologyIso,Iso.trans_hom]

/-- Exact supported-point readback on every common truncated class. -/
private theorem cartierSupportedTruncation_point :
    homologyMap ((GZ).map p₁) c ≫ homologyMap ((GZ).map (SS).g) c ≫
      originalCartierLocalizedSupportedPoint C hregular hdim w p hp j =
    homologyMap ((GZ).map j₁ι) c ≫ homologyMap (eQ).hom c ≫
      originalCartierCommonHomologyToStalk C hregular hdim w p hp j ≫
        originalCartierCommonStalkTargetPoint C hregular hdim w p hp j := by
  rw [cartierSupportedSingle_restriction,← Category.assoc,
    cartierCommonTruncation_homology,cartierCommonCoordinates_cancel_assoc,
    cartierCommonPoint_composite]
  simp only [Category.assoc]

/-- The canonical local quotient of the ORIGINAL Hom cone, on the original
common summand, is the original S6 target-point map. No supplied normalization
square and no choice of a class representative occurs in the statement. -/
theorem originalCartierLocalizedSupportedPoint_inr (y : (DQH).homology c) :
    originalCartierLocalizedSupportedPoint C hregular hdim w p hp j
      (localQ (homologyMap (mappingCone.inr dR) c y)) =
    originalCartierCommonStalkTargetPoint C hregular hdim w p hp j
      (originalCartierCommonHomologyToStalk C hregular hdim w p hp j y) := by
  let a := originalCartierDualSheafTruncationArrow C (E).ι (E).cartier
    (locallyRankOne_unit C.X)
  let localLeft := originalCartierLocalizedDualLeftRoof C hregular hdim w p hp j
  let localCoord := originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j
  let t := homologyMap ((GZ).map j₁ι) c ≫ homologyMap (eQ).hom c
  letI := arithmeticCommonTwistSerreTruncationι_affine_quasiIso C I O
    (E).cartier (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
    V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
  letI : QuasiIso ((GZ).map j₁ι) := inferInstance
  letI : IsIso t := inferInstance
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective t).mp inferInstance y
  rw [← hx]
  have hinr : homologyMap (mappingCone.inr ((GZ).map a)) c ≫
      homologyMap localLeft c ≫ homologyMap localCoord c =
      t ≫ homologyMap (mappingCone.inr dR) c := by
    rw [← homologyMap_comp,← homologyMap_comp]
    unfold localLeft localCoord originalCartierLocalizedDualLeftRoof
      originalCartierLocalizedFullConeCoordinates originalCartierStalkHomConeCoordinates
    simp only [mappingCone.map, mappingCone.inr_desc,
      ← homologyMap_comp,Category.assoc,Iso.trans_hom]
    rfl
  have hquot := originalCartierLocalizedHomConeQuotient_inr C hregular hdim w p hp j x
  have hinput := congrArg (fun f => f x) hinr
  simp only [ModuleCat.comp_apply] at hinput
  rw [hinput] at hquot
  rw [hquot]
  simpa only [ModuleCat.comp_apply,t] using
    congrArg (fun f => f x) (cartierSupportedTruncation_point C hregular hdim w p hp j)

end ArithCoh.Faltings.RiemannRochConstruction
