import FaltingsRRActualFrozenCommonIdealClass
import FaltingsRRActualPacketConormalStalkCore
import FaltingsRROriginalRefinedConormalIdeal
import RequestProject.Archimedean.ComplexFibreChartIdealExtensionNormalization

/-! SOURCE ONLY / UNCOMPILED. The actual polynomial-conormal module suffix
and the actual ambient ideal-class receiver have the same value on every
original ideal tensor. The old basis is not changed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean
open scoped Classical TensorProduct ChangeOfRings
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement

local macro "packetLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "packetOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "packetGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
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
  (Area : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (packetLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (packetLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (packetLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((packetLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (packetOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj
local notation "Poly" => MvPolynomial (Fin C.dimension) ℂ
local notation "dG" => (packetGreen% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := Area)
  (hConnected := hConnected)
local notation "UG" => (Xσ).basicOpen (dG).1

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
variable (i : Fin (C.dimension + 1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a)
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((packetGreen% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := Area)
      (hConnected := hConnected))).1))
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (((packetOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j)).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "U" => complexProjectiveAmbientChartOpen C₀ w.embedding i
local notation "hU" => complexProjectiveAmbientChart_isAffine C₀ w.embedding i
local notation "ePoly" => complexProjectiveAmbientPolynomialAlgEquiv C₀ w.embedding i

local notation "A₀" => (Xσ).presheaf.stalk xj
local notation "R₀" => chartRing C₀ w.embedding i
local notation "S₀" => principalRing C w.embedding i a
local notation "T" => localizedRing C w.embedding i a r
local notation "G" => Γ(Xσ,W)
local notation "f" => principalRestriction C w.embedding i a
local notation "g" => localizationMap C w.embedding i a r
local notation "u" => refinedChartMap C₀ w.embedding i (f ≫ g)
local notation "α" => commonRefinementRingMap u W hW hRange
local notation "λW" => (Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩)
local notation "τ" => actualRRFrozenPacketCurveStalkScalar
  C hregular hdim w p hp j i a r W hW hRange hqW
local notation "β" => ((iσ).stalkMap xj).hom
local notation "ρ" => actualRRFrozenPacketAmbientPolynomialScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "π" => (complexFibreCoordinatePolynomialMap C₀ w.embedding i).toRingHom
local notation "Ωp" => ModuleCat.of Poly (KaehlerDifferential ℂ Poly)
local notation "NM" => nestedAmbientModule C w.embedding i f g
local notation "NQ" => nestedKaehlerModule C w.embedding i f g
local notation "proj" => nestedKaehlerProjection C w.embedding i f g

local instance : Algebra ℂ R₀ := affineSectionAlgebra (complexFibreMap C₀ w.embedding) _
local instance : Algebra ℂ S₀ := affineSectionAlgebra (complexFibreMap C₀ w.embedding) _
local instance : Algebra ℂ T :=
  ((g).hom.comp (algebraMap ℂ S₀)).toAlgebra
local instance : Algebra ℂ G := affineSectionAlgebra (complexFibreMap C₀ w.embedding) W
local instance : Algebra Poly R₀ := (π).toAlgebra
local instance : IsScalarTower ℂ Poly R₀ := IsScalarTower.of_algebraMap_eq fun c =>
  ((complexFibreCoordinatePolynomialMap C₀ w.embedding i).commutes c).symm
local instance : Algebra R₀ S₀ := (f).hom.toAlgebra
local instance : Algebra S₀ T := (g).hom.toAlgebra
local instance : Algebra T G := (α).hom.toAlgebra
local instance : Algebra G A₀ := (λW).hom.toAlgebra
local instance : Algebra T A₀ := actualRRFrozenPacketCurveStalkAlgebra
  C hregular hdim w p hp j i a r W hW hRange hqW
local instance : IsScalarTower T G A₀ := IsScalarTower.of_algebraMap_eq' rfl
local instance : Algebra Poly B := actualRRFrozenPacketAmbientPolynomialAlgebra
  C hregular hdim w p hp j i a r W hRange hqW
local instance : Algebra ℂ B := actualRRFrozenPacketAmbientComplexAlgebra
  C hregular hdim w p hp j i a r W hRange hqW
local instance : Algebra B A₀ := (β).toAlgebra
local instance : Algebra ℂ A₀ := actualRRFrozenPacketCurveComplexAlgebra
  C hregular hdim w p hp j W hqW
local instance : IsScalarTower ℂ G A₀ := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower ℂ B A₀ := actualRRFrozenPacketAmbientCurveScalarTower
  C hregular hdim w p hp j i a r W hW hRange hqW
local instance : IsScalarTower ℂ T G := commonRefinementScalarTower u W hW hRange
  (complexFibreMap C₀ w.embedding) (refinedChartMap_over_base C w.embedding i a r)
local instance : Algebra.FormallyEtale T G :=
  commonRefinementRingMap_formallyEtale u W hW hRange
local instance : IsLocalization (hW.primeIdealOf ⟨xj,hqW ⟨_,rfl⟩⟩).asIdeal.primeCompl A₀ :=
  hW.isLocalization_stalk ⟨xj,hqW ⟨_,rfl⟩⟩
local instance : Algebra.FormallyEtale G A₀ := Algebra.FormallyEtale.of_isLocalization
  (hW.primeIdealOf ⟨xj,hqW ⟨_,rfl⟩⟩).asIdeal.primeCompl
local instance : IsScalarTower ℂ R₀ S₀ :=
  IsScalarTower.of_algebraMap_eq fun c =>
    (congrArg (fun v => v.hom c)
      (affineSectionScalarMap_restrict (complexFibreMap C₀ w.embedding)
        ((Xσ).basicOpen_le a))).symm
local instance : IsScalarTower ℂ S₀ T := IsScalarTower.of_algebraMap_eq' rfl
local instance : Algebra.FormallyEtale R₀ S₀ := by
  letI : IsLocalization.Away a S₀ :=
    (complexFibreCurveChart_isAffineOpen C₀ w.embedding i).isLocalization_basicOpen a
  exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
local instance : Algebra.FormallyEtale S₀ T :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)


open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
local notation "NC" => nestedConormalModule C w.embedding i f g
local notation "PC" => complexFibreCoordinatePolynomialExtension C₀ w.embedding i
local notation "χ" => (τ).comp ((g).hom.comp (f).hom)
local notation "J" => RingHom.ker β
open ArithCoh.Archimedean.ComplexFibreConormalChartComparison
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialNormalization
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "Ui" => ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i
local notation "hUi" => ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension i
local notation "I" => immersionIdealSheaf C.embedding
local notation "δi" => actualRRFrozenOriginalStandardStalkScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "Ji" => RingHom.ker (C.embedding.app Ui).hom
local notation "δT" => originalRefinedIdealScalar C w.embedding i (f ≫ g)
local notation "δA" => (τ).comp (δT).hom
local notation "SC" => actualRRFrozenPacketStalkExtension
  C hregular hdim w p hp j i a r W hW hRange hqW
local instance : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local instance : Algebra R₀ A₀ := (χ).toAlgebra
local instance : IsScalarTower ℂ R₀ A₀ :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ A₀ c = τ (g (f (algebraMap ℂ R₀ c)))
    rw [← IsScalarTower.algebraMap_apply ℂ R₀ S₀,
      ← IsScalarTower.algebraMap_apply ℂ S₀ T,
      IsScalarTower.algebraMap_apply ℂ T G,
      IsScalarTower.algebraMap_apply ℂ G A₀]
    rfl

/-- The original standard-chart scalar, not merely the complex coordinate
scalar, has the SAME ambient stalk value. -/
theorem actualRRFrozenOriginalStandardStalkScalar_polynomial (z : Γ(P₀,Ui)) :
    ρ (originalToPolynomial C₀ w.embedding i z) = δi z := by
  change (Pσ).presheaf.germ U yj _
      (ePoly ((ePoly).symm (((complexProjectiveAmbientProjection C₀ w.embedding).app Ui) z))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (Scheme.Hom.germ_stalkMap_apply
    (complexProjectiveAmbientProjection C₀ w.embedding) Ui yj _ z).symm

/-- The original standard-ideal scalar to the curve stalk is literally
ambient specialization followed by the actual closed-embedding stalk map. -/
theorem actualRRFrozenOriginalIdealStalkSquare : δA = (β).comp δi := by
  ext z
  have hs := RingHom.congr_fun (actualRRFrozenPacketStalkPolynomialSquare
    C hregular hdim w p hp j i a r W hW hRange hqW)
      (originalToPolynomial C₀ w.embedding i z)
  rw [actualRRFrozenOriginalStandardStalkScalar_polynomial] at hs
  have hq : π (originalToPolynomial C₀ w.embedding i z) =
      (curveProjection C₀ w.embedding i) ((originalQuotient C₀ i) z) := by
    have hz := RingHom.congr_fun (complexFibreEmbeddingChartRingSquare C₀ w.embedding i) z
    have he := congrArg (fun t => t (originalToPolynomial C₀ w.embedding i z))
      (complexFibreEmbeddingChartMap_polynomial C₀ w.embedding i)
    rw [← he]
    dsimp only [originalToPolynomial]
    rw [AlgEquiv.apply_symm_apply]
    exact hz.symm
  rw [hq] at hs
  exact hs.symm

local instance : Algebra Γ(P₀,Ui) B := (δi).toAlgebra
local instance : Algebra Γ(P₀,Ui) A₀ := (δA).toAlgebra
local instance : IsScalarTower Γ(P₀,Ui) B A₀ :=
  IsScalarTower.of_algebraMap_eq' (actualRRFrozenOriginalIdealStalkSquare
    C hregular hdim w p hp j i a r W hW hRange hqW)

/-- Actual kernel-class map on the SAME original standard-open ideal. -/
def actualRRFrozenOriginalIdealClassLinear : Ji →ₗ[Γ(P₀,Ui)] (SC).Cotangent :=
  (Algebra.Extension.Cotangent.mk (P := SC)).restrictScalars Γ(P₀,Ui) |>.comp
    (actualRRFrozenOriginalStandardIdealMap
      C hregular hdim w p hp j i a r W hRange hqW)

/-- Its extension along the original composed packet scalar. -/
def actualRRFrozenOriginalIdealClassScalar :
    (ModuleCat.extendScalars δA).obj (ModuleCat.of Γ(P₀,Ui) Ji) ⟶
      ModuleCat.of A₀ (SC).Cotangent :=
  ModuleCat.ofHom (LinearMap.liftBaseChange A₀
    (actualRRFrozenOriginalIdealClassLinear
      C hregular hdim w p hp j i a r W hW hRange hqW))

/-- Original-to-polynomial conormal transport sends each unit tensor to
the class of the actual polynomial image, with the actual ideal inclusion. -/
private theorem actualOriginalPolynomialConormal_unit (z : Ji) :
    (originalConormalPolynomialIso C₀ w.embedding i).hom
      ((1 : R₀) ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C₀ i,
        curveProjection C₀ w.embedding i]
        ((1 : ComplexFibreChartIdealBaseChange.Curve C₀ i)
          ⊗ₜ[Γ(P₀,Ui),originalQuotient C₀ i] z)) =
    Algebra.Extension.Cotangent.mk (P := PC)
      ⟨originalToPolynomial C₀ w.embedding i z.1, by
        change π (originalToPolynomial C₀ w.embedding i z.1) = 0
        have he := RingHom.congr_fun (complexFibreEmbeddingChartRingSquare C₀ w.embedding i) z.1
        have hpoly := congrArg (fun q => q (originalToPolynomial C₀ w.embedding i z.1))
          (complexFibreEmbeddingChartMap_polynomial C₀ w.embedding i)
        rw [← hpoly]
        dsimp only [originalToPolynomial]
        rw [AlgEquiv.apply_symm_apply,← he,z.2,map_zero]⟩ := by
  change (complexFibreConormalCoordinateEquiv C₀ w.embedding i).symm
    ((extensionScalarsCotangentIso (complexFibreEmbeddingExtension C₀ w.embedding i)).hom
      ((conormalModuleIso C₀ w.embedding i).hom _)) = _
  rw [conormalModuleIso_one_tmul, extensionScalarsCotangentIso_one_tmul]
  apply (complexFibreConormalCoordinateEquiv C₀ w.embedding i).injective
  rw [LinearEquiv.apply_symm_apply,complexFibreConormalCoordinateEquiv,
    extensionCotangentCoordinateEquiv_mk]
  apply congrArg (Algebra.Extension.Cotangent.mk (P := complexFibreEmbeddingExtension C₀ w.embedding i))
  apply Subtype.ext
  rw [ComplexFibreChartIdealExtension.idealExtensionIso_one_tmul]
  exact (AlgEquiv.apply_symm_apply ePoly _).symm

/-- The existing polynomial module suffix equals the actual ideal-class
map on all original standard-ideal tensors, before choosing an atlas basis. -/
theorem actualRRFrozenPacketConormalIdealModule :
    (ModuleCat.extendScalarsComp (δT).hom τ).hom.app (ModuleCat.of Γ(P₀,Ui) Ji) ≫
      (ModuleCat.extendScalars τ).map
        (originalRefinedIdealConormalMap C w.embedding i (f ≫ g)) ≫
      (ModuleCat.extendScalars τ).map
        (conormalAssociativity C w.embedding i f g).hom ≫
      ModuleCat.ofHom (actualRRFrozenPacketConormalStalkMap
        C hregular hdim w p hp j i a r W hW hRange hqW) =
      actualRRFrozenOriginalIdealClassScalar
        C hregular hdim w p hp j i a r W hW hRange hqW := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,
    ModuleCat.extendScalarsComp_hom_app_one_tmul,
    ModuleCat.ExtendScalars.map_tmul,originalRefinedIdealConormalMap]
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul,
    ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.extendScalarsComp_hom_app_one_tmul]
  rw [actualOriginalPolynomialConormal_unit]
  change actualRRFrozenPacketConormalStalkMap
    C hregular hdim w p hp j i a r W hW hRange hqW
      ((actualRRFrozenPacketConormalToNested
        C hregular hdim w p hp j i a r W hW hRange hqW).hom
          ((1 : A₀) ⊗ₜ[R₀,χ] Algebra.Extension.Cotangent.mk _)) = _
  rw [actualRRFrozenPacketConormalStalkMap,LinearMap.comp_apply,
    Iso.hom_inv_id_apply,LinearMap.liftBaseChange_tmul,one_smul,
    Algebra.Extension.Cotangent.map_mk]
  change Algebra.Extension.Cotangent.mk (P := SC) _ =
    (LinearMap.liftBaseChange A₀
      (actualRRFrozenOriginalIdealClassLinear
        C hregular hdim w p hp j i a r W hW hRange hqW))
      ((1 : A₀) ⊗ₜ[Γ(P₀,Ui),δA] z)
  rw [LinearMap.liftBaseChange_tmul,one_smul]
  apply congrArg (Algebra.Extension.Cotangent.mk (P := SC))
  apply Subtype.ext
  exact actualRRFrozenOriginalStandardStalkScalar_polynomial
    C hregular hdim w p hp j i a r W hRange hqW z.1

end ArithCoh.Faltings.RiemannRochConstruction
