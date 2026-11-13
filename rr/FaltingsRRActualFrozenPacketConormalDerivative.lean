import FaltingsRRActualPacketConormalIdealModule
import FaltingsRROriginalConormalIdealSection
import FaltingsRROriginalAtlasConormalUnit

/-! SOURCE ONLY / UNCOMPILED. Actual original atlas basis under the SAME
nested conormal injection and packet ambient Kaehler receiver. This source
retains every original coefficient action and the genuine common-open germ.
All proof bodies are explicit; no validation or acceptance is asserted. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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

local instance : IsClosedImmersion C.embedding := C.closed
local instance : (I).IsQuasicoherent := originalClosedImmersionIdeal_isQuasicoherent C.embedding
local instance : Algebra Γ(P₀,Ui) B := (δi).toAlgebra
local instance : Algebra Γ(P₀,Ui) A₀ := (δA).toAlgebra
local instance : IsScalarTower Γ(P₀,Ui) B A₀ :=
  IsScalarTower.of_algebraMap_eq' (actualRRFrozenOriginalIdealStalkSquare
    C hregular hdim w p hp j i a r W hW hRange hqW)

/-- The exact scalar-square transport followed by the canonical associator. -/
def actualRRFrozenOriginalIdealScalarReassoc :
    (ModuleCat.extendScalars δA).obj (ModuleCat.of Γ(P₀,Ui) Ji) ≅
    (ModuleCat.extendScalars β).obj
      ((ModuleCat.extendScalars δi).obj (ModuleCat.of Γ(P₀,Ui) Ji)) :=
  eqToIso (congrArg
      (fun d => (ModuleCat.extendScalars d).obj (ModuleCat.of Γ(P₀,Ui) Ji))
      (actualRRFrozenOriginalIdealStalkSquare
        C hregular hdim w p hp j i a r W hW hRange hqW)) ≪≫
    (ModuleCat.extendScalarsComp δi β).app (ModuleCat.of Γ(P₀,Ui) Ji)

/-- The same scalar transport sends an ideal unit to the same double unit. -/
theorem actualRRFrozenOriginalIdealScalarReassoc_one (z : Ji) :
    (actualRRFrozenOriginalIdealScalarReassoc
      C hregular hdim w p hp j i a r W hW hRange hqW).hom
      ((1 : A₀) ⊗ₜ[Γ(P₀,Ui),δA] z) =
      (1 : A₀) ⊗ₜ[B,β] ((1 : B) ⊗ₜ[Γ(P₀,Ui),δi] z) := by
  simp only [actualRRFrozenOriginalIdealScalarReassoc,Iso.trans_hom,
    ModuleCat.hom_comp,LinearMap.comp_apply]
  rw [ComplexFibreChartIdealExtension.eqToIso_extendScalars_one_tmul,
    ModuleCat.extendScalarsComp_hom_app_one_tmul]

/-- The actual conormal class after A-specialization equals the actual
B-ideal class and the original quotient-cotangent comparison. -/
theorem actualRRFrozenOriginalIdealClassScalar_reassoc :
    actualRRFrozenOriginalIdealClassScalar
      C hregular hdim w p hp j i a r W hW hRange hqW =
    (actualRRFrozenOriginalIdealScalarReassoc
      C hregular hdim w p hp j i a r W hW hRange hqW).hom ≫
      (ModuleCat.extendScalars β).map
        (ModuleCat.ofHom (actualRRFrozenOriginalStandardIdealTensorMap
          C hregular hdim w p hp j i a r W hRange hqW)) ≫
      (extensionScalarsCotangentIso SC).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply]
  rw [actualRRFrozenOriginalIdealScalarReassoc_one,
    ModuleCat.ExtendScalars.map_tmul,extensionScalarsCotangentIso_one_tmul]
  change (LinearMap.liftBaseChange A₀
    (actualRRFrozenOriginalIdealClassLinear
      C hregular hdim w p hp j i a r W hW hRange hqW))
      ((1 : A₀) ⊗ₜ[Γ(P₀,Ui),δA] z) = _
  rw [LinearMap.liftBaseChange_tmul,one_smul,
    actualRRFrozenOriginalStandardIdealTensorMap,
    LinearMap.liftBaseChange_tmul,one_smul]
  rfl

variable (k : C.regularImmersion.ι)
  (b : Spec T ⟶ (conormalCover C k).toScheme)
  (h : u ≫ complexFibreι C₀ w.embedding = b ≫ (conormalCover C k).ι)
local notation "hk" => actualRRFrozenPacketAtlas_mem
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "fv" => actualRRFrozenOriginalStalkEquationsAt
  C hregular hdim w p hp j k hk
local notation "V" => conormalCover C k
local notation "Uk" => C.regularImmersion.U k
local notation "Uc" => Uk ⊓ Ui
local notation "si" => Spec.map (CommRingCat.ofHom δi) ≫ (hUi).fromSpec
local notation "hsc" => actualRRFrozenOriginalStandardStalk_common_top
  C hregular hdim w p hp j i a r W hRange hqW k b h

private theorem packetOriginalConormalTop :
    ⊤ ≤ (u ≫ complexFibreι C₀ w.embedding) ⁻¹ᵁ V := by
  rw [h]
  simp
local notation "hVT" => packetOriginalConormalTop C w i a r k b h
local notation "hδT" => originalRefinedIdealSection_top C w.embedding i (f ≫ g) Uk hVT

private theorem packetOriginalIdealBTop : ⊤ ≤ si ⁻¹ᵁ Uk :=
  (hsc).trans ((Opens.map (si).base).monotone inf_le_left)
local notation "hδB" => packetOriginalIdealBTop C hregular hdim w p hp j i a r W hRange hqW k b h

private theorem packetOriginalIdealATop :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom δA) ≫ (hUi).fromSpec) ⁻¹ᵁ Uk := by
  change ⊤ ≤ (Spec.map (δT ≫ CommRingCat.ofHom τ) ≫ (hUi).fromSpec) ⁻¹ᵁ Uk
  rw [Spec.map_comp,Category.assoc]
  exact le_trans (by simp) ((Opens.map (Spec.map (CommRingCat.ofHom τ)).base).monotone hδT)
local notation "hδA" => packetOriginalIdealATop C hregular hdim w p hp j i a r W hW hRange hqW k b h

private theorem packetOriginalIdealABTop :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom δi ≫ CommRingCat.ofHom β) ≫ (hUi).fromSpec) ⁻¹ᵁ Uk := by
  rw [Spec.map_comp,Category.assoc]
  exact le_trans (by simp) ((Opens.map (Spec.map (CommRingCat.ofHom β)).base).monotone hδB)
local notation "hδAB" => packetOriginalIdealABTop C hregular hdim w p hp j i a r W hRange hqW k b h

/-- The B receiver on the atlas open is the SAME receiver already defined
on the genuine atlas/standard-chart overlap. This is just restriction of
the original ideal section through the actual pullback unit. -/
private theorem packetOriginalAtlasSection_B (v : Fin C.codimension) :
    originalIdealAffinePullbackSection C.embedding Ui hUi
      (CommRingCat.ofHom δi) Uk hδB
      (actualRRFrozenOriginalEquationIdealSection
        C hregular hdim w p hp j k hk v) =
    actualRRFrozenOriginalCommonIdealTensor
      C hregular hdim w p hp j i a r W hRange hqW k b h v := by
  unfold originalIdealAffinePullbackSection actualRRFrozenOriginalCommonIdealTensor
  apply congrArg (fun z => (tilde.isoTop _).inv
    ((originalIdealAffinePullbackIso C.embedding Ui hUi
      (CommRingCat.ofHom δi)).hom.app ⊤ z))
  exact (originalPullbackSectionTop_restrict si I inf_le_left hδB hsc
    (actualRRFrozenOriginalEquationIdealSection
      C hregular hdim w p hp j k hk v)).symm

/-- Literal A/B scalar-extension evaluation of the SAME atlas section. -/
private theorem packetOriginalAtlasSection_class (v : Fin C.codimension) :
    actualRRFrozenOriginalIdealClassScalar
      C hregular hdim w p hp j i a r W hW hRange hqW
      (originalIdealAffinePullbackSection C.embedding Ui hUi
        (CommRingCat.ofHom δA) Uk hδA
        (actualRRFrozenOriginalEquationIdealSection
          C hregular hdim w p hp j k hk v)) =
    Algebra.Extension.Cotangent.of
      (actualRRFrozenOriginalCommonIdealClass
        C hregular hdim w p hp j i a r W hRange hqW k b h v) := by
  let s := actualRRFrozenOriginalEquationIdealSection
    C hregular hdim w p hp j k hk v
  have he : CommRingCat.ofHom δA = CommRingCat.ofHom δi ≫ CommRingCat.ofHom β :=
    congrArg CommRingCat.ofHom (actualRRFrozenOriginalIdealStalkSquare
      C hregular hdim w p hp j i a r W hW hRange hqW)
  have hs := originalIdealAffinePullbackSection_congr C.embedding Ui hUi
    (CommRingCat.ofHom δA) he Uk hδA hδAB s
  have ht := originalIdealAffinePullbackSection_comp C.embedding Ui hUi
    (CommRingCat.ofHom δi) (CommRingCat.ofHom β) Uk hδB hδAB s
  rw [actualRRFrozenOriginalIdealClassScalar_reassoc]
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,
    actualRRFrozenOriginalIdealScalarReassoc,Iso.trans_hom]
  rw [hs,ht,ModuleCat.ExtendScalars.map_tmul,
    extensionScalarsCotangentIso_one_tmul,packetOriginalAtlasSection_B]
  rfl

/-- Full actual original atlas section readback. The inverse coordinate,
original ideal pullback-unit, original refined conormal receiver, actual
polynomial comparison, and actual ambient/curve stalk maps are all retained. -/
theorem actualRRFrozenPacketOriginalConormalSection_stalk
    (v : Fin C.codimension) :
    actualRRFrozenPacketConormalStalkMap
        C hregular hdim w p hp j i a r W hW hRange hqW
      ((1 : A₀) ⊗ₜ[T]
        (conormalAssociativity C w.embedding i f g).hom
          (originalConormalSectionElement C w.embedding i (f ≫ g) V hVT
            (((conormalCoordinates C k).e V le_rfl).symm (Pi.single v 1)))) =
      Algebra.Extension.Cotangent.of
        (actualRRFrozenOriginalConormalMap C hregular hdim w p hp j k hk
          (C.regularImmersion.conormalBasis k v)) := by
  let s := actualRRFrozenOriginalEquationIdealSection
    C hregular hdim w p hp j k hk v
  have hs : (originalIdealSectionsIso C.embedding Uk).inv
      (originalArithmeticAtlasEquationIdeal C k v) = s := by
    apply congrArg (originalIdealSectionsIso C.embedding Uk).inv
    apply Subtype.ext
    rfl
  rw [originalArithmeticConormalCoordinate_unit,hs,
    originalConormalSectionElement_ideal_unit]
  let zA := originalIdealAffinePullbackSection C.embedding Ui hUi
    (CommRingCat.ofHom δA) Uk hδA s
  have ht := originalIdealAffinePullbackSection_comp C.embedding Ui hUi
    δT (CommRingCat.ofHom τ) Uk hδT hδA s
  have hm := congrArg (fun m => m zA)
    (actualRRFrozenPacketConormalIdealModule
      C hregular hdim w p hp j i a r W hW hRange hqW)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at hm
  rw [ht,ModuleCat.ExtendScalars.map_tmul,ModuleCat.ExtendScalars.map_tmul] at hm
  exact hm.trans ((packetOriginalAtlasSection_class
    C hregular hdim w p hp j i a r W hW hRange hqW k b h v).trans
      (congrArg Algebra.Extension.Cotangent.of
        (actualRRFrozenOriginalCommonIdealClass_basis
          C hregular hdim w p hp j i a r W hRange hqW k b h v)))

/-- The existing extracted basis is the original coordinate generator. -/
theorem actualRRFrozenPacketConormalStalkMap_basis (v : Fin C.codimension) :
    actualRRFrozenPacketConormalStalkMap
        C hregular hdim w p hp j i a r W hW hRange hqW
      ((1 : A₀) ⊗ₜ[T] nestedEquationBasis C w.embedding i f g k b h v) =
      Algebra.Extension.Cotangent.of
        (actualRRFrozenOriginalConormalMap C hregular hdim w p hp j k hk
          (C.regularImmersion.conormalBasis k v)) := by
  simpa only [nestedEquationBasis,Module.Basis.map_apply,
    originalConormalSectionElement_generator C w.embedding i (f ≫ g) k b h V
      le_rfl hVT] using
    actualRRFrozenPacketOriginalConormalSection_stalk
      C hregular hdim w p hp j i a r W hW hRange hqW k b h v

/-- The SAME actual old basis has the SAME original equation derivative in
the packet ambient receiver. There is no additional conormal normalization. -/
theorem actualRRFrozenPacketNestedAmbientStalkEquiv_equation_basis
    (v : Fin C.codimension) :
    actualRRFrozenPacketNestedAmbientStalkEquiv
        C hregular hdim w p hp j i a r W hW hRange hqW
      ((1 : A₀) ⊗ₜ[T] nestedCotangentInjection C w.embedding i f g
        (nestedEquationBasis C w.embedding i f g k b h v)) =
      (1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B (fv v) := by
  rw [← LinearMap.baseChange_tmul,
    actualRRFrozenPacketConormalStalkMap_differential,
    actualRRFrozenPacketConormalStalkMap_basis,
    actualRRFrozenOriginalConormalMap_basis]
  exact Algebra.Extension.cotangentComplex_mk SC _

end ArithCoh.Faltings.RiemannRochConstruction
