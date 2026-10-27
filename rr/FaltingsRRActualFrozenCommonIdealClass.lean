import FaltingsRRActualFrozenCommonIdealStalk
import RequestProject.Archimedean.ComplexFibreChartIdealExtensionNormalization

/-! SOURCE ONLY / UNCOMPILED. The original atlas equation and the original
standard-projective ideal section agree at the SAME ambient germ through
their genuine common open. No extension of an atlas equation to the entire
standard projective open is assumed. -/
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

variable (k : C.regularImmersion.ι)
  (b : Spec T ⟶ (conormalCover C k).toScheme)
  (h : u ≫ complexFibreι C₀ w.embedding = b ≫ (conormalCover C k).ι)
local notation "hk" => actualRRFrozenPacketAtlas_mem
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "U₀" => C.regularImmersion.U k
local notation "Ui" => ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i
local notation "Uc" => U₀ ⊓ Ui
local notation "I" => immersionIdealSheaf C.embedding
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (I).IsQuasicoherent :=
  ArithCoh.RelativeCanonical.immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion C.embedding
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt
  C hregular hdim w p hp j k hk
local notation "fv" => actualRRFrozenOriginalStalkEquationsAt
  C hregular hdim w p hp j k hk


local notation "hUi" => ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension i
local notation "hyUi" => actualRRFrozenPacketAmbientChart_mem
  C hregular hdim w p hp j i a r W hRange hqW


local notation "δi" => actualRRFrozenOriginalStandardStalkScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "Ji" => RingHom.ker (C.embedding.app Ui).hom
local notation "Jb" => RingHom.ker β
local instance : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local instance : Algebra Γ(P₀,Ui) B := (δi).toAlgebra

/-- The actual original standard-open ideal base changes to the genuine
closed-embedding stalk kernel, retaining nilpotents and all coefficients. -/
theorem actualRRFrozenOriginalStandardIdeal_stalk : (Ji).map δi = Jb := by
  let V : (Pσ).Opens := πσ ⁻¹ᵁ Ui
  letI : IsAffineHom πσ := by
    change IsAffineHom (CategoryTheory.Limits.pullback.fst _
      (complexArithmeticBaseMap K w.embedding))
    infer_instance
  have hV : IsAffineOpen V := (hUi).preimage πσ
  have hy : yj ∈ V := hyUi
  have hs : RingHom.ker ((iσ).app V).hom = (Ji).map ((πσ).app Ui).hom :=
    closedPullback_app_kernel_on_affineOpen
      (complexFibreProjectiveEmbedding_isPullback C₀ w.embedding) Ui hUi
  have hg : ((Pσ).presheaf.germ V yj hy).hom.comp ((πσ).app Ui).hom = δi := by
    ext z
    exact (Scheme.Hom.germ_stalkMap_apply πσ Ui yj hy z).symm
  rw [← hg,← Ideal.map_map,← hs]
  exact (closedImmersion_stalkMap_kernel_on_affineOpen iσ V hV xj hy).symm

/-- The actual kernel map on original ideal elements. -/
def actualRRFrozenOriginalStandardIdealMap : Ji →ₗ[Γ(P₀,Ui)] Jb where
  toFun z := ⟨δi z.1, by
    rw [← actualRRFrozenOriginalStandardIdeal_stalk
      C hregular hdim w p hp j i a r W hRange hqW]
    exact Ideal.mem_map_of_mem δi z.2⟩
  map_add' x y := Subtype.ext (map_add δi x.1 y.1)
  map_smul' c z := Subtype.ext (map_mul δi c z.1)

/-- Its genuine scalar extension to B, on the original affine tensor model. -/
def actualRRFrozenOriginalStandardIdealTensorMap :
    (ModuleCat.extendScalars δi).obj (ModuleCat.of Γ(P₀,Ui) Ji) →ₗ[B] Jb :=
  LinearMap.liftBaseChange B
    (actualRRFrozenOriginalStandardIdealMap
      C hregular hdim w p hp j i a r W hRange hqW)

/-- The retained scalar coordinate is the inclusion of this actual ideal
map, on EVERY tensor, not only on the regular-equation generators. -/
theorem actualRRFrozenOriginalStandardIdealTensorMap_value
    (t : (ModuleCat.extendScalars δi).obj (ModuleCat.of Γ(P₀,Ui) Ji)) :
    (actualRRFrozenOriginalStandardIdealTensorMap
      C hregular hdim w p hp j i a r W hRange hqW t).1 =
      originalIdealAffinePullbackScalar C.embedding Ui (CommRingCat.ofHom δi) t := by
  let l : (ModuleCat.extendScalars δi).obj (ModuleCat.of Γ(P₀,Ui) Ji) →ₗ[B] B :=
    (Jb).subtype.comp (actualRRFrozenOriginalStandardIdealTensorMap
      C hregular hdim w p hp j i a r W hRange hqW)
  let rmap := (originalIdealAffinePullbackScalar C.embedding Ui
    (CommRingCat.ofHom δi)).hom
  have h : ModuleCat.ofHom l = ModuleCat.ofHom rmap := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro z
    change (actualRRFrozenOriginalStandardIdealTensorMap
      C hregular hdim w p hp j i a r W hRange hqW ((1 : B) ⊗ₜ[Γ(P₀,Ui),δi] z)).1 = _
    rw [actualRRFrozenOriginalStandardIdealTensorMap,
      LinearMap.liftBaseChange_tmul,one_smul]
    change δi z.1 =
      (affineScalarTensorIso (CommRingCat.ofHom δi)).hom
        ((ModuleCat.extendScalars δi).map (ModuleCat.ofHom (Ji).subtype)
          ((1 : B) ⊗ₜ[Γ(P₀,Ui),δi] z))
    rw [ModuleCat.ExtendScalars.map_tmul,affineScalarTensorIso_one_tmul]
  exact congrArg (fun q => q t) h

/-- The original section's class in the actual stalk ideal conormal. -/
def actualRRFrozenOriginalCommonIdealClass (v : Fin C.codimension) : (Jb).Cotangent :=
  (Jb).toCotangent (actualRRFrozenOriginalStandardIdealTensorMap
    C hregular hdim w p hp j i a r W hRange hqW
      (actualRRFrozenOriginalCommonIdealTensor
        C hregular hdim w p hp j i a r W hRange hqW k b h v))

/-- The raw original atlas basis and the ACTUAL standard-affine section
receiver give the same ideal class; no basis is redefined or renormalized. -/
theorem actualRRFrozenOriginalCommonIdealClass_basis (v : Fin C.codimension) :
    actualRRFrozenOriginalCommonIdealClass
      C hregular hdim w p hp j i a r W hRange hqW k b h v =
    actualRRFrozenOriginalConormalMap C hregular hdim w p hp j k hk
      (C.regularImmersion.conormalBasis k v) := by
  rw [actualRRFrozenOriginalConormalMap_basis]
  apply congrArg (Jb).toCotangent
  apply Subtype.ext
  rw [actualRRFrozenOriginalStandardIdealTensorMap_value,
    actualRRFrozenOriginalCommonIdealTensor_value]

end ArithCoh.Faltings.RiemannRochConstruction
