import FaltingsRRActualFrozenConormalCommonGerm
import FaltingsRROriginalIdealAffinePullback
import Mathlib.AlgebraicGeometry.Stalk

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

/-- The prescribed original projective-open scalar map into the SAME B. -/
def actualRRFrozenOriginalStandardStalkScalar : Γ(P₀,Ui) →+* B :=
  ((πσ).stalkMap yj).hom.comp ((P₀).presheaf.germ Ui (πσ yj) hyUi).hom
local notation "δi" => actualRRFrozenOriginalStandardStalkScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "si" => Spec.map (CommRingCat.ofHom δi) ≫ (hUi).fromSpec

/-- This is the genuine stalk morphism, not an open immersion of Spec B. -/
theorem actualRRFrozenOriginalStandardStalkMorphism :
    si = (Pσ).fromSpecStalk yj ≫ πσ := by
  change Spec.map ((P₀).presheaf.germ Ui (πσ yj) hyUi ≫ (πσ).stalkMap yj) ≫
    (hUi).fromSpec = _
  rw [Spec.map_comp,Category.assoc]
  change Spec.map ((πσ).stalkMap yj) ≫ (hUi).fromSpecStalk hyUi = _
  rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk πσ

/-- Its entire local spectrum is in every retained common open containing
its closed point. This uses only the genuine local-ring spectrum theorem. -/
theorem actualRRFrozenOriginalStandardStalk_common_top : ⊤ ≤ si ⁻¹ᵁ Uc := by
  apply (Scheme.preimage_eq_top_of_closedPoint_mem si ?_).ge
  rw [actualRRFrozenOriginalStandardStalkMorphism,Scheme.Hom.comp_apply,
    Scheme.fromSpecStalk_closedPoint]
  exact actualRRFrozenPacketOriginalCommonOpen_mem
    C hregular hdim w p hp j i a r W hRange hqW k b h

local notation "hsc" => actualRRFrozenOriginalStandardStalk_common_top
  C hregular hdim w p hp j i a r W hRange hqW k b h

/-- The actual affine-pullback scalar on the common open is the original
germ followed by the original ambientProjection stalk map. -/
theorem actualRRFrozenOriginalStandardStalk_common_scalar (z : Γ(P₀,Uc)) :
    (Scheme.ΓSpecIso B).hom ((si).appLE Uc ⊤ hsc z) =
      (πσ).stalkMap yj ((P₀).presheaf.germ Uc (πσ yj)
        (actualRRFrozenPacketOriginalCommonOpen_mem
          C hregular hdim w p hp j i a r W hRange hqW k b h) z) := by
  let hx : yj ∈ πσ ⁻¹ᵁ Uc := actualRRFrozenPacketOriginalCommonOpen_mem
    C hregular hdim w p hp j i a r W hRange hqW k b h
  have ht : ⊤ ≤ ((Pσ).fromSpecStalk yj) ⁻¹ᵁ (πσ ⁻¹ᵁ Uc) := by
    apply (Scheme.preimage_eq_top_of_closedPoint_mem ((Pσ).fromSpecStalk yj) ?_).ge
    simpa only [Scheme.fromSpecStalk_closedPoint] using hx
  have hm : ((Pσ).fromSpecStalk yj).appLE (πσ ⁻¹ᵁ Uc) ⊤ ht =
      (Pσ).presheaf.germ (πσ ⁻¹ᵁ Uc) yj hx ≫ (Scheme.ΓSpecIso B).inv := by
    dsimp only [Scheme.Hom.appLE]
    rw [Scheme.fromSpecStalk_app hx]
    simp only [Category.assoc,← Functor.map_comp]
    rw [show _ = 𝟙 _ from Subsingleton.elim _ _,Functor.map_id,Category.comp_id]
  have hc := Scheme.Hom.appLE_comp_appLE ((Pσ).fromSpecStalk yj) πσ
    Uc (πσ ⁻¹ᵁ Uc) ⊤ le_rfl ht
  rw [Scheme.Hom.appLE_eq_app,hm] at hc
  have hs : (si).appLE Uc ⊤ hsc =
      (πσ).app Uc ≫ (Pσ).presheaf.germ (πσ ⁻¹ᵁ Uc) yj hx ≫
        (Scheme.ΓSpecIso B).inv := by
    simpa only [actualRRFrozenOriginalStandardStalkMorphism,Category.assoc] using hc.symm
  rw [hs]
  simp only [ConcreteCategory.comp_apply,Iso.inv_hom_id_apply]
  exact (Scheme.Hom.germ_stalkMap_apply πσ Uc yj hx z).symm

/-- Actual original ideal section in the standard affine B-tensor model.
The input is the SAME atlas equation restricted to the common open. -/
def actualRRFrozenOriginalCommonIdealTensor (v : Fin C.codimension) :
    (ModuleCat.extendScalars δi).obj
      (ModuleCat.of Γ(P₀,Ui) (RingHom.ker (C.embedding.app Ui).hom)) :=
  (tilde.isoTop _).inv
    ((originalIdealAffinePullbackIso C.embedding Ui hUi (CommRingCat.ofHom δi)).hom.app ⊤
      (pullbackSectionTop si I Uc hsc
        (actualRRFrozenOriginalCommonIdealSection
          C hregular hdim w p hp j i a r W hRange hqW k b h v)))

/-- The terminal inclusion readback, before taking any cotangent quotient.
The actual tensor element's genuine scalar value is exactly f_v in B. -/
theorem actualRRFrozenOriginalCommonIdealTensor_value (v : Fin C.codimension) :
    originalIdealAffinePullbackScalar C.embedding Ui (CommRingCat.ofHom δi)
      (actualRRFrozenOriginalCommonIdealTensor
        C hregular hdim w p hp j i a r W hRange hqW k b h v) = fv v := by
  let t := actualRRFrozenOriginalCommonIdealTensor
    C hregular hdim w p hp j i a r W hRange hqW k b h v
  let s := actualRRFrozenOriginalCommonIdealSection
    C hregular hdim w p hp j i a r W hRange hqW k b h v
  let e := originalIdealAffinePullbackIso C.embedding Ui hUi (CommRingCat.ofHom δi)
  let m := originalIdealAffinePullbackScalar C.embedding Ui (CommRingCat.ofHom δi)
  have ht : (tilde.isoTop _).hom t =
      e.hom.app ⊤ (pullbackSectionTop si I Uc hsc s) := by
    exact Iso.inv_hom_id_apply _ _
  have hn := congrArg (fun m => m t) (tilde.toOpen_map_app m ⊤)
  have hs := originalIdealAffinePullbackIso_section C.embedding Ui hUi
    (CommRingCat.ofHom δi) Uc hsc s
  have hv : (Scheme.ΓSpecIso B).inv (m t) =
      (si).appLE Uc ⊤ hsc ((immersionIdealInclusion C.embedding).app Uc s) := by
    rw [← ht] at hs
    exact hn.symm.trans hs
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).injective
  rw [hv]
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).injective
  rw [Iso.inv_hom_id_apply,actualRRFrozenOriginalStandardStalk_common_scalar]
  rw [← originalIdealSectionsIso_inclusion_apply]
  exact actualRRFrozenOriginalCommonIdealSection_stalk
    C hregular hdim w p hp j i a r W hRange hqW k b h v

end ArithCoh.Faltings.RiemannRochConstruction
