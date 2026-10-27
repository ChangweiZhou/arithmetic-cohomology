import FaltingsRRActualFrozenPacketAmbientDerivative
import FaltingsRRActualFrozenStalkConormalDifferential
import RequestProject.Archimedean.ComplexFibreRefinedConormalDifferential
import RequestProject.Archimedean.ComplexFibreConormalBasisTransition

/-! SOURCE ONLY / UNCOMPILED. Unchanged actual conormal-to-stalk maps and
its cotangent differential square, split out before the atlas application.
The three receiver definitions are exposed with their same bodies. -/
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

/-- Exactly the actual ambient-to-curve stalk presentation, with the
packet's already proved scalar action. -/
def actualRRFrozenPacketStalkExtension : Algebra.Extension ℂ A₀ :=
  Algebra.Extension.ofSurjective (IsScalarTower.toAlgHom ℂ B A₀)
    ((iσ).stalkMap_surjective xj)

local notation "SC" => actualRRFrozenPacketStalkExtension C hregular hdim w p hp j i a r W hW hRange hqW

/-- The actual polynomial presentation maps to the actual stalk presentation.
Its lower square is the previously proved original geometric stalk square. -/
def actualRRFrozenPacketPolynomialStalkExtensionHom : (PC).Hom SC where
  toRingHom := ρ
  toRingHom_algebraMap := by
    intro c
    rfl
  algebraMap_toRingHom := by
    intro z
    exact RingHom.congr_fun
      (actualRRFrozenPacketStalkPolynomialSquare
        C hregular hdim w p hp j i a r W hW hRange hqW) z

def actualRRFrozenPacketConormalToNested :
    (ModuleCat.extendScalars χ).obj (polynomialConormalModule C₀ w.embedding i) ≅
      (ModuleCat.extendScalars τ).obj NC :=
  (ModuleCat.extendScalarsComp ((g).hom.comp (f).hom) τ).app
      (polynomialConormalModule C₀ w.embedding i) ≪≫
    (ModuleCat.extendScalars τ).mapIso
      ((ModuleCat.extendScalarsComp (f).hom (g).hom).app
        (polynomialConormalModule C₀ w.embedding i))

theorem actualRRFrozenPacketConormalToNested_one (z : (PC).Cotangent) :
    (actualRRFrozenPacketConormalToNested C hregular hdim w p hp j i a r W hW hRange hqW).hom
      ((1 : A₀) ⊗ₜ[R₀,χ] z) =
      (1 : A₀) ⊗ₜ[T] ((1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀] z)) := by
  simp only [actualRRFrozenPacketConormalToNested,Iso.trans_hom,Functor.mapIso_hom,
    ModuleCat.hom_comp,LinearMap.comp_apply]
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul,
    ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.extendScalarsComp_hom_app_one_tmul]

/-- Canonical conormal specialization. This is the map of the actual two
presentations, extended along the actual packet scalar and associated once. -/
def actualRRFrozenPacketConormalStalkMap : A₀ ⊗[T] NC →ₗ[A₀] (SC).Cotangent :=
  (LinearMap.liftBaseChange A₀ (Algebra.Extension.Cotangent.map
    (actualRRFrozenPacketPolynomialStalkExtensionHom
      C hregular hdim w p hp j i a r W hW hRange hqW))).comp
      (actualRRFrozenPacketConormalToNested
        C hregular hdim w p hp j i a r W hW hRange hqW).inv.hom

/-- No equation-frame claim enters this square. It is the actual
cotangentComplex_mk identity on every class of the polynomial kernel. -/
theorem actualRRFrozenPacketConormalStalkMap_differential
    (z : A₀ ⊗[T] NC) :
    actualRRFrozenPacketNestedAmbientStalkEquiv
        C hregular hdim w p hp j i a r W hW hRange hqW
      ((nestedCotangentInjection C w.embedding i f g).baseChange A₀ z) =
      (SC).cotangentComplex
        (actualRRFrozenPacketConormalStalkMap
          C hregular hdim w p hp j i a r W hW hRange hqW z) := by
  let e := actualRRFrozenPacketConormalToNested C hregular hdim w p hp j i a r W hW hRange hqW
  let l : A₀ ⊗[T] NC →ₗ[A₀] A₀ ⊗[B] KaehlerDifferential ℂ B :=
    (actualRRFrozenPacketNestedAmbientStalkEquiv
      C hregular hdim w p hp j i a r W hW hRange hqW).toLinearMap.comp
        ((nestedCotangentInjection C w.embedding i f g).baseChange A₀)
  let rmap : A₀ ⊗[T] NC →ₗ[A₀] A₀ ⊗[B] KaehlerDifferential ℂ B :=
    (SC).cotangentComplex.comp
      (actualRRFrozenPacketConormalStalkMap
        C hregular hdim w p hp j i a r W hW hRange hqW)
  have he : e.hom ≫ ModuleCat.ofHom l = e.hom ≫ ModuleCat.ofHom rmap := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro u
    obtain ⟨u,rfl⟩ := Algebra.Extension.Cotangent.mk_surjective u
    change l (e.hom ((1 : A₀) ⊗ₜ[R₀,χ] Algebra.Extension.Cotangent.mk u)) =
      rmap (e.hom ((1 : A₀) ⊗ₜ[R₀,χ] Algebra.Extension.Cotangent.mk u))
    have hr : rmap (e.hom ((1 : A₀) ⊗ₜ[R₀,χ]
        Algebra.Extension.Cotangent.mk u)) =
        (1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B (ρ u.1) := by
      dsimp only [rmap,LinearMap.comp_apply,actualRRFrozenPacketConormalStalkMap]
      rw [Iso.hom_inv_id_apply,LinearMap.liftBaseChange_tmul,one_smul,
        Algebra.Extension.Cotangent.map_mk,
        Algebra.Extension.cotangentComplex_mk]
      rfl
    rw [hr]
    dsimp only [l,LinearMap.comp_apply]
    rw [actualRRFrozenPacketConormalToNested_one,LinearMap.baseChange_tmul]
    change actualRRFrozenPacketNestedAmbientStalkEquiv
      C hregular hdim w p hp j i a r W hW hRange hqW
      ((1 : A₀) ⊗ₜ[T] ((1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀]
        (PC).cotangentComplex (Algebra.Extension.Cotangent.mk u)))) = _
    rw [Algebra.Extension.cotangentComplex_mk]
    exact actualRRFrozenPacketNestedAmbientStalkEquiv_D
      C hregular hdim w p hp j i a r W hW hRange hqW u.1
  have hm : ModuleCat.ofHom l = ModuleCat.ofHom rmap := (cancel_epi e.hom).mp he
  exact congrArg (fun m => m z) hm

end ArithCoh.Faltings.RiemannRochConstruction
