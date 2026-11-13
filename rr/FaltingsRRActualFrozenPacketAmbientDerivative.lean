import FaltingsRRActualFrozenPacketStalkScalars
import FaltingsRROriginalAdjunctionSectionFactorization
import RequestProject.Archimedean.ComplexRefinedAmbientDifferentialComparison

/-! SOURCE ONLY / UNCOMPILED. Literal frozen ambient differential input to
eta's original nested ambient receiver. The construction uses only canonical
scalar-extension compositions and the actual ambient/curve stalk square.
It is NOT the inverse of adjunction, and no new normalization is chosen. -/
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

/-- Three canonical composition isomorphisms, retaining the literal nested
original ambient module as the codomain. -/
private def packetPolynomialToNested :
    (ModuleCat.extendScalars ((τ).comp ((g).hom.comp ((f).hom.comp π)))).obj Ωp ≅
      (ModuleCat.extendScalars τ).obj NM :=
  (ModuleCat.extendScalarsComp ((g).hom.comp ((f).hom.comp π)) τ).app Ωp ≪≫
    (ModuleCat.extendScalars τ).mapIso
      ((ModuleCat.extendScalarsComp ((f).hom.comp π) (g).hom).app Ωp ≪≫
        (ModuleCat.extendScalars (g).hom).mapIso
          ((ModuleCat.extendScalarsComp π (f).hom).app Ωp))

private theorem packetPolynomialToNested_one (v : KaehlerDifferential ℂ Poly) :
    (packetPolynomialToNested C hregular hdim w p hp j i a r W hW hRange hqW).hom
      ((1 : A₀) ⊗ₜ[Poly,(τ).comp ((g).hom.comp ((f).hom.comp π))] v) =
      (1 : A₀) ⊗ₜ[T] ((1 : T) ⊗ₜ[S₀]
        ((1 : S₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[Poly,π] v))) := by
  simp only [packetPolynomialToNested, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
  rw [ModuleCat.ExtendScalars.map_tmul]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
  rw [ModuleCat.ExtendScalars.map_tmul]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul]

private theorem packetScalarTransport_one
    {R A : Type} [CommRing R] [CommRing A]
    (f g : R →+* A) (h : f = g) (M : ModuleCat R) (v : M) :
    (eqToIso (congrArg (fun z => (ModuleCat.extendScalars z).obj M) h)).hom
      ((1 : A) ⊗ₜ[R,f] v) = (1 : A) ⊗ₜ[R,g] v := by
  cases h
  rfl

/-- The original polynomial action square is the only data transport.
The differential comparison afterward is the original canonical one. -/
private def packetPolynomialToAmbient :
    (ModuleCat.extendScalars ((τ).comp ((g).hom.comp ((f).hom.comp π)))).obj Ωp ≅
      ModuleCat.of A₀ (A₀ ⊗[B] KaehlerDifferential ℂ B) :=
  eqToIso (congrArg (fun z => (ModuleCat.extendScalars z).obj Ωp)
      (actualRRFrozenPacketStalkPolynomialSquare
        C hregular hdim w p hp j i a r W hW hRange hqW).symm) ≪≫
    (ModuleCat.extendScalarsComp ρ β).app Ωp ≪≫
    (ModuleCat.extendScalars β).mapIso
      (actualRRFrozenPacketAmbientKaehlerEquiv
        C hregular hdim w p hp j i a r W hRange hqW).toModuleIso

private theorem packetPolynomialToAmbient_one_D (v : Poly) :
    (packetPolynomialToAmbient C hregular hdim w p hp j i a r W hW hRange hqW).hom
      ((1 : A₀) ⊗ₜ[Poly,(τ).comp ((g).hom.comp ((f).hom.comp π))]
        KaehlerDifferential.D ℂ Poly v) =
      (1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B (ρ v) := by
  simp only [packetPolynomialToAmbient, Iso.trans_hom, Functor.mapIso_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [packetScalarTransport_one]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
  rw [ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun z => (1 : A₀) ⊗ₜ[B] z)
    (by simpa only [one_smul] using
      actualRRFrozenPacketAmbientKaehlerEquiv_tmul_D
        C hregular hdim w p hp j i a r W hRange hqW (1 : B) v)

/-- Canonical comparison from the actual nested ambient module, at the actual
curve stalk, to the ambient differential module at that stalk. -/
def actualRRFrozenPacketNestedAmbientStalkEquiv :
    A₀ ⊗[T] NM ≃ₗ[A₀] A₀ ⊗[B] KaehlerDifferential ℂ B :=
  ((packetPolynomialToNested C hregular hdim w p hp j i a r W hW hRange hqW).symm ≪≫
    packetPolynomialToAmbient C hregular hdim w p hp j i a r W hW hRange hqW).toLinearEquiv

/-- Universal polynomial-generator formula, also available for applying the
existing original conormal-basis coordinate theorem. -/
theorem actualRRFrozenPacketNestedAmbientStalkEquiv_D (v : Poly) :
    actualRRFrozenPacketNestedAmbientStalkEquiv
        C hregular hdim w p hp j i a r W hW hRange hqW
      ((1 : A₀) ⊗ₜ[T] ((1 : T) ⊗ₜ[S₀]
        ((1 : S₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[Poly,π]
          KaehlerDifferential.D ℂ Poly v)))) =
      (1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B (ρ v) := by
  rw [← packetPolynomialToNested_one C hregular hdim w p hp j i a r W hW hRange hqW]
  change (packetPolynomialToAmbient C hregular hdim w p hp j i a r W hW hRange hqW).hom
    ((packetPolynomialToNested C hregular hdim w p hp j i a r W hW hRange hqW).inv
      ((packetPolynomialToNested C hregular hdim w p hp j i a r W hW hRange hqW).hom _)) = _
  rw [Iso.hom_inv_id_apply]
  exact packetPolynomialToAmbient_one_D C hregular hdim w p hp j i a r W hW hRange hqW v

/-- Actual nested Kähler projection, followed by the original common-open
readback, on the same universal differential. -/
theorem actualRRFrozenPacketNestedProjection_D (v : Poly) :
    originalRRNestedScalarDifferentialReadback C w.embedding i a r W hW hRange A₀
      ((proj).baseChange A₀
        ((1 : A₀) ⊗ₜ[T] ((1 : T) ⊗ₜ[S₀]
          ((1 : S₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[Poly,π]
            KaehlerDifferential.D ℂ Poly v))))) =
      (1 : A₀) ⊗ₜ[G] KaehlerDifferential.D ℂ G (α (g (f (π v)))) := by
  have hp : proj ((1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀]
        ((1 : R₀) ⊗ₜ[Poly,π] KaehlerDifferential.D ℂ Poly v))) =
      (1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀] KaehlerDifferential.D ℂ R₀ (π v)) := by
    change (1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀]
      KaehlerDifferential.mapBaseChange ℂ Poly R₀
        ((1 : R₀) ⊗ₜ[Poly,π] KaehlerDifferential.D ℂ Poly v)) = _
    simp only [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, one_smul]
  have hq : principalKaehlerReceiverEquiv C w.embedding i a r
      ((1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀] KaehlerDifferential.D ℂ R₀ (π v))) =
      KaehlerDifferential.D ℂ T (g (f (π v))) := by
    exact ArithCoh.Archimedean.BundledDoubleEtaleKaehler.bundledDoubleEtaleKaehlerEquiv_D
      f g (π v)
  rw [LinearMap.baseChange_tmul, hp]
  simp only [originalRRNestedScalarDifferentialReadback, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, hq,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

/-- The original nested projection is the actual ambient-to-curve differential
map, not a new map specified by its value on the frozen section. -/
theorem actualRRFrozenPacketNestedProjection_square
    (x : A₀ ⊗[T] NM) :
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ G A₀
      (originalRRNestedScalarDifferentialReadback C w.embedding i a r W hW hRange A₀
        ((proj).baseChange A₀ x)) =
    KaehlerDifferential.mapBaseChange ℂ B A₀
      (actualRRFrozenPacketNestedAmbientStalkEquiv
        C hregular hdim w p hp j i a r W hW hRange hqW x) := by
  let b := (nestedAmbientBasis C w.embedding i f g).baseChange A₀
  have hh :
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ G A₀).toLinearMap.comp
        ((originalRRNestedScalarDifferentialReadback C w.embedding i a r W hW hRange A₀).comp
          ((proj).baseChange A₀)) =
      (KaehlerDifferential.mapBaseChange ℂ B A₀).comp
        (actualRRFrozenPacketNestedAmbientStalkEquiv
          C hregular hdim w p hp j i a r W hW hRange hqW).toLinearMap := by
    apply b.ext
    intro v
    have hb : b v =
        (1 : A₀) ⊗ₜ[T] ((1 : T) ⊗ₜ[S₀] ((1 : S₀) ⊗ₜ[R₀]
          ((1 : R₀) ⊗ₜ[Poly,π] KaehlerDifferential.D ℂ Poly (MvPolynomial.X v)))) := by
      rw [Module.Basis.baseChange_apply]
      simp only [nestedAmbientBasis, Module.Basis.map_apply]
      rw [extendedAmbientBasis_apply]
      change (1 : A₀) ⊗ₜ[T]
        ((ModuleCat.extendScalarsComp (f).hom (g).hom).hom.app
          (polynomialAmbientModule C₀ w.embedding i)
            ((1 : T) ⊗ₜ[R₀,(g).hom.comp (f).hom]
              ((1 : R₀) ⊗ₜ[Poly,π]
                KaehlerDifferential.D ℂ Poly (MvPolynomial.X v)))) = _
      rw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
    simp only [LinearMap.comp_apply, hb]
    rw [actualRRFrozenPacketNestedProjection_D,
      actualRRFrozenPacketNestedAmbientStalkEquiv_D,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.mapBaseChange_tmul,
      one_smul, one_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    exact congrArg (KaehlerDifferential.D ℂ A₀)
      (DFunLike.congr_fun (actualRRFrozenPacketStalkPolynomialSquare
        C hregular hdim w p hp j i a r W hW hRange hqW) (MvPolynomial.X v)).symm
  exact DFunLike.congr_fun hh x

local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P Area hConnected p hp j W hWG hqW
local notation "tW" => (Xσ).presheaf.map (homOfLE hWG).op (dG).2.2.1

/-- The actual ambient derivative input. Only the canonical ambient comparison
is inverted; neither adjunction nor its normalization defines this vector. -/
def actualRRFrozenPacketAmbientDerivativeInput : A₀ ⊗[T] NM :=
  (actualRRFrozenPacketNestedAmbientStalkEquiv
    C hregular hdim w p hp j i a r W hW hRange hqW).symm
      ((1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B t)

/-- Terminal actual projection readback, in the original common-open
cotangent fibre retained by the fixed adjunction/point consumer. -/
theorem actualRRFrozenPacketAmbientDerivativeInput_projection :
    originalRRNestedScalarDifferentialReadback C w.embedding i a r W hW hRange A₀
      ((proj).baseChange A₀ (actualRRFrozenPacketAmbientDerivativeInput
        C hregular hdim hSmooth w P Area hConnected p hp j i a r W hW hWG hRange hqW)) =
      (1 : A₀) ⊗ₜ[G] KaehlerDifferential.D ℂ G tW := by
  apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ G A₀).injective
  rw [actualRRFrozenPacketNestedProjection_square]
  rw [actualRRFrozenPacketAmbientDerivativeInput, LinearEquiv.apply_symm_apply]
  simp only [KaehlerDifferential.mapBaseChange_tmul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    one_smul, KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D ℂ A₀)
    (actualRRFrozenGreenAmbientStalkLift_image
      C hregular hdim hSmooth w P Area hConnected p hp j W hWG hqW)

end ArithCoh.Faltings.RiemannRochConstruction
