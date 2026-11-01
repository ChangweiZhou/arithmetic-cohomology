import RequestProject.Faltings.Calculus.ActualCartierTensorPointNormProduct
import Mathlib.CategoryTheory.Adjunction.Mates

/-! Actual native E-then-point residue carrier and canonical tensor metric.
Private reuse of Root's frozen checked geometric carrier donor;public maps
are actual original N=omegaAdj(E),not a supplied isometry/interface. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Modules)

private theorem root_pullbackComp_unit_section (W : Z.Opens) (s : Γ(F,W)) :
    ((Scheme.Modules.pullbackComp f g).hom.app F).app ((f ≫ g) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app W s)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F).app W s := by
  have hu := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv F
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hv := congrArg (fun α => α ≫ (Scheme.Modules.pushforward (f ≫ g)).map
    ((Scheme.Modules.pullbackComp f g).hom.app F)) hu
  simp only [Category.assoc,← Functor.map_comp,Iso.inv_hom_id_app] at hv
  rw [Adjunction.comp_unit_app] at hv
  have he := ConcreteCategory.congr_hom (congrArg (fun α => α.app W) hv) s
  exact he


variable {A B : Scheme.{0}} (f : B ⟶ A) (F : A.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ B)

private theorem root_pointSection_pullbackComp (W : A.Opens) (U : B.Opens)
    (hU : U ≤ f ⁻¹ᵁ W) (hpU : Set.range p ⊆ (U : Set B)) (β : Γ(F,W)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ((Scheme.Modules.pullbackComp p f).app F)).hom
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hpU
        (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE hU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W β))) =
      geometricComplexPointSection F (p ≫ f) W
        (by rintro _ ⟨x,rfl⟩; exact hU (hpU ⟨x,rfl⟩)) β := by
  rw [geometricComplexPointSection_restrict]
  let e := (Scheme.Modules.pullbackComp p f).hom.app F
  let hp : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    intro x _
    exact hU (hpU ⟨x,rfl⟩)
  let b := (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      ((Scheme.Modules.pullback f).obj F)).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W β))
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf e).naturality (homOfLE hp).op) b
  dsimp only [geometricComplexPointSection]
  change e.app ⊤
    (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE hp).op b) = _
  change e.app ⊤
    (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE hp).op b) =
    ((Scheme.Modules.pullback (p ≫ f)).obj F).presheaf.map (homOfLE hp).op
      (e.app (p ⁻¹ᵁ (f ⁻¹ᵁ W)) b) at hn
  rw [hn]
  dsimp only [e,b]
  exact congrArg (fun s => ((Scheme.Modules.pullback (p ≫ f)).obj F).presheaf.map
    (homOfLE hp).op s) (root_pullbackComp_unit_section p f F W β)


end ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport

open NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (pE : Spec (CommRingCat.of ℂ) ⟶ E.D)
  (pA : Spec (CommRingCat.of ℂ) ⟶ C.X) (hp : pE ≫ E.ι = pA)

private def nativePointIso :
    GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj N) pE ≃ₗ[ℂ]
      GeometricComplexPointFibre N pA :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (((Scheme.Modules.pullbackComp pE E.ι).app N) ≪≫
      ((Scheme.Modules.pullbackCongr hp).app N))).toLinearEquiv

private def nativePointRange (W : C.X.Opens) (hrW : Set.range pA ⊆ (W : Set C.X)) :
    Set.range pE ⊆ (E.ι ⁻¹ᵁ W : Set E.D) := by
  rintro _ ⟨x,rfl⟩
  change (pE ≫ E.ι) x ∈ (W : Set C.X)
  rw [hp]
  exact hrW ⟨x,rfl⟩

private theorem pointSectionCongr {X : Scheme.{0}} (F : X.Modules)
    {p q : Spec (CommRingCat.of ℂ) ⟶ X} (h : p = q)
    (W : X.Opens) (hp : Set.range p ⊆ (W : Set X))
    (hq : Set.range q ⊆ (W : Set X)) (s : Γ(F,W)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullbackCongr h).app F)).hom
      (geometricComplexPointSection F p W hp s) = geometricComplexPointSection F q W hq s := by
  cases h
  simp [Scheme.Modules.pullbackCongr]

private theorem nativePointIso_section (W : C.X.Opens)
    (hrW : Set.range pA ⊆ (W : Set C.X)) (beta : Γ(N,W)) :
    nativePointIso C E N pE pA hp
      (geometricComplexPointSection ((Scheme.Modules.pullback E.ι).obj N) pE
        (E.ι ⁻¹ᵁ W) (nativePointRange C E pE pA hp W hrW)
        ((((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app W) beta)) =
      geometricComplexPointSection N pA W hrW beta := by
  change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    (((Scheme.Modules.pullbackCongr hp).app N).hom))
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (((Scheme.Modules.pullbackComp pE E.ι).app N).hom)) _) = _
  have hs := root_pointSection_pullbackComp E.ι N pE W (E.ι ⁻¹ᵁ W) le_rfl
    (nativePointRange C E pE pA hp W hrW) beta
  have hid (s : Γ((Scheme.Modules.pullback E.ι).obj N,E.ι ⁻¹ᵁ W)) :
      ((Scheme.Modules.pullback E.ι).obj N).presheaf.map (homOfLE (le_refl (E.ι ⁻¹ᵁ W))).op s = s := by
    change ((Scheme.Modules.pullback E.ι).obj N).presheaf.map (𝟙 (op (E.ι ⁻¹ᵁ W))) s = s
    exact ConcreteCategory.congr_hom (((Scheme.Modules.pullback E.ι).obj N).presheaf.map_id _) s
  rw [hid] at hs
  simp only [Functor.mapIso_hom] at hs
  rw [hs]
  exact pointSectionCongr N hp W _ hrW beta

variable (aN : GeometricComplexPointFibre N pA ≃ₗ[ℂ] ℂ) (H : ℝ) (hH : 0 < H)

private theorem nativePointIso_inner
    (v w : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj N) pE) :
    (geometricFibreWeightedHermitianCore ((Scheme.Modules.pullback E.ι).obj N) pE
      ((nativePointIso C E N pE pA hp).trans aN) H hH).inner v w =
    (geometricFibreWeightedHermitianCore N pA aN H hH).inner
      (nativePointIso C E N pE pA hp v) (nativePointIso C E N pE pA hp w) := rfl

private theorem nativePointIso_norm
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj N) pE) :
    Real.sqrt ((geometricFibreWeightedHermitianCore ((Scheme.Modules.pullback E.ι).obj N) pE
      ((nativePointIso C E N pE pA hp).trans aN) H hH).inner v v).re =
    Real.sqrt ((geometricFibreWeightedHermitianCore N pA aN H hH).inner
      (nativePointIso C E N pE pA hp v) (nativePointIso C E N pE pA hp v)).re := rfl


end ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport


namespace ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
local macro "weight%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorUnitWeight)
local macro "weightPos%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorUnitWeight_pos)
local macro "pointNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.pointNorm)
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ArithCoh.Archimedean.ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    ArithCoh.Jorgenson.DeligneDualLine.cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (q : ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (pE : Spec (CommRingCat.of ℂ) ⟶ E.D)
  (hp : pE ≫ E.ι =
    (q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
      ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ)
  (x : C.X)
  (hCartier : C.embedding ⁻¹ᵁ D.V ≤ ArithCoh.SerreLambda.lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
  (hJ : originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
    (originalJacobian C σ hSmooth D g hD
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)) ≠ 0)
  (rho otherG : ℝ) (hG : 0 < otherG)

/-- The native restriction-point to arithmetic tensor-point map is the
ACTUAL canonical moduleSpecGamma(pullbackComp then pullbackCongr). -/
def actualSupportedResiduePointIso :
    GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj
      (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE ≃ₗ[ℂ]
    GeometricComplexPointFibre (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
      ((q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ) :=
  NativePointTransport.nativePointIso C E
    (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier) pE _ hp

/-- WHOLE original sequential E-pullback then point section is carried by
this SAME actual native point isomorphism to the original arithmetic point
section;the source range is produced from the actual geometric square. -/
theorem actualSupportedResiduePointIso_section (W : C.X.Opens)
    (hrW : Set.range
      ((q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ) ⊆ (W : Set C.X))
    (beta : Γ(ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier,W)) :
    actualSupportedResiduePointIso C E σ hSmooth D g q pE hp
      (geometricComplexPointSection ((Scheme.Modules.pullback E.ι).obj
        (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE
        (E.ι ⁻¹ᵁ W) (NativePointTransport.nativePointRange C E pE _ hp W hrW)
        ((((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
          (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)).app W) beta)) =
    geometricComplexPointSection (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
      ((q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ) W hrW beta := by
  exact NativePointTransport.nativePointIso_section C E
    (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier) pE _ hp W hrW beta

/-- Native point metric is transported through this actual constructed map;
no metric-isometry comparison is supplied. -/
def actualSupportedCanonicalPointCore :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj
        (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :=
  geometricFibreWeightedHermitianCore _ _
    ((actualSupportedResiduePointIso C E σ hSmooth D g q pE hp).trans
      (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier))
    (weight% C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)⁻¹
    (inv_pos.mpr (weightPos% C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG))

theorem actualSupportedResiduePointIso_inner
    (v w : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj
      (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :
    (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG).inner v w =
    (FactorTensorPointMetric.actualFactorTensorPointCore C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG).inner
      (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v)
      (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp w) := rfl

theorem actualSupportedResiduePointIso_norm
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj
      (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :
    pointNorm% (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG) v =
    pointNorm% (FactorTensorPointMetric.actualFactorTensorPointCore C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)
      (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v) := rfl

/-- EVERY actual native E-restriction point vector has the true canonical
tensor norm under SAME constructed point map and SAME Cartier Jacobian. -/
theorem actualSupportedCanonicalPointCore_norm
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj
      (ArithCoh.SerreLambda.arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :
    pointNorm% (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG) v =
      ‖FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier
          (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v) /
        originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
          (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
          (originalJacobian C σ hSmooth D g hD
            (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier))‖ * otherG := by
  rw [actualSupportedResiduePointIso_norm]
  exact FactorTensorPointMetric.actualFactorTensorPointCore_norm C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG _
end ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint
