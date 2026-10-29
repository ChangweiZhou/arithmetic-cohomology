import RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointTensorMetric
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.SerreLambda.LineInverseCoherence
import RequestProject.RelativeCanonical.GeometricComplexPointDualFrame
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-! Narrow actual original Cartier dual/evaluation receiver with SAME global
omegaAdj map. Reuses exact proved e36/e1d bodies against Root full owners;
no imported original Core frame or replacement effective-divisor record. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor
namespace Evaluation
private theorem coordinates_frame {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (A : ModuleTrivialOn F U) : IsFrameOn ((A.e U le_rfl).symm 1) U := by
  intro W hW _
  have hres : F.presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) =
      (A.e W hW).symm 1 := by
    simpa only [resO,map_one] using ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(X,U))
  rw [hres]
  have he (r : Γ(X,W)) : A.e W hW (r • (A.e W hW).symm 1) = r := by
    rw [LinearEquiv.map_smul,LinearEquiv.apply_symm_apply]
    exact mul_one r
  constructor
  · intro r t h
    exact (he r).symm.trans ((congrArg (A.e W hW) h).trans (he t))
  · intro z
    exact ⟨A.e W hW z,(A.e W hW).injective (he _)⟩

private def dualPairing {X : Scheme.{0}} (L : X.Modules) : LineSectionPairing L (dual L) where
  app W := (show Γ(dual L,W) →ₗ[Γ(X,W)] (Γ(L,W) →ₗ[Γ(X,W)] Γ(X,W)) from
    { toFun := localHomEval
      map_add' := by intro x y; ext z; rfl
      map_smul' := by intro a x; ext z; exact localHomEval_smul a x z }).flip
  res U W h s f := by
    exact (LocalLinearHom.app_naturality (show LocalLinearHom L (SheafOfModules.unit X.ringCatSheaf) U from f)
      (Over.homMk (homOfLE h) : Over.mk (homOfLE h) ⟶ Over.mk (𝟙 U)) s).symm

private theorem frame_spans {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (s : Γ(F,U)) (hs : IsFrameOn s U) (x : Γ(F,U)) : ∃ a : Γ(X,U), a • s = x := by
  obtain ⟨a,ha⟩ := (hs.bijective (le_refl U) (le_refl U)).surjective x
  have hi : F.presheaf.map (homOfLE (le_refl U)).op s = s := by
    change F.presheaf.map (𝟙 (op U)) s = s
    exact ConcreteCategory.congr_hom (F.presheaf.map_id (op U)) s
  exact ⟨a,by simpa only [hi] using ha⟩

private theorem eval_bijective {X : Scheme.{0}} (L : X.Modules) (U : X.Opens)
    (s : Γ(L,U)) (hs : IsFrameOn s U) :
    Function.Bijective (fun f : Γ(dual L,U) => localHomEval f s) := by
  have he (a : Γ(X,U)) : localHomEval (a • dualFrame s hs) s = a := by
    rw [localHomEval_smul,dualFrame_eval_frame,smul_eq_mul,mul_one]
  constructor
  · intro f g h
    obtain ⟨a,rfl⟩ := frame_spans (dual L) U (dualFrame s hs) (isFrameOn_dualFrame s hs) f
    obtain ⟨b,rfl⟩ := frame_spans (dual L) U (dualFrame s hs) (isFrameOn_dualFrame s hs) g
    change localHomEval (a • dualFrame s hs) s = localHomEval (b • dualFrame s hs) s at h
    rw [he,he] at h
    rw [h]
  · intro a
    change Γ(X,U) at a
    exact ⟨a • dualFrame s hs,he a⟩
end Evaluation
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Constructed from actual canonical sheaf-dual evaluation on every open. -/
def canonicalCartierDualToInverse :
    dual (immersionIdealSheaf E.ι) ⟶ lineInverse (immersionIdealSheaf E.ι) E.cartier :=
  pairingToLineInverseHom (immersionIdealSheaf E.ι) E.cartier
    (Evaluation.dualPairing (immersionIdealSheaf E.ι))

instance canonicalCartierDualToInverse_isIso : IsIso (canonicalCartierDualToInverse C E) := by
  apply pairingToInverseHom_isIso
    (Evaluation.dualPairing (immersionIdealSheaf E.ι))
    (lineInverseCover (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseCover (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseCover_covers (immersionIdealSheaf E.ι) E.cartier) id (fun _ => le_rfl)
  intro k W hW
  exact Evaluation.eval_bijective _ W _
    (Evaluation.coordinates_frame _ _
      ((lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k).mono hW))

/-- Original inverse-Cartier line to canonical sheaf dual,with no arbitrary
line isomorphism supplied. -/
def canonicalCartierInverseDualIso :
    lineInverse (immersionIdealSheaf E.ι) E.cartier ≅ dual (immersionIdealSheaf E.ι) :=
  (asIso (canonicalCartierDualToInverse C E)).symm

/-- Whole original evaluation normalization on EVERY original open/section. -/
theorem canonicalCartierDualToInverse_evaluation (W : C.X.Opens)
    (x : Γ(immersionIdealSheaf E.ι,W)) (f : Γ(dual (immersionIdealSheaf E.ι),W)) :
    (lineInverseSectionPairing (immersionIdealSheaf E.ι) E.cartier).app W x
      ((canonicalCartierDualToInverse C E).app W f) = localHomEval f x :=
  pairingToInverseHom_evaluation _ _ _ _ W x f


/-- Literal ideal frame from original Cartier local freeness. -/
def cartierFrame (x : C.X) (W : C.X.Opens)
    (hW : W ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) :=
  ((lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier x).e W hW).symm 1

theorem cartierFrame_isFrame (x : C.X) (W : C.X.Opens)
    (hW : W ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) :
    IsFrameOn (cartierFrame C E x W hW) W :=
  Evaluation.coordinates_frame _ _
    ((lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier x).mono hW)

def inverseCoordinates (x : C.X) :
    ModuleTrivialOn (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) where
  e _W hW := chartSections (inverseLineFrameCocycle
    (lineInverseCover (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier)) x hW
  res _W _W' _hW h s := chartSections_res _ _ _ h s

theorem canonicalCartierDualToInverse_generator (x : C.X) (W : C.X.Opens)
    (hW : W ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) :
    (canonicalCartierDualToInverse C E).app W
      (dualFrame (cartierFrame C E x W hW) (cartierFrame_isFrame C E x W hW)) =
      ((inverseCoordinates C E x).e W hW).symm 1 := by
  apply ((inverseCoordinates C E x).e W hW).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := canonicalCartierDualToInverse_evaluation C E W
    (cartierFrame C E x W hW)
    (dualFrame (cartierFrame C E x W hW) (cartierFrame_isFrame C E x W hW))
  rw [dualFrame_eval_frame,lineInverseSectionPairing_coordinates
    (immersionIdealSheaf E.ι) E.cartier x W hW] at h
  simpa only [cartierFrame,LinearEquiv.apply_symm_apply,one_mul] using h

theorem canonicalCartierInverseDualIso_generator (x : C.X) (W : C.X.Opens)
    (hW : W ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) :
    (canonicalCartierInverseDualIso C E).hom.app W
      (((inverseCoordinates C E x).e W hW).symm 1) =
      dualFrame (cartierFrame C E x W hW) (cartierFrame_isFrame C E x W hW) := by
  rw [← canonicalCartierDualToInverse_generator C E x W hW]
  exact congrArg (fun f => f.app W
    (dualFrame (cartierFrame C E x W hW) (cartierFrame_isFrame C E x W hW)))
    (asIso (canonicalCartierDualToInverse C E)).hom_inv_id


namespace PointEvaluation
private theorem iso_section {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback p).mapIso e)).toLinearEquiv
      (geometricComplexPointSection F p U hr s) =
      geometricComplexPointSection G p U hr (e.hom.app U s) := by
  let T := (Scheme.Modules.pullback p).map e.hom
  let ηF := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let ηG := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  have hu : T.app (p ⁻¹ᵁ U) (ηF.app U s) = ηG.app U (e.hom.app U s) :=
    congrArg (fun q : F ⟶ (Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pullback p).obj G) => q.app U s)
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality e.hom).symm
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf T).naturality (homOfLE htop).op) (ηF.app U s)
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
    (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map
      (homOfLE htop).op (ηG.app U (e.hom.app U s))
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
      (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map (homOfLE htop).op
      (T.app (p ⁻¹ᵁ U) (ηF.app U s)) at hn
  rw [hn,hu]
end PointEvaluation

variable (p : Spec (CommRingCat.of ℂ) ⟶ C.X)
  (U : C.X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p) (hr : Set.range p ⊆ (U : Set C.X))
  (x : C.X) (hU : U ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)

/-- Actual canonical inverse-to-dual point map;no new point identification. -/
def canonicalInversePointIso :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier) p ≃ₗ[ℂ]
      GeometricComplexPointFibre (dual (immersionIdealSheaf E.ι)) p :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback p).mapIso (canonicalCartierInverseDualIso C E))).toLinearEquiv

def canonicalInversePointCoordinate :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier) p ≃ₗ[ℂ] ℂ :=
  (canonicalInversePointIso C E p).trans
    (geometricComplexPointDualFrameCoordinates (immersionIdealSheaf E.ι) p U pU hp
      (cartierFrame C E x U hU) (cartierFrame_isFrame C E x U hU))

def canonicalInversePointUnit :=
  geometricComplexPointSection (lineInverse (immersionIdealSheaf E.ι) E.cartier) p U hr
    (((inverseCoordinates C E x).e U hU).symm 1)

theorem canonicalInversePointCoordinate_unit :
    canonicalInversePointCoordinate C E p U pU hp x hU
      (canonicalInversePointUnit C E p U hr x hU) = 1 := by
  unfold canonicalInversePointCoordinate canonicalInversePointUnit
  dsimp only [LinearEquiv.trans_apply,canonicalInversePointIso]
  rw [PointEvaluation.iso_section,canonicalCartierInverseDualIso_generator]
  exact geometricComplexPointFibreCoordinates_section _ _ _ _ _ _ _ _

/-- Canonical dual/evaluation metric on the TRUE original inverse-Cartier
point fibre. H is instantiated by SAME actual Green pole coefficient. -/
def canonicalInversePointCore (H : ℝ) (hH : 0 < H) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier) p) :=
  geometricFibreWeightedHermitianCore _ _
    (canonicalInversePointCoordinate C E p U pU hp x hU) H⁻¹ (inv_pos.mpr hH)

theorem canonicalInversePointCore_norm (H : ℝ) (hH : 0 < H)
    (v : GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier) p) :
    letI := canonicalInversePointCore C E p U pU hp x hU H hH
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier) p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖canonicalInversePointCoordinate C E p U pU hp x hU v‖ * H := by
  rw [geometricFibreWeightedHermitianCore_norm,div_inv_eq_mul]

theorem canonicalInversePointCore_unit_norm (H : ℝ) (hH : 0 < H) :
    letI := canonicalInversePointCore C E p U pU hp x hU H hH
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier) p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖canonicalInversePointUnit C E p U hr x hU‖ = H := by
  rw [canonicalInversePointCore_norm,canonicalInversePointCoordinate_unit,norm_one,one_mul]

end ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor
