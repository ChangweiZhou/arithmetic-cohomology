import RequestProject.Faltings.Calculus.ActualOriginalResiduePointCalibration
import RequestProject.Faltings.Calculus.ActualOriginalTensorFrameCoordinate
import RequestProject.Faltings.Calculus.ActualCanonicalCartierJacobianComparison

/-! SAME raw-unit comparison for actual original native residue point
coordinates. Immediate consumer: canonical native metric411 to published
original residue Gram1798 and arithmetic degree7d6. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointCoordinatesSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates_section)
local macro "nativeIso%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualNativeCartierTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport.nativePointIso)
local macro "nativeRange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualNativeCartierTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport.nativePointRange)
local macro "nativeSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualNativeCartierTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport.nativePointIso_section)

private theorem coordinate_ext_on_unit {V : Type} [AddCommGroup V] [Module ℂ V]
    (a b : V ≃ₗ[ℂ] ℂ) (u : V) (ha : a u = 1) (hb : b u = 1) : a = b := by
  ext v
  have hv : v = a v • u := by
    apply a.injective
    rw [map_smul,ha,smul_eq_mul,mul_one]
  have h := congrArg b hv
  simpa only [map_smul,hb,smul_eq_mul,mul_one] using h.symm

private theorem pointCoordinate_restricted_unit {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (Z U : X.Opens) (hUZ : U ≤ Z)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hrU : Set.range p ⊆ (U : Set X)) (hrZ : Set.range p ⊆ (Z : Set X))
    (A : ModuleTrivialOn F U) (s : Γ(F,Z))
    (hs : A.e U le_rfl (F.presheaf.map (homOfLE hUZ).op s) = 1) :
    pointCoordinates% F p U pU hp A (geometricComplexPointSection F p Z hrZ s) = 1 := by
  rw [← geometricComplexPointSection_restrict F p Z U hUZ hrU s]
  rw [pointCoordinatesSection% F p U pU hp hrU A,hs,map_one]

private theorem nativeCoordinate_unit {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (F : C.X.Modules) (pE : Spec (CommRingCat.of ℂ) ⟶ E.D)
    (pA : Spec (CommRingCat.of ℂ) ⟶ C.X) (hp : pE ≫ E.ι = pA)
    (Z U : C.X.Opens) (hUZ : U ≤ Z)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = pA)
    (hrU : Set.range pA ⊆ (U : Set C.X)) (hrZ : Set.range pA ⊆ (Z : Set C.X))
    (A : ModuleTrivialOn F U) (s : Γ(F,Z))
    (hs : A.e U le_rfl (F.presheaf.map (homOfLE hUZ).op s) = 1) :
    ((nativeIso% C E F pE pA hp).trans (pointCoordinates% F pA U pU hpU A))
      (geometricComplexPointSection ((Scheme.Modules.pullback E.ι).obj F) pE
        (E.ι ⁻¹ᵁ Z) (nativeRange% C E pE pA hp Z hrZ)
        (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app F).app Z s)) = 1 := by
  change pointCoordinates% F pA U pU hpU A (nativeIso% C E F pE pA hp _) = 1
  rw [nativeSection% C E F pE pA hp Z hrZ s]
  exact pointCoordinate_restricted_unit F pA Z U hUZ pU hpU hrU hrZ A s hs


open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Mumford.ExternalTensorOpenIso
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open NativeCanonicalTensorPoint OriginalTensorFrameCoordinate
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
  (q : ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (pE : Spec (CommRingCat.of ℂ) ⟶ E.D)
  (hp : pE ≫ E.ι =
    (q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
      ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ)
  (x : C.X)
  (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))

/-- ORIGINAL native frame coordinate with its actual produced point lift.
This is the literal original restriction-frame/point constructor. -/
def actualOriginalSupportedPointCoordinate :
    GeometricComplexPointFibre (actualHorizontalResidueRestriction C E) pE ≃ₗ[ℂ] ℂ := by
  let W := C.embedding ⁻¹ᵁ D.V
  let Z := actualResidueFrameOpen C E (D.j,D.a,x)
  let pa := (q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
    ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ
  have hrW : Set.range pa ⊆ (W : Set C.X) := by
    rintro _ ⟨y,rfl⟩
    exact ((ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val y).property)
  have hrZ : Set.range pa ⊆ (Z : Set C.X) := fun _ hy => hV (hrW hy)
  let hrE := nativeRange% C E pE pa hp Z hrZ
  let UE := E.ι ⁻¹ᵁ Z
  let pUE := IsOpenImmersion.lift UE.ι pE (by simpa using hrE)
  exact geometricComplexPointFibreCoordinates (actualHorizontalResidueRestriction C E) pE UE pUE
    (IsOpenImmersion.lift_fac _ _ _) (actualHorizontalResidueRestrictionFrame C E (D.j,D.a,x))

/-- WHOLE native coordinate equality: the canonical tensor coordinate through
SAME actual E→point carrier is the ORIGINAL residue frame coordinate. -/
theorem actualNativeOriginalPointCoordinate_eq :
    (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp).trans
      (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x (hV.trans inf_le_right)) =
    actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV := by
  let W := C.embedding ⁻¹ᵁ D.V
  let k : actualResidueFrameIndex C := (D.j,D.a,x)
  let Z := actualResidueFrameOpen C E k
  let N := actualHorizontalResidueLine C E
  let pa := (q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
    ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ
  have hrW : Set.range pa ⊆ (W : Set C.X) := by
    rintro _ ⟨y,rfl⟩
    exact ((ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val y).property)
  have hrZ : Set.range pa ⊆ (Z : Set C.X) := fun _ hy => hV (hrW hy)
  let hrE := nativeRange% C E pE pa hp Z hrZ
  let UE := E.ι ⁻¹ᵁ Z
  let pUE := IsOpenImmersion.lift UE.ι pE (by simpa using hrE)
  have hpUE : pUE ≫ UE.ι = pE := IsOpenImmersion.lift_fac _ _ _
  let s : Γ(N,Z) := ((actualHorizontalResidueCoordinates C E k).e Z le_rfl).symm 1
  let u := geometricComplexPointSection ((Scheme.Modules.pullback E.ι).obj N) pE UE hrE
    (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app Z s)
  let a := actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV
  let b := (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp).trans
    (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x (hV.trans inf_le_right))
  have ha : a u = 1 :=
    OriginalPointCalibration.actualOriginalResiduePointCoordinate_unit C E k pE pUE hpUE hrE
  let pW := IsOpenImmersion.lift W.ι pa (by simpa using hrW)
  have hpW : pW ≫ W.ι = pa := IsOpenImmersion.lift_fac _ _ _
  let A := (omegaAdjFrame C D.j D.a).mono
    (le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha))
  let B := (CanonicalCartierTensor.inverseCoordinates C E x).mono (hV.trans inf_le_right)
  let T := tensorFrame (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne (immersionIdealSheaf E.ι) E.cartier) A B
  have hsN : N.presheaf.map (homOfLE hV).op s =
      ((actualHorizontalResidueCoordinates C E k).e W hV).symm 1 := by
    simpa only [ArithCoh.Geom.resO,map_one] using
      ModuleTrivialOn.symm_res (actualHorizontalResidueCoordinates C E k) Z W le_rfl hV (1 : Γ(C.X,Z))
  have hs : T.e W le_rfl (N.presheaf.map (homOfLE hV).op s) = 1 := by
    rw [hsN]
    have h := actualOriginalTensorCoordinate_rootFrame C E k W hV
      (((actualHorizontalResidueCoordinates C E k).e W hV).symm 1)
    exact h.trans (LinearEquiv.apply_symm_apply _ _)
  have hb : b u = 1 :=
    nativeCoordinate_unit C E N pE pa hp Z W hV pW hpW hrW hrZ T s hs
  exact (coordinate_ext_on_unit a b u ha hb).symm

end ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate
