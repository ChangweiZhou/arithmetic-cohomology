import FaltingsOriginalPositiveTensorLifts
import FaltingsOriginalConnectingDirectRow

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.PNSerre
open scoped TensorProduct
local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_affine" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine)
local macro "embeddingScalarRing" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing)
local macro "embeddingBase" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase)
local macro "arithmeticDirectInsertionRowMorphism" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/- CHECKED COMPONENT SOURCE: append after the actual arithmeticDirectInsertionRowMorphism
owner, importing the original positive tensor lift cache. This constructs the
literal receiving positive lifts; it does not assert the augmented q equation
or the final arithmetic connecting square. -/

local macro "originalPositiveQuasicoherent%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_quasicoherent)
local macro "originalPositiveLift%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift)
local macro "originalPositiveCochain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain)
local macro "originalPositiveLift_toCoch%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_toCoch)
local macro "originalPositiveLift_d%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_d)
local macro "originalPositiveLift_naturality%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_naturality)

/-- The actual c/b equation after the original tensor map and the actual
κ/id components of the direct receiving insertion row. The free-Yoneda maps
are explicitly the original positive tensor images followed by those fixed
row components; no row-comparison premise is introduced. -/
private theorem arithmeticOriginalReceivingPositiveLifts
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (a : embeddingScalarRing)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hcb : c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      ArithCoh.CechRes.dK (arithmeticStandardOpens C) 1 ≫ b) :
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤
    let D := (insertionSequence E.ι N).map
      (Scheme.Modules.pullback (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)))
    let T := (insertionSequence (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N)).map (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom)
    let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
    let φ : D ⟶ T := arithmeticDirectInsertionRowMorphism C σ E N
    let b' := originalPositiveLift% C σ N hN 0 a b ≫ F.map φ.τ₂
    let c' := originalPositiveLift% C σ A hA 1 a c ≫ F.map φ.τ₁
    c' ≫ (T.map F).f = ArithCoh.CechRes.dK O' 1 ≫ b' ∧
      ArithCoh.CechRes.toCoch O' 2 c' =
        ArithCoh.SheafCech.mapCochain (F.map φ.τ₁) O'
          (originalPositiveCochain% C σ A hA 1 a c) := by
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  let D := (insertionSequence E.ι N).map
    (Scheme.Modules.pullback (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)))
  let T := (insertionSequence (arithmeticComplexSupportInclusion C σ E)
    (complexLine C σ N)).map (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom)
  let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
  let φ : D ⟶ T := arithmeticDirectInsertionRowMorphism C σ E N
  let bD := originalPositiveLift% C σ N hN 0 a b
  let cD := originalPositiveLift% C σ A hA 1 a c
  have hcbD : cD ≫ F.map D.f = ArithCoh.CechRes.dK O' 1 ≫ bD := by
    have hn := originalPositiveLift_naturality% C σ (insertionSequence E.ι N).f
      hA hN 1 a c
    change originalPositiveLift% C σ N hN 1 a
      (c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f) =
      cD ≫ F.map D.f at hn
    rw [hcb, originalPositiveLift_d% C σ N hN 0 a b] at hn
    exact hn.symm
  constructor
  · change (cD ≫ F.map φ.τ₁) ≫ F.map T.f =
      ArithCoh.CechRes.dK O' 1 ≫ (bD ≫ F.map φ.τ₂)
    rw [Category.assoc, ← F.map_comp, φ.comm₁₂, F.map_comp,
      ← Category.assoc, hcbD, Category.assoc]
  · rw [ArithCoh.CechRes.toCoch_comp, originalPositiveLift_toCoch%]

local macro "originalPositiveZeroImageDsimp" : tactic => do
  let cochain := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain)
  let value := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorImage)
  `(tactic| dsimp only [$cochain:ident, $value:ident])

/-- Capture only the literal concentrated argument of the retained tensor
image. The zero proof is ordinary subtype/function extensionality; no new
cochain map, owner equality, or whole-comparison reduction is introduced. -/
local elab "originalStoredZeroArgument" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 do throwError "Expected original image equality"
    let some tensor := target.getAppArgs[1]!.find? (fun e =>
        e.getAppFn.isConstOf ``TensorProduct.tmul && e.getAppNumArgs > 0 &&
          e.getAppArgs.back!.getAppFn.isConstOf ``Subtype.mk) |
      throwError "Original stored concentrated tensor argument not found"
    let argument := tensor.getAppArgs.back!
    let type ← Lean.Meta.inferType argument
    let zero ← Lean.Meta.mkNumeral type 0
    let statement ← Lean.Meta.mkEq argument zero
    let proof ← Lean.Elab.Term.elabTermEnsuringType
      (← `(by
        apply Subtype.ext
        funext I
        simp [ArithCoh.CechRes.toCoch])) statement
    let (_, next) ← goal.note `hccExact proof (some statement)
    Lean.Elab.Tactic.replaceMainGoal [next]

/-- The zero value of the SAME positive tensor lift, needed only for the
actual receiving closed-cycle equation below. -/
private theorem arithmeticOriginalPositiveLift_zero
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ) (a : embeddingScalarRing) :
    originalPositiveLift% C σ L hL n a 0 = 0 := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  apply ArithCoh.CechRes.toCoch_injective O' (n+1)
  rw [originalPositiveLift_toCoch%]
  originalPositiveZeroImageDsimp
  originalStoredZeroArgument
  rw [hccExact, TensorProduct.tmul_zero, map_zero]
  funext I
  simp [ArithCoh.CechRes.toCoch]


/-- Closedness of the actual receiving c′, obtained from the retained original
closed c by its existing positive differential formula. No kernel-isomorphism
or extra exactness premise is introduced. -/
private theorem arithmeticOriginalReceivingPositiveClosed
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (a : embeddingScalarRing)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : ArithCoh.CechRes.dK (arithmeticStandardOpens C) 2 ≫ c = 0) :
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤
    let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
    let φ := arithmeticDirectInsertionRowMorphism C σ E N
    ArithCoh.CechRes.dK O' 2 ≫
      (originalPositiveLift% C σ A hA 1 a c ≫ F.map φ.τ₁) = 0 := by
  dsimp only
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  have hd := originalPositiveLift_d% C σ A hA 1 a c
  rw [hc, arithmeticOriginalPositiveLift_zero C σ A hA 2 a] at hd
  rw [← Category.assoc, ← hd, zero_comp]

#print axioms arithmeticOriginalReceivingPositiveLifts
#print axioms arithmeticOriginalPositiveLift_zero
#print axioms arithmeticOriginalReceivingPositiveClosed
end ArithCoh.Faltings.RiemannRochConstruction
