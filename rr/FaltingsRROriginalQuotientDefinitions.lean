import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Exact finite-support component of arithmetic RR.  This file constructs
H0 base change for the original supported restriction quotient using its
actual affine support, and retains the original restriction-unit sections.
It does not assert an unproved global base-change isomorphism of quotient sheaves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

/-- The literal finite support after extension by the fixed embedding. -/
def arithmeticComplexSupport : Scheme :=
  pullback (E.ι ≫ C.f) (complexArithmeticBaseMap K σ)

def arithmeticComplexSupportFirst : arithmeticComplexSupport C σ E ⟶ E.D :=
  pullback.fst (E.ι ≫ C.f) (complexArithmeticBaseMap K σ)

def arithmeticComplexSupportMap :
    arithmeticComplexSupport C σ E ⟶ Spec (CommRingCat.of ℂ) :=
  pullback.snd (E.ι ≫ C.f) (complexArithmeticBaseMap K σ)

/-- The actual closed support in the direct complex curve, by pullback pasting. -/
def arithmeticDirectSupportInclusion :
    arithmeticComplexSupport C σ E ⟶ directComplexFibre C σ :=
  (pullbackRightPullbackFstIso C.f (complexArithmeticBaseMap K σ) E.ι).inv ≫
    pullback.snd E.ι (pullback.fst C.f (complexArithmeticBaseMap K σ))

instance arithmeticDirectSupportInclusion_closed :
    IsClosedImmersion (arithmeticDirectSupportInclusion C σ E) := by
  dsimp only [arithmeticDirectSupportInclusion]
  infer_instance

@[reassoc (attr := simp)]
theorem arithmeticDirectSupportInclusion_first :
    arithmeticDirectSupportInclusion C σ E ≫
      pullback.fst C.f (complexArithmeticBaseMap K σ) =
        arithmeticComplexSupportFirst C σ E ≫ E.ι := by
  exact pullbackRightPullbackFstIso_inv_snd_fst C.f (complexArithmeticBaseMap K σ) E.ι

@[reassoc (attr := simp)]
theorem arithmeticDirectSupportInclusion_map :
    arithmeticDirectSupportInclusion C σ E ≫
      pullback.snd C.f (complexArithmeticBaseMap K σ) =
        arithmeticComplexSupportMap C σ E := by
  exact pullbackRightPullbackFstIso_inv_snd_snd C.f (complexArithmeticBaseMap K σ) E.ι

/-- The same finite support in the original iterated complex fibre. -/
def arithmeticComplexSupportInclusion :
    arithmeticComplexSupport C σ E ⟶ complexFibre C σ :=
  arithmeticDirectSupportInclusion C σ E ≫ (complexFibreDirectIso C σ).inv

instance arithmeticComplexSupportInclusion_closed :
    IsClosedImmersion (arithmeticComplexSupportInclusion C σ E) := by
  dsimp only [arithmeticComplexSupportInclusion]
  infer_instance

@[reassoc (attr := simp)]
theorem arithmeticComplexSupportInclusion_first :
    arithmeticComplexSupportInclusion C σ E ≫ complexFibreι C σ =
      arithmeticComplexSupportFirst C σ E ≫ E.ι := by
  rw [arithmeticComplexSupportInclusion, Category.assoc,
    ← complexFibreDirectIso_hom_fst C σ, Iso.inv_hom_id_assoc]
  exact arithmeticDirectSupportInclusion_first C σ E

@[reassoc (attr := simp)]
theorem arithmeticComplexSupportInclusion_map :
    arithmeticComplexSupportInclusion C σ E ≫ complexFibreMap C σ =
      arithmeticComplexSupportMap C σ E := by
  rw [arithmeticComplexSupportInclusion, Category.assoc,
    ← complexFibreDirectIso_hom_snd C σ, Iso.inv_hom_id_assoc]
  exact arithmeticDirectSupportInclusion_map C σ E

instance arithmeticComplexSupport_finite : IsFinite (arithmeticComplexSupportMap C σ E) := by
  dsimp only [arithmeticComplexSupportMap]
  infer_instance

instance arithmeticComplexSupport_affine : IsAffine (arithmeticComplexSupport C σ E) :=
  isAffine_of_isAffineHom (arithmeticComplexSupportMap C σ E)

/-- Only the quotient H1 vanishes, by its actual affine finite support.
No H1 of either arithmetic or complex line is discarded. -/
theorem arithmeticOriginalQuotientH1_subsingleton (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (baseHom C.f) (restrictQuot E.ι N) 1) :=
  restrictQuot_H1_subsingleton E.ι N hN

theorem arithmeticComplexQuotientH1_subsingleton (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 1) :=
  restrictQuot_H1_subsingleton (arithmeticComplexSupportInclusion C σ E)
    (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)

/-- The original pullback-pasting comparison of coefficient functors. -/
def arithmeticComplexSupportPullbackIso :
    Scheme.Modules.pullback E.ι ⋙ Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E) ≅
    Scheme.Modules.pullback (complexFibreι C σ) ⋙
      Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E) :=
  Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι ≪≫
    Scheme.Modules.pullbackCongr (arithmeticComplexSupportInclusion_first C σ E).symm ≪≫
    (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
      (complexFibreι C σ)).symm

/-- Both sides are the same original coefficient pulled to the actual support.
Only composition and the proved pullback square are used. -/
def arithmeticComplexSupportCoefficientIso (N : C.X.Modules) :
    (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj
      ((Scheme.Modules.pullback E.ι).obj N) ≅
    (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
      (complexLine C σ N) :=
  (arithmeticComplexSupportPullbackIso C σ E).app N

/-- The actual coefficient base-change map to the supported complex quotient.
The map is the adjunction mate of the original restriction counit. No
invertibility of this sheaf map is assumed or asserted. -/
def arithmeticOriginalQuotientSheafMap (N : C.X.Modules) :
    complexLine C σ (restrictQuot E.ι N) ⟶
      restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N) :=
  (Scheme.Modules.pullbackPushforwardAdjunction
    (arithmeticComplexSupportInclusion C σ E)).homEquiv _ _
    ((arithmeticComplexSupportCoefficientIso C σ E (restrictQuot E.ι N)).inv ≫
      (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).counit.app
          ((Scheme.Modules.pullback E.ι).obj N)) ≫
      (arithmeticComplexSupportCoefficientIso C σ E N).hom)


end ArithCoh.Faltings.RiemannRochConstruction
