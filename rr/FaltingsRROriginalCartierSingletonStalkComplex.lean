import FaltingsRROriginalCartierSingletonStalk
import FaltingsRROriginalCartierDualSingletonQuotient
import RequestProject.SerreLambda.S3BSerreTruncationEvaluation

/-! SOURCE ONLY / UNCOMPILED. The original q=0 singleton followed by the
actual scalar-extension counit at the original ambient stalk. The term map
is the already fixed singleton map, not an inverse on a selected finite
image. Its strict naturality supplies the actual local cone square. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open CochainComplex
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh
open ArithCoh.CechSys ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped Classical TensorProduct ChangeOfRings
local macro "singletonComplex36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
variable (k : (primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E)))
local notation "i₀" => (singletonComplex36% originalPointChart) C E σ k
local notation "U" => standardOpen R C.dimension i₀
local notation "B" => (singletonComplex36% originalPointAmbientStalk) C E σ k
local notation "α" => standardChartScalar R C.dimension i₀
local notation "θ" => (singletonComplex36% originalPointCombinedStalkScalar) C E σ k
local notation "ρ" => (θ).comp α
local notation "ι₀" => (singletonComplex36% originalPointAffineScalar) C E σ k
local notation "θ₀" => (singletonComplex36% originalPointStalkScalar) C E σ k
local notation "F" => ModuleCat.extendScalars ρ
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Ev" => SheafOfModules.evaluation (space R C.dimension).ringCatSheaf (op U)
local notation "G" => Ev ⋙ ModuleCat.extendScalars ι₀ ⋙ ModuleCat.extendScalars θ₀
local notation "GZ" => (G).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The original singleton counit on a genuine sheaf complex. -/
def originalCartierSingletonStalkComplex
    (D : CochainComplex (space R C.dimension).Modules ℤ) :
    (BC).obj (serreCechTotal R C.dimension D) ⟶ (GZ).obj D where
  f n := (F).map ((originalCartierTotalSingleton C i₀ D).f n) ≫
    originalCartierSingletonStalkSections C E σ k (D.X n) ≫
      (ModuleCat.extendScalarsComp ι₀ θ₀).hom.app _
  comm' n m hnm := by
    have hD := (originalCartierTotalSingleton C i₀ D).comm n m
    have hS := originalCartierSingletonStalkSections_natural C E σ k (D.d n m)
    have hT := (ModuleCat.extendScalarsComp ι₀ θ₀).hom.naturality
      (s3bAffineSectionMap U (D.d n m))
    simp only [Functor.comp_map] at hT
    change (F).map ((serreCechTotal R C.dimension D).d n m) ≫
      (F).map ((originalCartierTotalSingleton C i₀ D).f m) ≫ _ ≫ _ =
        (F).map ((originalCartierTotalSingleton C i₀ D).f n) ≫ _ ≫ _ ≫ _
    rw [← (F).map_comp_assoc, hD, (F).map_comp, Category.assoc,
      hS, Category.assoc, hT]
    rfl

/-- The displayed degree map on an ORIGINAL arithmetic cochain. -/
theorem originalCartierSingletonStalkComplex_one_tmul
    (D : CochainComplex (space R C.dimension).Modules ℤ) (n : ℤ)
    (x : (serreCechTotal R C.dimension D).X n) :
    (originalCartierSingletonStalkComplex C E σ k D).f n ((1 : B) ⊗ₜ[R,ρ] x) =
      (1 : B) ⊗ₜ[_,θ₀] ((1 : (singletonComplex36% originalPointAffineRing) C) ⊗ₜ[_,ι₀]
        ((originalCartierSingletonChartIso C i₀ (D.X n)).hom
          ((originalCartierTotalSingleton C i₀ D).f n x))) := by
  simp only [originalCartierSingletonStalkComplex, ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul, originalCartierSingletonStalkSections_one_tmul,
    ModuleCat.extendScalarsComp_hom_app_one_tmul]

/-- No quasi-isomorphism is invoked: actual original sheaf maps commute
strictly with the singleton, its scalar-extension counit, and the germ. -/
@[reassoc] theorem originalCartierSingletonStalkComplex_natural
    {D D' : CochainComplex (space R C.dimension).Modules ℤ} (u : D ⟶ D') :
    (BC).map (serreCechTotalMap R C.dimension u) ≫
      originalCartierSingletonStalkComplex C E σ k D' =
    originalCartierSingletonStalkComplex C E σ k D ≫ (GZ).map u := by
  apply HomologicalComplex.hom_ext
  intro n
  have hD := congrArg (fun v => v.f n)
    (originalCartierTotalSingleton_natural C i₀ u)
  have hS := originalCartierSingletonStalkSections_natural C E σ k (u.f n)
  have hT := (ModuleCat.extendScalarsComp ι₀ θ₀).hom.naturality
    (s3bAffineSectionMap U (u.f n))
  simp only [HomologicalComplex.comp_f] at hD
  simp only [Functor.comp_map] at hT
  change (F).map ((serreCechTotalMap R C.dimension u).f n) ≫
    (F).map ((originalCartierTotalSingleton C i₀ D').f n) ≫ _ ≫ _ =
      (F).map ((originalCartierTotalSingleton C i₀ D).f n) ≫ _ ≫ _ ≫ _
  rw [← (F).map_comp_assoc, hD, (F).map_comp, Category.assoc,
    hS, Category.assoc, hT]
  rfl

local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local instance : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C I E.cartier
local instance : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O hO
local notation "J₀" => s3bSerreTruncation C O
local notation "J₁" => arithmeticCommonTwistSerreTruncation C I O E.cartier hO u
local notation "a" => originalCartierDualSheafTruncationArrow C E.ι E.cartier hO
local notation "aT" => originalCartierDualTotalTruncationArrow C E.ι E.cartier hO

/-- The SAME original truncated cone localized at the SAME original point.
The first comparison is Mathlib's canonical additive-functor/cone map. -/
def originalCartierDualTruncatedConeStalk :
    (BC).obj (mappingCone aT) ⟶ mappingCone ((GZ).map a) :=
  (mappingCone.mapHomologicalComplexIso aT F).hom ≫
    mappingCone.map ((BC).map aT) ((GZ).map a)
      (originalCartierSingletonStalkComplex C E σ k J₀)
      (originalCartierSingletonStalkComplex C E σ k J₁)
      (originalCartierSingletonStalkComplex_natural C E σ k a)

@[reassoc] theorem originalCartierDualTruncatedConeStalk_inr :
    (BC).map (mappingCone.inr aT) ≫ originalCartierDualTruncatedConeStalk C E σ k =
      originalCartierSingletonStalkComplex C E σ k J₁ ≫ mappingCone.inr ((GZ).map a) := by
  unfold originalCartierDualTruncatedConeStalk
  rw [← Category.assoc, mappingCone.map_inr]
  exact (mappingCone.triangleMap ((BC).map aT) ((GZ).map a)
    (originalCartierSingletonStalkComplex C E σ k J₀)
    (originalCartierSingletonStalkComplex C E σ k J₁)
    (originalCartierSingletonStalkComplex_natural C E σ k a)).comm₂

end ArithCoh.Faltings.RiemannRochConstruction
