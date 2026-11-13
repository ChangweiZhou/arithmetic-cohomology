import FaltingsRROriginalPointQuotientEvaluation
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitCore

/-! SOURCE ONLY / UNCOMPILED. The actual SI supported quotient, not the
structure-sheaf scalar quotient. Its point value uses the original support
component, the original coefficient pullback square and the actual Cartier
pullback counit. No trivialization of SI or trace is used. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open Opposite CochainComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SheafCoh
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "serreQuotientSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0DirectKernelCandidate
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_apply)
local macro "serreQuotientData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "Q" => restrictQuot E.ι SI
local notation "L" => (Scheme.Modules.pullback E.ι).obj SI
local notation "Dσ" => arithmeticComplexSupport C₀ σ E
local notation "iσ" => arithmeticComplexSupportInclusion C₀ σ E
local notation "fσ" => arithmeticComplexSupportFirst C₀ σ E
local notation "π" => complexFibreι C₀ σ
local notation "Wσ" => complexLine C₀ σ SI
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
variable (j : (primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E)))
local notation "r" => actualRRRestrictionSupportPoint C₀ E σ j
local notation "q" => (primeHorizontalOriginalPoint C₀ E σ j).val
local notation "g" => r ≫ fσ
local notation "Pr" => Scheme.Modules.pullback r
local notation "Pg" => Scheme.Modules.pullback g

private theorem serreSupportedPoint_component : r ≫ iσ = q := by
  simpa only [actualRRRestrictionSupportPoint,Category.assoc] using
    primeHorizontalActualSupport_component C₀ E σ j

private theorem serreSupportedPoint_over_curve : g ≫ E.ι = q ≫ π := by
  rw [Category.assoc,← arithmeticComplexSupportInclusion_first,
    ← Category.assoc,serreSupportedPoint_component]

/-- Literal coefficient receiver used by the local supported section map:
g* E* SI -> (q*pi)*SI -> q*pi*SI. -/
def originalCartierSerreSupportedPointIso : (Pg).obj L ≅
    (Scheme.Modules.pullback q).obj Wσ :=
  (Scheme.Modules.pullbackComp g E.ι).app SI ≪≫
    (Scheme.Modules.pullbackCongr
      (serreSupportedPoint_over_curve C E σ j)).app SI ≪≫
    (Scheme.Modules.pullbackComp q π).symm.app SI

/-- The actual global supported SI section at the original point. This is
not a scalar coordinate and uses no inverse-line or residue normalization. -/
def originalCartierArithmeticSupportedSerrePoint
    (a : HR (baseHom C.f) Q 0) : GeometricComplexPointFibre Wσ q :=
  ((Γp).mapIso (originalCartierSerreSupportedPointIso C E σ j)).hom
    (canonicalPullbackSection g L ⊤ (by simp) (H0AddEquiv (modAb Q) ⊤ a))

/-- The original coefficient square followed by the original support-point
square is precisely the direct g section receiver. Both associativity
identities are the actual pullback pseudofunctor identities. -/
private theorem serreSupportedPoint_coefficient :
    (Pr).map (arithmeticComplexSupportCoefficientIso C₀ σ E SI).hom ≫
      (Scheme.Modules.pullbackComp r iσ).hom.app Wσ ≫
      (Scheme.Modules.pullbackCongr (serreSupportedPoint_component C E σ j)).hom.app Wσ =
    (Scheme.Modules.pullbackComp r fσ).hom.app L ≫
      (originalCartierSerreSupportedPointIso C E σ j).hom := by
  have h₁ := congrArg (fun η => η.app SI)
    (Scheme.Modules.pseudofunctor_associativity r fσ E.ι)
  have h₂ := congrArg (fun η => η.app SI)
    (Scheme.Modules.pseudofunctor_associativity r iσ π)
  simp only [NatTrans.comp_app,Functor.whiskerRight_app,Functor.whiskerLeft_app,
    Functor.associator_hom_app,Category.comp_id] at h₁ h₂
  unfold arithmeticComplexSupportCoefficientIso arithmeticComplexSupportPullbackIso
    originalCartierSerreSupportedPointIso
  simp only [Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Functor.map_comp,Category.assoc]
  apply (cancel_mono (Scheme.Modules.pullbackComp q π).hom.app SI).mp
  simp only [Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
  rw [← h₁,← h₂]
  simp [Scheme.Modules.pullbackCongr,serreSupportedPoint_over_curve,
    serreSupportedPoint_component,Category.assoc]

private theorem serreSupportedPoint_base :
    r ≫ arithmeticComplexSupportMap C₀ σ E = 𝟙 _ := by
  rw [← arithmeticComplexSupportInclusion_map,← Category.assoc,
    serreSupportedPoint_component]
  exact (primeHorizontalOriginalPoint C₀ E σ j).comm

/-- Pure-tensor evaluation for the ORIGINAL non-unit quotient SI. The
right side is a genuine SI fibre vector. -/
theorem originalCartierSerreQuotientPointEvaluation_tmul (z : ℂ)
    (a : HR (baseHom C.f) Q 0) :
    actualRRRestrictionPointEvaluation C₀ E σ SI j
      (arithmeticOriginalQuotientH0 C₀ σ E SI hSI (z ⊗ₜ[R] a)) =
    z • originalCartierArithmeticSupportedSerrePoint C E σ j a := by
  let t := H0AddEquiv (modAb Q) ⊤ a
  let y := (((Scheme.Modules.pullbackPushforwardAdjunction fσ).unit.app L).app ⊤ t)
  let e := arithmeticComplexSupportCoefficientIso C₀ σ E SI
  have hn := pullbackUnit_naturality r e.hom ⊤
    (baseHom (arithmeticComplexSupportMap C₀ σ E) z • y)
  have hc : (r).appTop (baseHom (arithmeticComplexSupportMap C₀ σ E) z) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z := by
    rw [← baseHom_comp,serreSupportedPoint_base]
    rfl
  have hcomp := congrArg (fun u => ((Γp).map u)
    (canonicalPullbackSection r ((Scheme.Modules.pullback fσ).obj L) ⊤ (by simp) y))
      (serreSupportedPoint_coefficient C E σ j)
  unfold actualRRRestrictionPointEvaluation
  rw [serreQuotientSections%,arithmeticOriginalQuotientH0_tmul]
  simp only [Scheme.Hom.preimage_top,Iso.trans_hom,Functor.mapIso_hom,
    Functor.map_comp,ModuleCat.comp_apply]
  rw [← hn,Scheme.Modules.Hom.app_smul,hc]
  change _ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z • _) = _
  rw [map_smul]
  apply congrArg (fun v => z • v)
  rw [hcomp]
  unfold originalCartierArithmeticSupportedSerrePoint
  apply congrArg ((Γp).mapIso (originalCartierSerreSupportedPointIso C E σ j)).hom
  change ((Scheme.Modules.pullbackComp r fσ).hom.app L).app ⊤
    (unitTop r ((Scheme.Modules.pullback fσ).obj L) ⊤ le_top
      (unitTop fσ L ⊤ le_top t)) = unitTop g L ⊤ le_top t
  rw [← unitTop_comp_full,iso_inv_hom_app]

local notation "i₀" => (serreQuotientData% originalPointChart) C E σ j
local notation "V₀" => standardOpen R C.dimension i₀
local notation "VC" => C.embedding ⁻¹ᵁ V₀
local notation "VD" => E.ι ⁻¹ᵁ VC
private theorem serreSupportedPoint_mem : ⊤ ≤ g ⁻¹ᵁ VD := by
  rw [← Scheme.Hom.comp_preimage,serreSupportedPoint_over_curve]
  simpa only [serreQuotientData% originalPointArithmetic,
    serreQuotientData% originalPoint] using
    (serreQuotientData% originalPointArithmetic_mem) C E σ j

/-- Restrict the SAME original global supported section to the actual
point singleton. This is naturality of the genuine section unit, not an
asserted equality of a point coefficient with a Laurent coefficient. -/
theorem originalCartierArithmeticSupportedSerrePoint_singleton
    (a : HR (baseHom C.f) Q 0) :
    originalCartierArithmeticSupportedSerrePoint C E σ j a =
    ((Γp).mapIso (originalCartierSerreSupportedPointIso C E σ j)).hom
      (canonicalPullbackSection g L VD (serreSupportedPoint_mem C E σ j)
        ((Q).presheaf.map (homOfLE (show VC ≤ ⊤ from le_top)).op
          (H0AddEquiv (modAb Q) ⊤ a))) := by
  apply congrArg ((Γp).mapIso (originalCartierSerreSupportedPointIso C E σ j)).hom
  exact (geometricComplexPointSection_restrict L g ⊤ VD le_top
    (by rintro z ⟨x,rfl⟩; exact serreSupportedPoint_mem C E σ j (by trivial))
    (H0AddEquiv (modAb Q) ⊤ a)).symm

/-- The preceding supported section is exactly the original pullback
counit applied to the singleton Q section. No O_E unit is substituted for SI. -/
theorem originalCartierArithmeticSupportedSerrePoint_singleton_counit
    (a : HR (baseHom C.f) Q 0) :
    originalCartierArithmeticSupportedSerrePoint C E σ j a =
    ((Γp).mapIso (originalCartierSerreSupportedPointIso C E σ j)).hom
      ((((Pg).map ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).counit.app L)).app ⊤)
        (canonicalPullbackSection g ((Scheme.Modules.pullback E.ι).obj Q)
          VD (serreSupportedPoint_mem C E σ j)
          ((((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app Q).app VC)
            ((Q).presheaf.map (homOfLE (show VC ≤ ⊤ from le_top)).op
              (H0AddEquiv (modAb Q) ⊤ a))))) := by
  rw [originalCartierArithmeticSupportedSerrePoint_singleton]
  apply congrArg ((Γp).mapIso (originalCartierSerreSupportedPointIso C E σ j)).hom
  have htri := congrArg (fun m => m.app VC
    ((Q).presheaf.map (homOfLE (show VC ≤ ⊤ from le_top)).op
      (H0AddEquiv (modAb Q) ⊤ a)))
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).right_triangle_components L)
  have hn := pullbackUnit_naturality g
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).counit.app L) VD
    ((((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app Q).app VC)
      ((Q).presheaf.map (homOfLE (show VC ≤ ⊤ from le_top)).op
        (H0AddEquiv (modAb Q) ⊤ a)))
  simp only [Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforward_map_app,
    ModuleCat.comp_apply,Scheme.Modules.Hom.id_app,ModuleCat.id_apply] at htri
  rw [← app_moduleRes,hn,htri]

end ArithCoh.Faltings.RiemannRochConstruction
