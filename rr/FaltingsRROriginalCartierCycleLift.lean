import FaltingsRROriginalCartierCoefficientCoverage
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! SOURCE ONLY / UNCOMPILED. Coverage by the EXISTING finite model lifts,
modulo an actual Laurent total boundary. Each quasi-isomorphism is the
original arithmetic lift, flat scalar extension, and the already proved
three-degree coefficient map. Arbitrary point cycles are not chosen to
match a trace: the lift is any preimage of their fixed homology class. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Projective
open scoped Classical TensorProduct nonZeroDivisors
local macro "cartierCycleData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem cartierShortComplexCycleLift
    {R : Type} [CommRing R] {A B : ShortComplex (ModuleCat R)}
    (u : A ⟶ B) [ShortComplex.QuasiIso u] (y : B.X₂) (hy : B.g y = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ x : A.X₂, A.g x = 0 ∧ ∃ b : B.X₁, u.τ₂ x + B.f b = y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let yC := B.moduleCatCyclesIso.inv (⟨y,hy⟩ : LinearMap.ker B.g.hom)
  let h := inv (ShortComplex.homologyMap u) (B.homologyπ yC)
  obtain ⟨xC,hxC⟩ := (ModuleCat.epi_iff_surjective A.homologyπ).1 inferInstance h
  let x := A.iCycles xC
  have hx : A.g x = 0 := by
    change (A.iCycles ≫ A.g) xC = 0
    rw [A.iCycles_g]
    rfl
  have hh : B.homologyπ (ShortComplex.cyclesMap u xC) = B.homologyπ yC := by
    rw [← ModuleCat.comp_apply,← ShortComplex.homologyπ_naturality,
      ModuleCat.comp_apply,hxC]
    change (inv (ShortComplex.homologyMap u) ≫ ShortComplex.homologyMap u)
      (B.homologyπ yC) = _
    rw [IsIso.inv_hom_id]
    rfl
  have hq := congrArg B.moduleCatHomologyIso.hom hh
  simp only [← ModuleCat.comp_apply,ShortComplex.π_moduleCatCyclesIso_hom,
    ModuleCat.comp_apply] at hq
  have hr := (Submodule.Quotient.eq _).1 hq
  obtain ⟨b,hb⟩ := hr
  have hb' : B.f b = u.τ₂ x - y := by
    have hv := congrArg Subtype.val hb
    change B.f b =
      (B.moduleCatCyclesIso.hom (ShortComplex.cyclesMap u xC)).val -
      (B.moduleCatCyclesIso.hom yC).val at hv
    have hxv : (B.moduleCatCyclesIso.hom (ShortComplex.cyclesMap u xC)).val = u.τ₂ x := by
      change (ShortComplex.cyclesMap u ≫ B.moduleCatCyclesIso.hom ≫
        B.moduleCatLeftHomologyData.i) xC = _
      rw [B.moduleCatCyclesIso_hom_i,ShortComplex.cyclesMap_i]
      rfl
    have hyv : (B.moduleCatCyclesIso.hom yC).val = y := by
      dsimp [yC]
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl
    simpa only [hxv,hyv] using hv
  refine ⟨x,hx,-b,?_⟩
  rw [map_neg,hb']
  abel

/-- Only the three-degree original short-complex quotient is used to lift
a fixed cycle. This lemma never supplies a pairing or normalization. -/
private theorem cartierCochainCycleLift
    {R : Type} [CommRing R] {A B : CochainComplex (ModuleCat R) ℤ}
    (u : A ⟶ B) (k : ℤ) [QuasiIsoAt u k]
    (y : B.X k) (hy : B.d k (k+1) y = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ x : A.X k, A.d k (k+1) x = 0 ∧
      ∃ b : B.X (k-1), u.f k x + B.d (k-1) k b = y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let v := (shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (k-1) k (k+1)).map u
  letI : ShortComplex.QuasiIso v :=
    (quasiIsoAt_iff' u (k-1) k (k+1) (by simp) (by simp)).1 inferInstance
  exact cartierShortComplexCycleLift v y hy

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "MI" => commonCechFiniteModel C₀ I hI
local notation "MO" => commonCechFiniteModel C₀ O hO
local notation "NI" => arithmeticSerreTargetFiniteModel C I hI
local notation "NO" => arithmeticSerreTargetFiniteModel C O hO
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map u
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
local instance : (G).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K (𝓞 K)⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "BC" => (ModuleCat.extendScalars (algebraMap R ℂ)).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap R ℂ)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

private theorem originalCartierFiniteDualLift_quasiIso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    QuasiIso (originalCartierFiniteDualLift C E) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let v := arithmeticSerreGeometricModelLift C I hI NI
  let l := serreCechTotalMap R C.dimension
    (arithmeticCommonTwistSerreTruncationLeft C I O hI hO u)
  let b := arithmeticCommonTwistSerreRoofLeft C I O hI hO u
  have he : originalCartierFiniteDualLift C E = v ≫ l ≫ b := by
    dsimp [v,l,b,originalCartierFiniteDualLift]
    rw [arithmeticCommonTwistSerreRoofLeft_left]
    rfl
  rw [he]
  letI := arithmeticSerreGeometricModelLift_quasiIso C I hI NI
  letI := arithmeticCommonTwistSerreTruncationLeft_cech_quasiIso C I O hI hO u
  letI := arithmeticCommonTwistSerreRoofLeft_quasiIso C I O hI hO u
  exact inferInstanceAs (QuasiIso (v ≫ l ≫ b))

/-- Original ideal finite model into literal coefficient-extended common total. -/
def originalCartierCommonPrimalFiniteComplexMap :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (BC).map (originalCartierFinitePrimalLift C E) ≫
    originalCartierCommonPrimalCoefficientMap C E σ

/-- Original SI model through its original geometric roof and common left map. -/
def originalCartierCommonDualFiniteComplexMap :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (BC).map (originalCartierFiniteDualLift C E) ≫
    originalCartierCommonDualCoefficientMap C E σ

/-- Original unit source finite model, independent of the common ideal model. -/
def originalCartierUnitPrimalFiniteComplexMap :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (BC).map (arithmeticS3BModelLift C O hO MO) ≫
    originalCartierUnitPrimalCoefficientMap C E σ

/-- Original SO finite model and exact geometric roof, not a trace-selected lift. -/
def originalCartierUnitDualFiniteComplexMap :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (BC).map (arithmeticSerreGeometricModelLift C O hO NO ≫
    arithmeticSerreGeometricRoofLeft C O hO) ≫
      originalCartierUnitDualCoefficientMap C E σ

theorem originalCartierCommonPrimalFiniteComplexMap_H1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    QuasiIsoAt (originalCartierCommonPrimalFiniteComplexMap C E σ) 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := arithmeticCommonTwistModelLift_quasiIso C I O hI hO u MI
  letI := originalCartierCommonPrimalCoefficients_H1 C E σ
  exact inferInstanceAs (QuasiIsoAt ((BC).map _ ≫ _) 1)

theorem originalCartierCommonDualFiniteComplexMap_H0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    QuasiIsoAt (originalCartierCommonDualFiniteComplexMap C E σ) (C.codimension : ℤ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierFiniteDualLift_quasiIso C E
  letI := originalCartierCommonDualCoefficients_H0 C E σ
  exact inferInstanceAs (QuasiIsoAt ((BC).map _ ≫ _) (C.codimension : ℤ))

theorem originalCartierUnitPrimalFiniteComplexMap_H0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    QuasiIsoAt (originalCartierUnitPrimalFiniteComplexMap C E σ) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := arithmeticS3BModelLift_quasiIso C O hO MO
  letI := originalCartierUnitPrimalCoefficients_H0 C E σ
  exact inferInstanceAs (QuasiIsoAt ((BC).map _ ≫ _) 0)

theorem originalCartierUnitDualFiniteComplexMap_H1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    QuasiIsoAt (originalCartierUnitDualFiniteComplexMap C E σ) (C.dimension : ℤ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := arithmeticSerreGeometricModelLift_quasiIso C O hO NO
  letI := arithmeticSerreGeometricRoofLeft_quasiIso C O hO
  letI := originalCartierUnitDualCoefficients_H1 C E σ
  exact inferInstanceAs (QuasiIsoAt ((BC).map (_ ≫ _) ≫ _) (C.dimension : ℤ))

local notation "TQσ" => (totT ℂ C.dimension
  ((cartierCycleData% originalPointCommonPolyData) C E σ) (allSlots _) (allSlots_ok _)).complex
local notation "GQσ" => (totG ℂ C.dimension
  ((cartierCycleData% originalPointCommonPolyData) C E σ) (allSlots _) (allSlots_ok _)).complex
local notation "GPσ" => (totG ℂ C.dimension
  ((cartierCycleData% originalPointPolyData) C σ) (allSlots _) (allSlots_ok _)).complex

/-- The fixed arbitrary common ideal cycle is an actual finite lift plus
a boundary. There is no dimension-only or trace-selected representative. -/
theorem originalCartierCommonPrimal_cycle_lift
    (y : (TQσ).X 1)
    (hy : (TQσ).d 1 2 y = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ x : ((BC).obj (finiteProjectiveModelComplex MI)).X 1,
      ((BC).obj (finiteProjectiveModelComplex MI)).d 1 2 x = 0 ∧
      ∃ b : (TQσ).X 0,
        (originalCartierCommonPrimalFiniteComplexMap C E σ).f 1 x +
          (TQσ).d 0 1 b = y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierCommonPrimalFiniteComplexMap_H1 C E σ
  simpa using cartierCochainCycleLift (originalCartierCommonPrimalFiniteComplexMap C E σ) 1 y hy

/-- The literal common dual cycle is likewise covered in degree c. -/
theorem originalCartierCommonDual_cycle_lift
    (y : (GQσ).X (C.codimension : ℤ))
    (hy : (GQσ).d
      C.codimension ((C.codimension : ℤ)+1) y = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ x : ((BC).obj (serreTranslatedFiniteModel NI (C.codimension : ℤ))).X C.codimension,
      ((BC).obj (serreTranslatedFiniteModel NI (C.codimension : ℤ))).d
        C.codimension ((C.codimension : ℤ)+1) x = 0 ∧
      ∃ b : (GQσ).X ((C.codimension : ℤ)-1),
        (originalCartierCommonDualFiniteComplexMap C E σ).f C.codimension x +
          (GQσ).d
            ((C.codimension : ℤ)-1) C.codimension b = y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierCommonDualFiniteComplexMap_H0 C E σ
  exact cartierCochainCycleLift (originalCartierCommonDualFiniteComplexMap C E σ)
    C.codimension y hy

/-- This is the exact arbitrary SO point-cycle coverage required by the
local residue proof; it does NOT presume that the point cycle is a finite lift. -/
theorem originalCartierUnitDual_cycle_lift
    (y : (GPσ).X (C.dimension : ℤ))
    (hy : (GPσ).d
      C.dimension ((C.dimension : ℤ)+1) y = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ x : ((BC).obj (serreTranslatedFiniteModel NO (C.codimension : ℤ))).X C.dimension,
      ((BC).obj (serreTranslatedFiniteModel NO (C.codimension : ℤ))).d
        C.dimension ((C.dimension : ℤ)+1) x = 0 ∧
      ∃ b : (GPσ).X ((C.dimension : ℤ)-1),
        (originalCartierUnitDualFiniteComplexMap C E σ).f C.dimension x +
          (GPσ).d
            ((C.dimension : ℤ)-1) C.dimension b = y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierUnitDualFiniteComplexMap_H1 C E σ
  exact cartierCochainCycleLift (originalCartierUnitDualFiniteComplexMap C E σ)
    C.dimension y hy
end ArithCoh.Faltings.RiemannRochConstruction
