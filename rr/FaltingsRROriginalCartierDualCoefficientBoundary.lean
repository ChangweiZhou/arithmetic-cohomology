import FaltingsRROriginalCartierDualCoefficientCone
import FaltingsRROriginalCartierTotalTraceHR
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! SOURCE ONLY / UNCOMPILED. Literal composition of the two original
coefficient-cone boundary squares. The additive base-change commShiftIso,
the original left roof, the minus-first cone boundary, and the canonical
homology shift all remain explicit. No right-roof, trace or adjoint equation
is assumed. The final receiver is the existing unit dual total H1 map. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex HomComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Projective
open ArithCoh.CechSys ArithCoh.Laurent
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "cartierConeCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierConeCoverage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientCoverage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierConePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I E.cartier
local instance : (G).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O (locallyRankOne_unit C.X)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "Q" => commonTwistPolyData R C.dimension F G f C.dimension_pos
local notation "P" => s3bPolyData R C.dimension G C.dimension_pos
local notation "rPoly" => commonTwistPolyRight R C.dimension F G f C.dimension_pos
local notation "rPolyσ" => (cartierConePoint% originalPointCommonRightPolyHom) C E σ
local notation "H" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (H).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local instance : PreservesFiniteLimits H :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
local notation "a" => originalCartierUnitDualCoefficientMap C E σ
local notation "b" => originalCartierCommonDualCoefficientMap C E σ
local notation "rσ" => originalCartierTotalDualArrow C E σ
local notation "ρ" => (cartierConeCoefficient% cartierCoefficientAmb) (R := R) (S := ℂ)


local notation "hO" => locallyRankOne_unit C.X
local notation "t" => originalCartierDualTotalTruncationArrow C E.ι E.cartier hO
local notation "r" => originalCartierArithmeticDualArrow C E
local notation "l₁" => s3bSerreGeometricRoofLeft C O
local notation "v" => (BC).map l₁ ≫ a
local notation "kappa" => originalCartierDualConeCoefficients C E σ
local notation "deltaT" => (mappingCone.triangle t).mor₃
local notation "deltaS" => (mappingCone.triangle rσ).mor₃
local notation "c" => (C.codimension : ℤ)
local notation "GP" => (totG ℂ C.dimension
  ((cartierConePoint% originalPointPolyData) C σ) (allSlots _) (allSlots_ok _)).complex

/-- FULL coefficient/left-roof boundary. In particular the shift comparison
belongs to the sheaf-truncation source, not to a silently identified Laurent
source. Its movement past the left roof is actual naturality. -/
@[reassoc] theorem originalCartierDualConeCoefficients_boundary :
    kappa ≫ deltaS =
      (BC).map deltaT ≫ ((BC).commShiftIso (1 : ℤ)).hom.app _ ≫ v⟦(1 : ℤ)⟧' := by
  calc
    kappa ≫ deltaS =
        (BC).map (originalCartierDualConeRoofLeft C E) ≫
          (BC).map (mappingCone.triangle r).mor₃ ≫
          ((BC).commShiftIso (1 : ℤ)).hom.app _ ≫ a⟦(1 : ℤ)⟧' := by
      rw [originalCartierDualConeCoefficients, Category.assoc,
        originalCartierDualLaurentConeCoefficients_boundary]
    _ = (BC).map deltaT ≫ (BC).map (l₁⟦(1 : ℤ)⟧') ≫
          ((BC).commShiftIso (1 : ℤ)).hom.app _ ≫ a⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp_assoc, originalCartierDualConeRoofLeft_boundary,
        Functor.map_comp, Category.assoc]
    _ = (BC).map deltaT ≫ ((BC).commShiftIso (1 : ℤ)).hom.app _ ≫
          ((BC).map l₁)⟦(1 : ℤ)⟧' ≫ a⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc ((BC).map (l₁⟦(1 : ℤ)⟧')),
        ((BC).commShiftIso (1 : ℤ)).hom.naturality l₁, Category.assoc]
    _ = _ := by rw [Functor.map_comp]; rfl

/-- The same equality before taking homology, on every actual cone
component. No cycle representative or sign is changed. -/
theorem originalCartierDualConeCoefficients_boundary_f
    (q : ℤ) (x : ((BC).obj (mappingCone t)).X q) :
    (deltaS).f q ((kappa).f q x) =
      (v⟦(1 : ℤ)⟧').f q
        ((((BC).commShiftIso (1 : ℤ)).hom.app _).f q
          (((BC).map deltaT).f q x)) := by
  have h := congrArg (fun u => u.f q) (originalCartierDualConeCoefficients_boundary C E σ)
  exact congrArg (fun u => u x) h

/-- The exact homology square, using Mathlib's original cochain homology
shift. Its target is degree c+1 of the SAME unit dual Laurent total. -/
@[reassoc] theorem originalCartierDualConeCoefficients_boundary_homology :
    homologyMap kappa c ≫ homologyMap deltaS c ≫
        ((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
          1 c (c+1) (by omega)).hom.app GP =
      homologyMap ((BC).map deltaT ≫ ((BC).commShiftIso (1 : ℤ)).hom.app _) c ≫
        ((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
          1 c (c+1) (by omega)).hom.app _ ≫ homologyMap v (c+1) := by
  rw [← homologyMap_comp_assoc, originalCartierDualConeCoefficients_boundary]
  rw [← Category.assoc ((BC).map deltaT), homologyMap_comp]
  rw [Category.assoc]
  congr 1
  exact ((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
    1 c (c+1) (by omega)).hom.naturality v

/-- Application to the EXISTING full unit H1 receiver. This does not
identify the right roof with original Ext: that is the separate original
unit augmentation, not a premise here. -/
theorem originalCartierDualConeCoefficients_boundary_pointH1
    (x : ((BC).obj (mappingCone t)).homology c) :
    originalCartierUnitDualTotalPointH1 C E σ
      (((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
        1 c (c+1) (by omega)).hom.app GP
        (homologyMap deltaS c (homologyMap kappa c x))) =
    originalCartierUnitDualTotalPointH1 C E σ
      (homologyMap v (c+1)
        (((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
          1 c (c+1) (by omega)).hom.app _
          (homologyMap ((BC).map deltaT ≫ ((BC).commShiftIso (1 : ℤ)).hom.app _) c x))) := by
  exact congrArg (originalCartierUnitDualTotalPointH1 C E σ)
    (congrArg (fun u => u x)
      (originalCartierDualConeCoefficients_boundary_homology C E σ))

/-- Arbitrary closed component version. Both classes use the original
cycle-to-homology map. The shift and the base-change shift comparison stay
visible, so this makes no unsigned shift identification. -/
theorem originalCartierDualConeCoefficients_boundary_cycle_pointH1
    (x : ((BC).obj (mappingCone t)).X c)
    (hx : ((BC).obj (mappingCone t)).d c (c+1) x = 0) :
    originalCartierUnitDualTotalPointH1 C E σ
      (((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
        1 c (c+1) (by omega)).hom.app GP
        (originalCartierTotalCycleClass (GP⟦(1 : ℤ)⟧) c
          ((deltaS).f c ((kappa).f c x)) (by
            have h := congrArg (fun u => u x) ((kappa ≫ deltaS).comm c (c+1))
            simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
              hx, map_zero] using h.symm))) =
    originalCartierUnitDualTotalPointH1 C E σ
      (homologyMap v (c+1)
        (((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).shiftIso
          1 c (c+1) (by omega)).hom.app _
          (originalCartierTotalCycleClass _ c
            (((BC).map deltaT ≫ ((BC).commShiftIso (1 : ℤ)).hom.app _).f c x) (by
              have h := congrArg (fun u => u x)
                (((BC).map deltaT ≫ ((BC).commShiftIso (1 : ℤ)).hom.app _).comm c (c+1))
              simpa only [ModuleCat.comp_apply, hx, map_zero] using h.symm)))) := by
  have h := originalCartierDualConeCoefficients_boundary_pointH1 C E σ
    (originalCartierTotalCycleClass ((BC).obj (mappingCone t)) c x hx)
  simpa only [originalCartierTotalCycleClass_map] using h

end ArithCoh.Faltings.RiemannRochConstruction
