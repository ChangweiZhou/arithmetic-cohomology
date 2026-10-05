module

public import RequestProject.SerreLambda.P1SerreDegreeZeroNormalization
public import RequestProject.SerreLambda.P1SerreTargetComparison
public import RequestProject.SerreLambda.S3BDualCycleSections
public import RequestProject.SerreLambda.S3BSerreLocalMap

/-! Actual P¹ degree-zero S3B cycles from geometric evaluation followed by
the original augmentation. The construction uses the inverse of the proved
cycle-to-Hom equivalence, retaining the exact Hom representative. It does not
choose an Ext class with a prescribed scalar or assume the Serre trace map. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

section AffineCycle

variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (F : (space R 1).Modules) [F.IsFinitePresentation]
  (V : (space R 1).Opens) (hV : IsAffineOpen V)
  (a : Fin 2) (ha : V ≤ stdOpen R 1 a)
  (β : ModuleCat.of Γ(space R 1, V) Γ(F, V) ⟶
    ModuleCat.of Γ(space R 1, V) Γ(omegaPN R 1, V))

/-- The actual augmentation followed by evaluation is a literal closed
degree-zero Hom representative in the original affine S3B resolution. -/
def p1S3BEvaluationCocycle :=
  (s3bAffineSectionResolution R 1 F V hV a ha).linearYonedaCocycle
    ((s3bAffineSectionResolution R 1 F V hV a ha).π.f 0 ≫ β)
    (by rw [← Category.assoc,
      (s3bAffineSectionResolution R 1 F V hV a ha).complex_d_comp_π_f_zero,
      zero_comp])

/-- The corresponding section of the actual S3B cycle sheaf. Only the
already proved cycle-to-Hom equivalence is inverted. -/
def p1S3BEvaluationCycle : Γ(s3bDualCycleSheaf R 1 F 0, V) :=
  (s3bDualCycleHomEquiv R 1 F V hV a ha 0).symm
    (p1S3BEvaluationCocycle R F V hV a ha β)

/-- The actual cycle has exactly the prescribed original augmentation
representative, as an equality of genuine module morphisms. -/
theorem p1S3BEvaluationCycle_hom :
    s3bAffineHomRowTermEquiv R 1 F V a ha 0
      (s3bDualCycleSection R 1 F V 0 (p1S3BEvaluationCycle R F V hV a ha β)) =
        (s3bAffineSectionResolution R 1 F V hV a ha).π.f 0 ≫ β := by
  have h := (s3bDualCycleHomEquiv R 1 F V hV a ha 0).apply_symm_apply
    (p1S3BEvaluationCocycle R F V hV a ha β)
  exact congrArg Subtype.val h

/-- Its actual Ext class is `Ext.mk₀` of geometric evaluation itself. -/
theorem p1S3BEvaluationCycle_ext :
    s3bDualCycleExtMap R 1 F V hV a ha 0
      (p1S3BEvaluationCycle R F V hV a ha β) = Ext.mk₀ β := by
  change (s3bAffineSectionResolution R 1 F V hV a ha).linearYonedaCocycleToExt _ 0
    (s3bDualCycleHomEquiv R 1 F V hV a ha 0
      ((s3bDualCycleHomEquiv R 1 F V hV a ha 0).symm
        (p1S3BEvaluationCocycle R F V hV a ha β))) = _
  rw [LinearEquiv.apply_symm_apply]
  have hc : (s3bAffineSectionResolution R 1 F V hV a ha).complex.d 1 0 ≫
      ((s3bAffineSectionResolution R 1 F V hV a ha).π.f 0 ≫ β) = 0 := by
    rw [← Category.assoc,
      (s3bAffineSectionResolution R 1 F V hV a ha).complex_d_comp_π_f_zero, zero_comp]
  change (s3bAffineSectionResolution R 1 F V hV a ha).extMk
    ((s3bAffineSectionResolution R 1 F V hV a ha).π.f 0 ≫ β) 1 rfl hc = Ext.mk₀ β
  exact extMk_augmentation_zero (s3bAffineSectionResolution R 1 F V hV a ha) β hc

/-- Empty-equation coordinates of the actual cycle are evaluation at the
original source-frame unit, in the original omega frame. -/
theorem p1S3BEvaluationCycle_coordinate
    (f : Fin 0 → Γ(space R 1, V)) (hf : RegularEquationFamily 0 f)
    (I : Ideal Γ(space R 1, V)) (hfI : familyIdeal f = I)
    (eF : ModuleCat.of Γ(space R 1, V) Γ(F, V) ≅
      ModuleCat.of Γ(space R 1, V) (Γ(space R 1, V) ⧸ I))
    (eω : ModuleCat.of Γ(space R 1, V) Γ(omegaPN R 1, V) ≅
      ModuleCat.of Γ(space R 1, V) Γ(space R 1, V)) :
    framedEquationExtCoordinate f hf I hfI eF eω
      (s3bDualCycleExtMap R 1 F V hV a ha 0
        (p1S3BEvaluationCycle R F V hV a ha β)) =
      Ideal.Quotient.mk I (eω.hom (β (eF.inv 1))) := by
  rw [p1S3BEvaluationCycle_ext]
  exact framedEquationExtCoordinate_zero_mk f hf I hfI eF eω β

end AffineCycle

section GeometricEvaluation

variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- Geometric evaluation for the actual independently constructed P¹ Serre
target, using its multiplication-normalized complementary-twist comparison
and the literal identity-pushforward comparison on the source. -/
def p1GeometricEvaluationHom (V : (space (𝓞 K) 1).Opens)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    ModuleCat.of Γ(space (𝓞 K) 1, V)
        Γ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n), V) ⟶
      ModuleCat.of Γ(space (𝓞 K) 1, V) Γ(omegaPN (𝓞 K) 1, V) :=
  ModuleCat.ofHom
    ((PNTwist_mul (𝓞 K) 1 (show (-n - 2) + n = -((1 : ℤ) + 1) by ring) V
      ((p1SerreTargetTwistIso K n hL).hom.app V y)).comp
        ((((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app
          (PNTwist (𝓞 K) 1 n)).val.app (op V)).hom))

/-- Identity pushforward contributes no rescaling: the actual Hom map is
the original multiplication of the source and complementary twist. -/
theorem p1GeometricEvaluationHom_apply (V : (space (𝓞 K) 1).Opens)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V))
    (s : Γ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (PNTwist (𝓞 K) 1 n), V)) :
    p1GeometricEvaluationHom K n hL V y s =
      PNTwist_mul (𝓞 K) 1 (show (-n - 2) + n = -((1 : ℤ) + 1) by ring) V
        ((p1SerreTargetTwistIso K n hL).hom.app V y) s := rfl

/-- An actual target section determines an actual dual S3B cycle through
geometric multiplication followed by the original augmentation. -/
def p1GeometricEvaluationCycle (V : (space (𝓞 K) 1).Opens)
    (hV : IsAffineOpen V) (a : Fin 2) (ha : V ≤ stdOpen (𝓞 K) 1 a)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    Γ(s3bDualCycleSheaf (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) 0, V) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact p1S3BEvaluationCycle (𝓞 K) _ V hV a ha (p1GeometricEvaluationHom K n hL V y)

/-- The actual geometric cycle represents precisely the original
multiplication morphism in Ext⁰, not a class chosen by its scalar coordinate. -/
theorem p1GeometricEvaluationCycle_ext (V : (space (𝓞 K) 1).Opens)
    (hV : IsAffineOpen V) (a : Fin 2) (ha : V ≤ stdOpen (𝓞 K) 1 a)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    s3bDualCycleExtMap (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) V hV a ha 0
      (p1GeometricEvaluationCycle K n hL V hV a ha y) =
      Ext.mk₀ (p1GeometricEvaluationHom K n hL V y) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact p1S3BEvaluationCycle_ext (𝓞 K) _ V hV a ha _

end GeometricEvaluation

end ArithCoh.SerreLambda
