module

public import RequestProject.SerreLambda.P1AugmentationTranspose
public import RequestProject.SerreLambda.P1SerreCycleNormalization
public import RequestProject.SerreLambda.CommonTwistDualSheafTranspose
public import RequestProject.SerreLambda.S3BSerreTruncationKernel
public import RequestProject.SerreLambda.ArithmeticSerreGeometricRoof

/-! The original P¹ augmentation transpose is a genuine global sheaf map
into the original dual cycles. Its composition with the original Serre
cycle map is the identity. This gives a concrete section of the actual
codimension-zero geometric roof, independently of any projective lift. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom
open ArithCoh.TwistGeneration

namespace ArithCoh.SerreLambda

def p1TwistDegreeIso (R : Type) [CommRing R] (a b : ℤ) (h : a = b) :
    PNTwist R 1 a ≅ PNTwist R 1 b := eqToIso (congrArg (PNTwist R 1) h)

private theorem p1TwistDegreeIso_coordinate (R : Type) [CommRing R]
    (a b : ℤ) (h : a = b) (i : Fin 2) (V : (space R 1).Opens)
    (hi : V ≤ stdOpen R 1 i) (y : Γ(PNTwist R 1 a, V)) :
    twistChartSections R 1 b i hi ((p1TwistDegreeIso R a b h).hom.app V y) =
      twistChartSections R 1 a i hi y := by
  subst b
  rfl

variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The prescribed actual target comparison, with only the literal degree
identity needed for the omega-complementary transpose convention. -/
def p1GlobalTargetToComplement :
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ⟶
        PNTwist (𝓞 K) 1 (-((1 : ℤ) + 1) - n) :=
  (Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app _ ≫
    (p1SerreTargetTwistIso K n hL).hom ≫
      (p1TwistDegreeIso (𝓞 K) (-n - 2) (-((1 : ℤ) + 1) - n) (by ring)).hom

attribute [local irreducible] p1SerreTargetTwistIso p1TwistDegreeIso

/-- The identity-pushforward and literal degree adapter preserve the
original complementary-twist chart coordinate. -/
theorem p1GlobalTargetToComplement_coordinate
    (V : (space (𝓞 K) 1).Opens) (a : Fin 2) (ha : V ≤ stdOpen (𝓞 K) 1 a)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    twistChartSections (𝓞 K) 1 (-((1 : ℤ) + 1) - n) a ha
      ((p1GlobalTargetToComplement K n hL).app V y) =
    twistChartSections (𝓞 K) 1 (-n - 2) a ha
      ((p1SerreTargetTwistIso K n hL).hom.app V y) := by
  simp only [p1GlobalTargetToComplement, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardId_hom_app_app, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply]
  exact p1TwistDegreeIso_coordinate (𝓞 K) (-n - 2) (-((1 : ℤ) + 1) - n) (by ring)
    a V ha ((p1SerreTargetTwistIso K n hL).hom.app V y)

/-- The original augmentation transpose, on the actual geometric target. -/
def p1GlobalEvaluationTermMap :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ⟶
    s3bAffineDualTerm (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) 0 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact p1GlobalTargetToComplement K n hL ≫
    twistSumι (𝓞 K) 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0 ≫
      commonTwistDualSheafTranspose
        (p1S3BAugmentationToOne (𝓞 K)
          ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
            (PNTwist (𝓞 K) 1 n)) n
          ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)))
        (-((1 : ℤ) + 1))

/-- Closedness is exactly the transpose of the original augmentation law. -/
theorem p1GlobalEvaluationTermMap_closed :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1GlobalEvaluationTermMap K n hL ≫
      s3bDualSheafDifferential (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) 0 = 0 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  have hcomp := commonTwistDualSheafTranspose_comp
    (s3bTwistDifferential (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) 0)
    (p1S3BAugmentationToOne (𝓞 K)
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) n
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)))
    (-((1 : ℤ) + 1))
  unfold p1GlobalEvaluationTermMap
  rw [Category.assoc, Category.assoc,
    ← commonTwistDualSheafTranspose_s3bDifferential]
  refine (congrArg (fun f => p1GlobalTargetToComplement K n hL ≫
    twistSumι (𝓞 K) 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0 ≫ f)
    hcomp.symm).trans ?_
  rw [p1S3BAugmentationToOne_closed, commonTwistDualSheafTranspose_zero,
    comp_zero, comp_zero]

/-- A genuine global map to the actual kernel sheaf, with no choice of
an Ext class or inverse to the Serre map. -/
def p1GlobalEvaluationCycleMap :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ⟶
    s3bDualCycleSheaf (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) 0 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact kernel.lift _ (p1GlobalEvaluationTermMap K n hL)
    (p1GlobalEvaluationTermMap_closed K n hL)

/-- Read back just the original term-map composition on sections, keeping
the independently defined transpose and target comparison intact. -/
theorem p1GlobalEvaluationTermMap_app
    (V : (space (𝓞 K) 1).Opens)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (p1GlobalEvaluationTermMap K n hL).app V y =
      (commonTwistDualSheafTranspose
        (p1S3BAugmentationToOne (𝓞 K)
          ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
            (PNTwist (𝓞 K) 1 n)) n
          ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)))
        (-((1 : ℤ) + 1))).app V
        ((twistSumι (𝓞 K) 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app V
          ((p1GlobalTargetToComplement K n hL).app V y)) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  rfl

attribute [local irreducible] p1GlobalEvaluationTermMap p1GlobalTargetToComplement
  commonTwistDualSheafTranspose

/-- The degree adapter changes no actual omega-valued evaluation. -/
theorem p1GlobalAugmentationEvaluationHom
    (V : (space (𝓞 K) 1).Opens) (a : Fin 2) (ha : V ≤ stdOpen (𝓞 K) 1 a)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1AugmentationEvaluationHom (𝓞 K)
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) n
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)) V
      ((p1GlobalTargetToComplement K n hL).app V y) = p1GeometricEvaluationHom K n hL V y := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply (twistChartSections (𝓞 K) 1 (-2) a ha).injective
  change twistChartSections (𝓞 K) 1 (-2) a ha
    (PNTwist_mul (𝓞 K) 1 (show -((1 : ℤ) + 1) - n + n = -2 by ring) V
      ((p1GlobalTargetToComplement K n hL).app V y) s) =
    twistChartSections (𝓞 K) 1 (-2) a ha
      (PNTwist_mul (𝓞 K) 1 (show (-n - 2) + n = -2 by ring) V
        ((p1SerreTargetTwistIso K n hL).hom.app V y) s)
  refine (twistChartSections_mul (𝓞 K) 1
    (show -((1 : ℤ) + 1) - n + n = -2 by ring) a ha
    ((p1GlobalTargetToComplement K n hL).app V y) s).trans ?_
  refine (congrArg (fun u => u * twistChartSections (𝓞 K) 1 n a ha s)
    (p1GlobalTargetToComplement_coordinate K n hL V a ha y)).trans ?_
  exact (twistChartSections_mul (𝓞 K) 1 (show (-n - 2) + n = -2 by ring)
    a ha ((p1SerreTargetTwistIso K n hL).hom.app V y) s).symm

/-- Every affine section of the global transpose is exactly the already
normalized original evaluation cycle. -/
theorem p1GlobalEvaluationCycleMap_app
    (V : (space (𝓞 K) 1).Opens) (hV : IsAffineOpen V)
    (a : Fin 2) (ha : V ≤ stdOpen (𝓞 K) 1 a)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (p1GlobalEvaluationCycleMap K n hL).app V y =
      p1GeometricEvaluationCycle K n hL V hV a ha y := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  apply s3bDualCycleSection_injective (𝓞 K) 1 _ V 0
  have hk := congrArg (fun f => f.app V y)
    (kernel.lift_ι _ (p1GlobalEvaluationTermMap K n hL)
      (p1GlobalEvaluationTermMap_closed K n hL))
  change s3bDualCycleSection (𝓞 K) 1 _ V 0
    ((p1GlobalEvaluationCycleMap K n hL).app V y) = _ at hk
  refine hk.trans ((p1GlobalEvaluationTermMap_app K n hL V y).trans ?_)
  refine (commonTwistDualSheafTranspose_app
    (p1S3BAugmentationToOne (𝓞 K)
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) n
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)))
    (-((1 : ℤ) + 1)) V a ha
    ((twistSumι (𝓞 K) 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app V
      ((p1GlobalTargetToComplement K n hL).app V y))).trans ?_
  refine (p1AugmentationTranspose_eq_cycleSection (𝓞 K)
    ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (PNTwist (𝓞 K) 1 n)) n
    ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n))
    V hV a ha ((p1GlobalTargetToComplement K n hL).app V y)).trans ?_
  exact congrArg (fun β => s3bDualCycleSection (𝓞 K) 1
    ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (PNTwist (𝓞 K) 1 n)) V 0
    (p1S3BEvaluationCycle (𝓞 K)
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) V hV a ha β))
    (p1GlobalAugmentationEvaluationHom K n hL V a ha y)

/-- The actual global transpose is a right inverse of the original global
geometric Serre cycle map. The equality is checked on its proved affine basis. -/
theorem p1GlobalEvaluationCycleMap_serre :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1GlobalEvaluationCycleMap K n hL ≫
      s3bSerreCycleMap (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL = 𝟙 _ := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let C := p1SerreLCICurve K
  let L := PNTwist (𝓞 K) 1 n
  let T := (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL)
  let B := fun V : s3bSerreBasisIndex C L hL => V.val
  have hB := s3bSerreBasisIndex_isBasis C L hL
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨T.presheaf, T.isSheaf⟩
    (fun i : {i : s3bSerreBasisIndex C L hL // B i ≤ W.unop} => B i.val) W.unop
    (fun i => homOfLE i.property) (ModuleBasisMap.basisCover_le (B := B) hB W.unop)
    _ _ (fun i => ?_)
  change moduleRes T i.property
      (((p1GlobalEvaluationCycleMap K n hL ≫ s3bSerreCycleMap C L hL).app W.unop) y) = _
  rw [← modules_app_res]
  rcases i.val.property.2.2 with hempty | hd
  · haveI := serrePushforwardSection_subsingleton C.embedding
      (arithmeticSerreTarget C L hL) hempty
    exact Subsingleton.elim _ _
  · let d := hd.some
    change (s3bSerreCycleMap C L hL).app (B i.val)
      ((p1GlobalEvaluationCycleMap K n hL).app (B i.val) (moduleRes T i.property y)) = _
    rw [p1GlobalEvaluationCycleMap_app K n hL _ d.affine d.index.2.1 d.omega,
      p1SerreCycleMap_evaluationCycle K n hL d]
    rfl

end ArithCoh.SerreLambda
