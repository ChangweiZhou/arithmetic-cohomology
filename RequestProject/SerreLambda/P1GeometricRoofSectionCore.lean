module

public import RequestProject.SerreLambda.P1AugmentationGlobalNormalization

/-! The concrete P¹ truncation section and its original component identities,
constructed from the actual augmentation transpose. This foundation is kept
separate from the final Čech identity so kernel-checking memory is released. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- Functorial transport of a genuine section through an isomorphism.
Keeping this cancellation abstract prevents reduction of concrete Čech data. -/
theorem p1FunctorIso_map_retraction {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {S T : A} (u : S ⟶ T) (v : T ⟶ S)
    (h : u ≫ v = 𝟙 S) {Y : B} (e : F.obj S ≅ Y) :
    e.inv ≫ F.map u ≫ F.map v ≫ e.hom = 𝟙 Y := by
  rw [← CategoryTheory.Functor.map_comp_assoc, h, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The original truncation boundary is its literal degree-zero cycle sheaf. -/
def p1TruncationCycleIso :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (arithmeticSerreTruncation (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL).X 0 ≅
      s3bDualCycleSheaf (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) 0 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact serreNatTruncationCyclesIso (s3bDualSheafComplex (𝓞 K) 1 _) 0
    (s3bDualSheafDifferential (𝓞 K) 1 _ 0) (s3bDualSheafComplex_d (𝓞 K) 1 _ 0)

/-- Insert the actual global evaluation cycle into the original truncation. -/
def p1EvaluationTruncationSection :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ⟶
      arithmeticSerreTruncation (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact HomologicalComplex.mkHomFromSingle
    (K := arithmeticSerreTruncation (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (j := (0 : ℤ))
    (p1GlobalEvaluationCycleMap K n hL ≫ (p1TruncationCycleIso K n hL).inv)
    (fun k hk =>
      (CochainComplex.isZero_of_isStrictlyLE
        (CochainComplex.truncLE
          ((s3bDualSheafComplex (𝓞 K) 1
            ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
              (PNTwist (𝓞 K) 1 n))).extend ComplexShape.embeddingUpNat) 0)
        0 k (by change (0 : ℤ) + 1 = k at hk; omega)).eq_of_tgt _ _)

/-- At the original boundary the new section recovers the actual evaluation
cycle under the already normalized truncation-cycle inclusion. -/
theorem p1EvaluationTruncationSection_cycles :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (p1EvaluationTruncationSection K n hL).f 0 ≫
      s3bSerreTruncationCycleLift (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))).hom ≫
      p1GlobalEvaluationCycleMap K n hL := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  have he : (p1TruncationCycleIso K n hL).hom =
      s3bSerreTruncationCycleLift (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) :=
    serreNatTruncationCyclesIso_hom _ _ _ _
  rw [p1EvaluationTruncationSection,
    HomologicalComplex.mkHomFromSingle_f
      (K := arithmeticSerreTruncation (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      (j := (0 : ℤ)),
    ← he, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The left arrow retains exactly the actual transposed augmentation
in the original degree-zero sheaf term. -/
theorem p1EvaluationTruncationSection_left_zero :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (p1EvaluationTruncationSection K n hL).f 0 ≫
      (s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)).f 0 ≫
      ((s3bDualSheafComplex (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n))).extendXIso ComplexShape.embeddingUpNat (i := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact 0) rfl).hom =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))).hom ≫
      p1GlobalEvaluationTermMap K n hL := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  refine (congrArg (fun f => (p1EvaluationTruncationSection K n hL).f 0 ≫ f)
    (s3bSerreTruncationCycleLift_ι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)).symm).trans ?_
  rw [← Category.assoc, p1EvaluationTruncationSection_cycles, Category.assoc]
  exact congrArg (fun f =>
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))).hom ≫ f)
    (kernel.lift_ι
      (s3bDualSheafDifferential (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) 0)
      (p1GlobalEvaluationTermMap K n hL) (p1GlobalEvaluationTermMap_closed K n hL))

/-- The section is a literal right inverse of the original geometric
projection, not a section chosen from its quasi-isomorphism property. -/
theorem p1EvaluationTruncationSection_right :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1EvaluationTruncationSection K n hL ≫
      s3bSerreTruncationToSingle (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL = 𝟙 _ := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  apply HomologicalComplex.hom_ext
  intro k
  by_cases hk : k = 0
  · subst k
    apply (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))).hom).mp
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Category.assoc, Category.id_comp]
    refine (congrArg (fun f => (p1EvaluationTruncationSection K n hL).f 0 ≫ f)
      (s3bSerreTruncationToSingle_f_top (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)).trans ?_
    rw [← Category.assoc, p1EvaluationTruncationSection_cycles, Category.assoc,
      p1GlobalEvaluationCycleMap_serre, Category.comp_id]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ k hk).eq_of_tgt _ _

/-- The concrete section of the actual Čech geometric roof. -/
def p1GeometricRoofSection :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    arithmeticSerreTranslatedCech (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ⟶
      serreCechTotal (𝓞 K) 1
        (arithmeticSerreTruncation (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact (serreCechSingleIso (𝓞 K) 1
    ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) 0).inv ≫
    serreCechTotalMap (𝓞 K) 1 (p1EvaluationTruncationSection K n hL)

end ArithCoh.SerreLambda
