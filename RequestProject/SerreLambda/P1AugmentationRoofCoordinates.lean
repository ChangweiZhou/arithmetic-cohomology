module

public import RequestProject.SerreLambda.P1AugmentationRoofColumnZero

/-! Actual augmentation-roof column coordinates and literal off-column vanishing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent
  ArithCoh.TwistGeneration ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda
section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso s3bSerreDualTotalIso

/-- In total degree one the original roof section has no contribution in
sheaf degree one. The vanishing comes from the original single sheaf complex. -/
theorem p1GeometricRoofSection_column_one_zero
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X 1) (b : ℕ) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (((p1GeometricRoofSection K n hL ≫
      arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL).f 1).hom z).1 1 b = 0 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let F : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
    (PNTwist (𝓞 K) 1 n)
  let H := (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
    (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
  let J := s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  let f := p1EvaluationTruncationSection K n hL ≫
    s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)
  let y := (((p1GeometricRoofSection K n hL ≫
    arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).f 1).hom z)
  have hzero : IsZero (serreCechComponent (𝓞 K) 1 J 1 ⟨0, by decide⟩) := by
    exact (HomologicalComplex.eval (ModuleCat (𝓞 K)) (.up ℕ) 0).map_isZero
      ((serreSheafCechFunctor (𝓞 K) 1).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 H 1 (by decide)))
  have hp : (serreCechTotalMap (𝓞 K) 1 f).f 1 ≫
      serreCechComponentProjection (𝓞 K) 1 (s3bSerreDualExtended (𝓞 K) 1 F)
        1 ⟨0, by decide⟩ = 0 := by
    exact (serreCechTotalMap_projection (𝓞 K) 1 f 1 ⟨0, by decide⟩).trans
      ((congrArg
        (fun g : serreCechComponent (𝓞 K) 1 J 1 ⟨0, by decide⟩ ⟶
            serreCechComponent (𝓞 K) 1 (s3bSerreDualExtended (𝓞 K) 1 F) 1 ⟨0, by decide⟩ =>
          serreCechComponentProjection (𝓞 K) 1 J 1 ⟨0, by decide⟩ ≫ g)
        (hzero.eq_of_src (serreCechComponentMap (𝓞 K) 1 f 1 ⟨0, by decide⟩) 0)).trans
        comp_zero)
  have he := p1GeometricRoofSection_left_pointwise K n hL 1 z
  have hz : (serreCechComponentProjection (𝓞 K) 1
      (s3bSerreDualExtended (𝓞 K) 1 F) 1 ⟨0, by decide⟩).hom
      (((s3bSerreDualTotalIso (𝓞 K) 1 F (by decide)).hom.f 1).hom y) = 0 := by
    refine (congrArg
      (serreCechComponentProjection (𝓞 K) 1
        (s3bSerreDualExtended (𝓞 K) 1 F) 1 ⟨0, by decide⟩).hom he).trans ?_
    exact congrArg
      (fun g : (serreCechTotal (𝓞 K) 1 J).X 1 ⟶
          serreCechComponent (𝓞 K) 1 (s3bSerreDualExtended (𝓞 K) 1 F) 1 ⟨0, by decide⟩ =>
        g.hom (((serreCechSingleIso (𝓞 K) 1 H 0).inv.f 1).hom z)) hp
  have hn := s3bSerreDualTotalIso_normalization (𝓞 K) 1 F (by decide)
    1 0 (by decide) 1 (by norm_num) y
  have hsign : (s3bDualColumnSign 1 1 : ℤ) •
      s3bDualColumnActual (𝓞 K) 1 F (by decide) 1 0 1 (by norm_num) y = 0 :=
    hn.symm.trans ((congrArg
      (s3bDualSheafCechEquiv (𝓞 K) 1 F 1 0 (1 - (0 : ℤ)) (by norm_num)) hz).trans
      (map_zero _))
  have ha : s3bDualColumnActual (𝓞 K) 1 F (by decide) 1 0 1 (by norm_num) y = 0 := by
    have hh := congrArg (fun t => (s3bDualColumnSign 1 1 : ℤ) • t) hsign
    simpa only [smul_zero, smul_smul, Int.units_coe_mul_self, one_smul] using hh
  by_cases hb : b < (resolutionPresentation (𝓞 K) 1 F 1).rank
  · have hh := congrArg (fun t => (s3bDualCechLaurentEquiv (𝓞 K) 1 F 1 0 t ⟨b, hb⟩).1) ha
    have hread := congrArg
      (fun v : (∀ b' : Fin (resolutionPresentation (𝓞 K) 1 F 1).rank,
        laurentTerm (𝓞 K) 1 (s3bAffineDualDegree (𝓞 K) 1 F 1) 0) => (v ⟨b, hb⟩).1)
      (s3bDualColumnActual_laurent (𝓞 K) 1 F (by decide) 1 0 1 (by norm_num) y)
    have hzero := congrArg
      (fun v : (∀ b' : Fin (resolutionPresentation (𝓞 K) 1 F 1).rank,
        laurentTerm (𝓞 K) 1 (s3bAffineDualDegree (𝓞 K) 1 F 1) 0) => (v ⟨b, hb⟩).1)
      (map_zero (s3bDualCechLaurentEquiv (𝓞 K) 1 F 1 0))
    exact hread.symm.trans (hh.trans hzero)
  · apply (y.2 1 b).2
    change ¬ b < s3bRank (𝓞 K) 1 F (-1)
    rwa [s3bRank_nat (𝓞 K) 1 F 1 (by norm_num)]

/-- On the two original Čech degrees every nonzero sheaf column of the
actual roof section vanishes, before passing to cohomology. -/
theorem p1GeometricRoofSection_other (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) (j : ℤ) (hj : j ≠ 0) (b : ℕ) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (((p1GeometricRoofSection K n hL ≫
      arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL).f q).hom z).1 j b = 0 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let F : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
    (PNTwist (𝓞 K) 1 n)
  let y := (((p1GeometricRoofSection K n hL ≫
    arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).f q).hom z)
  by_cases hjneg : j < 0
  · exact s3bDualTotal_column_neg (𝓞 K) 1 F (by decide) q j hjneg y b
  · by_cases hjq : (q : ℤ) < j
    · exact s3bDualTotal_column_outside (𝓞 K) 1 F (by decide) q j y b (Or.inl (by omega))
    · have hq1 : q = 1 := by omega
      have hj1 : j = 1 := by omega
      subst q j
      exact p1GeometricRoofSection_column_one_zero K n hL z b

/-- The entire actual geometric roof section in degrees zero and one is
insertion of the original global evaluation map into the original dual total. -/
theorem p1GeometricRoofSection_eq_insert (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    ((p1GeometricRoofSection K n hL ≫
      arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL).f q).hom z =
    s3bDualColumnInsert (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) (by decide) 0 q q (by omega)
      (moduleCechLinearMap (p1GlobalEvaluationTermMap K n hL) q
        (p1GeometricTargetActualCoordinates K n hL q hq z)) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let F : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
    (PNTwist (𝓞 K) 1 n)
  apply Subtype.ext
  funext j b
  by_cases hj : j = 0
  · subst j
    by_cases hb : b < (resolutionPresentation (𝓞 K) 1 F 0).rank
    · have h := congrArg (fun t => (s3bDualCechLaurentEquiv (𝓞 K) 1 F 0 q t ⟨b, hb⟩).1)
        (p1GeometricRoofSection_columnActual K n hL q hq z)
      have hread := congrArg
        (fun v : (∀ b' : Fin (resolutionPresentation (𝓞 K) 1 F 0).rank,
          laurentTerm (𝓞 K) 1 (s3bAffineDualDegree (𝓞 K) 1 F 0) q) => (v ⟨b, hb⟩).1)
        (s3bDualColumnActual_laurent (𝓞 K) 1 F (by decide) 0 q q (by omega)
          (((p1GeometricRoofSection K n hL ≫
            arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
              (PNTwist (𝓞 K) 1 n) hL).f q).hom z))
      exact hread.symm.trans (h.trans
        (s3bDualColumnInsert_same (𝓞 K) 1 F (by decide) 0 q q (by omega)
          (moduleCechLinearMap (p1GlobalEvaluationTermMap K n hL) q
            (p1GeometricTargetActualCoordinates K n hL q hq z)) ⟨b, hb⟩).symm)
    · have hz (t : (s3bDualTotalCech (𝓞 K) 1 F (by decide)).X (q : ℤ)) : t.1 0 b = 0 := by
        apply (t.2 0 b).2
        change ¬ b < s3bRank (𝓞 K) 1 F 0
        rwa [s3bRank_nat (𝓞 K) 1 F 0 (by simp)]
      rw [hz, hz]
  · rw [p1GeometricRoofSection_other K n hL q hq z j hj b,
      s3bDualColumnInsert_other (𝓞 K) 1 F (by decide) 0 q q (by omega) _ j hj b]

end Arithmetic

end ArithCoh.SerreLambda
