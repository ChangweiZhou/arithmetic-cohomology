module

public import RequestProject.SerreLambda.P1AugmentationRoofCoordinates

/-! The actual P¹ geometric roof is the original polynomial transpose and has the original Laurent trace square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent
  ArithCoh.TwistGeneration ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

/-- Pointwise form of the original strict augmentation trace square,
proved before inserting concrete arithmetic sheaves or roof sections. -/
theorem p1S3BAugmentationTrace_pointwise (R : Type) [CommRing R] [IsNoetherianRing R]
    (F : (space R 1).Modules) [F.IsFinitePresentation] (n : ℤ)
    (e : F ⟶ PNTwist R 1 n) (k : ℤ)
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X k)
    (x : (s3bTotalCech R 1 F (by decide)).X (1 - k)) :
    ((s3bTotalTraceMap R 1 F (by decide)).f k).hom
      (((p1S3BAugmentationPolyMap R F n e).dualTotalMap.f k).hom y) x =
    ((localTotTraceMap R 1 (p1OneColumnPolyData R n)
      (allSlots (p1OneColumnPolyData R n)) (allSlots_ok (p1OneColumnPolyData R n))).f k).hom y
      (((p1S3BAugmentationPolyMap R F n e).primalTotalMap.f (1 - k)).hom x) := by
  have h := congrArg
    (fun g : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
        (allSlots_ok (p1OneColumnPolyData R n))).complex ⟶
        dualCx (s3bTotalCech R 1 F (by decide)) (1 : ℤ) => (g.f k).hom y x)
    (p1S3BAugmentationTrace_naturality R F n e)
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    dualCxMap_f_apply] using h

section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso s3bSerreDualTotalIso

/-- The original geometric target placed in the original one-column
Laurent total, using only the fixed target map and literal zero-slot insertion. -/
def p1GeometricTargetOneColumn (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (totG (𝓞 K) 1 (p1OneColumnPolyData (𝓞 K) n)
      (allSlots (p1OneColumnPolyData (𝓞 K) n))
      (allSlots_ok (p1OneColumnPolyData (𝓞 K) n))).X (q : ℤ) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact p1OneColumnDualInsert (𝓞 K) n q
    (moduleCechLinearMap (p1GlobalTargetToComplement K n hL) q
      (p1GeometricTargetActualCoordinates K n hL q hq z))

/-- The actual geometric roof section is the actual polynomial transpose
on both original Čech degrees. No equality of traces is a premise. -/
theorem p1GeometricRoofSection_dualTotalMap (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    ((p1GeometricRoofSection K n hL ≫
      arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL).f q).hom z =
    ((p1ArithmeticAugmentationPolyMap K n).dualTotalMap.f q).hom
      (p1GeometricTargetOneColumn K n hL q hq z) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let F : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj (PNTwist (𝓞 K) 1 n)
  let H : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
  let e := (Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)
  let v := p1GeometricTargetActualCoordinates K n hL q hq z
  let c := moduleCechLinearMap (p1GlobalTargetToComplement K n hL) q v
  let w := p1GeometricTargetOneColumn K n hL q hq z
  have hw : p1OneColumnDualActual (𝓞 K) n q w = c :=
    p1OneColumnDualActual_insert (𝓞 K) n q c
  have heval : moduleCechLinearMap (p1GlobalEvaluationTermMap K n hL) q v =
      moduleCechLinearMap (p1AugmentationTransposeTerm (𝓞 K) F n e) q c :=
    (congrArg (fun f : H ⟶ s3bAffineDualTerm (𝓞 K) 1 F 0 => moduleCechLinearMap f q v)
      (p1GlobalEvaluationTermMap_factor K n hL)).trans
      (congrArg (fun f => f v)
        (moduleCechLinearMap_comp (p1GlobalTargetToComplement K n hL)
          (p1AugmentationTransposeTerm (𝓞 K) F n e) q).symm)
  refine (p1GeometricRoofSection_eq_insert K n hL q hq z).trans ?_
  refine (congrArg (s3bDualColumnInsert (𝓞 K) 1 F (by decide) 0 q q (by omega)) heval).trans ?_
  refine (congrArg (fun y => s3bDualColumnInsert (𝓞 K) 1 F (by decide) 0 q q (by omega)
    (moduleCechLinearMap (p1AugmentationTransposeTerm (𝓞 K) F n e) q y)) hw.symm).trans ?_
  exact (p1AugmentationDualTotal_eq_insert (𝓞 K) F n e q w).symm

/-- The literal trace square for the original geometric roof section and
the original S3B augmentation on the two actual P¹ Čech degrees. -/
theorem p1GeometricRoofSection_trace_square (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ))
    (x :
      letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL
      (s3bTotalCech (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) (by decide)).X (1 - (q : ℤ))) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (((s3bTotalTraceMap (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) (by decide)).f q).hom
      (((p1GeometricRoofSection K n hL ≫
        arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
          (PNTwist (𝓞 K) 1 n) hL).f q).hom z)) x =
    ((localTotTraceMap (𝓞 K) 1 (p1OneColumnPolyData (𝓞 K) n)
      (allSlots (p1OneColumnPolyData (𝓞 K) n))
      (allSlots_ok (p1OneColumnPolyData (𝓞 K) n))).f q).hom
      (p1GeometricTargetOneColumn K n hL q hq z)
      (((p1ArithmeticAugmentationPolyMap K n).primalTotalMap.f (1 - (q : ℤ))).hom x) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let F : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj (PNTwist (𝓞 K) 1 n)
  refine (congrArg (fun y : (s3bDualTotalCech (𝓞 K) 1 F (by decide)).X (q : ℤ) =>
    ((s3bTotalTraceMap (𝓞 K) 1 F (by decide)).f q).hom y x)
    (p1GeometricRoofSection_dualTotalMap K n hL q hq z)).trans ?_
  exact p1S3BAugmentationTrace_pointwise (𝓞 K) F n
    ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n))
    q (p1GeometricTargetOneColumn K n hL q hq z) x

/-- The original roof trace is the unchanged Laurent residue, with the
original augmentation in its primal slot and the fixed geometric target
coordinates in its dual slot. -/
theorem p1GeometricRoofSection_trace_laurent (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ))
    (x :
      letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL
      (s3bTotalCech (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) (by decide)).X (1 - (q : ℤ))) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (((s3bTotalTraceMap (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) (by decide)).f q).hom
      (((p1GeometricRoofSection K n hL ≫
        arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
          (PNTwist (𝓞 K) 1 n) hL).f q).hom z)) x =
    laurentPairing (1 - (q : ℤ)).toNat
      ((((p1ArithmeticAugmentationPolyMap K n).primalTotalMap.f (1 - (q : ℤ))).hom x).1 0 0)
      (twistCechLaurentEquiv (𝓞 K) 1 (-((1 : ℤ) + 1) - n) q
        (moduleCechLinearMap (p1GlobalTargetToComplement K n hL) q
          (p1GeometricTargetActualCoordinates K n hL q hq z))).1 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  refine (p1GeometricRoofSection_trace_square K n hL q hq z x).trans ?_
  refine (p1OneColumn_localTotPairing (𝓞 K) n (q : ℤ) (by omega) (by omega)
    (p1GeometricTargetOneColumn K n hL q hq z).1
    ((((p1ArithmeticAugmentationPolyMap K n).primalTotalMap.f (1 - (q : ℤ))).hom x).1)).trans ?_
  exact congrArg (fun y => laurentPairing (1 - (q : ℤ)).toNat
    ((((p1ArithmeticAugmentationPolyMap K n).primalTotalMap.f (1 - (q : ℤ))).hom x).1 0 0) y)
    (p1OneColumnDualInsert_zero (𝓞 K) n q
      (moduleCechLinearMap (p1GlobalTargetToComplement K n hL) q
        (p1GeometricTargetActualCoordinates K n hL q hq z)))

end Arithmetic

end ArithCoh.SerreLambda
