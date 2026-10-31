module

public import RequestProject.DRR.Divisor.OriginalTwoStageStrictKernelComparison
public import RequestProject.DRR.Divisor.OriginalFiniteTotalQuotientProjection

/-!
# R27 — comparison of the REAL geometric total quotient and the chosen split

The original R25 total quotient projection q_geo is obtained by
projective-model comparison with the direct geometric extension,
then its TRUE finiteProjection. The R26 total quotient projection
q_split is constructed from an arbitrarily CHOSEN integral splitting
of the original supported H0 exact row.

They must NOT be declared equal: the splitting can differ from
the geometrically transported quotient coordinates. Nor is equality
on H0 of ambient complexes sufficient to manufacture a chain
homotopy retaining the nonacyclic extension block.

R27 first strictifies the staged-to-direct comparison over the
ACTUAL original double-kernel finite subcomplex, using its existing
integral relative homotopy (OriginalTwoStageStrictKernelComparison).
Postcomposing with the DIRECT original geometric finiteProjection
then gives q_strict, a true chain map which:
  1. is homotopic to q_geo via an EXPLICIT integral homotopy;
  2. kills the original finite double-kernel inclusion STRICTLY;
  3. therefore factors uniquely through the R26 exact finite
     total-quotient row q_split, as a genuine O_K-linear
     ENDOMORPHISM theta of the SAME original H0_S6(Q_EF).

We CONSTRUCT theta from the existing integral exact-row section
and PROVE the full degree-zero factorization
         q_strict^0 = theta ∘ q_split^0,
not just its restriction to H0 of the ambient model.

The determinant of theta, its possible nontrivial upper shear
relative to the two supported finite-flat factors, and compatibility
with the F/E filtration are NOT automatically 1.
They must be calculated before the genuine two-order graded
Koszul determinant exchange is closed.

These are UNCOMPILED Lean source candidates; no axioms/CI executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The REAL original total quotient finiteProjection, transported
through the genuinely strictified (kernel-respecting)
original staged-to-direct finite projective comparison. -/
def originalTwoStageStrictTotalProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) :=
  (originalDirectFiniteTotalQuotientProjection C E F N hN).comp
    (originalTwoStageToTotalStrictFiniteComparison C E F N hN)

/-- The new strict quotient projection and the R25 ACTUAL
original geometric projection are integrally chain-homotopic.
This is produced by the already constructed strictification
homotopy, rather than assumed from agreement on cohomology. -/
def originalTwoStageStrictTotalProjection_geometricHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN))
      (originalTwoStageStrictTotalProjection C E F N hN) :=
  (originalTwoStageToTotalStrictFiniteComparison_homotopy
    C E F N hN).compLeft
      (originalDirectFiniteTotalQuotientProjection C E F N hN)

/-- The TRUE geometric quotient map, AFTER strictification,
annihilates the original finite double-kernel degree-zero
inclusion EXACTLY, not just up to chain homotopy. -/
theorem originalTwoStageStrictTotalProjection_kernel_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageStrictTotalProjection C E F N hN).f0 ∘ₗ
      (originalTwoStageFiniteCompositeInjection C E F N hN).f0 = 0 := by
  have h := originalTwoStageToTotalStrictFiniteComparison_kernelSquare
    C E F N hN
  apply LinearMap.ext
  intro a
  have hh := congrArg (fun f : TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTotalDirectAmbientFiniteModel C E F N hN).d => f.f0 a) h
  change
    (originalTwoStageToTotalStrictFiniteComparison C E F N hN).f0
      ((originalTwoStageFiniteCompositeInjection C E F N hN).f0 a) =
      (originalTotalDirectFiniteInjection C E F N hN).f0 a at hh
  change
    (originalDirectFiniteTotalQuotientProjection C E F N hN).f0
      ((originalTwoStageToTotalStrictFiniteComparison C E F N hN).f0
        ((originalTwoStageFiniteCompositeInjection C E F N hN).f0 a)) = 0
  rw [hh]
  rfl

/-- The genuine original total quotient H0 correction endomorphism.
This is forced by the ACTUAL original geometric q_geo comparison and
the R26 finite exact quotient row. It is NOT chosen as an arbitrary
comparison scalar, and is NOT asserted to equal the identity. -/
def originalTwoStageTotalQuotientDefect
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) →ₗ[𝓞 K]
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  let row := originalFiniteStageTotalRow0 C E F N hN
  exact (originalTwoStageStrictTotalProjection C E F N hN).f0 ∘ₗ
    (row.chooseSection).1

/-- A GENUINE full finite-degree-zero factorization:
the homotopy-strict original geometric total quotient map
equals the R26 chosen-split quotient map followed by the
ACTUAL geometric defect endomorphism theta.

This does NOT require H1(N)=0 or that the chosen splitting
is compatible with the geometric quotient lifts. -/
theorem originalTwoStageStrictTotalProjection_factor
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageStrictTotalProjection C E F N hN).f0 =
      (originalTwoStageTotalQuotientDefect C E F N hN) ∘ₗ
        (originalFiniteStageTotalQuotientMap C E F N hN).f0 := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  let row := originalFiniteStageTotalRow0 C E F N hN
  let σ := row.chooseSection
  let q := originalTwoStageStrictTotalProjection C E F N hN
  have hzero : ∀ a : (originalTwoStageKernelFiniteModel C E F N hN).P0,
      q.f0 (row.i a) = 0 := by
    intro a
    have h := LinearMap.congr_fun
      (originalTwoStageStrictTotalProjection_kernel_zero C E F N hN) a
    simpa only [LinearMap.zero_apply, LinearMap.comp_apply] using h
  apply LinearMap.ext
  intro x
  let z := (row.split σ).symm x
  have hz : row.split σ z = x := (row.split σ).apply_symm_apply x
  have hq : z.2 = row.q x := row.split_symm_snd σ x
  calc
    q.f0 x = q.f0 (row.split σ z) := by rw [hz]
    _ = q.f0 (row.i z.1 + σ.1 z.2) := rfl
    _ = q.f0 (σ.1 z.2) := by
      rw [map_add, hzero, zero_add]
    _ = (originalTwoStageTotalQuotientDefect C E F N hN)
          (row.q x) := by
      change q.f0 (σ.1 z.2) = q.f0 (σ.1 (row.q x))
      rw [hq]

/-- The original geometric total quotient projection, after
actual projective model comparison, is INTEGRALLY HOMOTOPIC
to theta times the chosen-split finite total quotient map.
The correction theta is explicit and the homotopy retains
the complete source degree-one extension differential. -/
theorem originalTwoStageGeometricVsSplitTotalProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN))
      { f0 := (originalTwoStageTotalQuotientDefect C E F N hN) ∘ₗ
          (originalFiniteStageTotalQuotientMap C E F N hN).f0
        f1 := 0
        comm := by
          apply LinearMap.ext
          intro x
          exact Subsingleton.elim _ _ } := by
  have hfactor := originalTwoStageStrictTotalProjection_factor
    C E F N hN
  convert originalTwoStageStrictTotalProjection_geometricHomotopy
    C E F N hN using 1
  apply TwoTermHom.ext'
  · exact hfactor
  · rfl

end ArithCoh.DRR.Divisor
