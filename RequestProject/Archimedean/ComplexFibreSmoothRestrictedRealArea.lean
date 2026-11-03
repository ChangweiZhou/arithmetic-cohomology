module

public import RequestProject.Archimedean.ComplexFibreSmoothLocalRealTraceAnchor
public import RequestProject.Archimedean.ComplexFibreScalarDirichletVariation
public import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-!
# Exact local area mass versus the original restricted scalar L² input

The original Dirichlet constraint is a restriction of the *actual*
scalar-area L² class to an OPEN coordinate disk. The analytic trace
anchor was established using an integral on a CLOSED coordinate disk.

The present comparison is made only for a closed disk of logarithmic
radius b strictly inside the open Dirichlet disk of radius a. This
avoids silently asserting that the two boundaries have zero measure.

There are no new scalar-area compatibility axioms: the local input
is the original LpToLpRestrictCLM, and the L² squared norm uses the
standard integral definition of its genuine Haar/area inner product.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance localDiskRestrictionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance localDiskRestrictionMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance localDiskRestrictionBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "G" =>
  complexFibreIntegratedGlobalGraph C σ hSmooth O P A
    (complexFibreCanonicalUnitMetric C σ hSmooth)

/-- For arbitrary original measurable restriction set S, the integral
of the original smooth real-square is bounded by the squared norm of
the *actual* restricted scalar L² class. This is proved using the
definition of the L² inner product, not a supplied local mass estimate. -/
theorem complexFibreSmoothScalar_realSq_setIntegral_le_restrictedL2
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (S : Set (ComplexRationalPoint C σ)) :
    (∫ p in S, (f.val p).re ^ 2 ∂μ) ≤
      ‖LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 S
        (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)‖ ^ 2 := by
  let x : Lp ℂ 2 (μ.restrict S) :=
    LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 S
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)
  have hAE : (x : ComplexRationalPoint C σ → ℂ) =ᵐ[μ.restrict S] f.val := by
    exact (LpToLpRestrictCLM_coeFn ℂ S
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)).trans
        (ae_restrict_of_ae
          (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f))
  have hre : Integrable (fun p => (f.val p).re ^ 2) (μ.restrict S) :=
    (complexFibreSmoothScalar_realSq_global_integrable
      C σ hSmooth P A f).integrableOn
  have hn : Integrable (fun p => Complex.normSq (f.val p)) (μ.restrict S) := by
    have hc : Continuous (fun p : ComplexRationalPoint C σ =>
        ((Complex.normSq (f.val p) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Complex.continuous_normSq.comp
          (complexFibreSmoothScalar_continuous C σ hSmooth f))
    have hi := complexFibreGlobalAreaMeasure_integrable
      C σ hSmooth O P A _ hc
    exact (by simpa only [Complex.ofReal_re] using hi.re.integrableOn)
  have hmono :
      (∫ p in S, (f.val p).re ^ 2 ∂μ) ≤
        ∫ p in S, Complex.normSq (f.val p) ∂μ := by
    apply integral_mono hre hn
    intro p
    rw [Complex.normSq_apply]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hnorm :
      (∫ p in S, Complex.normSq (f.val p) ∂μ) = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
    apply integral_congr_ae
    filter_upwards [hAE] with p hp
    rw [hp, RCLike.inner_apply']
    simpa only [Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.star_def] using
      (Complex.normSq_eq_conj_mul_self (f.val p)).symm
  exact hmono.trans_eq hnorm

/-- The original inner CLOSED chart disk is set-theoretically included
in the prescribed OPEN chart Dirichlet disk whenever b < a. No
boundary-null statement is used in this theorem. -/
theorem complexFibre_closedDisk_image_subset_openDirichletDisk
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b a : ℝ) (hba : b < a) :
    (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
    (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) :=
  Set.image_mono (Metric.closedBall_subset_ball (Real.exp_lt_exp.mpr hba))

/-- The area mass on a genuinely INNER closed chart disk is bounded
by the squared norm of the actual original Dirichlet restriction of
the smooth graph input to the larger OPEN coordinate disk. -/
theorem complexFibreSmoothScalar_innerRealSq_le_diskRestriction_norm_sq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b a : ℝ) (hba : b < a) :
    (∫ p in
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b),
      (f.val p).re ^ 2 ∂μ) ≤
      ‖complexFibreScalarDiskRestriction C σ hSmooth P A j a
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 := by
  let Bsmall := (complexFibreLineFrameChart C σ hSmooth O j).symm ''
    Metric.closedBall (0 : ℂ) (Real.exp b)
  let Bbig := (complexFibreLineFrameChart C σ hSmooth O j).symm ''
    Metric.ball (0 : ℂ) (Real.exp a)
  have hbig : IntegrableOn (fun p : ComplexRationalPoint C σ =>
      (f.val p).re ^ 2) Bbig μ :=
    (complexFibreSmoothScalar_realSq_global_integrable
      C σ hSmooth P A f).integrableOn
  have hsmall :
      (∫ p in Bsmall, (f.val p).re ^ 2 ∂μ) ≤
      ∫ p in Bbig, (f.val p).re ^ 2 ∂μ :=
    setIntegral_mono_set hbig
      (Eventually.of_forall (fun p => sq_nonneg ((f.val p).re)))
      (complexFibre_closedDisk_image_subset_openDirichletDisk
        C σ hSmooth j b a hba).eventuallySubset
  have hr :=
    complexFibreSmoothScalar_realSq_setIntegral_le_restrictedL2
      C σ hSmooth P A f Bbig
  have hs :
      complexFibreScalarDiskRestriction C σ hSmooth P A j a
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
      LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 Bbig
        (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) := by
    change LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 Bbig
      (complexFibreScalarEnergyInput C σ hSmooth P A
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)) = _
    rw [complexFibreScalarEnergyInput_ofSmooth]
  simpa only [Bsmall, Bbig, hs] using hsmall.trans hr

end ArithCoh.Archimedean
end
