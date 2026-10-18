module

public import RequestProject.Archimedean.WentworthOriginalGeometricFourierModeClosure
public import RequestProject.Archimedean.WentworthGeometricTwoModeCore

set_option autoImplicit false

/-!
# ORIGINAL compact Riemann-surface geometric DtN H¹ core — source endpoint

The original exterior Dirichlet-to-Neumann operator is a densely
defined REAL operator on the true closed real-valued probability-Haar
circle Hilbert space E. Its actual smooth harmonic-exterior domain is
a proper subset of the maximal signed Fourier |D| domain a priori.

Earlier geometrical sources proved:
  (i) the original smooth DtN graph is closable;
  (ii) Q_geom=Λ_original-|D| extends to a bounded REAL selfadjoint
       operator, uniquely and independently of the auxiliary collar;
  (iii) the minimal closed graph is contained in the maximal graph
       of |D|+Q_geom.

The new quartic Euler harmonic-exterior construction supplies
actual smooth global scalar witnesses with simultaneous true
signed-Haar value and |D|-normal convergence for EACH real
cosine/sine mode. Its tail estimate, weighted-H² summation,
uniform quartic-collar budget and Hilbert H²→H¹ interpolation
produce these limiting modes without postulated Robin solvability.
The exact original smooth-core Q_geom comparison then places
each corrected Fourier mode in the true minimal geometric closure.

By the existing genuine real two-sided Fourier graph-core theorem,
those TWO real mode families suffice to reverse (iii).

The following theorem therefore has NO assumed mode lift or
assumed maximal-domain equivalence:

 Graph(closure Λ_original)
   = { (v, |D|v + Q_geom v) : v ∈ D(|D|)_real }.

Important verification status: this is a SOURCE-ONLY proof chain.
NO Lean/lake compilation or recursive axiom audit was performed.
It is a proposed elimination of the genuine real-H¹ graph gap,
NOT a kernel-verified declaration of completed Wentworth geometry.
The complexified jump determinant, trace-class spectral bridge,
BFK gluing, plumbing anomalies, and final bosonization are still
independent mathematical endpoints.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance originalGeometricCoreClosedTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- No supplied lifting premise: both REAL Fourier-component families
are carried by the actual original smooth compact-surface harmonic
exterior Euler approximants into the minimal geometric DtN graph
closure in the genuine joint Haar-H¹ graph topology. -/
theorem complexFibreActualExteriorTwoModeLiftProperty_of_originalEuler
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b c : ℝ) (hbc : b < c)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorTwoModeLiftProperty
      C σ hSmooth P A j b c hbc hBj hCj := by
  let d : ℝ := b - 1
  have hdb : d < b := by dsimp [d]; linarith
  constructor
  · intro n
    have h :=
      complexFibreActualExterior_realMode_corrected_in_closure
        C σ hSmooth P A j d b c hdb hbc hBj hCj
          Complex.reCLM n
          (fun k hk hkm =>
            realCosine_coeff_eq_zero_off_signed_modes n k hk hkm)
          (modePartH_re_mem_absDDomain n)
          (absD_modePartH_re n)
    simpa only [realCosGraphPair,
      absD_modePartH_re] using h
  · intro n
    have h :=
      complexFibreActualExterior_realMode_corrected_in_closure
        C σ hSmooth P A j d b c hdb hbc hBj hCj
          Complex.imCLM n
          (fun k hk hkm =>
            realSine_coeff_eq_zero_off_signed_modes n k hk hkm)
          (modePartH_im_mem_absDDomain n)
          (absD_modePartH_im n)
    simpa only [realSinGraphPair,
      absD_modePartH_im] using h

/-- SOURCE-LEVEL ENDPOINT: exact domain/graph identification of the
actual minimal closed original compact-surface REAL exterior DtN
with the complete signed-Haar Fourier |D| plus the original
canonically bounded geometric correction.

No hypothesis asserts an original harmonic lift, Robin deficiency
regularity, Fredholm alternative, self-adjointness or graph equality:
the only inputs are the original smooth curve/partition/area/chart
and a genuine two-circle chart annulus. -/
theorem complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_originalH1
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b c : ℝ) (hbc : b < c)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph =
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j b c hbc hBj hCj :=
  complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_of_two_modes
    C σ hSmooth P A j b c hbc hBj hCj
    (complexFibreActualExteriorTwoModeLiftProperty_of_originalEuler
      C σ hSmooth P A j b c hbc hBj hCj)

end ArithCoh.Archimedean
end
