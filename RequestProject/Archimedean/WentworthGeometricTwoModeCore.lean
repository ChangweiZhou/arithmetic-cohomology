module

public import RequestProject.Archimedean.WentworthTwoGeneratorGraphCore
public import RequestProject.Archimedean.WentworthGeometricFourierCoreReduction
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

set_option autoImplicit false

/-!
# ORIGINAL geometric Wentworth H¹ core: two exact modes per frequency

The geometric Q below is the previously constructed, uniquely
bounded, real-valued compact-exterior Fourier correction, not an
arbitrary supplied bounded perturbation.  We construct the explicit
continuous real-linear correction of the FULL two-sided Fourier
value/|D| graph and prove that *just* its actual cosine and sine
graph pairs, if obtained as original harmonic-exterior graph limits,
give complete geometric operator-domain equality.

This strictly weakens the old prerequisite that all H¹ values already
possess geometric lifts. The two per-frequency harmonic lifts remain
the concrete unsolved geometric/PDE leaf, not a theorem of this file.

Source-only candidate; no Lean/lake compilation or kernel audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricTwoModeCoreTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Restrict the literal pointwise real-part projection of Haar-L²
to its own proved closed real-valued range. -/
def wentworthRealHaarProjectionToE : HC →L[ℝ] E :=
  realPartH.codRestrict E (fun x => ⟨x, rfl⟩)

/-- All real-valued Haar L² classes are fixed by that restriction. -/
theorem wentworthRealHaarProjectionToE_fixed
    (v : HC) (hv : v ∈ E) :
    wentworthRealHaarProjectionToE v = (⟨v, hv⟩ : E) := by
  apply Subtype.ext
  exact (mem_realBoundarySubspace_iff v).mp hv

/-- Continuous real-linear graph transform
      (v,w) ↦ (Re v, Re w + Q_geom(Re v))
on the COMPLETE complex Haar H×H; the range is the true real Haar
product E×E.  The operator Q_geom is the actual compact-surface
exterior DtN minus the Fourier |D|, extended by the original
two-circle Wronskian/Parseval estimate. -/
def complexFibreActualExteriorCorrectedFourierGraphMap
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (HC × HC) →L[ℝ] (E × E) :=
  let R := wentworthRealHaarProjectionToE
  let fstR : (HC × HC) →L[ℝ] E :=
    R.comp (ContinuousLinearMap.fst ℝ HC HC)
  let sndR : (HC × HC) →L[ℝ] E :=
    R.comp (ContinuousLinearMap.snd ℝ HC HC)
  let B := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  fstR.prod (sndR + B.comp fstR)

/-- The transform has exactly the original corrected geometric
Fourier normal, with no operator-domain assumption. -/
theorem complexFibreActualExteriorCorrectedFourierGraphMap_apply
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : HC × HC) :
    complexFibreActualExteriorCorrectedFourierGraphMap
      C σ hSmooth P A j a b hab hAj hBj p =
    (wentworthRealHaarProjectionToE p.1,
     wentworthRealHaarProjectionToE p.2 +
       complexFibreActualExteriorBoundedFourierDefectReal
         C σ hSmooth P A j a b hab hAj hBj
           (wentworthRealHaarProjectionToE p.1)) := rfl

/-- The remaining *actual original-geometry* obligation is two
families indexed by signed integer frequencies. Each corrected
cosine/sine pair must be a limit, in the JOINT value/normal graph
topology, of the original smooth harmonic-exterior pairs.

This is not postulated as an unconditional theorem. -/
def complexFibreActualExteriorTwoModeLiftProperty
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) : Prop :=
  (∀ n : ℤ,
     complexFibreActualExteriorCorrectedFourierGraphMap
       C σ hSmooth P A j a b hab hAj hBj (realCosGraphPair n) ∈
       (complexFibreActualExteriorRealDtNRealOperator
         C σ hSmooth P A j a hAj).closure.graph) ∧
  (∀ n : ℤ,
     complexFibreActualExteriorCorrectedFourierGraphMap
       C σ hSmooth P A j a b hab hAj hBj (realSinGraphPair n) ∈
       (complexFibreActualExteriorRealDtNRealOperator
         C σ hSmooth P A j a hAj).closure.graph)

/-- Mathematical upgrade: only the two true real geometric
boundary-mode lift families imply the FULL original geometric H¹
operator-domain theorem. This does NOT use bare L² density.

Proof: the corrected graph map is a continuous real-linear map,
the true signed Haar Fourier graph is jointly H×H-dense in finite
real projected mode pairs, and the original geometric minimal
closed graph is a closed REAL submodule. -/
theorem complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_of_two_modes
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hModes : complexFibreActualExteriorTwoModeLiftProperty
      C σ hSmooth P A j a b hab hAj hBj) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.graph =
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let B := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  let Φ := complexFibreActualExteriorCorrectedFourierGraphMap
    C σ hSmooth P A j a b hab hAj hBj
  have hLift : complexFibreActualExteriorFourierLiftProperty
      C σ hSmooth P A j a b hab hAj hBj := by
    intro v hv
    have hAll : Φ (v.val, absD v) ∈ T.closure.graph :=
      two_mode_lifts_imply_full_real_absD_graph
        T.closure.graph
        (complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
          C σ hSmooth P A j a hAj)
        Φ hModes.1 hModes.2 v hv
    have hvAbs : absD v ∈ E := absD_mem_realBoundarySubspace v hv
    have hValue : wentworthRealHaarProjectionToE v.val =
        (⟨v.val, hv⟩ : E) :=
      wentworthRealHaarProjectionToE_fixed v.val hv
    have hNormal : wentworthRealHaarProjectionToE (absD v) =
        (⟨absD v, hvAbs⟩ : E) :=
      wentworthRealHaarProjectionToE_fixed (absD v) hvAbs
    change
      (wentworthRealHaarProjectionToE v.val,
       wentworthRealHaarProjectionToE (absD v) +
         B (wentworthRealHaarProjectionToE v.val)) ∈
      T.closure.graph at hAll
    rw [hValue, hNormal] at hAll
    exact hAll
  exact complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_of_lifts
    C σ hSmooth P A j a b hab hAj hBj hLift

end ArithCoh.Archimedean
end
