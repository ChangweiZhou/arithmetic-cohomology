module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNMaxFourierExtension
public import RequestProject.Archimedean.WentworthForwardRealGraphCore

set_option autoImplicit false

/-!
# Wentworth geometric H¹ domain: finite Fourier lifting reduction

This module isolates the exact geometric H¹ core obligation after the
ORIGINAL bounded Fourier correction has been constructed.

For any real signed Fourier graph pair (v, |D|v), the corresponding
maximal geometric graph pair is (v, |D|v + Q_geom v).  This is a genuine
member of the closed maximal Fourier-plus-geometric graph.  It is NOT
claimed to belong to the closure of original harmonic exterior normals.
The latter is the indispensable PDE lifting/core theorem.

No Lean compiler or kernel audit has been executed for this source.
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

local instance geometricFourierCoreReductionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- For each original real boundary Fourier H¹ datum v, the
maximal comparison graph has an explicitly given normal consisting
of the genuine |D| derivative and the uniquely bounded geometric
correction Q_geom. The output is *real-valued*. -/
theorem complexFibreActualExteriorMaxFourierGraph_contains_absD_pair
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : absDDomain) (hv : v.val ∈ E) :
    (⟨v.val, hv⟩ : E,
      ⟨absD v,
        absD_mem_realBoundarySubspace v hv⟩ +
        complexFibreActualExteriorBoundedFourierDefectReal
          C σ hSmooth P A j a b hab hAj hBj ⟨v.val, hv⟩) ∈
      complexFibreActualExteriorDtNMaxFourierGraph
        C σ hSmooth P A j a b hab hAj hBj := by
  rw [complexFibreActualExteriorDtNMaxFourierGraph_mem_iff]
  change (v.val,
    ((absD v : HC) +
      complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj (⟨v.val, hv⟩ : E)) -
      complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj (⟨v.val, hv⟩ : E))
      ∈ absDGraph
  rw [add_sub_cancel_right]
  exact (absDGraph_iff _).mpr ⟨v, rfl⟩

/-- The concrete missing geometric theorem can be narrowed to the
actual corrected normal of *each* real signed Fourier generator.

No such lifting hypothesis is silently asserted here. -/
def complexFibreActualExteriorFourierLiftProperty
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) : Prop :=
  ∀ (v : absDDomain) (hv : v.val ∈ E),
    (⟨v.val, hv⟩ : E,
      ⟨absD v, absD_mem_realBoundarySubspace v hv⟩ +
        complexFibreActualExteriorBoundedFourierDefectReal
          C σ hSmooth P A j a b hab hAj hBj ⟨v.val, hv⟩) ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).closure.graph

/-- Exact graph equality follows if the genuine corrected H¹
Fourier-lifting property is established. Unlike an assumed
equivalence, the forward direction is already proved geometrically
by the closed-graph Wronskian/Parseval comparison. -/
theorem complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_of_lifts
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hLift : complexFibreActualExteriorFourierLiftProperty
      C σ hSmooth P A j a b hab hAj hBj) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.graph =
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj := by
  apply complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_of_reverse
    C σ hSmooth P A j a b hab hAj hBj
  intro p hp
  have hFour :=
    (complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj p).mp hp
  obtain ⟨v, hv⟩ := (absDGraph_iff _).mp hFour
  have hValue : (p.1 : HC) = v.val :=
    congrArg Prod.fst hv
  have hNormal :
      (p.2 : HC) -
        complexFibreActualExteriorBoundedFourierDefect
          C σ hSmooth P A j a b hab hAj hBj p.1 = absD v :=
    congrArg Prod.snd hv
  have hReal : v.val ∈ E := by
    rw [← hValue]
    exact p.1.property
  have hPair := hLift v hReal
  have hFirst : (⟨v.val, hReal⟩ : E) = p.1 :=
    Subtype.ext hValue.symm
  have hSecond :
      (⟨absD v, absD_mem_realBoundarySubspace v hReal⟩ : E) +
        complexFibreActualExteriorBoundedFourierDefectReal
          C σ hSmooth P A j a b hab hAj hBj ⟨v.val, hReal⟩ = p.2 := by
    apply Subtype.ext
    change absD v +
      complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj
          (⟨v.val, hReal⟩ : E) = (p.2 : HC)
    rw [hFirst]
    exact (sub_eq_iff_eq_add).mp hNormal |>.symm
  simpa only [hFirst, hSecond] using hPair

end ArithCoh.Archimedean
end
