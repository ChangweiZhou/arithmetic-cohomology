module

public import RequestProject.Archimedean.WentworthGeometricTwoModeCore
public import RequestProject.Archimedean.WentworthOriginalExteriorH2FromTail
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealBoundedFourier

set_option autoImplicit false

/-!
# Every ORIGINAL smooth harmonic exterior is a corrected Fourier graph pair

The real compact-surface geometric DtN operator and its Fourier defect
were independently constructed on the exact ORIGINAL smooth exterior
boundary/normal relation. The two-circle Wronskian/Parseval argument
supplied a bounded, REAL-valued correction Q_geom with proven core
agreement; no arbitrary perturbation operator is introduced.

For any original global smooth scalar F whose real part is genuinely
harmonic outside a physical disk of radius r<b, the pair
  (Tr_b F,  |D|Tr_b F + Q_geom(Tr_b F))
lies in the *original smooth real DtN graph*, not only in its
maximal Fourier extension or its closure.

The proof builds the original geometric boundary/normal relation,
restricts both components to the true real-valued Haar Hilbert space,
uses the actual partial-operator graph identification, then uses
the exact bounded Fourier defect reconstruction on that SAME graph
element. It also identifies the previously constructed continuous
graph-correction map on the full complex two-sided Haar pair.

This is the exact bridge required to upgrade the H¹ approximations
of the original harmonic Euler family to GEOMETRIC graph closure.
It is not an abstract regularity premise, nor a declaration of
essential self-adjointness.

Source-only candidate. No Lean/lake compilation or axiom audit.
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

local instance originalSmoothCorrectedGraphTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- ORIGINAL genuine harmonic exterior scalar: its actual
true-Haar Fourier value/derivative pair, passed through the
canonical bounded GEOMETRIC graph correction, already belongs
to the ORIGINAL (nonclosed) real geometric DtN graph. -/
theorem complexFibreActualExteriorCorrectedFourierGraphMap_ofSmoothHarmonic
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r b c : ℝ) (har : a < r) (hrb : r < b) (hbc : b < c)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hHarm : complexFibreSmoothScalarRealPart C σ hSmooth F ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r) :
    let v : HC := complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj F
    let hv : v ∈ absDDomain :=
      complexFibreOriginalSmoothRealTrace_mem_absDDomain
        C σ hSmooth j b hBj F
    complexFibreActualExteriorCorrectedFourierGraphMap
      C σ hSmooth P A j b c hbc hBj hCj (v, absD ⟨v, hv⟩) ∈
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j b hBj).graph := by
  dsimp only
  let v : HC := complexFibreSmoothScalarRealCircleTraceAt
    C σ hSmooth j b hBj F
  let nrm : HC := complexFibreSmoothExteriorScaledNormalAt
    C σ hSmooth j b hBj
      (complexFibreSmoothScalarRealPart C σ hSmooth F)
  let hv : v ∈ absDDomain :=
    complexFibreOriginalSmoothRealTrace_mem_absDDomain
      C σ hSmooth j b hBj F
  have hvE : v ∈ E :=
    complexFibreOriginalSmoothRealTrace_mem_realBoundarySubspace
      C σ hSmooth P A j b hBj F
  have hnE : nrm ∈ E :=
    complexFibreSmoothExteriorScaledNormal_mem_realBoundary
      C σ hSmooth j b hBj
        (complexFibreSmoothScalarRealPart C σ hSmooth F)
  have hpair :
      (v, nrm) ∈ complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj :=
    ⟨a, r, har, hrb, F, hHarm, rfl, rfl⟩
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hgraph :
      ((⟨v, hvE⟩ : E), (⟨nrm, hnE⟩ : E)) ∈ T.graph := by
    rw [complexFibreActualExteriorRealDtNRealOperator_graph]
    exact hpair
  have hDomain : (⟨v, hvE⟩ : E) ∈ T.domain :=
    LinearPMap.mem_domain_of_mem_graph hgraph
  let x : T.domain := ⟨(⟨v, hvE⟩ : E), hDomain⟩
  have hT : T x = (⟨nrm, hnE⟩ : E) :=
    (LinearPMap.image_iff hDomain).mpr hgraph
  have hCore :
      complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j b hBj x =
        (⟨v, hv⟩ : absDDomain) := Subtype.ext rfl
  have hBcore :=
    complexFibreActualExteriorBoundedFourierDefect_ofCore
      C σ hSmooth P A j b c hbc hBj hCj x
  have hReconstruct :=
    complexFibreActualExteriorDtNFourierDefect_reconstruct
      C σ hSmooth P A j b hBj x
  have hNormal : nrm =
      absD ⟨v, hv⟩ +
        complexFibreActualExteriorBoundedFourierDefect
          C σ hSmooth P A j b c hbc hBj hCj (⟨v, hvE⟩ : E) := by
    calc
      nrm = ((T x : E) : HC) :=
        congrArg Subtype.val hT.symm
      _ = absD (complexFibreActualExteriorRealDtNCoreToAbsD
          C σ hSmooth P A j b hBj x) +
          complexFibreActualExteriorDtNFourierDefect
            C σ hSmooth P A j b hBj x := hReconstruct.symm
      _ = absD ⟨v, hv⟩ +
          complexFibreActualExteriorBoundedFourierDefect
            C σ hSmooth P A j b c hbc hBj hCj
              (⟨v, hvE⟩ : E) := by
                rw [hCore, ← hBcore]
  have hAbsReal : absD ⟨v, hv⟩ ∈ E :=
    absD_mem_realBoundarySubspace ⟨v, hv⟩ hvE
  have hNormalE :
      (⟨nrm, hnE⟩ : E) =
        (⟨absD ⟨v, hv⟩, hAbsReal⟩ : E) +
          complexFibreActualExteriorBoundedFourierDefectReal
            C σ hSmooth P A j b c hbc hBj hCj
              (⟨v, hvE⟩ : E) := by
    apply Subtype.ext
    change nrm = absD ⟨v, hv⟩ +
      complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j b c hbc hBj hCj
          (⟨v, hvE⟩ : E)
    exact hNormal
  have hMap :
      complexFibreActualExteriorCorrectedFourierGraphMap
        C σ hSmooth P A j b c hbc hBj hCj
        (v, absD ⟨v, hv⟩) =
      ((⟨v, hvE⟩ : E),
        (⟨absD ⟨v, hv⟩, hAbsReal⟩ : E) +
          complexFibreActualExteriorBoundedFourierDefectReal
            C σ hSmooth P A j b c hbc hBj hCj
              (⟨v, hvE⟩ : E)) := by
    rw [complexFibreActualExteriorCorrectedFourierGraphMap_apply,
      wentworthRealHaarProjectionToE_fixed v hvE,
      wentworthRealHaarProjectionToE_fixed
        (absD ⟨v, hv⟩) hAbsReal]
  rw [hMap, ← hNormalE]
  exact hgraph

end ArithCoh.Archimedean
end
