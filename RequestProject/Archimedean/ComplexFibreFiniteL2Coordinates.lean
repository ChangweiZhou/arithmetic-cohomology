module

public import RequestProject.Archimedean.ComplexFibrePartitionCoefficientTest

/-!
# Finite L2 coordinates of actual global smooth line sections

The map records the literal partition-weighted original coefficients in the
finite family of chart L2 spaces. Positivity of a partition weight at each
point and the original frame descent law prove injectivity. Local weighted
dbar Rellich gives compactness of bounded localized graph-energy families.
This does not yet identify a global closed Dolbeault operator or its Hodge
cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteL2CoordinatesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibreFiniteL2Coordinates
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ] (P.frames → ChartL2) :=
  LinearMap.pi (fun i => (chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L i.val)).comp
    (complexFibrePartitionCoefficientTestLinear C σ hSmooth L P i))

theorem complexFibrePartition_exists_pos
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (p : ComplexRationalPoint C σ) :
    ∃ i : P.frames, 0 < P.weight i p := by
  classical
  by_contra! h
  have hz : ∀ i, P.weight i p = 0 := fun i => le_antisymm (h i) (P.nonneg i p)
  have ho := P.sum_one p
  simp only [hz, Finset.sum_const_zero] at ho
  exact zero_ne_one ho

theorem complexFibreFiniteL2Coordinates_eq_zero
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (hf : complexFibreFiniteL2Coordinates C σ hSmooth L P f = 0) : f = 0 := by
  apply Subtype.ext
  funext j z
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let p := (φ j).symm z.val
  have hpj : p ∈ (φ j).source := (φ j).map_target z.property.1
  obtain ⟨i, hi⟩ := complexFibrePartition_exists_pos C σ hSmooth L P p
  have hpi : p ∈ (φ i.val).source := P.support i
    (subset_tsupport _ (Function.mem_support.mpr hi.ne'))
  have hzi : (φ i.val) p ∈ (φ i.val).target := (φ i.val).map_source hpi
  have htest : complexFibrePartitionCoefficientTest C σ hSmooth L P i f = 0 := by
    apply chartTestL2_injective
    have heq := congrFun hf i
    change chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) = 0 at heq
    simpa only [← (chartTestL2Linear _).map_zero] using heq
  have he := congrArg (fun t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) =>
    t ((φ i.val) p)) htest
  change complexFibrePartitionCoefficientTest C σ hSmooth L P i f ((φ i.val) p) = (0 : ℂ) at he
  rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i f hzi] at he
  have hleft : (φ i.val).symm ((φ i.val) p) = p := (φ i.val).left_inv hpi
  change P.weight i ((φ i.val).symm ((φ i.val) p)) •
    f.val i.val ⟨(φ i.val) p, hzi, mem_univ _⟩ = 0 at he
  rw [hleft, smul_eq_zero] at he
  have hfi : f.val i.val ⟨(φ i.val) p, hzi, mem_univ _⟩ = 0 :=
    he.resolve_left hi.ne'
  have hzji : z.val ∈
      ((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).symm.trans
        (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i.val)).source :=
    ⟨z.property, hpi, mem_univ _⟩
  change f.val j z = 0
  rw [f.property.2 j i.val z.val hzji]
  change complexFibreLineFrameCoefficient C σ hSmooth L j i.val z.val *
    f.val i.val ⟨(φ i.val) p, hzi, mem_univ _⟩ = 0
  rw [hfi, mul_zero]

/-- The finite L2 coordinates retain every original smooth line section. -/
theorem complexFibreFiniteL2Coordinates_injective
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    Function.Injective (complexFibreFiniteL2Coordinates C σ hSmooth L P) := by
  apply (injective_iff_map_eq_zero _).mpr
  exact complexFibreFiniteL2Coordinates_eq_zero C σ hSmooth L P

set_option maxHeartbeats 800000 in
/-- Compactness in the finite atlas follows from proved chart Rellich. The
energy bounds concern derivatives of the original localized coefficients. -/
theorem complexFibreFiniteL2Coordinates_rellich
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (S : Set (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤))
    (M B : P.frames → ℝ)
    (hnorm : ∀ i f, f ∈ S → chartWeightedNormSq (H.weight i.val)
      (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) ≤ M i)
    (henergy : ∀ i f, f ∈ S → chartWeightedNormSq (H.weight i.val)
      (chartDbar (complexFibreLineFrameTarget C σ hSmooth L i.val)
        (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)) ≤ B i) :
    IsCompact (closure (complexFibreFiniteL2Coordinates C σ hSmooth L P '' S)) := by
  let A := fun i : P.frames => closure
    (chartTestL2 '' (complexFibrePartitionCoefficientTest C σ hSmooth L P i '' S))
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    apply isCompact_closure_chartTestL2_of_weighted
      (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
      (H.smooth i.val).continuousOn (H.positive i.val)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i)
      (complexFibrePartitionCoefficientTest C σ hSmooth L P i '' S) (M := M i) (B := B i)
    · rintro _ ⟨f, hf, rfl⟩
      exact complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P i f
    · rintro _ ⟨f, hf, rfl⟩
      exact hnorm i f hf
    · rintro _ ⟨f, hf, rfl⟩
      exact henergy i f hf
  have hprod := isCompact_pi_infinite hA
  apply hprod.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hprod.isClosed
  rintro _ ⟨f, hf, rfl⟩ i
  exact subset_closure ⟨complexFibrePartitionCoefficientTest C σ hSmooth L P i f,
    ⟨f, hf, rfl⟩, rfl⟩

end ArithCoh.Archimedean
