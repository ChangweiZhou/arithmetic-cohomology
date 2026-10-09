module

public import RequestProject.Archimedean.ComplexFibrePartitionDbar

/-!
# Reconstruction from the original finite partition coefficients

The actual frame coefficient is zero off the overlap. Consequently every
original smooth coefficient is the finite sum of the transported, partitioned
coefficients, with no supplied identification between section spaces. Applying
the actual derivative of a partition weight gives an explicit finite transport
formula for the zeroth-order term in the accepted Leibniz comparison.

This module prepares the algebraic identity for a subsequent L2 estimate. It
does not assert boundedness or identify completed section-space norms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteCoefficientReconstructionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The transported supported coefficient is the original coefficient times
the same partition weight at the original point, even outside the overlap. -/
theorem complexFibrePartitionCoefficientTest_transport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (j : P.frames)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreLineFrameCoefficient C σ hSmooth L i j.val z *
        complexFibrePartitionCoefficientTest C σ hSmooth L P j f
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z) =
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) •
        f.val i ⟨z, hz, mem_univ _⟩ := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let p := (φ i).symm z
  by_cases hpj : p ∈ (φ j.val).source
  · have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
    have hleft : (φ j.val).symm ((φ j.val) p) = p := (φ j.val).left_inv hpj
    have hzij : z ∈ ((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).symm.trans
        (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j.val)).source :=
      ⟨⟨hz, mem_univ _⟩, hpj, mem_univ _⟩
    have hf := f.property.2 i j.val z hzij
    change f.val i ⟨z, hz, mem_univ _⟩ =
      complexFibreLineFrameCoefficient C σ hSmooth L i j.val z *
        f.val j.val ⟨(φ j.val) p, hzj, mem_univ _⟩ at hf
    change complexFibreLineFrameCoefficient C σ hSmooth L i j.val z *
        complexFibrePartitionCoefficientTest C σ hSmooth L P j f ((φ j.val) p) =
      P.weight j p • f.val i ⟨z, hz, mem_univ _⟩
    rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P j f hzj, hleft, hf]
    simp only [Complex.real_smul]
    ring
  · have hzij : z ∉ ((φ i).symm.trans (φ j.val)).source := fun h => hpj h.2
    have hg := complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L
      i j.val z hzij
    have hw : P.weight j p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hpj (P.support j h))
    change complexFibreLineFrameCoefficient C σ hSmooth L i j.val z * _ =
      P.weight j p • _
    rw [hg, hw, zero_mul, zero_smul]

/-- The exact finite reconstruction uses the original evaluated frame
coefficients, literal chart transitions, and the proved partition sum. -/
theorem complexFibreFiniteCoefficient_reconstruct
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    f.val i ⟨z, hz, mem_univ _⟩ =
      ∑ j : P.frames, complexFibreLineFrameCoefficient C σ hSmooth L i j.val z *
        complexFibrePartitionCoefficientTest C σ hSmooth L P j f
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z) := by
  classical
  calc
    _ = ∑ j : P.frames,
        P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) •
          f.val i ⟨z, hz, mem_univ _⟩ := by
      rw [← Finset.sum_smul, P.sum_one, one_smul]
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      (complexFibrePartitionCoefficientTest_transport C σ hSmooth L P f i j hz).symm)

/-- Exact finite transport formula for the zeroth-order Leibniz error. This
holds on the whole complex plane, including the zero extension at boundaries. -/
theorem complexFibrePartitionDbarErrorTest_reconstruct
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z =
      ∑ j : P.frames,
        chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
          (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
            complexFibrePartitionCoefficientTest C σ hSmooth L P j f
              (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
                (complexFibreLineFrameChart C σ hSmooth L j.val)) z)) := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · change chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
      complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z = _
    rw [(complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).2
      ⟨z, hz, mem_univ _⟩,
      complexFibreFiniteCoefficient_reconstruct C σ hSmooth L P f i.val hz,
      Finset.mul_sum]
  · have hχ : chartDbar _
        (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz
        ((chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)).tsupport_subset h))
    change chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z * _ = _
    simp only [hχ, zero_mul, Finset.sum_const_zero]

end ArithCoh.Archimedean
