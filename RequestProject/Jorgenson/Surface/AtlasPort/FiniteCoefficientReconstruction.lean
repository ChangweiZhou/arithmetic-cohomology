module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionDbar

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

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The transported supported coefficient is the original coefficient times
the same partition weight at the original point, even outside the overlap. -/
theorem complexFibrePartitionCoefficientTest_transport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (j : P.frames)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreLineFrameCoefficient 𝔛 i j.val z *
        complexFibrePartitionCoefficientTest 𝔛 P j f
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) z) =
      P.weight j ((complexFibreLineFrameChart 𝔛 i).symm z) •
        f.val i ⟨z, hz, mem_univ _⟩ := by
  classical
  let φ := complexFibreLineFrameChart 𝔛
  let p := (φ i).symm z
  by_cases hpj : p ∈ (φ j.val).source
  · have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
    have hleft : (φ j.val).symm ((φ j.val) p) = p := (φ j.val).left_inv hpj
    have hzij : z ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
        (complexFibreOpenLineFrameChart 𝔛 ⊤ j.val)).source :=
      ⟨⟨hz, mem_univ _⟩, hpj, mem_univ _⟩
    have hf := f.property.2 i j.val z hzij
    change f.val i ⟨z, hz, mem_univ _⟩ =
      complexFibreLineFrameCoefficient 𝔛 i j.val z *
        f.val j.val ⟨(φ j.val) p, hzj, mem_univ _⟩ at hf
    change complexFibreLineFrameCoefficient 𝔛 i j.val z *
        complexFibrePartitionCoefficientTest 𝔛 P j f ((φ j.val) p) =
      P.weight j p • f.val i ⟨z, hz, mem_univ _⟩
    rw [complexFibrePartitionCoefficientTest_apply 𝔛 P j f hzj, hleft, hf]
    simp only [Complex.real_smul]
    ring
  · have hzij : z ∉ ((φ i).symm.trans (φ j.val)).source := fun h => hpj h.2
    have hg := complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛
      i j.val z hzij
    have hw : P.weight j p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hpj (P.support j h))
    change complexFibreLineFrameCoefficient 𝔛 i j.val z * _ =
      P.weight j p • _
    rw [hg, hw, zero_mul, zero_smul]

/-- The exact finite reconstruction uses the original evaluated frame
coefficients, literal chart transitions, and the proved partition sum. -/
theorem complexFibreFiniteCoefficient_reconstruct
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    f.val i ⟨z, hz, mem_univ _⟩ =
      ∑ j : P.frames, complexFibreLineFrameCoefficient 𝔛 i j.val z *
        complexFibrePartitionCoefficientTest 𝔛 P j f
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) z) := by
  classical
  calc
    _ = ∑ j : P.frames,
        P.weight j ((complexFibreLineFrameChart 𝔛 i).symm z) •
          f.val i ⟨z, hz, mem_univ _⟩ := by
      rw [← Finset.sum_smul, P.sum_one, one_smul]
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      (complexFibrePartitionCoefficientTest_transport 𝔛 P f i j hz).symm)

/-- Exact finite transport formula for the zeroth-order Leibniz error. This
holds on the whole complex plane, including the zero extension at boundaries. -/
theorem complexFibrePartitionDbarErrorTest_reconstruct
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (z : ℂ) :
    complexFibrePartitionDbarErrorTest 𝔛 P i f z =
      ∑ j : P.frames,
        chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
          (complexFibreLineFrameCoefficient 𝔛 i.val j.val z *
            complexFibrePartitionCoefficientTest 𝔛 P j f
              (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
                (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · change chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
      complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val z = _
    rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i.val).2
      ⟨z, hz, mem_univ _⟩,
      complexFibreFiniteCoefficient_reconstruct 𝔛 P f i.val hz,
      Finset.mul_sum]
  · have hχ : chartDbar _
        (complexFibrePartitionComplexWeightTest 𝔛 P i) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz
        ((chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i)).tsupport_subset h))
    change chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z * _ = _
    simp only [hχ, zero_mul, Finset.sum_const_zero]

end ArithCoh.Archimedean.AtlasPort