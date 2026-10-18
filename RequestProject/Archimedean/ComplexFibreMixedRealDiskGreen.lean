module

public import RequestProject.Archimedean.ComplexFibreMixedCompactGreen
public import RequestProject.Archimedean.WentworthBilinearDiskTrace

set_option autoImplicit false

/-!
# Genuine mixed original scalar disk bulk integral in Cartesian coordinates

The former Cartesian chart bridge only handled u Δu. Here the
two factors are the actual original globally smooth REAL scalars
f and g independently. The original compact coordinate extensions
are constructed separately; the first factor is compared by the
original extension germ, and the second factor's Laplacian is
compared by the original Hessian/real-coordinate theorem.

This retains the actual complex-plane/Euclidean-plane Lebesgue
change of variables and does not supply any mixed-bulk equality as
an extra compatibility hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance mixedDiskBulkTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The ORIGINAL mixed compact scalar integral is the genuine
Cartesian disk integral of u_f * Δu_g, where the two real disk
fields are constructed separately from the original globally
smooth scalars f and g and the SAME original disk chart. -/
theorem complexFibreScalarRealDisk_mixed_bulk_integral
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hg : ∀ p, (g.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
      star (complexFibreScalarInChart
        C σ hSmooth f.val j.center z) *
        localEuclideanLaplacian
          (complexFibreScalarInChart
            C σ hSmooth g.val j.center) z) =
      ((∫ q in roundDisk b,
          complexFibreScalarRealDiskField
            C σ hSmooth f j b hBj q *
          laplace (complexFibreScalarRealDiskField
            C σ hSmooth g j b hBj) q : ℝ) : ℂ) := by
  rw [integral_complex_closedDisk, ← integral_complex_ofReal]
  apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
  intro q hq
  have hqB : complexCoordinate q ∈
      Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [roundDisk_eq_complex_preimage,
      mem_preimage] using hq
  have hfval :=
    ((complexFibreScalarRealChartExtension_germ
      C σ hSmooth f hf j
      (Metric.closedBall 0 (Real.exp b))
      (isCompact_closedBall _ _) hBj).filter_mono
      (nhds_le_nhdsSet hqB)).eq_of_nhds
  have hgLap :=
    complexFibreScalarRealChartExtension_laplacian
      C σ hSmooth g hg j
      (Metric.closedBall 0 (Real.exp b))
      (isCompact_closedBall _ _) hBj q hqB
  dsimp only
  rw [← hfval, hgLap]
  simp only [complexFibreScalarRealDiskField, Function.comp_apply,
    Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]

/-- The genuine ORIGINAL mixed local Green pairing is the Cartesian
mixed Laplacian bulk integral, multiplied by the correct -1/4
positive-Laplacian normalization. This binds the ACTUAL global
Dolbeault Green operator to the ACTUAL bilinear Cartesian disk Green
identity needed for geometric DtN symmetry. -/
theorem complexFibreSmoothScalar_green_mixed_roundDisk
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hg : ∀ p, (g.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hgExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian
        C σ hSmooth A g).val p = 0) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)
      (complexFibreGlobalScalarDbar C σ hSmooth g) =
        -(1 / 4 : ℂ) *
        ((∫ q in roundDisk b,
          complexFibreScalarRealDiskField
            C σ hSmooth f j b hBj q *
          laplace (complexFibreScalarRealDiskField
            C σ hSmooth g j b hBj) q : ℝ) : ℂ) := by
  rw [complexFibreSmoothScalar_green_compact_mixed
    C σ hSmooth P A f g j
      (Metric.closedBall (0 : ℂ) (Real.exp b))
      (isCompact_closedBall _ _) hBj hgExt]
  rw [complexFibreScalarRealDisk_mixed_bulk_integral
    C σ hSmooth f g hf hg j b hBj]

end ArithCoh.Archimedean
end
