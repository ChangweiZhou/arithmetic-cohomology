module

public import RequestProject.Archimedean.ComplexFibreMixedRealDiskGreen

set_option autoImplicit false

/-!
# Symmetry of the ORIGINAL mixed real disk Laplacian bulk integrals

For two independently given ORIGINAL global real smooth scalars whose
genuine original Laplacians vanish outside one original closed
coordinate disk, their real Cartesian disk mixed Laplacian integrals
are equal.

This follows from the previous TRUE mixed compact localization and
Hermitian symmetry of the original global Dolbeault-form Hilbert
pairing. It is not obtained by polarizing only the diagonal
positive energy, which would not by itself imply boundary
operator symmetry.

The exact original -1/4 scalar Wirtinger normalization cancels on
the two sides, with no assumed normal-trace symmetry.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance mixedRealDiskSymmTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Original geometric Cartesian mixed disk Laplacian symmetry:
the disk flux of f against Δg equals that of g against Δf
provided BOTH actual original global scalars are harmonic on
the actual compact exterior. No boundary-value uniqueness or
abstract selfadjoint Dirichlet-to-Neumann operator is assumed. -/
theorem complexFibreSmoothScalar_realMixedDiskLaplace_symm
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hg : ∀ p, (g.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hfExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian
        C σ hSmooth A f).val p = 0)
    (hgExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian
        C σ hSmooth A g).val p = 0) :
    (∫ q in roundDisk b,
      complexFibreScalarRealDiskField C σ hSmooth f j b hBj q *
        laplace (complexFibreScalarRealDiskField
          C σ hSmooth g j b hBj) q) =
    (∫ q in roundDisk b,
      complexFibreScalarRealDiskField C σ hSmooth g j b hBj q *
        laplace (complexFibreScalarRealDiskField
          C σ hSmooth f j b hBj) q) := by
  let I : ℝ := ∫ q in roundDisk b,
    complexFibreScalarRealDiskField C σ hSmooth f j b hBj q *
      laplace (complexFibreScalarRealDiskField
        C σ hSmooth g j b hBj) q
  let J : ℝ := ∫ q in roundDisk b,
    complexFibreScalarRealDiskField C σ hSmooth g j b hBj q *
      laplace (complexFibreScalarRealDiskField
        C σ hSmooth f j b hBj) q
  let Efg : ℂ := complexFibreIntegratedScalarFormPairing C σ hSmooth P
    (complexFibreGlobalScalarDbar C σ hSmooth f)
    (complexFibreGlobalScalarDbar C σ hSmooth g)
  let Egf : ℂ := complexFibreIntegratedScalarFormPairing C σ hSmooth P
    (complexFibreGlobalScalarDbar C σ hSmooth g)
    (complexFibreGlobalScalarDbar C σ hSmooth f)
  have hfg : Efg = -(1 / 4 : ℂ) * (I : ℂ) := by
    exact complexFibreSmoothScalar_green_mixed_roundDisk
      C σ hSmooth P A f g hf hg j b hBj hgExt
  have hgf : Egf = -(1 / 4 : ℂ) * (J : ℂ) := by
    exact complexFibreSmoothScalar_green_mixed_roundDisk
      C σ hSmooth P A g f hg hf j b hBj hfExt
  have hs : Efg.re = Egf.re :=
    complexFibreSmoothScalar_green_mixed_real_symm
      C σ hSmooth P f g
  have hfactor : (-(1 / 4 : ℂ)) =
      ((-(1 / 4 : ℝ)) : ℂ) := by norm_num
  have hi : Efg.re = -(1 / 4 : ℝ) * I := by
    rw [hfg, hfactor, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hj : Egf.re = -(1 / 4 : ℝ) * J := by
    rw [hgf, hfactor, ← Complex.ofReal_mul, Complex.ofReal_re]
  change I = J
  linarith

end ArithCoh.Archimedean
end
