module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorGreenBulk
public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals

set_option autoImplicit false

/-!
# Genuine MIXED global-to-compact chart Green localization

The previous original compact Green localization identified only the
diagonal pairing f=f. Symmetry of the actual punctured-surface
Dirichlet-to-Neumann operator requires independent f,g. This file
derives the mixed statement from the existing ORIGINAL global
Dolbeault Green identity, actual compact-chart change of variables,
and explicit scalar Laplacian chart formula.

No mixed Green identity or exterior trace symmetry is supplied as an
input. The outside-disk harmonicity condition concerns the SECOND
original smooth field g only, as appropriate for the first Green
identity. The original geometric factor -1/4 is preserved.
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
local instance mixedCompactGreenTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance mixedCompactGreenMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance mixedCompactGreenBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

include P A in
/-- The mixed ORIGINAL compact Green localization. Only the
original Laplacian of g must vanish outside the actual inverse-chart
compact set; the test f is an arbitrary original global smooth scalar.
The result is the literal mixed scalar integral and not a diagonal
quadratic polarization. -/
theorem complexFibreSmoothScalar_green_compact_mixed
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm '' B →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A g).val p = 0) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)
      (complexFibreGlobalScalarDbar C σ hSmooth g) =
      -(1 / 4 : ℂ) * ∫ z in B,
        star (complexFibreScalarInChart C σ hSmooth f.val j.center z) *
          localEuclideanLaplacian
            (complexFibreScalarInChart C σ hSmooth g.val j.center) z := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let S := φ.symm '' B
  let Lg := complexFibreSmoothScalarLaplacian C σ hSmooth A g
  let F := fun p => star (f.val p) * Lg.val p
  have hF : Continuous F :=
    (complexFibreSmoothScalar_continuous C σ hSmooth f).star.mul
      (complexFibreSmoothScalar_continuous C σ hSmooth Lg)
  rw [← complexFibreSmoothScalarLaplacian_green_integral
    C σ hSmooth P A f g]
  change (∫ p, F p ∂complexFibreGlobalAreaMeasure
    C σ hSmooth O P A) = _
  calc
    _ = ∫ p in S, F p ∂complexFibreGlobalAreaMeasure
          C σ hSmooth O P A := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      change star (f.val p) * Lg.val p = 0
      rw [hzero p hp, mul_zero]
    _ = ∫ z in B, (A.weight j z : ℂ) * F (φ.symm z) :=
      complexFibreGlobalAreaMeasure_compact_chart_integral
        C σ hSmooth O P A F hF j B hB hBj
    _ = ∫ z in B, -(1 / 4 : ℂ) *
          (star (complexFibreScalarInChart
             C σ hSmooth f.val j.center z) *
             localEuclideanLaplacian
               (complexFibreScalarInChart
                 C σ hSmooth g.val j.center) z) := by
      apply setIntegral_congr_fun hB.isClosed.measurableSet
      intro z hz
      have hL := complexFibreSmoothScalarLaplacian_in_chart
        C σ hSmooth A g j z (hBj hz)
      change Lg.val (φ.symm z) = _ at hL
      change (A.weight j z : ℂ) *
          (star (f.val (φ.symm z)) * Lg.val (φ.symm z)) = _
      rw [hL]
      change (A.weight j z : ℂ) *
        (star (complexFibreScalarInChart C σ hSmooth f.val j.center z) * _) = _
      have hA : (A.weight j z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (A.positive j z (hBj hz)).ne'
      field_simp [hA]
      <;> ring
    _ = _ := integral_const_mul _ _

include P A in
/-- The REAL PARTS of the two original mixed global Green
pairings agree. This is the Hermitian symmetry of the independently
constructed original smooth form-completion inner product, NOT a
postulated geometric normal symmetry or a polarization of the
positive quadratic form. -/
theorem complexFibreSmoothScalar_green_mixed_real_symm
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (complexFibreIntegratedScalarFormPairing C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)
      (complexFibreGlobalScalarDbar C σ hSmooth g)).re =
    (complexFibreIntegratedScalarFormPairing C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth g)
      (complexFibreGlobalScalarDbar C σ hSmooth f)).re := by
  rw [← complexFibreSmoothScalarFormToL2_inner,
    ← complexFibreSmoothScalarFormToL2_inner]
  have h := inner_conj_symm (𝕜 := ℂ)
    (complexFibreSmoothScalarFormToL2 C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f))
    (complexFibreSmoothScalarFormToL2 C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth g))
  have hre := congrArg Complex.re h
  simpa only [Complex.star_def, Complex.conj_re] using hre.symm

end ArithCoh.Archimedean
end
