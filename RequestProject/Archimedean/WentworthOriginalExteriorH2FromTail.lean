module

public import RequestProject.Archimedean.WentworthSignedHaarH2TailSummation
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreOriginalRealTraceAbsDGraphCore

set_option autoImplicit false

/-!
# Actual ORIGINAL harmonic exterior H² from a signed-Haar off-two-mode tail

This binds the signed Fourier ℓ² summation theorem to the genuine
compact complex-fibre smooth scalar, chart, and ORIGINAL Laplacian.
The geometric input is a true global smooth scalar F whose REAL part
is harmonic exterior to the inner physical disk of log radius r.
No manufactured Poisson operator or unrelated harmonic collar is used.

For r<s<b<c, actual smooth real traces at s,b,c coincide with the
single Cartesian log-pullback produced using the outer chart disk c.
The real harmonic exterior equation implies the original collar PDE,
so the proved three-circle Fourier coefficient estimate applies.

If the *actual original trace at s* has squared Fourier tail ε
off {n,-n}, then the TRUE target circle trace at b belongs to the
H² maximal signed-Haar domain and satisfies the quantitative bound

 || |D|² Tr_b(F) ||²
    <= 2 |n|^4 ||Tr_b(F)||²
       + 2 ((4/(b-s)²)² ε
             + (4/(c-b)²)² ||Tr_c(F)||²).

This is an ACTUAL original geometric smooth-exterior result, not
the final geometric Dirichlet-to-Neumann H¹ graph-core theorem.

Source-only proof candidate; Lean/lake compilation and axiom audit
are not run.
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

local instance originalExteriorH2Topology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The original smooth REAL scalar circle trace, for any enclosing
coordinate disk cutoff, equals the *literal* Cartesian boundary
trace of the SAME scalar at the given smaller physical circle.
The complex canonical unit is not inserted as a boundary weight. -/
theorem complexFibreSmoothRealCircleTrace_eq_outerDiskTrace
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (t c : ℝ) (htc : t ≤ c)
    (hTj : Metric.closedBall (0 : ℂ) (Real.exp t) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j t hTj F =
      roundDiskTrace
        (complexFibreScalarRealDiskField C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth F)
          j c hCj)
        (complexFibreScalarRealDiskField_smooth C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth F)
          j c hCj) t := by
  exact complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
    C σ hSmooth F j t c htc hTj hCj

/-- The original compact-surface global smooth REAL harmonic
exterior has actual H² Fourier trace at b, provided the original
inner Haar tail at s is small. All three circle values and every
Fourier coefficient originate from the SAME original scalar. -/
theorem complexFibreOriginalHarmonicExterior_trace_H2_of_tail
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r s b c : ℝ) (hrs : r < s) (hsb : s < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hHarm : complexFibreSmoothScalarRealPart C σ hSmooth F ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r)
    (n : ℤ) (ε : ℝ) (hε : 0 ≤ ε)
    (hTail :
      let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
      ∀ (B : Finset ℤ), (∀ k ∈ B, k ≠ n ∧ k ≠ -n) →
        (∑ k ∈ B, ‖coeff
          (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j s hSj F) k‖ ^ 2) ≤ ε) :
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
    ∃ hv : complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F ∈ absDDomain,
      ∃ hv2 :
        absD ⟨complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F, hv⟩ ∈ absDDomain,
      ‖absD ⟨absD ⟨complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F, hv⟩, hv2⟩‖ ^ 2 ≤
        2 * frequency n ^ 4 *
          ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F‖ ^ 2 +
        2 * (((4 / (b - s) ^ 2) ^ 2) * ε +
          ((4 / (c - b) ^ 2) ^ 2) *
            ‖complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j c hCj F‖ ^ 2) := by
  dsimp only at hTail ⊢
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  let U := complexFibreSmoothScalarRealPart C σ hSmooth F
  let u := complexFibreScalarRealDiskField C σ hSmooth U j c hCj
  let hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth U j c hCj
  let w := logPullback u
  let hw := contDiff_logPullback hu
  let hp := logPullback_periodic u
  have hReal : ∀ p, (U.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F
  have hHarmS : U ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j s :=
    complexFibreRealHarmonicExteriorSpace_mono
      C σ hSmooth P A j r s hrs.le U hHarm
  have hCollar :
      ∀ p ∈ Set.Icc (s, 0) (c, 2 * Real.pi),
        laplace w p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A U hReal j s c (hsb.trans hbc).le hCj
      ((mem_complexFibreRealHarmonicExteriorSpace
        C σ hSmooth P A j s U).mp hHarmS).2
  have hS :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j s hSj F = boundaryTrace w hw hp s := by
    exact complexFibreSmoothRealCircleTrace_eq_outerDiskTrace
      C σ hSmooth F j s c (hsb.trans hbc).le hSj hCj
  have hB :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F = boundaryTrace w hw hp b := by
    exact complexFibreSmoothRealCircleTrace_eq_outerDiskTrace
      C σ hSmooth F j b c hbc.le hBj hCj
  have hC :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F = boundaryTrace w hw hp c := by
    exact complexFibreSmoothRealCircleTrace_eq_outerDiskTrace
      C σ hSmooth F j c c le_rfl hCj hCj
  let f : absDDomain :=
    ⟨complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F,
      complexFibreOriginalSmoothRealTrace_mem_absDDomain
        C σ hSmooth j b hBj F⟩
  let α : ℝ := 4 / (b - s) ^ 2
  let β : ℝ := 4 / (c - b) ^ 2
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hCoeff (k : ℤ) :
      frequency k ^ 2 * ‖coeff f.val k‖ ≤
        α * ‖coeff
          (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j s hSj F) k‖ +
        β * ‖coeff
          (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j c hCj F) k‖ := by
    change frequency k ^ 2 *
        ‖coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F) k‖ ≤ _
    rw [hB, hS, hC]
    exact harmonicCollar_coeff_threeCircle_second_derivative_all
      w hw hp s b c hsb hbc hCollar k
  have h := absD_second_mem_and_norm_sq_le_of_two_mode_tail
    f
    (complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j s hSj F)
    (complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j c hCj F)
    n α β ε hα hβ hε hCoeff hTail
  obtain ⟨hf2, hBound⟩ := h
  exact ⟨f.property, hf2, hBound⟩

end ArithCoh.Archimedean
end
