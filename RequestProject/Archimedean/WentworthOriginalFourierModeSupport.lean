module

public import RequestProject.Archimedean.WentworthDirichletFourierInnerConstraint
public import RequestProject.Archimedean.WentworthCircleAbsDRealModes
public import RequestProject.Archimedean.WentworthRealFourierHaarTests

set_option autoImplicit false

/-!
# Finite Fourier support of the ACTUAL original Dirichlet minimizers

Each real cosine/sine boundary mode has only the two genuine signed
Haar Fourier frequencies +n and -n.  The original global
coordinate-datum construction and the genuine disk-constrained
Euler minimizer were already connected by an EXACT completed
inner trace identity.

This module proves that the ACTUAL Euler minimizer inherits finite
Fourier support at the original disk boundary. Thus on a harmonic
collar outside that boundary, all other signed modes have zero inner
Dirichlet data, exactly as needed by the original two-circle
sinh/exponential damping theorem.

The remaining nontrivial geometric step is to transport this
completed inner trace to the harmonic smooth exterior germ at a
with uniform trace bounds on a fixed outer circle. No H¹ core
equality or full bosonization is asserted.

Source-only development; no Lean compilation or kernel audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open ArithCoh.Archimedean.WentworthCollar

/-- The original Haar cosine-type real Fourier mode is supported
only at the signed frequencies n and -n, including the zero
frequency without spurious modes. -/
theorem realCosine_coeff_eq_zero_off_signed_modes
    (n k : ℤ) (hkn : k ≠ n) (hkm : k ≠ -n) :
    coeff (modePartH Complex.reCLM n) k = 0 := by
  rw [modePartH_re_eq_half_modes, coeff_smul, coeff_add]
  simp only [coeff_mode, if_neg (Ne.symm hkn), if_neg (Ne.symm hkm),
    add_zero, mul_zero]

/-- The original Haar sine-type real Fourier mode likewise has
no other signed coefficient. -/
theorem realSine_coeff_eq_zero_off_signed_modes
    (n k : ℤ) (hkn : k ≠ n) (hkm : k ≠ -n) :
    coeff (modePartH Complex.imCLM n) k = 0 := by
  rw [modePartH_im_eq_signed_modes, coeff_smul, coeff_sub_genuine]
  simp only [coeff_mode, if_neg (Ne.symm hkn), if_neg (Ne.symm hkm),
    sub_zero, mul_zero]

end ArithCoh.Archimedean.WentworthCircle

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance fourierMinimizerSupportTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance fourierMinimizerSupportNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The physical inner trace of a constructed Euler minimizer has
NO high Fourier modes beyond the prescribed signed pair {n,-n}.
The support proof is purely the explicit original boundary datum
identity and the genuine two-sided Hilbert coefficient calculation;
it is NOT an abstract boundary solvability premise. -/
theorem exists_complexFibreDirichletFourierMinimizer_inner_mode_support
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (hSupport : ∀ k : ℤ, k ≠ n → k ≠ -n →
       coeff (modePartH L n) k = 0) :
    let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hab.le)).trans hBj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj L n
    ∃ g : G,
      g - complexFibreScalarEnergyGraphOfSmooth
        C σ hSmooth P A f ∈
        complexFibreScalarDirichletVariations
          C σ hSmooth P A j a ∧
      (∀ w : complexFibreScalarDirichletVariations
          C σ hSmooth P A j a,
        inner ℂ
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g)
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H (w : G)) = 0) ∧
      (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j a hAj g =
        (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n) ∧
      ∀ k : ℤ, k ≠ n → k ≠ -n →
        coeff (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g) k = 0 := by
  dsimp only
  let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hab.le)).trans hBj
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  obtain ⟨g, hg, hEuler, hTrace⟩ :=
    exists_complexFibreDirichletFourierMinimizer_innerRealTrace
      C σ hSmooth P A j a b hab hBj L n
  refine ⟨g, hg, hEuler, hTrace, ?_⟩
  intro k hkn hkm
  rw [hTrace]
  change coeff (((Real.exp (a - b) ^ n.natAbs : ℝ) : ℂ) •
    modePartH L n) k = 0
  rw [coeff_smul, hSupport k hkn hkm]
  simp

/-- In particular, both genuine original global cosine and sine
prescriptions give original compact-curve Dirichlet minimizers
with the expected exactly two-signed-frequency inner trace. -/
theorem exists_complexFibreDirichletCosMinimizer_inner_mode_support
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hab.le)).trans hBj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj Complex.reCLM n
    ∃ g : G,
      g - complexFibreScalarEnergyGraphOfSmooth
        C σ hSmooth P A f ∈
        complexFibreScalarDirichletVariations
          C σ hSmooth P A j a ∧
      (∀ w : complexFibreScalarDirichletVariations
          C σ hSmooth P A j a,
        inner ℂ
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g)
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H (w : G)) = 0) ∧
      (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j a hAj g =
        (Real.exp (a - b) ^ n.natAbs : ℝ) •
          modePartH Complex.reCLM n) ∧
      ∀ k : ℤ, k ≠ n → k ≠ -n →
        coeff (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g) k = 0 := by
  exact exists_complexFibreDirichletFourierMinimizer_inner_mode_support
    C σ hSmooth P A j a b hab hBj Complex.reCLM n
    (fun k hk hm => realCosine_coeff_eq_zero_off_signed_modes n k hk hm)

/-- The same original geometric construction handles sine boundary
data independently, rather than pretending real sine traces are
complex multiples of real cosine traces. -/
theorem exists_complexFibreDirichletSinMinimizer_inner_mode_support
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hab.le)).trans hBj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj Complex.imCLM n
    ∃ g : G,
      g - complexFibreScalarEnergyGraphOfSmooth
        C σ hSmooth P A f ∈
        complexFibreScalarDirichletVariations
          C σ hSmooth P A j a ∧
      (∀ w : complexFibreScalarDirichletVariations
          C σ hSmooth P A j a,
        inner ℂ
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g)
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H (w : G)) = 0) ∧
      (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j a hAj g =
        (Real.exp (a - b) ^ n.natAbs : ℝ) •
          modePartH Complex.imCLM n) ∧
      ∀ k : ℤ, k ≠ n → k ≠ -n →
        coeff (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g) k = 0 := by
  exact exists_complexFibreDirichletFourierMinimizer_inner_mode_support
    C σ hSmooth P A j a b hab hBj Complex.imCLM n
    (fun k hk hm => realSine_coeff_eq_zero_off_signed_modes n k hk hm)

end ArithCoh.Archimedean
end
