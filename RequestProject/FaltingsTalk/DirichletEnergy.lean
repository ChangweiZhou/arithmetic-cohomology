import RequestProject.FaltingsTalk.PoissonExistence

/-! # Faltings talk §2, M3(b): the Dirichlet energy `∫ φ ∂∂̄φ/(πi)`

For a real smooth `φ`, `E(φ) = Re ∫ φ · LF_A φ dμ_A = (2/π) ‖∂̄φ‖²`. This does not depend on `A`
(`densityRatio_laplacian_pairing`). It is `≥ 0` (`dirichletEnergy_nonneg`) and vanishes iff `φ`
is constant (`dirichletEnergy_eq_zero_iff`; preconnected fibre).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance dirichletTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The Dirichlet energy `Re ∫ φ · LF_A φ dμ_A`. -/
def dirichletEnergy (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) : ℝ :=
  (∫ p, φ.val p * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A φ).val p
    ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A).re

theorem dirichletEnergy_eq (φ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hφ : ∀ p, (φ.val p).im = 0) :
    dirichletEnergy C σ hSmooth P A φ =
      2 / Real.pi * ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth φ)‖ ^ 2 := by
  have hs : ∀ p, star (φ.val p) = φ.val p := fun p => Complex.conj_eq_iff_im.mpr (hφ p)
  have h := complexFibreSmoothScalarFaltingsLaplacian_energy_integral C σ hSmooth P A φ
  simp only [hs] at h
  unfold dirichletEnergy
  rw [h, complexFibreSmoothScalarDbar_norm_sq]
  have : (2 / (Real.pi : ℂ)) = ((2 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem dirichletEnergy_nonneg (φ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hφ : ∀ p, (φ.val p).im = 0) : 0 ≤ dirichletEnergy C σ hSmooth P A φ := by
  rw [dirichletEnergy_eq C σ hSmooth P A φ hφ]
  exact mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _)

theorem dirichletEnergy_eq_zero_iff (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hφ : ∀ p, (φ.val p).im = 0) :
    dirichletEnergy C σ hSmooth P A φ = 0 ↔
      ∃ c : ℂ, φ = complexFibreSmoothScalarConstant C σ hSmooth c := by
  rw [← complexFibreSmoothScalar_dbar_zero_iff_constant C σ hSmooth hConnected,
    dirichletEnergy_eq C σ hSmooth P A φ hφ]
  constructor
  · intro h
    have hn : ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth φ)‖ ^ 2 = 0 := by
      have hπ : (2 / Real.pi) ≠ 0 := div_ne_zero two_ne_zero Real.pi_ne_zero
      exact (mul_eq_zero.mp h).resolve_left hπ
    have h0 : complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth φ) = 0 := by
      simpa using hn
    exact complexFibreSmoothScalarFormToL2_injective C σ hSmooth P (h0.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero, norm_zero]
    ring

/-- Pairing with the Poisson potential: `Re ∫ ψ · LF_A φ dμ_A = Re ∫ ψ ν − Re ∫ ψ μ`. -/
theorem poissonPairing (A' : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (φ ψ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hφ : DensityPoisson C σ hSmooth P A A' φ) :
    (∫ p, ψ.val p * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A φ).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A).re =
      (meanAgainst C σ hSmooth P A' ψ.val).re - (meanAgainst C σ hSmooth P A ψ.val).re := by
  rcases isEmpty_or_nonempty (ComplexRationalPoint C σ) with he | ⟨⟨q⟩⟩
  · simp [meanAgainst, integral_of_isEmpty]
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth _ P A
  have hint : ∀ f : ComplexRationalPoint C σ → ℂ, Continuous f →
      Integrable f (complexFibreGlobalAreaMeasure C σ hSmooth _ P A) := fun f hf =>
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth _ P A f hf
  have hr := Complex.continuous_ofReal.comp (densityRatio_continuous C σ hSmooth A A')
  have hc := complexFibreSmoothScalar_continuous C σ hSmooth ψ
  have heq : (fun p => ψ.val p * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A φ).val p) =
      fun p => (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth _ P A') univ)⁻¹ : ℝ) : ℂ) *
          ((densityRatio C σ hSmooth A A' p : ℂ) * ψ.val p) -
        (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth _ P A) univ)⁻¹ : ℝ) : ℂ) *
          ψ.val p := by
    funext p; rw [hφ.eq p]; push_cast; ring
  have h1 : Integrable (fun p => (densityRatio C σ hSmooth A A' p : ℂ) * ψ.val p)
      (complexFibreGlobalAreaMeasure C σ hSmooth _ P A) := hint _ (hr.mul hc)
  have h2 : Integrable (fun p => ψ.val p) (complexFibreGlobalAreaMeasure C σ hSmooth _ P A) :=
    hint _ hc
  unfold meanAgainst
  rw [heq, integral_sub (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, ← densityRatio_integral C σ hSmooth A A' P,
    Complex.sub_re]

/-- The energy is `∫ φ (ν − μ)`, the pairing of the potential with its own measure. -/
theorem dirichletEnergy_poisson (A' : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hφ : DensityPoisson C σ hSmooth P A A' φ) :
    dirichletEnergy C σ hSmooth P A φ =
      (meanAgainst C σ hSmooth P A' φ.val).re - (meanAgainst C σ hSmooth P A φ.val).re :=
  poissonPairing C σ hSmooth P A A' φ φ hφ

/-- `LF` is `ℂ`-linear for scalars. -/
theorem faltingsLaplacian_smul (c : ℂ) (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A (c • f) =
      c • complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A f := by
  apply complexFibreSmoothScalar_ext_in_frame_charts C σ hSmooth
  intro i z hz
  change complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A (c • f)).val i.center z =
    c * complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A f).val i.center z
  rw [complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A (c • f) i z hz,
    complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A f i z hz]
  have hf : ContDiffAt ℝ 2 (complexFibreScalarInChart C σ hSmooth f.val i.center) z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
      f.property hz.1).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  change _ * localEuclideanLaplacian
    (c • complexFibreScalarInChart C σ hSmooth f.val i.center) z = _
  rw [chartClassical_laplacian_eq_mathlib, chartClassical_laplacian_eq_mathlib,
    InnerProductSpace.laplacian_smul c hf, smul_eq_mul]
  ring

end ArithCoh.FaltingsTalk
