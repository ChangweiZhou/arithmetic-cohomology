import RequestProject.FaltingsTalk.GreenChange

/-! # Faltings talk §2, M2(a): the density ratio is smooth, and the Poisson equation is solvable

* `densityRatioScalar`: `r = dμ_{A'}/dμ_A` as an element of the repo's smooth scalar carrier;
* `densityPoisson_exists`: for ANY two area densities `A, A'` (same partition, preconnected
  fibre) there is a real smooth `φ` with `∂∂̄φ/(πi) = ν − μ` (`DensityPoisson`), from the repo's
  mean-zero solvability `complexFibreScalar_exists_real_smooth_meanZero_solution`.
So the hypothesis of M1 is never vacuous.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff Manifold

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance poissonExTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance poissonExMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance poissonExBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (A A' : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The density ratio as a smooth scalar. -/
def densityRatioScalar : complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun p => (densityRatio C σ hSmooth A A' p : ℂ), ?_⟩
  intro p
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨(Complex.continuous_ofReal.comp
      (densityRatio_continuous C σ hSmooth A A')).continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun z => (densityRatio C σ hSmooth A A' ((complexFibreGlobalChartAt C σ hSmooth p).symm z) : ℂ))
    (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p)
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φc := complexFibreLineFrameChart C σ hSmooth O i
  have hp : p ∈ φc.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have hz : φc p ∈ φc.target := φc.map_source hp
  have hsm : ContDiffOn ℝ ∞ (fun z => ((A'.weight i z / A.weight i z : ℝ) : ℂ)) φc.target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((A'.smooth i).div (A.smooth i) fun z hz => (A.positive i z hz).ne')
  have hat := (hsm.contDiffAt (φc.open_target.mem_nhds hz)).congr_of_eventuallyEq
    (f₁ := fun z => (densityRatio C σ hSmooth A A' (φc.symm z) : ℂ)) (by
      filter_upwards [φc.open_target.mem_nhds hz] with z hz'
      rw [densityRatio_chart C σ hSmooth A A' i z hz'])
  exact hat.contDiffWithinAt

theorem densityRatioScalar_apply (p : ComplexRationalPoint C σ) :
    (densityRatioScalar C σ hSmooth A A').val p = (densityRatio C σ hSmooth A A' p : ℂ) := rfl

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ
local notation "V'" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') univ

/-- **Solvability**: the talk's `φ` exists for every pair of densities. -/
theorem densityPoisson_exists (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) :
    ∃ φ : complexFibreSmoothScalarSubmodule C σ hSmooth, DensityPoisson C σ hSmooth P A A' φ := by
  rcases isEmpty_or_nonempty (ComplexRationalPoint C σ) with he | ⟨⟨q⟩⟩
  · exact ⟨0, ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  let rS := densityRatioScalar C σ hSmooth A A'
  let f : complexFibreSmoothScalarSubmodule C σ hSmooth :=
    ((Real.pi / 2 : ℝ) : ℂ) • ((((V'⁻¹ : ℝ) : ℂ) • rS) -
      complexFibreSmoothScalarConstant C σ hSmooth ((V⁻¹ : ℝ) : ℂ))
  have hfv : ∀ p, f.val p = (((Real.pi / 2) * (densityRatio C σ hSmooth A A' p / V' - V⁻¹) : ℝ) : ℂ) := by
    intro p
    change ((Real.pi / 2 : ℝ) : ℂ) * (((V'⁻¹ : ℝ) : ℂ) * (densityRatio C σ hSmooth A A' p : ℂ) -
      ((V⁻¹ : ℝ) : ℂ)) = _
    push_cast; ring
  have hf : ∀ p, (f.val p).im = 0 := fun p => by rw [hfv p, Complex.ofReal_im]
  have hV' : V' ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A' q
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q
  have hf0 : (∫ p, f.val p ∂μ) = 0 := by
    have hr := densityRatio_integral C σ hSmooth A A' P (fun _ => (1 : ℂ))
    simp only [mul_one, integral_const, Complex.real_smul] at hr
    have hri : Integrable (fun p => (densityRatio C σ hSmooth A A' p : ℂ)) μ :=
      complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
        (Complex.continuous_ofReal.comp (densityRatio_continuous C σ hSmooth A A'))
    have heq : (fun p => f.val p) = fun p => ((Real.pi / 2 : ℝ) : ℂ) *
        (((V'⁻¹ : ℝ) : ℂ) * (densityRatio C σ hSmooth A A' p : ℂ) - ((V⁻¹ : ℝ) : ℂ)) := by
      funext p; rw [hfv p]; push_cast; ring
    rw [heq, integral_const_mul, integral_sub (hri.const_mul _) (integrable_const _),
      integral_const_mul, ← hr, integral_const, Complex.real_smul]
    have hVc : ((V : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
    have hV'c : ((V' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV'
    simp only [Complex.ofReal_inv]
    field_simp
    ring
  obtain ⟨v, hvr, hΔ, -, -⟩ :=
    complexFibreScalar_exists_real_smooth_meanZero_solution C σ hSmooth P A hConnected f hf hf0
  refine ⟨v, hvr, fun p => ?_⟩
  change (2 / (Real.pi : ℂ)) * (complexFibreSmoothScalarLaplacian C σ hSmooth A v).val p = _
  rw [hΔ, hfv p]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end ArithCoh.FaltingsTalk
