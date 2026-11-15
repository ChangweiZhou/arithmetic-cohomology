import RequestProject.FaltingsTalk.DensityRatio

/-! # Faltings talk §2, M1(b): the Green function under a change of density

Conventions (all checked below against the repo):
* `μ = μ_A / V`, `ν = μ_{A'} / V'` are the probability measures of two area densities.
* The talk's operator `∂∂̄/(πi)` on functions is `LF_A t · μ_A` (`LF_A` is
  `complexFibreSmoothScalarFaltingsLaplacian`, `= -(2π A)⁻¹ Δ` in charts), independent of `A`
  (`densityRatio_laplacian_pairing`).
* The talk's `g_μ(x, ·)` is the repo potential `u_A(x, ·) = complexFibreNormalizedLogPotential`:
  `∫ u_A(x,·) LF_A t dμ_A = t x − ∫ t μ` and `∫ u_A(x,·) μ = 0`. So `g_μ = Re u_A = −log G_A`.
* `φ` solves `∂∂̄φ/(πi) = ν − μ`, i.e. `LF_A φ = r/V' − 1/V` pointwise (`DensityPoisson`).

Main result (`normalizedLogPotential_change`), at every pair of points, pole included:
`u_{A'}(x, y) = u_A(x, y) − φ(x) − φ(y) + (∫ φ μ + ∫ φ ν)`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance greenChangeTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance greenChangeMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance greenChangeBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A A' : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "μ'" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A'
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ
local notation "V'" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') univ
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth

/-- `φ` is a real smooth solution of the talk's Poisson equation `∂∂̄φ/(πi) = ν − μ`,
written pointwise against `μ_A`: `LF_A φ = r/V' − 1/V` with `r = dμ_{A'}/dμ_A`. -/
structure DensityPoisson (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) : Prop where
  real : ∀ p, (φ.val p).im = 0
  eq : ∀ p, (LF A φ).val p =
    ((densityRatio C σ hSmooth A A' p / V' - V⁻¹ : ℝ) : ℂ)

/-- `∫ φ μ` (probability normalization of `μ_A`). -/
def meanAgainst (B : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (f : ComplexRationalPoint C σ → ℂ) : ℂ :=
  (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P B) univ)⁻¹ : ℝ) : ℂ) *
    ∫ p, f p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P B

/-- The residual of the cutoff logarithm scales by the ratio. -/
theorem logAreaResidual_ratio (q p : ComplexRationalPoint C σ) :
    (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p =
      (densityRatio C σ hSmooth A A' p : ℂ) *
        (complexFibreCanonicalLogAreaResidual C σ hSmooth A' q).val p := by
  set i := complexFibreCanonicalUnitFrameChart C σ q with hi
  set φc := complexFibreLineFrameChart C σ hSmooth O i with hφc
  by_cases hp : p ∈ φc.source
  · have hz := φc.map_source hp
    have h := complexFibreCanonicalLogAreaResidual_density_mul C σ hSmooth A q _ hz
    have h' := complexFibreCanonicalLogAreaResidual_density_mul C σ hSmooth A' q _ hz
    rw [φc.left_inv hp] at h h'
    rw [densityRatio_eq_comp C σ hSmooth A A' i p hp]
    have hA : ((A.weight i (φc p) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.positive i _ hz).ne'
    rw [← h'] at h
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hA]
    linear_combination h
  · have h0 : ∀ B : ComplexFibreSmoothAreaDensity C σ hSmooth O,
        (complexFibreCanonicalLogAreaResidual C σ hSmooth B q).val p = 0 := fun B =>
      image_eq_zero_of_notMem_tsupport fun ht =>
        hp (complexFibreCanonicalLogAreaResidual_tsupport_subset_source C σ hSmooth B q ht)
    rw [h0 A, h0 A', mul_zero]

theorem faltingsLaplacian_sub (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    (LF A (f - g)).val p = (LF A f).val p - (LF A g).val p := by
  have h := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  change _ = (LF A (f - g)).val p + (LF A g).val p - (LF A g).val p
  ring

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "v" => complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected
local notation "v'" => complexFibreChosenLogSmoothCorrection C σ hSmooth P A' hConnected
local notation "u" => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected
local notation "u'" => complexFibreNormalizedLogPotential C σ hSmooth P A' hConnected

/-- Step 1: the two potentials differ by `−φ` plus a constant depending on the pole. -/
theorem normalizedLogPotential_change_aux (φ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hφ : DensityPoisson C σ hSmooth P A A' φ) (q : ComplexRationalPoint C σ) :
    ∃ k : ℂ, ∀ p, u' q p = u q p - φ.val p + k := by
  let w := (v' q + φ) - v q
  have hLw : LF A w = 0 := by
    apply Subtype.ext
    funext p
    change (LF A w).val p = 0
    rw [faltingsLaplacian_sub C σ hSmooth A, complexFibreSmoothScalarFaltingsLaplacian_add]
    change (LF A (v' q)).val p + (LF A φ).val p - (LF A (v q)).val p = 0
    rw [densityRatio_faltingsLaplacian C σ hSmooth A A',
      complexFibreChosenLogSmoothCorrection_laplacian, hφ.eq p,
      complexFibreChosenLogSmoothCorrection_laplacian,
      complexFibreCanonicalLogMeanZeroForcing_apply, complexFibreCanonicalLogMeanZeroForcing_apply,
      logAreaResidual_ratio C σ hSmooth A A' q p]
    have hV' : (V' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A' q)
    push_cast
    field_simp
    ring
  let k := (∫ p, w.val p ∂μ) / (V : ℂ)
  have hV : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q)
  have h0 : w - complexFibreSmoothScalarConstant C σ hSmooth k = 0 := by
    refine arakelovSmoothScalar_eq_zero_of_faltingsLaplacian C σ hSmooth P A hConnected _ ?_ ?_
    · rw [complexFibreSmoothScalarFaltingsLaplacian_sub_constant, hLw]
    · letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
      change (∫ p, (w.val p - k) ∂μ) = 0
      rw [integral_sub (complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
        (complexFibreSmoothScalar_continuous C σ hSmooth w)) (integrable_const k),
        integral_const, Complex.real_smul]
      dsimp only [k]
      field_simp
      ring
  refine ⟨k - complexFibreCutoffNegLogMean C σ hSmooth P A' q +
    complexFibreCutoffNegLogMean C σ hSmooth P A q, fun p => ?_⟩
  have hw : w.val p = k := by
    have := congrArg (fun f : complexFibreSmoothScalarSubmodule C σ hSmooth => f.val p) h0
    simpa [sub_eq_zero] using this
  change (v' q).val p + φ.val p - (v q).val p = k at hw
  rw [complexFibreNormalizedLogPotential_apply, complexFibreNormalizedLogPotential_apply]
  linear_combination hw

/-- **Change of the Green potential** (the talk's `g`): for all `x, y` (the pole included),
`u_{A'}(x, y) = u_A(x, y) − φ(x) − φ(y) + (∫φ μ + ∫φ ν)`. -/
theorem normalizedLogPotential_change (φ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hφ : DensityPoisson C σ hSmooth P A A' φ) (q p : ComplexRationalPoint C σ) :
    u' q p = u q p - φ.val p - φ.val q +
      (meanAgainst C σ hSmooth P A φ.val + meanAgainst C σ hSmooth P A' φ.val) := by
  obtain ⟨k, hk⟩ := normalizedLogPotential_change_aux C σ hSmooth P A A' hConnected φ hφ q
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  set r : ComplexRationalPoint C σ → ℂ := fun p => (densityRatio C σ hSmooth A A' p : ℂ)
  have hV' : (V' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A' q)
  have hr : ∀ p, r p = (V' : ℂ) * ((LF A φ).val p + ((V⁻¹ : ℝ) : ℂ)) := by
    intro p
    rw [hφ.eq p]
    push_cast
    field_simp
    ring
  have hrc : Continuous r := Complex.continuous_ofReal.comp (densityRatio_continuous C σ hSmooth A A')
  have hW := complexFibreNormalizedLogPotential_faltings_weak_identity C σ hSmooth P A hConnected q φ
  have hu := complexFibreNormalizedLogPotential_integrable C σ hSmooth P A hConnected q
  have hru : Integrable (fun p => r p * u q p) μ := by
    have : (fun p => r p * u q p) =
        fun p => (V' : ℂ) * (u q p * (LF A φ).val p + ((V⁻¹ : ℝ) : ℂ) * u q p) := by
      funext p; rw [hr p]; ring
    rw [this]
    exact (hW.1.add (hu.const_mul _)).const_mul _
  have hint : ∀ f : ComplexRationalPoint C σ → ℂ, Continuous f → Integrable f μ :=
    fun f hf => complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A f hf
  have hφi := hint _ (hrc.mul (complexFibreSmoothScalar_continuous C σ hSmooth φ))
  have hz := complexFibreNormalizedLogPotential_integral C σ hSmooth P A' hConnected q
  rw [densityRatio_integral C σ hSmooth A A' P] at hz
  change (∫ p, r p * u' q p ∂μ) = 0 at hz
  have hsplit : (fun p => r p * u' q p) =
      fun p => (r p * u q p - r p * φ.val p) + k * r p := by
    funext p; rw [hk p]; ring
  have hs1 : Integrable (fun p => r p * u q p - r p * φ.val p) μ := hru.sub hφi
  have hs2 : Integrable (fun p => k * r p) μ := (hint r hrc).const_mul k
  have hs3 : Integrable (fun p => r p * φ.val p) μ := hφi
  rw [hsplit, integral_add hs1 hs2, integral_sub hru hs3, integral_const_mul] at hz
  have h1 : (∫ p, r p * u q p ∂μ) = (V' : ℂ) * (φ.val q - ((V⁻¹ : ℝ) : ℂ) * ∫ p, φ.val p ∂μ) := by
    have hc : (fun p => r p * u q p) = fun p => (V' : ℂ) * (u q p * (LF A φ).val p) +
        ((V' : ℂ) * ((V⁻¹ : ℝ) : ℂ)) * u q p := by
      funext p; rw [hr p]; ring
    rw [hc, integral_add (hW.1.const_mul _) (hu.const_mul _), integral_const_mul,
      integral_const_mul, hW.2,
      complexFibreNormalizedLogPotential_integral C σ hSmooth P A hConnected q]
    ring
  have h2 : (∫ p, r p * φ.val p ∂μ) = ∫ p, φ.val p ∂μ' :=
    (densityRatio_integral C σ hSmooth A A' P φ.val).symm
  have h3 : (∫ p, r p ∂μ) = (V' : ℂ) := by
    have := densityRatio_integral C σ hSmooth A A' P (fun _ => (1 : ℂ))
    simp only [mul_one] at this
    rw [← this, integral_const, Complex.real_smul, mul_one]
  rw [h1, h2, h3] at hz
  rw [hk p]
  unfold meanAgainst
  have hk' : k = -φ.val q + ((V⁻¹ : ℝ) : ℂ) * (∫ p, φ.val p ∂μ) +
      ((V'⁻¹ : ℝ) : ℂ) * (∫ p, φ.val p ∂μ') := by
    apply mul_left_cancel₀ hV'
    simp only [Complex.ofReal_inv] at hz ⊢
    field_simp
    linear_combination hz
  rw [hk']
  ring

end ArithCoh.FaltingsTalk
