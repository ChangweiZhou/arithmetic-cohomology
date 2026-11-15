import RequestProject.FaltingsTalk.DirichletEnergy

/-! # Faltings talk §2, M3(e): densities from potentials (non-vacuity of the variation)

Given a base density `A` of mass 1 and a real smooth `ψ` with `1 + LF_A ψ > 0`,
`densityOfPotential` is the density `A·(1 + LF_A ψ)`, i.e. `ν = μ + ∂∂̄ψ/(πi)`, and `ψ` is its
potential (`densityOfPotential_poisson`). `exists_potential_family`: for real `φ, ψ` with
`1 + LF_A φ > 0` there is a family `A'_t` whose potentials are `φ + tψ` for all `t` near `0`.
So the hypothesis of `omegaSq_hasDerivAt` is satisfiable.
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

local instance potDensityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance potDensityMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance potDensityBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ch" i => complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The density `A · (1 + Re LF_A ψ)`. -/
def densityOfPotential (ψ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hψ : ∀ p, 0 < 1 + ((LF A ψ).val p).re) :
    ComplexFibreSmoothAreaDensity C σ hSmooth O where
  weight i z := A.weight i z * (1 + ((LF A ψ).val ((ch i).symm z)).re)
  smooth i := by
    letI := complexFibreChartedSpace C σ hSmooth
    have h : ContDiffOn ℝ ∞ (fun z => (LF A ψ).val ((ch i).symm z)) (ch i).target := fun z hz =>
      (complexFibreScalarInChart_contDiffAt C σ hSmooth (LF A ψ).val i.center z
        (LF A ψ).property hz.1).contDiffWithinAt
    exact (A.smooth i).mul (contDiffOn_const.add (Complex.reCLM.contDiff.comp_contDiffOn h))
  positive i z hz := mul_pos (A.positive i z hz) (hψ _)
  transition i j z hz := by
    have hinv : (ch j).symm (((ch i).symm.trans (ch j)) z) = (ch i).symm z := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (ch j).left_inv hz.2
    rw [A.transition i j z hz, hinv]
    ring

theorem densityOfPotential_ratio (ψ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hψ : ∀ p, 0 < 1 + ((LF A ψ).val p).re) (p : ComplexRationalPoint C σ) :
    densityRatio C σ hSmooth A (densityOfPotential C σ hSmooth A ψ hψ) p =
      1 + ((LF A ψ).val p).re := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  have hp : p ∈ (ch i).source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  rw [densityRatio_eq_comp C σ hSmooth A _ i p hp]
  change A.weight i _ * (1 + ((LF A ψ).val ((ch i).symm ((ch i) p))).re) / A.weight i _ = _
  rw [(ch i).left_inv hp, mul_div_cancel_left₀ _ (A.positive i _ ((ch i).map_source hp)).ne']

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- For a base of mass 1, `ψ` is the potential of `densityOfPotential ψ`. -/
theorem densityOfPotential_poisson
    (hV : Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P A) univ = 1)
    (ψ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hr : ∀ p, (ψ.val p).im = 0)
    (hψ : ∀ p, 0 < 1 + ((LF A ψ).val p).re) :
    DensityPoisson C σ hSmooth P A (densityOfPotential C σ hSmooth A ψ hψ) ψ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hLr : ∀ p, ((LF A ψ).val p).im = 0 :=
    complexFibreSmoothScalarFaltingsLaplacian_im C σ hSmooth A ψ hr
  have hV' : Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P
      (densityOfPotential C σ hSmooth A ψ hψ)) univ = 1 := by
    have h := densityRatio_integral C σ hSmooth A (densityOfPotential C σ hSmooth A ψ hψ) P
      (fun _ => (1 : ℂ))
    simp only [mul_one, integral_const, Complex.real_smul] at h
    have hc : (fun p => (densityRatio C σ hSmooth A (densityOfPotential C σ hSmooth A ψ hψ) p : ℂ)) =
        fun p => 1 + (LF A ψ).val p := by
      funext p
      rw [densityOfPotential_ratio]
      apply Complex.ext <;> simp [hLr p]
    rw [hc, integral_add (integrable_const _) (complexFibreGlobalAreaMeasure_integrable C σ hSmooth
      O P A _ (complexFibreSmoothScalar_continuous C σ hSmooth _)), integral_const,
      complexFibreSmoothScalarFaltingsLaplacian_integral_zero, hV] at h
    simp only [Complex.real_smul, Complex.ofReal_one, one_mul, add_zero] at h
    exact_mod_cast h
  refine ⟨hr, fun p => ?_⟩
  rw [hV', hV, densityOfPotential_ratio]
  apply Complex.ext <;> simp [hLr p]

/-- **Families exist**: potentials `φ + tψ` for all `t` near `0`. -/
theorem exists_potential_family
    (hV : Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P A) univ = 1)
    (φ ψ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hφr : ∀ p, (φ.val p).im = 0)
    (hψr : ∀ p, (ψ.val p).im = 0) (hφ : ∀ p, 0 < 1 + ((LF A φ).val p).re) :
    ∃ Afam : ℝ → ComplexFibreSmoothAreaDensity C σ hSmooth O,
      ∀ᶠ (t : ℝ) in 𝓝 0, DensityPoisson C σ hSmooth P A (Afam t) (φ + (t : ℂ) • ψ) := by
  classical
  letI := complexRationalPoint_compactSpace C σ
  have hpos : ∀ᶠ (t : ℝ) in 𝓝 0, ∀ p, 0 < 1 + ((LF A (φ + (t : ℂ) • ψ)).val p).re := by
    rcases isEmpty_or_nonempty (ComplexRationalPoint C σ) with he | hne
    · exact Eventually.of_forall fun t p => isEmptyElim p
    have hcφ : Continuous fun p => 1 + ((LF A φ).val p).re := continuous_const.add
      (Complex.continuous_re.comp (complexFibreSmoothScalar_continuous C σ hSmooth _))
    have hcψ : Continuous fun p => |((LF A ψ).val p).re| :=
      (Complex.continuous_re.comp (complexFibreSmoothScalar_continuous C σ hSmooth _)).abs
    obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcφ.continuousOn
    obtain ⟨p₁, -, hp₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcψ.continuousOn
    set δ := 1 + ((LF A φ).val p₀).re
    set M := |((LF A ψ).val p₁).re|
    have hδ : 0 < δ := hφ p₀
    have hM : 0 ≤ M := abs_nonneg _
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := δ / (M + 1)) (div_pos hδ (by linarith : (0 : ℝ) < M + 1))]
      with t ht p
    have hL : (LF A (φ + (t : ℂ) • ψ)).val p = (LF A φ).val p + (t : ℂ) * (LF A ψ).val p := by
      rw [complexFibreSmoothScalarFaltingsLaplacian_add, faltingsLaplacian_smul]; rfl
    rw [hL, Complex.add_re, Complex.re_ofReal_mul]
    have h1 : δ ≤ 1 + ((LF A φ).val p).re := hp₀ (mem_univ p)
    have h2 : |((LF A ψ).val p).re| ≤ M := hp₁ (mem_univ p)
    have ht' : |t| < δ / (M + 1) := by simpa [Real.dist_eq] using ht
    have h3 : |t * ((LF A ψ).val p).re| ≤ |t| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : |t| * M < δ := by
      have : |t| * (M + 1) < δ := (lt_div_iff₀ (by linarith)).mp ht'
      nlinarith [abs_nonneg t]
    have := neg_abs_le (t * ((LF A ψ).val p).re)
    linarith
  refine ⟨fun t => if h : ∀ p, 0 < 1 + ((LF A (φ + (t : ℂ) • ψ)).val p).re then
    densityOfPotential C σ hSmooth A _ h else A, ?_⟩
  filter_upwards [hpos] with t ht
  rw [dif_pos ht]
  refine densityOfPotential_poisson C σ hSmooth A P hV _ (fun p => ?_) ht
  change (φ.val p + (t : ℂ) * ψ.val p).im = 0
  simp [hφr p, hψr p]

end ArithCoh.FaltingsTalk
