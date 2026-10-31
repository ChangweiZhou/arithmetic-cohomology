module

public import RequestProject.Jorgenson.Gluing.NeckTraceLocalize
public import RequestProject.Jorgenson.Gluing.KreinAtlasForm
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartGraphLift
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The circle trace on the AtlasPort form domain (gluing route, item B4b, part 3)

`NeckCircle 𝔛`: a frame chart `j`, radii `0 < r₁ < r₀ < r₂` with the closed annulus
`{r₁ ≤ |z| ≤ r₂}` inside the chart target, and a twist `τ ∈ [0,1]` (`τ = 0` scalar line,
`τ = ½` Neveu–Schwarz, i.e. chart coefficient in the `(dz)^{1/2}` frame, cylinder frame
`(dζ)^{1/2} = z^{-1/2}(dz)^{1/2}`). The cut is the circle `{|z| = r₀}`.

The trace of a smooth section `f` is the `H^{1/2}`-normalized sequence of cylinder-frame Fourier
coefficients
  `traceCoord f n = √(max 1 |n + τ|) · r₀^τ · f̂ₙ(r₀)`,
`f̂ₙ(r₀)` the `n`-th Fourier coefficient of `θ ↦ f_j(r₀ e^{iθ})` (`f_j` the chart coefficient).
In the frame `(dζ)^{1/2}` the section is `r₀^τ e^{iτθ} f_j`, whose `e^{i(n+τ)θ}` coefficient is
`r₀^τ f̂ₙ`; so these are exactly the `CircleTraceSpace` coordinates of `KreinAtlasCircle`.

* `sum_norm_sq_traceCoord_le`: `Σ_{n∈S} |traceCoord f n|² ≤ K (DbarEnergy f + ScalarEnergy f)`
  (Fourier analysis in `NeckTraceFourier`, localization in `NeckTraceLocalize`).
* `traceSmooth`: the trace as a `ℂ`-linear map from smooth sections to `ℓ²(ℤ)`;
  `norm_traceSmooth_le`: `‖traceSmooth f‖ ≤ √K ‖graph f‖`.
* `traceGraph`: its continuous extension to the completed graph
  `complexFibreIntegratedGlobalGraph` (`LinearMap.extendOfNorm` along the dense smooth graph);
  `traceGraph_ofSmooth`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology InnerProductSpace ENNReal
open Set MeasureTheory Filter ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.NeckTrace

open KreinAtlas

/-- A circle `{|z| = r₀}` in a frame chart, with a collar annulus in the chart, and a twist. -/
structure NeckCircle {𝔐 : Type} [TopologicalSpace 𝔐] (𝔛 : LineAtlas 𝔐) where
  j : 𝔛.ι
  r₁ : ℝ
  r₀ : ℝ
  r₂ : ℝ
  pos : 0 < r₁
  lt₁ : r₁ < r₀
  lt₂ : r₀ < r₂
  sub : annulus r₁ r₂ ⊆ (complexFibreLineFrameChart 𝔛 j).target
  τ : ℝ
  τ_nonneg : 0 ≤ τ
  τ_le : τ ≤ 1

theorem traceWeight_add_le (n τ : ℝ) (hτ : 0 ≤ τ) :
    traceWeight (n + τ) ≤ (1 + τ) * traceWeight n := by
  unfold traceWeight
  have h1 : |n + τ| ≤ |n| + τ := (abs_add_le n τ).trans (by rw [abs_of_nonneg hτ])
  have hm : 1 ≤ max 1 |n| := le_max_left _ _
  have hm' : |n| ≤ max 1 |n| := le_max_right _ _
  apply max_le <;> nlinarith

theorem circleCoeff_congr {r₀ : ℝ} {F F' : ℂ → ℂ}
    (h : ∀ θ, F (cyl (Real.log r₀) θ) = F' (cyl (Real.log r₀) θ)) (n : ℤ) :
    circleCoeff r₀ F n = circleCoeff r₀ F' n := by
  unfold circleCoeff; congr 1; funext θ; exact h θ

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (c : NeckCircle 𝔛)

theorem NeckCircle.r₀_pos : 0 < c.r₀ := c.pos.trans c.lt₁

theorem NeckCircle.cyl_mem (θ : ℝ) :
    cyl (Real.log c.r₀) θ ∈ (complexFibreLineFrameChart 𝔛 c.j).target :=
  c.sub (cyl_mem_annulus c.pos (c.lt₁.le.trans c.lt₂.le)
    ⟨Real.log_le_log c.pos c.lt₁.le, Real.log_le_log c.r₀_pos c.lt₂.le⟩)

/-- The normalization factor `√(max 1 |n+τ|) · r₀^τ`. -/
def NeckCircle.factor (n : ℤ) : ℝ := Real.sqrt (traceWeight (n + c.τ)) * c.r₀ ^ c.τ

theorem NeckCircle.factor_sq (n : ℤ) :
    c.factor n ^ 2 = traceWeight (n + c.τ) * (c.r₀ ^ c.τ) ^ 2 := by
  rw [NeckCircle.factor, mul_pow, Real.sq_sqrt (traceWeight_pos _).le]

theorem NeckCircle.factor_pos (n : ℤ) : 0 < c.factor n :=
  mul_pos (Real.sqrt_pos.mpr (traceWeight_pos _)) (Real.rpow_pos_of_pos c.r₀_pos _)

/-- The trace coordinates of a smooth section. -/
def traceCoord (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (n : ℤ) : ℂ :=
  (c.factor n : ℂ) * circleCoeff c.r₀ (complexFibreOriginalLineCoefficient 𝔛 f c.j) n

theorem traceCoord_eq_chartRep (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (n : ℤ) :
    traceCoord c f n = (c.factor n : ℂ) * circleCoeff c.r₀ (chartRep 𝔛 f c.j) n := by
  rw [traceCoord, circleCoeff_congr (F' := chartRep 𝔛 f c.j) (fun θ =>
    complexFibreOriginalLineCoefficient_eq_representative 𝔛 f c.j (c.cyl_mem θ))]

theorem continuous_coeff_cyl (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    Continuous fun θ => complexFibreOriginalLineCoefficient 𝔛 f c.j (cyl (Real.log c.r₀) θ) :=
  (complexFibreOriginalLineCoefficient_continuousOn 𝔛 f c.j).comp_continuous
    (continuous_cyl.comp (Continuous.prodMk_right _)) c.cyl_mem

theorem traceCoord_add (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (n : ℤ) :
    traceCoord c (f + g) n = traceCoord c f n + traceCoord c g n := by
  simp only [traceCoord, circleCoeff, complexFibreOriginalLineCoefficient_add]
  rw [fourierCoeffOn_add' (continuous_coeff_cyl c f) (continuous_coeff_cyl c g), mul_add]

theorem traceCoord_smul (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (n : ℤ) :
    traceCoord c (a • f) n = a * traceCoord c f n := by
  simp only [traceCoord, circleCoeff, complexFibreOriginalLineCoefficient_smul]
  rw [fourierCoeffOn_const_mul']; ring

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- **The trace inequality on smooth sections.** -/
theorem exists_sum_norm_sq_traceCoord_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (S : Finset ℤ),
      ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2 ≤
        K * (complexFibreIntegratedDbarEnergy 𝔛 P H f + complexFibreIntegratedScalarEnergy 𝔛 P A H f) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_circleCoeff_bound c.pos c.lt₁ c.lt₂
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_energyDensity_le P A H c.j (isCompact_annulus c.r₁ c.r₂) c.sub
  set R := (c.r₀ ^ c.τ) ^ 2
  have hR : 0 ≤ R := by positivity
  refine ⟨R * (1 + c.τ) * (C₁ * C₂), by have := c.τ_nonneg; positivity, fun f S => ?_⟩
  have hb := h₁ _ (chartRep 𝔛 f c.j) (complexFibreLineFrameChart 𝔛 c.j).open_target c.sub
    ((chartRep_contDiffOn 𝔛 f c.j).of_le (by simp)) S
  calc ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2
      = ∑ n ∈ S, R * (traceWeight (n + c.τ) * ‖circleCoeff c.r₀ (chartRep 𝔛 f c.j) n‖ ^ 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [traceCoord_eq_chartRep, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          c.factor_sq]
        ring
    _ ≤ ∑ n ∈ S, R * ((1 + c.τ) * (traceWeight n * ‖circleCoeff c.r₀ (chartRep 𝔛 f c.j) n‖ ^ 2)) := by
        refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ hR
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (traceWeight_add_le n c.τ c.τ_nonneg) (sq_nonneg _)
    _ = R * (1 + c.τ) * ∑ n ∈ S, traceWeight n * ‖circleCoeff c.r₀ (chartRep 𝔛 f c.j) n‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ R * (1 + c.τ) * (C₁ * (C₂ * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
          complexFibreIntegratedScalarEnergy 𝔛 P A H f))) := by
        have := c.τ_nonneg
        refine mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (h₂ f) hC₁)) ?_
        positivity
    _ = _ := by ring

/-- The trace inequality constant (chosen). -/
def traceConst : ℝ := Classical.choose (exists_sum_norm_sq_traceCoord_le c P A H)

theorem traceConst_nonneg : 0 ≤ traceConst c P A H :=
  (Classical.choose_spec (exists_sum_norm_sq_traceCoord_le c P A H)).1

theorem sum_norm_sq_traceCoord_le (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (S : Finset ℤ) :
    ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2 ≤
      traceConst c P A H * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
        complexFibreIntegratedScalarEnergy 𝔛 P A H f) :=
  (Classical.choose_spec (exists_sum_norm_sq_traceCoord_le c P A H)).2 f S

include P A H in
theorem memℓp_traceCoord (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    Memℓp (fun n => traceCoord c f n) 2 := by
  refine memℓp_gen' (C := traceConst c P A H * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
    complexFibreIntegratedScalarEnergy 𝔛 P A H f)) fun S => ?_
  have h := sum_norm_sq_traceCoord_le c P A H f S
  simpa [Real.rpow_two] using h

/-- **The trace on smooth sections**, valued in `ℓ²(ℤ)`. -/
def traceSmooth : ComplexFibreLineEnergySection 𝔛 P A H →ₗ[ℂ] lp (fun _ : ℤ => ℂ) 2 where
  toFun f := ⟨fun n => traceCoord c f n, memℓp_traceCoord c P A H f⟩
  map_add' f g := by
    ext n
    exact traceCoord_add c f g n
  map_smul' a f := by
    ext n
    exact traceCoord_smul c a f n

theorem traceSmooth_apply (f : ComplexFibreLineEnergySection 𝔛 P A H) (n : ℤ) :
    traceSmooth c P A H f n = traceCoord c f n := rfl

/-- The smooth graph map as a linear map. -/
def graphOfSmoothLinear :
    ComplexFibreLineEnergySection 𝔛 P A H →ₗ[ℂ] complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H).codRestrict _ fun f =>
    (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)).le_topologicalClosure
      (LinearMap.mem_range_self _ f)

theorem graphOfSmoothLinear_apply (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    graphOfSmoothLinear P A H f = complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f := rfl

theorem norm_sq_graphOfSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f‖ ^ 2 =
      complexFibreIntegratedDbarEnergy 𝔛 P H f + complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  rw [complexFibreIntegratedGlobalGraph_norm_sq, complexFibreIntegratedGlobalGraphOfSmooth_input,
    complexFibreIntegratedGlobalGraphOfSmooth_derivative, complexFibreLineL2Embedding_norm_sq,
    complexFibreLineL2SmoothDbar_norm_sq, add_comm]
  rfl

/-- **Boundedness on smooth sections**: `‖γ f‖ ≤ √K ‖graph f‖`. -/
theorem norm_traceSmooth_le (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖traceSmooth c P A H f‖ ≤
      Real.sqrt (traceConst c P A H) * ‖graphOfSmoothLinear P A H f‖ := by
  rw [graphOfSmoothLinear_apply]
  have hE := norm_sq_graphOfSmooth P A H f
  have hK := traceConst_nonneg c P A H
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun S => ?_
  have h := sum_norm_sq_traceCoord_le c P A H f S
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, Real.sq_sqrt hK, hE]
  exact h

/-- **The trace on the completed graph** (complex-linear, bounded). -/
def traceGraph : complexFibreIntegratedGlobalGraph 𝔛 P A H →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (traceSmooth c P A H).extendOfNorm (graphOfSmoothLinear P A H)

theorem graphOfSmoothLinear_denseRange : DenseRange (graphOfSmoothLinear P A H) :=
  complexFibreIntegratedGlobalGraphOfSmooth_denseRange 𝔛 P A H

theorem traceGraph_ofSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    traceGraph c P A H (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) =
      traceSmooth c P A H f :=
  LinearMap.extendOfNorm_eq (graphOfSmoothLinear_denseRange P A H)
    ⟨_, norm_traceSmooth_le c P A H⟩ f

theorem norm_traceGraph_le (u : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ‖traceGraph c P A H u‖ ≤ Real.sqrt (traceConst c P A H) * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (graphOfSmoothLinear_denseRange P A H) _
    (norm_traceSmooth_le c P A H) u

end ArithCoh.Jorgenson.Gluing.NeckTrace
