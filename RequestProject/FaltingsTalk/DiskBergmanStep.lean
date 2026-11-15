import RequestProject.FaltingsTalk.DiskChartMeasure
import RequestProject.FaltingsTalk.DiskBergmanPoint

/-! # Faltings talk §3, M4b: the Bergman comparison for `μ_can` in a disk coordinate

* `diskForm_lintegral_le_norm_sq`: `∫_{|u|<1} |ω_ψ|² ≤ ‖ω‖²` (restriction to the disk does not
  increase the `L²` norm `(i/2)∫ω∧ω̄`; `diskTransport` with `F = 1_disk`);
* `diskForm_bergman`: `π (1−|u|²)² |ω_ψ(u)|² ≤ ‖ω‖²` (with `bergman_pointwise`);
* `sum_diskForm_le`: for an orthonormal basis `(ω_j)`, `Σ_j |ω_{j,ψ}(u)|² ≤ 1/(π(1−|u|²)²)`
  (`sum_norm_sq_le_of_bound`: take `ω = Σ_j conj(ω_{j,ψ}(u)) ω_j`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ENNReal ComplexConjugate InnerProductSpace

namespace ArithCoh.FaltingsTalk

/-- **Sup argument**: a bound `K |ℓ v|² ≤ ‖v‖²` gives `Σ_j |ℓ(b_j)|² ≤ 1/K`. -/
theorem sum_norm_sq_le_of_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (ℓ : E →ₗ[ℂ] ℂ) {K : ℝ} (hK : 0 < K)
    (h : ∀ v, K * ‖ℓ v‖ ^ 2 ≤ ‖v‖ ^ 2) : ∑ j, ‖ℓ (b j)‖ ^ 2 ≤ 1 / K := by
  set S := ∑ j, ‖ℓ (b j)‖ ^ 2
  set v : E := ∑ j, conj (ℓ (b j)) • b j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hℓ : ℓ v = (S : ℂ) := by
    simp only [v, S, map_sum, map_smul, smul_eq_mul, Complex.conj_mul']
    push_cast; rfl
  have hv : ‖v‖ ^ 2 = S := by
    rw [@norm_sq_eq_re_inner ℂ, b.orthonormal.inner_sum]
    simp only [Complex.conj_conj, Complex.mul_conj', RCLike.re_to_complex, Complex.re_sum, S]
    refine Finset.sum_congr rfl fun j _ => ?_
    norm_cast
  have h1 := h v
  rw [hℓ, hv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hK]
    nlinarith

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance diskBergmanStepTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskBergmanStepMeasurable : MeasurableSpace Pt := borel Pt
local instance diskBergmanStepBorel : BorelSpace Pt := ⟨rfl⟩

local notation "Part" => ComplexFibreFiniteFramePartition C0 σ hSmooth O
local notation "En" => ComplexFibreHolomorphicOneFormEnergySection C0 σ hSmooth

/-- Restricting to an embedded disk does not increase the `L²` norm of a holomorphic form. -/
theorem diskForm_lintegral_le_norm_sq (P : Part) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (v : En P) :
    ∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (Complex.normSq (diskForm ψ v u)) ≤
      ENNReal.ofReal (‖v‖ ^ 2) := by
  classical
  set F : Pt → ℝ≥0∞ := ψ.chart.source.indicator 1
  have hF : Measurable F := measurable_one.indicator ψ.chart.open_source.measurableSet
  have hT := diskTransport P (fun _ : Unit => (v : ComplexFibreUnitCorrectedHolomorphicOneForms
    C0 σ hSmooth)) ψ F hF (fun p hp => indicator_of_notMem hp _)
  simp only [diskFormSq, Finset.univ_unique, Finset.sum_singleton] at hT
  have hball : ∀ u ∈ ball (0 : ℂ) 1, F (ψ.chart.symm u) = 1 := by
    intro u hu
    have : u ∈ ψ.chart.target := by rw [ψ.target_eq]; exact hu
    exact indicator_of_mem (ψ.chart.map_target this) _
  rw [← setLIntegral_congr_fun measurableSet_ball
    (fun u hu => by rw [hball u hu, mul_one] :
      ∀ u ∈ ball (0 : ℂ) 1, ENNReal.ofReal (Complex.normSq (diskForm ψ v u)) * F (ψ.chart.symm u) =
        ENNReal.ofReal (Complex.normSq (diskForm ψ v u))), ← hT]
  -- the partition sum is the energy
  set f : P.frames → ℂ → ℝ := fun k z =>
    complexFibrePartitionChartWeight C0 σ hSmooth O P k z * Complex.normSq (v.val k.val z)
  have hfe : ∀ k z, f k z = (complexFibreSupportedHolomorphicOneFormPairingDensity
      C0 σ hSmooth P v v k z).re := by
    intro k z
    simp only [f, complexFibreSupportedHolomorphicOneFormPairingDensity, mul_assoc,
      Complex.conj_mul', Complex.normSq_eq_norm_sq]
    norm_cast
  have hfi : ∀ k, Integrable (f k) := fun k =>
    ((complexFibreSupportedHolomorphicOneFormPairingDensity_integrable C0 σ hSmooth P v v k).re).congr
      (Eventually.of_forall fun z => (hfe k z).symm)
  have hf0 : ∀ k z, 0 ≤ f k z := fun k z =>
    mul_nonneg (complexFibrePartitionChartWeight_nonneg C0 σ hSmooth O P k z) (Complex.normSq_nonneg _)
  have hnorm : ‖v‖ ^ 2 = ∑ k, ∫ z, f k z := by
    rw [@norm_sq_eq_re_inner ℂ, complexFibreHolomorphicOneFormEnergySection_inner,
      complexFibreHolomorphicOneFormPairing, RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← RCLike.re_to_complex, ← integral_re
      (complexFibreSupportedHolomorphicOneFormPairingDensity_integrable C0 σ hSmooth P v v k)]
    exact integral_congr_ae (Eventually.of_forall fun z => (hfe k z).symm)
  rw [hnorm, ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg (hf0 k))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (hf0 k))]
  refine lintegral_mono fun z => ?_
  exact mul_le_of_le_one_right (zero_le _) (indicator_le_self' (fun _ _ => zero_le _) _)

/-- The disk evaluation `ω ↦ ω_ψ(u)` as a linear functional. -/
def diskFormEval (P : Part) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (u : ℂ) :
    En P →ₗ[ℂ] ℂ where
  toFun v := diskForm ψ v u
  map_add' v w := diskForm_add ψ v w u
  map_smul' c v := diskForm_smul ψ c v u

/-- **Pointwise Bergman bound for one form.** -/
theorem diskForm_bergman (P : Part) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (v : En P) :
    Real.pi * (1 - ‖u‖ ^ 2) ^ 2 * ‖diskForm ψ v u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := (bergman_pointwise (diskForm_differentiableOn ψ v) hu).trans
    ((le_of_eq (by simp_rw [Complex.normSq_eq_norm_sq])).trans
      (diskForm_lintegral_le_norm_sq P ψ v))
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h

/-- **The Bergman comparison**: `Σ_j |ω_{j,ψ}(u)|² ≤ 1/(π(1−|u|²)²)` for an orthonormal basis. -/
theorem sum_diskForm_le (P : Part) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (En P)) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ∑ j, Complex.normSq (diskForm ψ (b j) u) ≤ 1 / (Real.pi * (1 - ‖u‖ ^ 2) ^ 2) := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hK : 0 < Real.pi * (1 - ‖u‖ ^ 2) ^ 2 := by
    have : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    positivity
  simp_rw [Complex.normSq_eq_norm_sq]
  exact sum_norm_sq_le_of_bound b (diskFormEval P ψ u) hK (diskForm_bergman P ψ hu)

end ArithCoh.FaltingsTalk
