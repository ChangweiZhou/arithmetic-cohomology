module

public import RequestProject.Jorgenson.ForwardDeligneSerreDualIsometry
public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyUnconditional

/-!
# The analytic Serre identification on X_σ and the `hH1` input of the BGS line anomaly

With the derivative frame atlas `Dat` of `omegaAdj` (taken as hypothesis) and data `(P, A, H)`
on `L`, the dual data on `L' = arithmeticSerreTarget C L hL = ω ⊗ L⁻¹` are
`P' = serrePartition`, `A' = serreArea A` (the area density `A`) and `H' = serreMetric A H`
(the metric `(A H)⁻¹`). This file proves:

* `serreDualH0_inner`: `H⁰(K ⊗ L⁻¹) ≃ H⁰(X_σ, L')` is an isometry from the L² metric with fibre
  metric `H⁻¹` (`complementaryL2Pairing P H`) to the actual `H⁰` metric of `(L', P', A', H')`;
* `serreDualMap`, `serreDualMap_inner`, `serreDualMap_norm`: **analytic Serre duality**
  `H¹(X_σ, L) ≅ conj H⁰(X_σ, L')` (harmonic representative `α ↦ H·conj α`, a holomorphic
  section of `K ⊗ L⁻¹`), conjugate-linear and isometric for the L² metrics with dual data,
  normalization constant `1` in the branch's `dx dy` normalization
  (`⟪Φ u, Φ v⟫ = ⟪v, u⟫`; in Deligne's `1/π` normalization both sides scale by `1/π`);
* `gram_serreDual_h0`: Gram matrices of `H⁰(L')` are complementary L² Gram matrices;
* `log_gram_h1_sub_eq_log_gram_serreDual_sub`: the Serre isometry on Gram determinants
  `log det G¹_{A,H₁}(γ) − log det G¹_{A,H}(γ) = log det G⁰_{L',(AH)⁻¹}(β') − log det G⁰_{L',(AH₁)⁻¹}(β')`;
* `serreWeight`: the weight `f` read on `L'`; `lineMetric_serreMetric_weight`: `e^f (A e^f H)⁻¹`
  is `(A H)⁻¹` on every chart;
* `LineSerreDual.ofSerreData`: an inhabitant of `LineSerreDual P A H W` built from the actual
  `(L', P', A', (A e^f H)⁻¹, f)`, with the determinant and chart-integral identities as the only
  remaining inputs; `hH1_ofSerreData`: the `hH1` hypothesis of `spectralNorm_lineMetric_final`
  holds for it;
* `spectralNorm_lineMetric_serreData`: the BGS anomaly for `H ↦ e^f H` with `hH1` discharged.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.DeligneLineAnomaly
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

namespace ArithCoh.Jorgenson.DeligneSerreDual

set_option synthInstance.maxHeartbeats 400000

/-! ### Metric congruence of the integrated line pairing -/

section Congr

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {M : C.X.Modules}

local instance serreDualAnomalyCongrPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The integrated line pairing only depends on the values of the metric on the chart
targets. -/
theorem linePairing_congr_metric (P : ComplexFibreFiniteFramePartition C σ hSmooth M)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth M)
    {H₁ H₂ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth M}
    (h : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth M i).target →
      H₁.weight i z = H₂.weight i z)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth M ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth M P A H₁ f g =
      complexFibreIntegratedLinePairing C σ hSmooth M P A H₂ f g := by
  classical
  unfold complexFibreIntegratedLinePairing
  refine Finset.sum_congr rfl (fun i _ => integral_congr_ae (Eventually.of_forall (fun z => ?_)))
  unfold complexFibreSupportedLinePairingDensity
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth M i.val).target
  · rw [h i.val z hz]
  · unfold complexFibrePartitionChartWeight
    rw [if_neg hz, zero_smul, zero_smul]

end Congr

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Ls" => arithmeticSerreTarget C L hL
local notation "χ" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth L
local notation "χ'" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
  (arithmeticSerreTarget C L hL)
local notation "sA" => auxSerre C σ L hL hSmooth Dat
local notation "bA" => auxBase C σ L hL hSmooth Dat
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections
  C.toProjectiveFlatRelativeCurve σ hSmooth L
local notation "𝒫'" => serrePartition C σ L hL hSmooth Dat
local notation "𝒜'" => serreArea C σ L hL hSmooth Dat A
local notation "IH0'" H₀:max => ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
  (arithmeticSerreTarget C L hL) (serrePartition C σ L hL hSmooth Dat)
  (serreArea C σ L hL hSmooth Dat A) (serreMetric C σ L hL hSmooth Dat A H₀)
local notation "IH1" => ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H

local instance serreDualAnomalyPointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-! ### The analytic Serre identification -/

/-- `H⁰(K ⊗ L⁻¹) ≃ H⁰(X_σ, L')` with the dual data `(P', A, (A H)⁻¹)` on `L'`. -/
abbrev serreDualH0Equiv : Comp ≃ₗ[ℂ] IH0' H :=
  complementaryEquivSerreTargetIntegratedH0 C σ L hL hSmooth Dat 𝒫' 𝒜'
    (serreMetric C σ L hL hSmooth Dat A H)

/-- **Degree-zero Serre isometry.** -/
theorem serreDualH0_inner (t t' : Comp) :
    ⟪serreDualH0Equiv C σ L hL hSmooth Dat A H t, serreDualH0Equiv C σ L hL hSmooth Dat A H t'⟫_ℂ =
      DeligneSerre.complementaryL2Pairing C₀ σ hSmooth L P H t t' :=
  serreTarget_linePairing_eq C σ L hL hSmooth Dat 𝒫' P A H
    (fun j hj => (exists_serrePartition C σ L hL hSmooth Dat).choose_spec j hj) t t'

/-- **Analytic Serre duality** `H¹(X_σ, L) ≅ conj H⁰(X_σ, L')`: the harmonic representative
`α` of a class goes to the holomorphic section `H·conj α` of `K ⊗ L⁻¹ = L'`. -/
def serreDualMap : IH1 ≃ₗ⋆[ℂ] IH0' H :=
  (complexFibreIntegratedH1EquivComplementaryHolomorphic C₀ σ hSmooth L H P A).trans
    (serreDualH0Equiv C σ L hL hSmooth Dat A H)

/-- **The Serre identification is a conjugate-linear isometry for the L² metrics with dual
data:** `⟪Φ u, Φ v⟫_{H⁰(L',P',A,(AH)⁻¹)} = ⟪v, u⟫_{H¹(L,P,A,H)}`. -/
theorem serreDualMap_inner (u v : IH1) :
    ⟪serreDualMap C σ L hL hSmooth Dat P A H u, serreDualMap C σ L hL hSmooth Dat P A H v⟫_ℂ =
      ⟪v, u⟫_ℂ := by
  unfold serreDualMap
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, serreDualH0_inner,
    ← DeligneSerre.inner_complementaryEquiv_symm C₀ σ hSmooth L P A H, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

theorem serreDualMap_norm (u : IH1) :
    ‖serreDualMap C σ L hL hSmooth Dat P A H u‖ = ‖u‖ := by
  have h := serreDualMap_inner C σ L hL hSmooth Dat P A H u u
  have h1 : ‖serreDualMap C σ L hL hSmooth Dat P A H u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, h]
  have := norm_nonneg (serreDualMap C σ L hL hSmooth Dat P A H u)
  have := norm_nonneg u
  nlinarith [sq_nonneg (‖serreDualMap C σ L hL hSmooth Dat P A H u‖ - ‖u‖),
    sq_nonneg (‖serreDualMap C σ L hL hSmooth Dat P A H u‖ + ‖u‖)]

/-! ### Gram determinants -/

/-- The Gram matrix of a family of `H⁰(L')` (dual data of `(A, H)`) is the complementary L² Gram
matrix of the corresponding complementary sections. -/
theorem gram_serreDual_h0 (β' : Fin (Module.finrank ℂ IH1) → IH0' H) :
    gram β' = gram (compL2Family C₀ σ hSmooth L P A H
      (fun i => (serreDualH0Equiv C σ L hL hSmooth Dat A H).symm (β' i))) := by
  ext i j
  simp only [gram, Matrix.of_apply]
  rw [DeligneSerre.complementaryL2_inner_eq]
  conv_lhs => rw [← (serreDualH0Equiv C σ L hL hSmooth Dat A H).apply_symm_apply (β' i),
    ← (serreDualH0Equiv C σ L hL hSmooth Dat A H).apply_symm_apply (β' j)]
  rw [serreDualH0_inner C σ L hL hSmooth Dat P A H]
  rfl

/-- **Serre isometry on Gram determinants, with `H⁰(L')`.** For metric data `(A, H)` and
`(A, H₁)` on `L` (same `P`), a basis `γ` of `H¹(L)` and a basis `β'` of `H⁰(L')`:
`log det G¹_{A,H₁}(γ) − log det G¹_{A,H}(γ) = log det G⁰_{(AH)⁻¹}(β') − log det G⁰_{(AH₁)⁻¹}(β')`. -/
theorem log_gram_h1_sub_eq_log_gram_serreDual_sub
    (H₁ : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    (β' : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ (IH0' H)) :
    Real.log (gram (V := ComplexFibreIntegratedH1 C₀ σ hSmooth L P A H₁) γ).det.re -
        Real.log (gram (V := IH1) γ).det.re =
      Real.log (gram (V := IH0' H) β').det.re - Real.log (gram (V := IH0' H₁) β').det.re := by
  have h := log_gram_h1_sub_eq_log_gram_complementary_sub C₀ σ hSmooth L P A H A H₁ γ
    (β'.map (serreDualH0Equiv C σ L hL hSmooth Dat A H).symm)
  rw [gram_serreDual_h0 C σ L hL hSmooth Dat P A H β',
    gram_serreDual_h0 C σ L hL hSmooth Dat P A H₁ β']
  simpa only [Module.Basis.map_apply] using h

/-! ### The weight `f` on `L'` and the line-metric family of `L'` -/

include Dat in
/-- The smooth weight `f` read on `L'` (same function on X_σ). -/
def serreWeight (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L) :
    ComplexFibreSmoothWeight C₀ σ hSmooth Ls where
  fn := W.fn
  smooth i := by
    apply contDiffOn_of_locally_contDiffOn
    intro z₀ hz₀
    set p := (χ' i).symm z₀
    let T := (χ' i).symm.trans (χ' (sA p))
    refine ⟨T.source, T.open_source, ⟨hz₀, auxSerre_mem_source C σ L hL hSmooth Dat p⟩, ?_⟩
    have hT : ContDiffOn ℝ ∞ T T.source :=
      ((complexFibreLineFrameChart_transition_analyticOnNhd C₀ σ hSmooth Ls i (sA p)
        ).contDiffOn_of_completeSpace).restrict_scalars ℝ
    have hmap : Set.MapsTo T T.source (χ (bA p)).target := fun z hz => (χ' (sA p)).map_source hz.2
    have h := (W.smooth (bA p)).comp hT hmap
    refine (h.mono Set.inter_subset_right).congr (fun z hz => ?_)
    change W.fn ((χ' i).symm z) = W.fn ((χ' (sA p)).symm ((χ' (sA p)) ((χ' i).symm z)))
    exact congrArg W.fn ((χ' (sA p)).left_inv hz.2.2).symm
  bound := W.bound
  bound_nonneg := W.bound_nonneg
  abs_le := W.abs_le

theorem serreWeight_chart (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L)
    (p : ComplexRationalPoint C₀ σ) (z : ℂ) :
    (serreWeight C σ L hL hSmooth Dat W).chart (sA p) z = W.chart (bA p) z := by
  classical
  unfold ComplexFibreSmoothWeight.chart
  rfl

/-- **The line-metric family of `L'` at `u = 1` is the dual of `(A, H)`:** on every chart of `L'`,
`e^f · (A e^f H)⁻¹ = (A H)⁻¹`. -/
theorem lineMetric_serreMetric_weight
    (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C₀ σ Ls) {z : ℂ} (hz : z ∈ (χ' i).target) :
    ((serreWeight C σ L hL hSmooth Dat W).lineMetric
        (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) 1).weight i z =
      (serreMetric C σ L hL hSmooth Dat A H).weight i z := by
  refine metric_weight_eq_ext _ (serreMetricSub C σ L hL hSmooth Dat A H) (fun p y hy => ?_) i hz
  change Real.exp (1 * (serreWeight C σ L hL hSmooth Dat W).chart (sA p) y) *
      (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)).weight (sA p) y =
    (A.weight (bA p) y * H.weight (bA p) y)⁻¹
  rw [serreMetric_weight_auxSerre C σ L hL hSmooth Dat A _ p hy, serreWeight_chart]
  change Real.exp (1 * W.chart (bA p) y) *
      (A.weight (bA p) y * (Real.exp (1 * W.chart (bA p) y) * H.weight (bA p) y))⁻¹ = _
  have he := (Real.exp_pos (1 * W.chart (bA p) y)).ne'
  have hA := (A.positive (bA p) y hy).ne'
  have hH := (H.positive (bA p) y hy).ne'
  field_simp

/-! ### The Serre-dual realization of the line-metric change -/

/-- The inputs of `LineSerreDual` not supplied here, stated for the actual dual data
`(L', P', A, (A e^f H)⁻¹, f)`: the determinant identities (Serre/Hodge-star spectral
identification) and the chart-integral identities (partition independence). -/
structure SerreDualRemaining
    (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L) : Prop where
  det_conformal : complexFibreIntegratedZetaDeterminant C₀ σ hSmooth L P
      (W.conformalArea A 1) H =
    complexFibreIntegratedZetaDeterminant C₀ σ hSmooth Ls 𝒫'
      ((serreWeight C σ L hL hSmooth Dat W).conformalArea 𝒜' 1)
      (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1))
  det_line : complexFibreIntegratedZetaDeterminant C₀ σ hSmooth L P A (W.lineMetric H 1) =
    complexFibreIntegratedZetaDeterminant C₀ σ hSmooth Ls 𝒫' 𝒜'
      (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1))
  curv : (complexFibreWeightedCurvatureIntegral C₀ σ hSmooth Ls 𝒫' 𝒜'
      ((serreWeight C σ L hL hSmooth Dat W).charts 𝒫')).re =
    (complexFibreWeightedCurvatureIntegral C₀ σ hSmooth L P A (W.charts P)).re
  lap : ((serreWeight C σ L hL hSmooth Dat W).weightedLaplacianIntegral 𝒫'
      ((serreWeight C σ L hL hSmooth Dat W).charts 𝒫')).re =
    (W.weightedLaplacianIntegral P (W.charts P)).re
  lineLog : (complexFibreWeightedHeatLineLogIntegral C₀ σ hSmooth Ls 𝒫'
      (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1))
      ((serreWeight C σ L hL hSmooth Dat W).charts 𝒫')).re =
    2 * (complexFibreWeightedCurvatureIntegral C₀ σ hSmooth L P A (W.charts P)).re -
      (complexFibreWeightedHeatLineLogIntegral C₀ σ hSmooth L P H (W.charts P)).re -
      (W.weightedLaplacianIntegral P (W.charts P)).re

/-- **An inhabitant of `LineSerreDual P A H W`** from the actual dual data
`(L', P', A, (A e^f H)⁻¹, f)`; the determinant identities and the chart-integral identities are
the remaining inputs. -/
def LineSerreDual.ofSerreData
    (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L)
    (R : SerreDualRemaining C σ L hL hSmooth Dat P A H W) : LineSerreDual P A H W where
  L' := Ls
  P' := 𝒫'
  A' := 𝒜'
  H' := serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)
  W' := serreWeight C σ L hL hSmooth Dat W
  fn_eq := rfl
  det_conformal := R.det_conformal
  det_line := R.det_line
  curv := R.curv
  lap := R.lap
  lineLog := R.lineLog

/-! ### The `hH1` input -/

omit [NumberField K] in
theorem det_gram_reindex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m n : ℕ}
    (b : Fin m → V) (e : Fin m ≃ Fin n) : (gram (b ∘ e.symm)).det = (gram b).det := by
  have : gram (b ∘ e.symm) = (gram b).submatrix e.symm e.symm := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply]
  rw [this, Matrix.det_submatrix_equiv_self]

theorem finrank_serreDual_h0 :
    Module.finrank ℂ (IH0' H) = Module.finrank ℂ IH1 :=
  (serreDualH0Equiv C σ L hL hSmooth Dat A H).finrank_eq.symm.trans
    (complexFibreComplementaryHolomorphic_finrank_eq_h1 C₀ σ hSmooth L P A H)

variable (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L)

/-- The `L'`-Gram matrix at `u = 1` of the line-metric family `e^{uf}(A e^f H)⁻¹` is the Gram
matrix for the dual metric `(A H)⁻¹`. -/
theorem h0Gram_one_serre {n : ℕ} (β' : Fin n → IH0' (W.lineMetric H 1)) :
    (serreWeight C σ L hL hSmooth Dat W).h0Gram 𝒫' 𝒜'
        (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) β' 1 =
      gram (V := IH0' H) β' := by
  ext i j
  simp only [ComplexFibreSmoothWeight.h0Gram, gram, Matrix.of_apply]
  exact linePairing_congr_metric _ _
    (fun k z hz => lineMetric_serreMetric_weight C σ L hL hSmooth Dat A H W k hz) _ _

theorem h0Gram_zero_serre {n : ℕ} (β' : Fin n → IH0' (W.lineMetric H 1)) :
    (serreWeight C σ L hL hSmooth Dat W).h0Gram 𝒫' 𝒜'
        (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) β' 0 =
      gram (V := IH0' (W.lineMetric H 1)) β' := by
  ext i j
  simp only [ComplexFibreSmoothWeight.h0Gram, gram, Matrix.of_apply]
  rw [ComplexFibreSmoothWeight.lineMetric_zero]
  rfl

/-- The identification `H⁰(K ⊗ L⁻¹) ≃ H⁰(L')` does not depend on the metric data. -/
theorem serreDualH0Equiv_symm_congr
    (H₁ : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)
    (x : IH0' H₁) :
    (serreDualH0Equiv C σ L hL hSmooth Dat A H).symm x =
      (serreDualH0Equiv C σ L hL hSmooth Dat A H₁).symm x := by
  unfold serreDualH0Equiv complementaryEquivSerreTargetIntegratedH0
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  have h : complexFibreIntegratedH0EquivSmoothKernel C₀ σ hSmooth Ls 𝒫' 𝒜'
      (serreMetric C σ L hL hSmooth Dat A H) x =
    complexFibreIntegratedH0EquivSmoothKernel C₀ σ hSmooth Ls 𝒫' 𝒜'
      (serreMetric C σ L hL hSmooth Dat A H₁) x := rfl
  rw [h]

/-- **`hH1` for the actual Serre-dual data**, in the exact form of the hypothesis of
`spectralNorm_lineMetric_final` / `spectralNorm_lineMetric_unconditional`. -/
theorem hH1_serre
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    (β' : Module.Basis (Fin (Module.finrank ℂ (IH0' (W.lineMetric H 1)))) ℂ
      (IH0' (W.lineMetric H 1))) :
    Real.log (gram (V := ComplexFibreIntegratedH1 C₀ σ hSmooth L P A (W.lineMetric H 1))
          γ).det.re - Real.log (gram (V := IH1) γ).det.re =
      Real.log ((serreWeight C σ L hL hSmooth Dat W).h0Gram 𝒫' 𝒜'
          (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) β' 1).det.re -
        Real.log ((serreWeight C σ L hL hSmooth Dat W).h0Gram 𝒫' 𝒜'
          (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) β' 0).det.re := by
  have hm : Module.finrank ℂ (IH0' (W.lineMetric H 1)) = Module.finrank ℂ IH1 :=
    finrank_serreDual_h0 C σ L hL hSmooth Dat P A (W.lineMetric H 1)
  let e := finCongr hm
  let e₁ := serreDualH0Equiv C σ L hL hSmooth Dat A (W.lineMetric H 1)
  let βc : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ Comp := (β'.map e₁.symm).reindex e
  have hβc : ∀ i, βc i = e₁.symm (β' (e.symm i)) := fun i => by
    simp only [βc, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have h := log_gram_h1_sub_eq_log_gram_complementary_sub C₀ σ hSmooth L P A H A
    (W.lineMetric H 1) γ βc
  rw [h0Gram_one_serre, h0Gram_zero_serre]
  have g0 : (gram (V := IH0' H) β').det =
      (gram (compL2Family C₀ σ hSmooth L P A H βc)).det := by
    rw [← det_gram_reindex (V := IH0' H) (⇑β') e,
      gram_serreDual_h0 C σ L hL hSmooth Dat P A H]
    congr 3
    funext i
    rw [hβc]
    rfl
  have g1 : (gram (V := IH0' (W.lineMetric H 1)) β').det =
      (gram (compL2Family C₀ σ hSmooth L P A (W.lineMetric H 1) βc)).det := by
    rw [← det_gram_reindex (V := IH0' (W.lineMetric H 1)) (⇑β') e,
      gram_serreDual_h0 C σ L hL hSmooth Dat P A (W.lineMetric H 1)]
    congr 3
    funext i
    rw [hβc]
    rfl
  rw [g0, g1]
  exact h

/-! ### The BGS line anomaly with `hH1` discharged -/

local notation "IH0" => ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H

/-- **The torsion anomaly for `H ↦ e^f H` on X_σ**, with `UniformSeeley` and the Serre isometry
on `H¹` (`hH1`) discharged; the remaining inputs are the frame atlas `Dat` of `omegaAdj` and the
determinant/chart-integral identities `R` of the actual Serre-dual data. -/
theorem spectralNorm_lineMetric_serreData
    (R : SerreDualRemaining C σ L hL hSmooth Dat P A H W)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    (β' : Module.Basis (Fin (Module.finrank ℂ (IH0' (W.lineMetric H 1)))) ℂ
      (IH0' (W.lineMetric H 1)))
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C₀ σ hSmooth L P A H} (ht : t ≠ 0)
    (u : ℝ) (hu : u = 1) :
    2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A
          (W.lineMetric H u) t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A H t)) =
      (W.pfL P H + (W.pfL P H + W.pfd P)) / 2 - W.pfω P A / 2 :=
  W.spectralNorm_lineMetric_unconditional P A H
    (LineSerreDual.ofSerreData C σ L hL hSmooth Dat P A H W R) β γ β'
    (hH1_serre C σ L hL hSmooth Dat P A H W γ β') ht u hu

open ArithCoh.Jorgenson.DeligneAnomaly in
/-- **The proved instance of `bgsTwelve`** with `hH1` discharged. -/
theorem spectralNorm_lineMetric_bgsTwelve_serreData
    (R : SerreDualRemaining C σ L hL hSmooth Dat P A H W)
    {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω] (T : CurveForms ℝ Fun Ω) (cω cL : Ω)
    (fT : Fun) (hpL : T.pair fT cL = W.pfL P H) (hpd : T.pair fT (T.ddc fT) = W.pfd P)
    (hpω : T.pair fT cω = W.pfω P A)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    (β' : Module.Basis (Fin (Module.finrank ℂ (IH0' (W.lineMetric H 1)))) ℂ
      (IH0' (W.lineMetric H 1)))
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C₀ σ hSmooth L P A H} (ht : t ≠ 0)
    (u : ℝ) (hu : u = 1) :
    12 * (2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A
          (W.lineMetric H u) t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A H t))) =
      T.bgsTwelve (cω, 0) (cL, fT) :=
  W.spectralNorm_lineMetric_bgsTwelve_unconditional P A H
    (LineSerreDual.ofSerreData C σ L hL hSmooth Dat P A H W R) T cω cL fT hpL hpd hpω β γ β'
    (hH1_serre C σ L hL hSmooth Dat P A H W γ β') ht u hu

end ArithCoh.Jorgenson.DeligneSerreDual
