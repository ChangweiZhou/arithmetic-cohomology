module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyFamily
public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyGram
public import RequestProject.Archimedean.ComplexFibreIntegratedCohomologyDeterminant

/-!
# Variation of the actual L² determinant metric along `H_u = e^{uf} H`

The Dolbeault groups `H⁰`, `H¹` (`ComplexFibreIntegratedH0/H1 P A H`) are the same types for
every metric (the metric is a phantom argument); only their inner products move. For fixed
bases `β` of `H⁰` and `γ` of `H¹` and `t ≠ 0` in `det H⁰ ⊗ (det H¹)⁻¹`:

* `log_l2Norm_sq_lineMetric`: `log ‖t‖²_{L²,H_u} = log |coord_{β,γ} t|² + log det G⁰_u(β)
  − log det G¹_u(γ)` with the actual Gram matrices (`detLineNorm_detLineVector_sq`).
* `linePairing_lineMetric`: the L² pairing of `(A, H_u)` is the pairing of `(e^{uf}A, H)`, so
  `hasDerivAt_linePairing_lineMetric`: `d/du ⟨s,s'⟩_{H_u} = ⟨s, f s'⟩_{H_u}` (chart form).
* `hasDerivAt_h0Gram`: the entries of the actual `H⁰` Gram matrix `G⁰_u(β)` are
  differentiable in `u` with derivative `∑_k ∫ f_k · (pairing density of (A,H_u))`.
* `hasDerivAt_log_l2Norm_sq_lineMetric`: **variation of the L² metric**
  `d/du log‖t‖²_{L²,H_u} = Re tr(G⁰⁻¹G⁰') − Re tr(G¹⁻¹G¹') = Z⁰(u) − Z¹(u)`; the `H⁰` part is
  proved, the entries of the `H¹` Gram matrix (harmonic representatives move with `H_u`) are
  assumed differentiable with derivative `G¹'` (hypothesis `hG1`; by the envelope property of
  the harmonic projection, `G¹'_{ij} = ⟨h_i, f h_j⟩_{H_u}` for the harmonic representatives).
* `zeroTrace0_of_orthonormal`: at a `u`-orthonormal basis `Z⁰(u) = ∑_i Re⟨e_i, f e_i⟩_u`
  (`Tr(f P_{H⁰})`).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Jorgenson.DeligneLineAnomaly ArithCoh.FiniteHermitian

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance lineAnomalyL2PointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-! ### The L² pairing along the line family -/

theorem ComplexFibreSmoothWeight.linePairingDensity_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P A (W.lineMetric H u) f g i z =
      complexFibreSupportedLinePairingDensity C σ hSmooth L P (W.conformalArea A u) H f g i z := by
  simp only [complexFibreSupportedLinePairingDensity, ComplexFibreSmoothWeight.lineMetric,
    ComplexFibreSmoothWeight.conformalArea]
  congr 3
  ring_nf

/-- The mass form of `(A, e^{uf}H)` is the mass form of `(e^{uf}A, H)`. -/
theorem ComplexFibreSmoothWeight.linePairing_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A (W.lineMetric H u) f g =
      complexFibreIntegratedLinePairing C σ hSmooth L P (W.conformalArea A u) H f g := by
  unfold complexFibreIntegratedLinePairing
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
  exact W.linePairingDensity_lineMetric P A H u f g i z

/-- **First variation of the mass form along `H_u`**:
`d/du ⟨s, s'⟩_{H_u} = ∑_i ∫ f_i · (pairing density of (A, H_u))`, i.e. `⟨s, f s'⟩_{H_u}`. -/
theorem ComplexFibreSmoothWeight.hasDerivAt_linePairing_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (u₀ : ℝ) :
    HasDerivAt (fun u => complexFibreIntegratedLinePairing C σ hSmooth L P A (W.lineMetric H u) f g)
      (∑ i : P.frames, ∫ z, (W.chart i.val z : ℂ) *
        complexFibreSupportedLinePairingDensity C σ hSmooth L P A (W.lineMetric H u₀) f g i z) u₀ := by
  have h := W.conformal_pairing_hasDerivAt P A H f g u₀
  simp_rw [← W.linePairingDensity_lineMetric P A H u₀ f g] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  exact W.linePairing_lineMetric P A H u f g

/-! ### The `H⁰` Gram matrix -/

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "IH1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H

/-- The holomorphic section representing a class of `H⁰` (metric independent). -/
def complexFibreH0Section (x : IH0) : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ :=
  (complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P A H x).val

/-- The actual Gram matrix of a fixed family `β` in `H⁰` for the metric `H_u`. -/
def ComplexFibreSmoothWeight.h0Gram (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ}
    (β : Fin n → IH0) (u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => complexFibreIntegratedLinePairing C σ hSmooth L P A (W.lineMetric H u)
    (complexFibreH0Section P A H (β i)) (complexFibreH0Section P A H (β j))

/-- The Gram matrix in the inner product of `H⁰` at `H_u` is `h0Gram`. -/
theorem ComplexFibreSmoothWeight.gram_h0_lineMetric (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (β : Fin n → IH0) (u : ℝ) :
    gram (V := ComplexFibreIntegratedH0 C σ hSmooth L P A (W.lineMetric H u)) β =
      W.h0Gram P A H β u := rfl

/-- **The entries of the `H⁰` Gram matrix are differentiable along `H_u`.** -/
theorem ComplexFibreSmoothWeight.hasDerivAt_h0Gram (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (β : Fin n → IH0) (u : ℝ) (i j : Fin n) :
    HasDerivAt (fun v => W.h0Gram P A H β v i j)
      (∑ k : P.frames, ∫ z, (W.chart k.val z : ℂ) *
        complexFibreSupportedLinePairingDensity C σ hSmooth L P A (W.lineMetric H u)
          (complexFibreH0Section P A H (β i)) (complexFibreH0Section P A H (β j)) k z) u :=
  W.hasDerivAt_linePairing_lineMetric P A H _ _ u

/-- The `H⁰` derivative matrix `G⁰'_u`. -/
def ComplexFibreSmoothWeight.h0GramDeriv (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ}
    (β : Fin n → IH0) (u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ k : P.frames, ∫ z, (W.chart k.val z : ℂ) *
    complexFibreSupportedLinePairingDensity C σ hSmooth L P A (W.lineMetric H u)
      (complexFibreH0Section P A H (β i)) (complexFibreH0Section P A H (β j)) k z

/-- `Z⁰(u) = Re tr(G⁰_u⁻¹ G⁰'_u)` (`= Tr(f P_{H⁰})` in the metric `H_u`). -/
def ComplexFibreSmoothWeight.zeroTrace0 (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ}
    (β : Fin n → IH0) (u : ℝ) : ℝ :=
  ((W.h0Gram P A H β u)⁻¹ * W.h0GramDeriv P A H β u).trace.re

/-- At a basis that is orthonormal for `H_u`, `Z⁰(u) = ∑_i Re ⟨e_i, f e_i⟩_{H_u}`. -/
theorem ComplexFibreSmoothWeight.zeroTrace0_of_orthonormal
    (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ} (β : Fin n → IH0) (u : ℝ)
    (hβ : W.h0Gram P A H β u = 1) :
    W.zeroTrace0 P A H β u = ∑ i, (W.h0GramDeriv P A H β u i i).re :=
  trace_inv_mul_of_eq_one _ hβ

/-! ### The L² determinant norm along the family -/

/-- **The actual L² determinant norm in fixed bases** for the metric `H_u`:
`log‖t‖²_{L²,H_u} = log|coord t|² + log det G⁰_u(β) − log det G¹_u(γ)`. -/
theorem ComplexFibreSmoothWeight.log_l2Norm_sq_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
        (W.lineMetric H u) t ^ 2) =
      Real.log (‖detLineCoordinate β γ t‖ ^ 2) + Real.log (W.h0Gram P A H β u).det.re -
        Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H u))
          γ).det.re := by
  set e0 := complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)
  set e1 := complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)
  have hc : detLineCoordinate β γ t ≠ 0 := by
    intro h
    apply ht
    rw [← detLineVector_reconstruct β γ t, h, zero_smul]
  have hnorm : complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
      (W.lineMetric H u) t ^ 2 =
      ‖detLineCoordinate β γ t‖ ^ 2 *
        ((W.h0Gram P A H β u).det.re /
          (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H u)) γ).det.re) := by
    unfold complexFibreIntegratedCohomologyDeterminantNorm
    conv_lhs => rw [← detLineVector_reconstruct β γ t]
    rw [detLineNorm_smul, mul_pow, detLineNorm_detLineVector_sq e0 e1 β γ]
    rfl
  have h0 : 0 < (W.h0Gram P A H β u).det.re := by
    rw [← W.gram_h0_lineMetric P A H β u]
    exact det_gram_basis_pos e0 β
  have h1 : 0 < (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H u))
      γ).det.re := det_gram_basis_pos e1 γ
  have hc2 : 0 < ‖detLineCoordinate β γ t‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  rw [hnorm, Real.log_mul hc2.ne' (div_pos h0 h1).ne', Real.log_div h0.ne' h1.ne']
  ring

/-- **Variation of the L² determinant metric along `H_u`.** With the `H⁰` Gram derivative
proved (`hasDerivAt_h0Gram`) and the `H¹` Gram entries differentiable with derivative `G1'`:
`d/du log‖t‖²_{L²,H_u} = Z⁰(u) − Re tr(G¹_u⁻¹ G1')`. -/
theorem ComplexFibreSmoothWeight.hasDerivAt_log_l2Norm_sq_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    (G1' : Matrix (Fin (Module.finrank ℂ IH1)) (Fin (Module.finrank ℂ IH1)) ℂ)
    (hG1 : ∀ i j, HasDerivAt (fun v => gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A
      (W.lineMetric H v)) γ i j) (G1' i j) u) :
    HasDerivAt (fun v => Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
        (W.lineMetric H v) t ^ 2))
      (W.zeroTrace0 P A H β u -
        ((gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H u)) γ)⁻¹ *
          G1').trace.re) u := by
  set e0 := complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)
  set e1 := complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)
  have hfun : (fun v => Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
      (W.lineMetric H v) t ^ 2)) = fun v => Real.log (‖detLineCoordinate β γ t‖ ^ 2) +
        Real.log ((W.h0Gram P A H β v).det.re /
          (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H v)) γ).det.re) := by
    funext v
    rw [W.log_l2Norm_sq_lineMetric P A H v β γ ht]
    have h0 : 0 < (W.h0Gram P A H β v).det.re := by
      rw [← W.gram_h0_lineMetric P A H β v]
      exact det_gram_basis_pos
        (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A (W.lineMetric H v)) β
    have h1 := det_gram_basis_pos
      (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A (W.lineMetric H v)) γ
    erw [Real.log_div h0.ne' h1.ne']
    rw [add_sub_assoc]
    rfl
  rw [hfun]
  have hr0 : (W.h0Gram P A H β u).det = (((W.h0Gram P A H β u).det.re : ℝ) : ℂ) := by
    rw [← W.gram_h0_lineMetric P A H β u]
    exact det_gram_ofReal e0 β
  have hp0 : 0 < (W.h0Gram P A H β u).det.re := by
    rw [← W.gram_h0_lineMetric P A H β u]
    exact det_gram_basis_pos e0 β
  have h := hasDerivAt_log_gram_ratio (G0 := W.h0Gram P A H β)
    (G1 := fun v => gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H v)) γ)
    (G0' := W.h0GramDeriv P A H β u) (G1' := G1')
    (fun i j => W.hasDerivAt_h0Gram P A H β u i j) hG1 hr0 hp0
    (det_gram_ofReal e1 γ) (det_gram_basis_pos e1 γ)
  have := h.const_add (Real.log (‖detLineCoordinate β γ t‖ ^ 2))
  simpa only [zero_add] using this

end ArithCoh.Archimedean
