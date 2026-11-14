module

public import RequestProject.Jorgenson.JoLu.ScalarPerpGate

/-!
# R3e on `C⊥` for a frame of any size (e.g. the four real constant modes)

The trace spaces are realified complex spaces, so the constants on the two cut circles span a
**4-dimensional** real space (real and imaginary `n = 0` modes on both circles). The `Fin 2`
`ConstModeFrame` of `ScalarSchurOpGate` removes only the real constants, so its `Ψ` keeps the
`1/λ`-singular imaginary constant block, and `ScalarSchurFrames.abs_Ψ_le` etc. (whose hypothesis
`PerpComparison` then cannot hold with a `λ`-uniform `K`) should **not** be used with it.

This file states the `C⊥` comparison for an orthonormal frame `e : ι → B` of **any** finite size
(intended: `ι = Fin 4`, all constant modes, so that `C⊥` is exactly the `|ν| ≥ 1` modes):

* `frameTrace F e λ = Tr(G R′)`, `G = perpInv e (F.R λ)`;
* **`FramePerpComparison`** and **`FramePerpComparison.abs_frameTrace_sub_le`**:
  `|frameTrace F_f e_f λ − frameTrace F_c e_c λ| ≤ K² a M + K b`;
* `FramePerpComparison.of_full` (uncompressed bounds suffice, `‖Q‖ ≤ 1`);
* **`framePsi`**: `Ψ_m = Σ± frameTrace` for four frame families on the four scalar forms of a
  `ScalarCutData p`; **`abs_framePsi_le`**, **`framePsi_hbound`**, **`framePsi_hlim`** and the
  spin-profile version **`framePsi_fields_of_profile`** (majorant `perpMajorant K₀ M₀ D₀`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold InnerProductSpace
open Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarPerp

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.GluingAssembly
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

section Frames

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
  {ι : Type*} [Fintype ι]

/-- The `C⊥` trace `Tr(G R′(λ))` of a closed form for the frame `e`. -/
def frameTrace (F : ClosedForm V B W) (e : ι → B) (lam : ℝ) : ℝ :=
  trace (perpInv e (F.R lam) * deriv F.R lam)

theorem isUnit_bordered_of_pos (F : ClosedForm V B W) {e : ι → B} (he : Orthonormal ℝ e)
    {lam : ℝ} (hlam : 0 < lam) : IsUnit (bordered e (F.R lam)) := by
  obtain ⟨C, hC, h⟩ := (F.toFormData lam hlam).dtn_lower_bound
  rw [F.R_of_pos hlam]
  exact ScalarSchurOp.isUnit_bordered he hC h

/-- **The `C⊥` comparison at `λ` for frames `e_f`, `e_c` of any size** (`Q = 1 − proj e_f`). -/
def FramePerpComparison (Ff : ClosedForm V B W) (Fc : ClosedForm V' B W') (ef ec : ι → B)
    (lam K M a b : ℝ) : Prop :=
  ‖perpInv ef (Ff.R lam)‖ ≤ K ∧ ‖perpInv ec (Fc.R lam)‖ ≤ K ∧
    traceNorm ((1 - proj ef) * deriv Ff.R lam * (1 - proj ef)) ≤ M ∧
    ∃ U : B ≃ₗᵢ[ℝ] B, (∀ i, U (ec i) = ef i) ∧
      ‖(1 - proj ef) * (Ff.R lam - conjL U (Fc.R lam)) * (1 - proj ef)‖ ≤ a ∧
      traceNorm ((1 - proj ef) * (deriv Ff.R lam - conjL U (deriv Fc.R lam)) *
        (1 - proj ef)) ≤ b

theorem FramePerpComparison.abs_frameTrace_sub_le {Ff : ClosedForm V B W}
    {Fc : ClosedForm V' B W'} {ef ec : ι → B} (hef : Orthonormal ℝ ef) (hec : Orthonormal ℝ ec)
    {lam K M a b : ℝ} (h : FramePerpComparison Ff Fc ef ec lam K M a b) (hlam : 0 < lam)
    (hf : IsNuclear (deriv Ff.R lam)) (hc : IsNuclear (deriv Fc.R lam)) :
    |frameTrace Ff ef lam - frameTrace Fc ec lam| ≤ K ^ 2 * a * M + K * b := by
  obtain ⟨hKf, hKc, hM, U, hU, ha, hb⟩ := h
  have h := abs_trace_perpInv_mul_sub_le U hef hec hU
    (isUnit_bordered_of_pos Ff hef hlam) (isUnit_bordered_of_pos Fc hec hlam) hf hc
  unfold frameTrace
  refine h.trans ?_
  set gf := ‖perpInv ef (Ff.R lam)‖
  set gc := ‖perpInv ec (Fc.R lam)‖
  set α := ‖(1 - proj ef) * (Ff.R lam - conjL U (Fc.R lam)) * (1 - proj ef)‖
  set μ := traceNorm ((1 - proj ef) * deriv Ff.R lam * (1 - proj ef))
  set β := traceNorm ((1 - proj ef) * (deriv Ff.R lam - conjL U (deriv Fc.R lam)) *
    (1 - proj ef))
  have e1 : 0 ≤ gf := norm_nonneg _
  have e2 : 0 ≤ gc := norm_nonneg _
  have e3 : 0 ≤ α := norm_nonneg _
  have e4 : 0 ≤ μ := traceNorm_nonneg _
  have e5 : 0 ≤ β := traceNorm_nonneg _
  have hK0 : 0 ≤ K := e1.trans hKf
  have t1 : gf * α * gc * μ ≤ K * a * K * M :=
    mul_le_mul (mul_le_mul (mul_le_mul hKf ha e3 hK0) hKc e2 (mul_nonneg hK0 (e3.trans ha)))
      hM e4 (mul_nonneg (mul_nonneg hK0 (e3.trans ha)) hK0)
  have t2 : gc * β ≤ K * b := mul_le_mul hKc hb e5 hK0
  nlinarith

theorem FramePerpComparison.of_full {Ff : ClosedForm V B W} {Fc : ClosedForm V' B W'}
    {ef ec : ι → B} (hef : Orthonormal ℝ ef) {lam K M a b : ℝ}
    (hf : IsNuclear (deriv Ff.R lam)) (hc : IsNuclear (deriv Fc.R lam))
    (hKf : ‖perpInv ef (Ff.R lam)‖ ≤ K) (hKc : ‖perpInv ec (Fc.R lam)‖ ≤ K)
    (hM : traceNorm (deriv Ff.R lam) ≤ M) (U : B ≃ₗᵢ[ℝ] B) (hU : ∀ i, U (ec i) = ef i)
    (ha : ‖Ff.R lam - conjL U (Fc.R lam)‖ ≤ a)
    (hb : traceNorm (deriv Ff.R lam - conjL U (deriv Fc.R lam)) ≤ b) :
    FramePerpComparison Ff Fc ef ec lam K M a b :=
  ⟨hKf, hKc, (traceNorm_compress_le hef hf).trans hM, U, hU,
    (norm_compress_le hef _).trans ha,
    (traceNorm_compress_le hef (hf.sub (isNuclear_conjL hc U))).trans hb⟩

end Frames

/-! ### The pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)
  {κ : Type*} [Fintype κ] (e₁ e₀ e₁' e₀' : ℕ → κ → TwoCircleTraceSpace)

/-- `Ψ_m = Σ± Tr(G R′)` for frame families `e₁, e₀, e₁', e₀'` (any size; intended: the four real
constant modes) on the four scalar forms. -/
def framePsi (m : ℕ) (lam : ℝ) : ℝ :=
  frameTrace (D.F₁ m) (e₁ m) lam - frameTrace (D.F₀ m) (e₀ m) lam -
    frameTrace (D.C₁ m) (e₁' m) lam + frameTrace (D.C₀ m) (e₀' m) lam

variable (h₁ : ∀ m, Orthonormal ℝ (e₁ m)) (h₀ : ∀ m, Orthonormal ℝ (e₀ m))
  (h₁' : ∀ m, Orthonormal ℝ (e₁' m)) (h₀' : ∀ m, Orthonormal ℝ (e₀' m))
  (K M a b : ℕ → ℝ → ℝ)
  (hcmp₁ : ∀ m lam, 0 < lam → FramePerpComparison (D.F₁ m) (D.C₁ m) (e₁ m) (e₁' m) lam
    (K m lam) (M m lam) (a m lam) (b m lam))
  (hcmp₀ : ∀ m lam, 0 < lam → FramePerpComparison (D.F₀ m) (D.C₀ m) (e₀ m) (e₀' m) lam
    (K m lam) (M m lam) (a m lam) (b m lam))
include h₁ h₀ h₁' h₀' hcmp₁ hcmp₀

/-- **`|Ψ_m(λ)| ≤ 2 (K² a M + K b)`** on `(0, ∞)`. -/
theorem abs_framePsi_le : ∀ m, ∀ lam ∈ Ioi (0 : ℝ),
    |framePsi D e₁ e₀ e₁' e₀' m lam| ≤
      2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) := by
  intro m lam (hlam : 0 < lam)
  have p₁ := (hcmp₁ m lam hlam).abs_frameTrace_sub_le (h₁ m) (h₁' m) hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSf₁ D m) hlam)
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSc₁ D m) hlam)
  have p₀ := (hcmp₀ m lam hlam).abs_frameTrace_sub_le (h₀ m) (h₀' m) hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSf₀ D m) hlam)
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSc₀ D m) hlam)
  have e : framePsi D e₁ e₀ e₁' e₀' m lam =
      (frameTrace (D.F₁ m) (e₁ m) lam - frameTrace (D.C₁ m) (e₁' m) lam) -
      (frameTrace (D.F₀ m) (e₀ m) lam - frameTrace (D.C₀ m) (e₀' m) lam) := by
    unfold framePsi; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **`hbound`** for the frame `Ψ`. -/
theorem framePsi_hbound {g : ℝ → ℝ} (hdom : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ),
      2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) ≤ g lam) :
    ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |framePsi D e₁ e₀ e₁' e₀' m lam| ≤ g lam := by
  filter_upwards [hdom] with m hm lam hlam
  exact (abs_framePsi_le D e₁ e₀ e₁' e₀' h₁ h₀ h₁' h₀' K M a b hcmp₁ hcmp₀ m lam hlam).trans
    (hm lam hlam)

/-- **`hlim`** for the frame `Ψ`. -/
theorem framePsi_hlim (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto
      (fun m => K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) atTop (𝓝 0)) :
    ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => framePsi D e₁ e₀ e₁' e₀' m lam) atTop (𝓝 0) := by
  intro lam hlam
  have h2 := (hlim lam hlam).const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun m => ?_) h2
  rw [Real.norm_eq_abs]
  exact abs_framePsi_le D e₁ e₀ e₁' e₀' h₁ h₀ h₁' h₀' K M a b hcmp₁ hcmp₀ m lam hlam

end Pair

section Profile

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)
  {κ : Type*} [Fintype κ] (e₁ e₀ e₁' e₀' : ℕ → κ → TwoCircleTraceSpace)

/-- **The four `C⊥` fields from the spin profiles, for frames of any size**: with
`a_m = capPairA ℓ_m T_m`, `b_m = derivDecay ℓ_m T_m D₀`, constant `K₀, M₀`, `ℓ_m ≥ 8`, `T_m ≥ 4`,
`ℓ_m, T_m → ∞`: `g = perpMajorant K₀ M₀ D₀` is integrable, `|Ψ_m| ≤ g` for all `m`, `Ψ_m → 0`. -/
theorem framePsi_fields_of_profile (h₁ : ∀ m, Orthonormal ℝ (e₁ m))
    (h₀ : ∀ m, Orthonormal ℝ (e₀ m)) (h₁' : ∀ m, Orthonormal ℝ (e₁' m))
    (h₀' : ∀ m, Orthonormal ℝ (e₀' m)) (ℓ T : ℕ → ℝ) {K₀ M₀ D₀ : ℝ}
    (hK : 0 ≤ K₀) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
    (hℓ' : Tendsto ℓ atTop atTop) (hT' : Tendsto T atTop atTop)
    (hcmp₁ : ∀ m lam, 0 < lam → FramePerpComparison (D.F₁ m) (D.C₁ m) (e₁ m) (e₁' m) lam
      K₀ M₀ (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam))
    (hcmp₀ : ∀ m lam, 0 < lam → FramePerpComparison (D.F₀ m) (D.C₀ m) (e₀ m) (e₀' m) lam
      K₀ M₀ (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam)) :
    IntegrableOn (perpMajorant K₀ M₀ D₀) (Ioi 0) ∧
    (∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ),
      |framePsi D e₁ e₀ e₁' e₀' m lam| ≤ perpMajorant K₀ M₀ D₀ lam) ∧
    ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => framePsi D e₁ e₀ e₁' e₀' m lam) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  set c := K₀ ^ 2 * M₀ * (64 * π) + K₀ * (16 * π * (320 + 16 * D₀)) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨integrableOn_perpMajorant K₀ M₀ D₀,
    framePsi_hbound D e₁ e₀ e₁' e₀' h₁ h₀ h₁' h₀' (fun _ _ => K₀) (fun _ _ => M₀)
      (fun m lam => capPairA (ℓ m) (T m) lam) (fun m lam => derivDecay (ℓ m) (T m) D₀ lam)
      hcmp₁ hcmp₀ ?_,
    framePsi_hlim D e₁ e₀ e₁' e₀' h₁ h₀ h₁' h₀' (fun _ _ => K₀) (fun _ _ => M₀)
      (fun m lam => capPairA (ℓ m) (T m) lam) (fun m lam => derivDecay (ℓ m) (T m) D₀ lam)
      hcmp₁ hcmp₀ ?_⟩
  · refine Eventually.of_forall fun m lam (hlam : 0 < lam) => ?_
    set φ := (1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam)) with hφ
    have h1 := comparison_le_of_bounds hK le_rfl hM le_rfl (capPairA_nonneg _ _ _)
      (capPairA_le_profile (lam := lam) (hℓ m) (hT m)) (derivDecay_nonneg _ _ lam hD)
      (derivDecay_le (D := D₀) (lam := lam) (hℓ m) (hT m) hD)
    have h2 := sqrtProfile_le hlam
    have e : 2 * (K₀ ^ 2 * M₀ * (64 * π * φ) + K₀ * (16 * π * (320 + 16 * D₀) * φ)) =
        2 * c * φ := by rw [hc]; ring
    rw [e] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * c)
    calc 2 * c * φ ≤ 2 * c * (2 * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) *
          Real.exp (-(2 * Real.sqrt lam))) := this
      _ = perpMajorant K₀ M₀ D₀ lam := by rw [perpMajorant, ← hc]; ring
  · intro lam _
    have ha := tendsto_capPairA hℓ' hT' lam
    have hb := tendsto_derivDecay hℓ' hT' D₀ lam
    have h := ((ha.const_mul (K₀ ^ 2)).mul_const M₀).add (hb.const_mul K₀)
    simpa using h

end Profile

end ArithCoh.Jorgenson.JoLu.ScalarPerp
