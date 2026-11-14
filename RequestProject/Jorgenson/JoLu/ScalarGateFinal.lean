module

public import RequestProject.Jorgenson.JoLu.ScalarLimInf
public import RequestProject.Jorgenson.JoLu.ScalarRateCap
public import RequestProject.Jorgenson.JoLu.ScalarConjForm
public import RequestProject.Jorgenson.JoLu.ScalarHeat
public import RequestProject.Jorgenson.JoLu.ScalarExtDeriv
public import RequestProject.Jorgenson.JoLu.ScalarCmpPair
public import RequestProject.Jorgenson.JoLu.ScalarFourFrame

/-!
# The scalar matched gate from the neck residual alone

All committed scalar pieces assembled into `ScalarAssembly.ScalarPairResiduals` for one
geometric pair, with the per-member neck residual `ScalarLim.ScalarConstNeckResidual` as the only
remaining hypothesis:

* cut data: `ScalarExtIso.matchedCutData` with `Lcap m = m + 20`, `r₀ = 1/8`, which needs
  `|τ_m| < r₀² e⁻⁸` for **every** `m`; this holds after shifting the plumbing index
  (`shiftPair p k`, `τ'_m = τ_{m+k}`), and the gate of the original pair follows by reindexing
  (`scalarDD_shift`);
* R3b: `ScalarHS.scalarCutData_hHS*` (inside `ScalarFour.ScalarSchurFrames4.toKreinCore`);
* R3c: `ScalarExtIso.scalarCutData_hδ_of_isMatched`;
* `hΦ`: `ScalarHeat.scalarCutData_hΦ`;
* `C⊥`: `ScalarCoerc.ScalarCmpData.ofTraceIsoCapConj` (trace isometry
  `ScalarExtIso.scalarExtTraceIso`, cap DtN `ScalarCapDtN.scalarCapPairDtNIdentity`, conjugations
  `ScalarConj.scalarFibreFormConj` / `scalarCappedFormConj`, `hM` from
  `ScalarExtDeriv.scalarCutData_hM₁/₀`), then `ScalarInf.abs_Ψ₄_le_of_cmp` and
  `ScalarCmp.constFramePsi_fields`;
* constant block: `ScalarLim.toSchurBlockDataInf_of_neckResidual` with the rates
  `ScalarRate.ofTraceIsoCapConj_hrate`.

Main results: **`pairResiduals`**, **`pair_hdd`**, **`towerCut`**, **`TowerNeckResidual`**,
**`gluingGateScalarMatched_of_neckResidual`**.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarGateFinal

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.CapRobinDeriv
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarSchurGate
open ArithCoh.Jorgenson.JoLu.ScalarFour ArithCoh.Jorgenson.JoLu.ScalarZero
open ArithCoh.Jorgenson.JoLu.ScalarExtIso ArithCoh.Jorgenson.JoLu.ScalarCmp
open ArithCoh.Jorgenson.JoLu.ScalarPerp ArithCoh.Jorgenson.JoLu.ScalarLim

/-! ### The cut parameters -/

/-- The common cut radius `r₀ = 1/8`. -/
def finalR₀ : ℝ := 1 / 8

/-- The cap lengths `Lcap m = m + 20`. -/
def finalLcap (m : ℕ) : ℝ := (m : ℝ) + 20

/-- The smallness threshold `r₀² e⁻⁸` for `|τ_m|`. -/
def finalEps : ℝ := finalR₀ ^ 2 / Real.exp 8

theorem finalR₀_pos : 0 < finalR₀ := by norm_num [finalR₀]

theorem finalR₀_lt : finalR₀ < 1 / 4 := by norm_num [finalR₀]

theorem finalEps_pos : 0 < finalEps := div_pos (pow_pos finalR₀_pos 2) (Real.exp_pos 8)

theorem finalEps_lt : finalEps < finalR₀ ^ 2 := by
  unfold finalEps
  rw [div_lt_iff₀ (Real.exp_pos 8)]
  have h1 : (1 : ℝ) < Real.exp 8 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have h2 : 0 < finalR₀ ^ 2 := pow_pos finalR₀_pos 2
  nlinarith

theorem tendsto_finalLcap : Tendsto finalLcap atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem exp_two_ge_four : (4 : ℝ) ≤ Real.exp 2 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

theorem finalLcap_hT (m : ℕ) : 4 ≤ capCutLength (finalLcap m) finalR₀ := by
  rw [capCutLength_eq _ finalR₀_pos]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 * finalR₀ := by
    have := finalR₀_pos; positivity
  have hlog : Real.log (1 / 4) ≤ Real.log (2 * Real.sqrt 2 * finalR₀) :=
    Real.log_le_log (by norm_num) (by unfold finalR₀; nlinarith)
  have h4 : Real.log 4 ≤ 2 := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) exp_two_ge_four
  have h14 : Real.log (1 / 4) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  unfold finalLcap
  linarith

theorem finalLcap_hr₁ (m : ℕ) : Real.sqrt 2 * capRadius (finalLcap m) < finalR₀ := by
  have hT := finalLcap_hT m
  rw [capCutLength] at hT
  have h0 := sqrt_two_mul_capRadius_pos (finalLcap m)
  have hpos : 0 < finalR₀ / (Real.sqrt 2 * capRadius (finalLcap m)) := div_pos finalR₀_pos h0
  have h1 : 1 < finalR₀ / (Real.sqrt 2 * capRadius (finalLcap m)) := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hpos.le hc
    linarith
  rwa [one_lt_div h0] at h1

/-! ### Matched cut data under a uniform smallness of `τ` -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]

theorem final_hτ (τ : Parameter) : 4 * ‖τ.value‖ < ‖τ.value‖ / finalR₀ := by
  have hτ : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  rw [lt_div_iff₀ finalR₀_pos]
  unfold finalR₀; nlinarith

theorem final_hlt {τ : Parameter} (h : ‖τ.value‖ < finalEps) :
    ‖τ.value‖ / finalR₀ < finalR₀ := by
  rw [div_lt_iff₀ finalR₀_pos]
  have := finalEps_lt
  nlinarith

theorem final_hℓ {τ : Parameter} (h : ‖τ.value‖ < finalEps) :
    8 ≤ Real.log (finalR₀ / (‖τ.value‖ / finalR₀)) := by
  have hτ : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  have hr := finalR₀_pos
  rw [Real.le_log_iff_exp_le (div_pos hr (div_pos hτ hr))]
  have e : finalR₀ / (‖τ.value‖ / finalR₀) = finalR₀ ^ 2 / ‖τ.value‖ := by
    field_simp
  rw [e, le_div_iff₀ hτ]
  have h' : ‖τ.value‖ * Real.exp 8 < finalR₀ ^ 2 := by
    have := (lt_div_iff₀ (Real.exp_pos 8)).1 h
    linarith
  linarith

/-- **The matched cut data** (`Lcap m = m + 20`, `r₀ = 1/8`, `ρ₂ = r₀`, `ρ₁ m = |τ_m|/r₀`) of a
pair with `|τ_m| < r₀² e⁻⁸` for all `m`. -/
def finalCutData (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)
    (h : ∀ m, ‖(p.τ m).value‖ < finalEps) : ScalarCutData p :=
  matchedCutData finalLcap finalR₀ finalLcap_hr₁ finalR₀_lt (fun m => final_hτ (p.τ m))
    (fun m => final_hlt (h m))

theorem finalCutData_matched (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)
    (h : ∀ m, ‖(p.τ m).value‖ < finalEps) : MatchedRadii (finalCutData p h) :=
  matchedCutData_matchedRadii _ _ _ _ _ _

/-! ### The per-pair assembly for any matched cut data -/

variable {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} [ConnectedSpace X₁] [ConnectedSpace X₀]

/-- The common `hM` constant of both members. -/
def finalM (D : ScalarCutData p) : ℝ :=
  max (max (ScalarExtDeriv.cutData_hMConst₁ D) (ScalarExtDeriv.cutData_hMConst₀ D)) 0

theorem finalM_nonneg (D : ScalarCutData p) : 0 ≤ finalM D := le_max_right _ _

variable (D : ScalarCutData p) (hD : MatchedRadii D)
  (hℓ : ∀ m, 8 ≤ Real.log (D.ρ₂ m / D.ρ₁ m))
  (hT : ∀ m, 4 ≤ capCutLength (D.Lcap m) D.r₀)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`ScalarCmpData` of member 1** at every `m` (`c = π/4`). -/
def cmp₁ (m : ℕ) : ScalarCmpData (D.F₁ m) (D.C₁ m) (Real.log (D.ρ₂ m / D.ρ₁ m))
    (capCutLength (D.Lcap m) D.r₀) (capRobinConst 1) (π / 4) (finalM D) :=
  ScalarCoerc.ScalarCmpData.ofTraceIsoCapConj p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁
    p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.Lcap m) (D.hr₁ m) D.hr₂
    (norm_phase₀ (p.τ m)) ExteriorTransfer.norm_one_phase
    (scalarExtTraceIso p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      (D.Lcap m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ (hD m).1 (hD m).2)
    (hT m) (by linarith [hℓ m])
    (ScalarCapDtN.scalarCapPairDtNIdentity p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      (D.Lcap m) (D.hr₁ m) D.hr₂)
    (ScalarConj.scalarFibreFormConj p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁
      (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m))
    (ScalarConj.scalarCappedFormConj p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      (D.Lcap m) (D.hr₁ m) D.hr₂)
    (fun lam hlam => (ScalarExtDeriv.scalarCutData_hM₁ D hD (fun m => by linarith [hℓ m]) m lam
      hlam).trans ((le_max_left _ _).trans (le_max_left _ _)))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`ScalarCmpData` of member 0** at every `m` (`c = π/4`). -/
def cmp₀ (m : ℕ) : ScalarCmpData (D.F₀ m) (D.C₀ m) (Real.log (D.ρ₂ m / D.ρ₁ m))
    (capCutLength (D.Lcap m) D.r₀) (capRobinConst 1) (π / 4) (finalM D) :=
  ScalarCoerc.ScalarCmpData.ofTraceIsoCapConj p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀
    p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.Lcap m) (D.hr₁ m) D.hr₂
    (norm_phase₀ (p.τ m)) ExteriorTransfer.norm_one_phase
    (scalarExtTraceIso p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      (D.Lcap m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ (hD m).1 (hD m).2)
    (hT m) (by linarith [hℓ m])
    (ScalarCapDtN.scalarCapPairDtNIdentity p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      (D.Lcap m) (D.hr₁ m) D.hr₂)
    (ScalarConj.scalarFibreFormConj p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀
      (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m))
    (ScalarConj.scalarCappedFormConj p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      (D.Lcap m) (D.hr₁ m) D.hr₂)
    (fun lam hlam => (ScalarExtDeriv.scalarCutData_hM₀ D hD (fun m => by linarith [hℓ m]) m lam
      hlam).trans ((le_max_right _ _).trans (le_max_left _ _)))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem hrate₁ (m : ℕ) : Tendsto (fun t => t ^ 2 *
    ‖(2 * π) • CollarDtN.annulusDtNOp 0 t (Real.log (D.ρ₂ m / D.ρ₁ m)) -
      Convergence.conjL (cmp₁ D hD hℓ hT m).U ((cmp₁ D hD hℓ hT m).N t)‖) atTop (𝓝 0) :=
  ScalarRate.ofTraceIsoCapConj_hrate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem hrate₀ (m : ℕ) : Tendsto (fun t => t ^ 2 *
    ‖(2 * π) • CollarDtN.annulusDtNOp 0 t (Real.log (D.ρ₂ m / D.ρ₁ m)) -
      Convergence.conjL (cmp₀ D hD hℓ hT m).U ((cmp₀ D hD hℓ hT m).N t)‖) atTop (𝓝 0) :=
  ScalarRate.ofTraceIsoCapConj_hrate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `Ψ₄` of the `constVec4` frames is `framePsi` of `constFrame` on all four forms. -/
theorem Ψ₄_eq_constFrames (m : ℕ) (lam : ℝ) :
    (scalarConstFrames4 D).Ψ₄ m lam =
      framePsi D constFrames constFrames constFrames constFrames m lam := by
  unfold ScalarSchurFrames4.Ψ₄ framePsi
  simp only [scalarConstFrames4, constFrames]
  rw [frameTrace_congr (D.F₁ m) ScalarInf.proj_constVec4 lam,
    frameTrace_congr (D.F₀ m) ScalarInf.proj_constVec4 lam,
    frameTrace_congr (D.C₁ m) ScalarInf.proj_constVec4 lam,
    frameTrace_congr (D.C₀ m) ScalarInf.proj_constVec4 lam]

variable (hL : Tendsto D.Lcap atTop atTop)

include hD in
theorem matched_ρ₁ (m : ℕ) : D.ρ₁ m = ‖(p.τ m).value‖ / D.r₀ := by
  have hτ : 0 < ‖(p.τ m).value‖ := norm_pos_iff.2 (p.τ m).nonzero
  rw [← (hD m).2, div_div_cancel₀ hτ.ne']

include hD hℓ hT hL in
set_option maxHeartbeats 4000000 in
/-- The three `C⊥` fields of `Ψ₄` (majorant `perpMajorant (perpK (π/4)) M D₀`). -/
theorem psi_fields :
    IntegrableOn (perpMajorant (perpK (π / 4)) (finalM D) (capRobinConst 1)) (Ioi 0) ∧
    (∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |(scalarConstFrames4 D).Ψ₄ m lam| ≤
        perpMajorant (perpK (π / 4)) (finalM D) (capRobinConst 1) lam) ∧
    ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => (scalarConstFrames4 D).Ψ₄ m lam) atTop (𝓝 0) := by
  have hl := matched_lengths_tendsto D (fun m => (hD m).1) (matched_ρ₁ D hD) p.τ_tendsto hL
  have H := constFramePsi_fields D ((by positivity)) (finalM_nonneg D)
    (capRobinConst_nonneg 1) hℓ hT hl.1 hl.2 (cmp₁ D hD hℓ hT) (cmp₀ D hD hℓ hT)
  simp_rw [Ψ₄_eq_constFrames D]
  exact H

set_option maxHeartbeats 4000000 in
/-- **The Krein core** of the pair (R3b, R3c, `hΦ`, the 4-mode split and the `C⊥` fields). -/
def kreinCore : ScalarKreinCore p :=
  (scalarConstFrames4 D).toKreinCore (scalarCutData_hδ_of_isMatched D hD)
    (ScalarHeat.scalarCutData_hΦ D hD)
    (ScalarInf.hχ_of_cmp (ScalarHeat.scalarCutData_hΦ D hD) _ _ (by positivity)
      (finalM_nonneg D) (capRobinConst_nonneg 1) hℓ hT (cmp₁ D hD hℓ hT) (cmp₀ D hD hℓ hT))
    (perpMajorant (perpK (π / 4)) (finalM D) (capRobinConst 1))
    (psi_fields D hD hℓ hT hL).1 (psi_fields D hD hℓ hT hL).2.1 (psi_fields D hD hℓ hT hL).2.2

variable (R : ScalarConstNeckResidual D)

set_option maxHeartbeats 4000000 in
/-- **The constant-block Schur data** with `hlim` from the neck residual. -/
def schurData : SchurBlockData p D.Lcap (scalarConstFrames4 D).χ₄ :=
  toSchurBlockDataInf_of_neckResidual D R (ScalarHeat.scalarCutData_hΦ D hD) _ _
    (by positivity) (finalM_nonneg D) (capRobinConst_nonneg 1) hℓ hT
    (cmp₁ D hD hℓ hT) (cmp₀ D hD hℓ hT) (hrate₁ D hD hℓ hT) (hrate₀ D hD hℓ hT)

/-- **The scalar pair residuals from the neck residual alone** (for matched cut data with
`ℓ_m ≥ 8`, `T_m ≥ 4`, `Lcap → ∞`). -/
def pairResiduals : ScalarPairResiduals p where
  toScalarKreinCore := kreinCore D hD hℓ hT hL
  hzero := (schurData D hD hℓ hT R).hzero

theorem pairResiduals_Lcap : (pairResiduals D hD hℓ hT hL R).Lcap = D.Lcap := rfl

include hD hℓ hT hL R in
/-- **The scalar double-difference limit** of the pair from the neck residual. -/
theorem pair_hdd : Tendsto (scalarDD p D.Lcap) atTop (𝓝 0) :=
  (pairResiduals D hD hℓ hT hL R).hdd

end Pair

/-! ### Shifting the plumbing index -/

section Shift

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]

/-- The pair with plumbing parameters `τ'_m = τ_{m+k}`. -/
def shiftPair (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) (k : ℕ) :
    GeometricOneNodePair X₁ X₀ ι₁ ι₀ :=
  { p with
    τ := fun m => p.τ (m + k)
    τ_tendsto := p.τ_tendsto.comp (tendsto_add_atTop_nat k) }

theorem scalarDD_shift (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) (k : ℕ) (Lcap : ℕ → ℝ) (m : ℕ) :
    scalarDD (shiftPair p k) Lcap m = scalarDD p (fun j => Lcap (j - k)) (m + k) := by
  simp only [scalarDD, Nat.add_sub_cancel]
  rfl

/-- **The scalar double-difference limit transfers back from the shifted pair.** -/
theorem tendsto_scalarDD_of_shift (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) (k : ℕ)
    {Lcap : ℕ → ℝ} (h : Tendsto (scalarDD (shiftPair p k) Lcap) atTop (𝓝 0)) :
    Tendsto (scalarDD p (fun j => Lcap (j - k))) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat k]
  exact h.congr fun m => scalarDD_shift p k Lcap m

theorem exists_shift_small (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) :
    ∃ k, ∀ m, ‖((shiftPair p k).τ m).value‖ < finalEps := by
  have h : ∀ᶠ m in atTop, ‖(p.τ m).value‖ < finalEps := by
    have := p.τ_tendsto.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds finalEps_pos)
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact ⟨k, fun m => hk (m + k) (Nat.le_add_left k m)⟩

/-- The chosen shift. -/
def towerShift (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) : ℕ := Classical.choose (exists_shift_small p)

theorem towerShift_spec (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) :
    ∀ m, ‖((shiftPair p (towerShift p)).τ m).value‖ < finalEps :=
  Classical.choose_spec (exists_shift_small p)

/-- **The chosen matched cut data** of a pair: `finalCutData` on the shifted pair
`shiftPair p (towerShift p)` (`Lcap m = m + 20`, `r₀ = 1/8`, `ρ₂ = r₀`, `ρ₁ m = |τ_{m+k}|/r₀`). -/
def towerCut (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) :
    ScalarCutData (shiftPair p (towerShift p)) :=
  finalCutData _ (towerShift_spec p)

theorem towerCut_matched (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) : MatchedRadii (towerCut p) :=
  finalCutData_matched _ _

theorem towerCut_hℓ (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) (m : ℕ) :
    8 ≤ Real.log ((towerCut p).ρ₂ m / (towerCut p).ρ₁ m) :=
  final_hℓ (towerShift_spec p m)

theorem towerCut_hT (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) (m : ℕ) :
    4 ≤ capCutLength ((towerCut p).Lcap m) (towerCut p).r₀ :=
  finalLcap_hT m

/-- **The scalar double-difference limit of a pair from the neck residual of its chosen cut
data**, with cap lengths `Lcap j = (j − k) + 20`. -/
theorem hdd_of_neckResidual [ConnectedSpace X₁] [ConnectedSpace X₀]
    (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀) (R : ScalarConstNeckResidual (towerCut p)) :
    Tendsto (scalarDD p (fun j => finalLcap (j - towerShift p))) atTop (𝓝 0) :=
  tendsto_scalarDD_of_shift p _
    (pair_hdd (towerCut p) (towerCut_matched p) (towerCut_hℓ p) (towerCut_hT p)
      tendsto_finalLcap R)

end Shift

/-! ### On a supply -/

/-- **The neck residual of a supply**: `ScalarConstNeckResidual` of the chosen matched cut data
`towerCut` of every supplied pair. -/
def TowerNeckResidual (S : SupplyOfPairs) : Prop :=
  ∀ n, ScalarConstNeckResidual (towerCut (S.geom n).pair)

/-- **The scalar matched gate from the neck residual alone.** -/
def gluingGateScalarMatched_of_neckResidual (S : SupplyOfPairs) (hN : TowerNeckResidual S) :
    GluingGateScalarMatched S where
  Lcap n j := finalLcap (j - towerShift (S.geom n).pair)
  hdd n := hdd_of_neckResidual (S.geom n).pair (hN n)

end ArithCoh.Jorgenson.JoLu.ScalarGateFinal
