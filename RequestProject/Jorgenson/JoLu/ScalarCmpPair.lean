module

public import RequestProject.Jorgenson.JoLu.ScalarCmpGate
public import RequestProject.Jorgenson.JoLu.ScalarCutHdelta
public import RequestProject.Jorgenson.Gluing.ExteriorIsoAbstract

/-!
# R3e on `C⊥`, part 6: the scalar pairs `(F m, C m)` of a `ScalarCutData`

* **`ScalarCmpData F_f F_c ℓ T D c M`**: the inputs of `framePerpComparison_of_split` for every
  `λ > 0` (the unitary `U` and the cap-pair family `N` as data);
  **`ScalarCmpData.framePerpComparison`**;
* **`scalar_hX`**: for the scalar fibre form and the scalar capped form, the splitting identity
  `R_f(μ) − 2π annulusDtNOp 0 μ ℓ = U (R_c(μ) − R_cp(μ)) U⁻¹` (`ℓ = log(ρ₂/ρ₁)`, `R_cp` the DtN of
  the scalar cap pair `scalarCapPair`) holds for every `μ > 0` as soon as the two exterior pieces
  are related by a trace isometry `TraceIso X°_cap X°_fib U` — the splittings of both forms and
  the twist-`0` annulus are discharged (`scalarFibreKerSplitting`, `scalarCapSplitting`,
  `R_eq_add_two_pi_annulusDtNOp`);
* `ScalarCmpData.ofTraceIso`: the data from the trace isometry and the remaining inputs;
* **`constFramePsi_fields`**: for a `ScalarCutData p` with `ScalarCmpData` for both members and
  all `m` (`ℓ_m = log(ρ₂ m/ρ₁ m) ≥ 8`, `T_m = capCutLength (Lcap m) r₀ ≥ 4`, both `→ ∞`), the
  three `C⊥` fields (integrable majorant `perpMajorant (perpK c) M₀ D₀`, domination, pointwise
  limit) for `framePsi` at the frame `constFrame` of the four real constant modes on all four
  forms;
* `matched_lengths_tendsto`: at the matched radii `ρ₂ m = r₀`, `ρ₁ m = |τ_m|/r₀`, with `τ_m → 0`
  and `Lcap m → ∞`, both lengths tend to `∞`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology MeasureTheory
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.GluingAssembly
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.ExteriorIso
open ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarDirichlet ArithCoh.Jorgenson.JoLu.ScalarCut

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCmp

/-! ### The data for all `λ > 0` -/

section Data

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **The `C⊥` comparison inputs of a fibre/capped pair of forms**, for every `λ > 0`: the
unitary `U` preserving the constants, the cap-pair family `N` with the splitting `hX`, the
`C⊥`-coercivity `c` of both DtN maps, the trace bound `M` of `Q R_f′ Q`, and the cap-pair bounds
(cap halves of `capPairA`, `derivDecay`). -/
structure ScalarCmpData (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H') (ℓ T D c M : ℝ) where
  U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace
  hU : conjL U (proj constFrame) = proj constFrame
  N : ℝ → TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace
  hX : ∀ μ, 0 < μ → Ff.R μ - (2 * π) • annulusDtNOp 0 μ ℓ = conjL U (Fc.R μ - N μ)
  hN : ∀ lam, 0 < lam → DifferentiableAt ℝ N lam
  hcf : ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤ ⟪Ff.R lam φ, φ⟫_ℝ
  hcc : ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤ ⟪Fc.R lam φ, φ⟫_ℝ
  hM : ∀ lam, 0 < lam →
    traceNorm ((1 - proj constFrame) * deriv Ff.R lam * (1 - proj constFrame)) ≤ M
  ha : ∀ lam, 0 < lam → ‖(1 - proj constFrame) *
    ((2 * π) • modeBlockOp (halfCylEntry 0 lam) - conjL U (N lam)) * (1 - proj constFrame)‖ ≤
      capPartA T lam
  hb : ∀ lam, 0 < lam →
    IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
      conjL U (deriv N lam)) * (1 - proj constFrame)) ∧
    traceNorm ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
      conjL U (deriv N lam)) * (1 - proj constFrame)) ≤ capPartB T D lam

/-- **`FramePerpComparison` for all `λ > 0`** (frames `constFrame` and `U⁻¹ ∘ constFrame`). -/
theorem ScalarCmpData.framePerpComparison {Ff : ClosedForm V TwoCircleTraceSpace H}
    {Fc : ClosedForm V' TwoCircleTraceSpace H'} {ℓ T D c M : ℝ}
    (Z : ScalarCmpData Ff Fc ℓ T D c M) (hℓ : 8 ≤ ℓ) (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) :
    FramePerpComparison Ff Fc constFrame (fun i => Z.U.symm (constFrame i)) lam (perpK c) M
      (capPairA ℓ T lam) (derivDecay ℓ T D lam) :=
  framePerpComparison_of_split Ff Fc Z.U Z.hU Z.N hℓ hlam Z.hX (Z.hN lam hlam) hc
    (Z.hcf lam hlam) (Z.hcc lam hlam) (Z.hM lam hlam) (Z.ha lam hlam) (Z.hb lam hlam)

end Data

/-! ### The splitting identity of the scalar forms -/

section Concrete

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

set_option maxHeartbeats 4000000 in
/-- **The scalar splitting identity from a trace isometry of the exteriors**: for every `μ > 0`,
`R_fib(μ) − 2π annulusDtNOp 0 μ (log(ρ₂/ρ₁)) = U (R_cap(μ) − R_cp(μ)) U⁻¹`. -/
theorem scalar_hX {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (IT : TraceIso
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) U) :
    ∀ μ, 0 < μ → (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R μ -
        (2 * π) • annulusDtNOp 0 μ (Real.log (ρ₂ / ρ₁)) =
      conjL U ((scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ -
        (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R μ) := by
  intro μ hμ
  have hf := R_eq_add_two_pi_annulusDtNOp 0 (annLength_pos' (rho₁_pos τ h₁) h₁₂)
    (scalarFibreKerSplitting B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) hμ
  have hc := (scalarCapSplitting B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R_eq hμ
  rw [KerClosedForm.ofClosedForm_R] at hc
  rw [hf, hc, add_sub_cancel_right, add_sub_cancel_right, IT.R_eq_conjL μ]

set_option maxHeartbeats 4000000 in
/-- **`ScalarCmpData` of a scalar fibre/capped pair from a trace isometry of the exteriors**
(`N = R_cp`, the DtN of the scalar cap pair), and the remaining inputs. -/
def ScalarCmpData.ofTraceIso {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (IT : TraceIso
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) U)
    (hU : conjL U (proj constFrame) = proj constFrame) {T D c M : ℝ}
    (hN : ∀ lam, 0 < lam → DifferentiableAt ℝ (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
      (CitedInputs.basePartition S hcharts A)).R lam)
    (hcf : ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤
      ⟪(scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam φ, φ⟫_ℝ)
    (hcc : ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤
      ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R lam φ, φ⟫_ℝ)
    (hM : ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ M)
    (ha : ∀ lam, 0 < lam → ‖(1 - proj constFrame) *
      ((2 * π) • modeBlockOp (halfCylEntry 0 lam) - conjL U ((scalarCapPair B S hcharts A e₁ e₂
        he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A)).R lam)) *
        (1 - proj constFrame)‖ ≤ capPartA T lam)
    (hb : ∀ lam, 0 < lam →
      IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL U (deriv (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R lam)) * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) *
        ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL U (deriv (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R lam)) * (1 - proj constFrame)) ≤
        capPartB T D lam) :
    ScalarCmpData (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
      (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) (Real.log (ρ₂ / ρ₁)) T D c M where
  U := U
  hU := hU
  N := (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A)).R
  hX := scalar_hX B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ L hr₁ hr₂ IT
  hN := hN
  hcf := hcf
  hcc := hcc
  hM := hM
  ha := ha
  hb := hb

end Concrete

/-! ### The pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)

/-- The frame `constFrame` on every form of every member. -/
abbrev constFrames : ℕ → Fin 4 → TwoCircleTraceSpace := fun _ => constFrame

set_option maxHeartbeats 4000000 in
/-- **The three `C⊥` fields at the four real constant modes** for the scalar pairs of a
`ScalarCutData`: with `ℓ_m = log(ρ₂ m / ρ₁ m) ≥ 8`, `T_m = capCutLength (Lcap m) r₀ ≥ 4`,
`ℓ_m, T_m → ∞`, `C⊥`-coercivity `c > 0`, `M₀, D₀ ≥ 0`, and `ScalarCmpData` of both members for
every `m`: `perpMajorant (perpK c) M₀ D₀` is integrable on `(0, ∞)`, dominates
`|framePsi D constFrames constFrames constFrames constFrames m|` for all `m`, and
`framePsi … m λ → 0` for every `λ > 0`. -/
theorem constFramePsi_fields {c M₀ D₀ : ℝ} (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ Real.log (D.ρ₂ m / D.ρ₁ m)) (hT : ∀ m, 4 ≤ capCutLength (D.Lcap m) D.r₀)
    (hℓ' : Tendsto (fun m => Real.log (D.ρ₂ m / D.ρ₁ m)) atTop atTop)
    (hT' : Tendsto (fun m => capCutLength (D.Lcap m) D.r₀) atTop atTop)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (Real.log (D.ρ₂ m / D.ρ₁ m))
      (capCutLength (D.Lcap m) D.r₀) D₀ c M₀)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (Real.log (D.ρ₂ m / D.ρ₁ m))
      (capCutLength (D.Lcap m) D.r₀) D₀ c M₀) :
    IntegrableOn (perpMajorant (perpK c) M₀ D₀) (Ioi 0) ∧
    (∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ),
      |framePsi D constFrames constFrames constFrames constFrames m lam| ≤
        perpMajorant (perpK c) M₀ D₀ lam) ∧
    ∀ lam ∈ Ioi (0 : ℝ),
      Tendsto (fun m => framePsi D constFrames constFrames constFrames constFrames m lam) atTop
        (𝓝 0) := by
  set e₁' : ℕ → Fin 4 → TwoCircleTraceSpace := fun m i => (Z₁ m).U.symm (constFrame i)
  set e₀' : ℕ → Fin 4 → TwoCircleTraceSpace := fun m i => (Z₀ m).U.symm (constFrame i)
  have h := framePsi_fields_of_profile D constFrames constFrames e₁' e₀'
    (fun _ => constFrame_orthonormal) (fun _ => constFrame_orthonormal)
    (fun m => orthonormal_symm_constFrame (Z₁ m).U) (fun m => orthonormal_symm_constFrame (Z₀ m).U)
    (fun m => Real.log (D.ρ₂ m / D.ρ₁ m)) (fun m => capCutLength (D.Lcap m) D.r₀)
    (perpK_nonneg hc) hM hD hℓ hT hℓ' hT'
    (fun m lam hlam => (Z₁ m).framePerpComparison (hℓ m) hc hlam)
    (fun m lam hlam => (Z₀ m).framePerpComparison (hℓ m) hc hlam)
  have e : framePsi D constFrames constFrames e₁' e₀' =
      framePsi D constFrames constFrames constFrames constFrames := by
    funext m lam
    unfold framePsi
    rw [frameTrace_congr (D.C₁ m) (proj_symm_constFrame (Z₁ m).U (Z₁ m).hU) lam,
      frameTrace_congr (D.C₀ m) (proj_symm_constFrame (Z₀ m).U (Z₀ m).hU) lam]
  rw [e] at h
  exact h

/-- **The lengths at the matched radii**: with `ρ₂ m = r₀`, `ρ₁ m = |τ_m|/r₀`, `τ_m → 0`, and
`Lcap m → ∞`, both `ℓ_m = log(ρ₂ m/ρ₁ m)` and `T_m = capCutLength (Lcap m) r₀` tend to `∞`. -/
theorem matched_lengths_tendsto (hρ₂ : ∀ m, D.ρ₂ m = D.r₀)
    (hρ₁ : ∀ m, D.ρ₁ m = ‖(p.τ m).value‖ / D.r₀)
    (hτ : Tendsto (fun m => (p.τ m).value) atTop (𝓝 0)) (hL : Tendsto D.Lcap atTop atTop) :
    Tendsto (fun m => Real.log (D.ρ₂ m / D.ρ₁ m)) atTop atTop ∧
      Tendsto (fun m => capCutLength (D.Lcap m) D.r₀) atTop atTop := by
  have hr : 0 < D.r₀ := (sqrt_two_mul_capRadius_pos (D.Lcap 0)).trans (D.hr₁ 0)
  refine ⟨?_, tendsto_capCutLength hL hr⟩
  have h := tendsto_matched_length hτ hr
  refine h.congr fun m => ?_
  rw [hρ₂, hρ₁]

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarCmp
