module

public import RequestProject.Jorgenson.JoLu.ScalarNeck
public import RequestProject.Jorgenson.JoLu.ScalarExtIso
public import RequestProject.Jorgenson.JoLu.ScalarCmpPair

/-!
# R3e, 4-mode constant block: the neck residual at matched radii, reduced to the neck defect

* `inner_conjL_apply`, **`inner_R_U_eq_of_split`**: a splitting
  `R_f(μ) − 2π A(μ) = U (R_c(μ) − N(μ)) U⁻¹` gives
  `⟪R_f(μ) U φ, U φ⟫ = ⟪R_c(μ) φ, φ⟫ + (2π ⟪A(μ) U φ, U φ⟫ − ⟪N(μ) φ, φ⟫)`;
* **`NeckFormCmp.ofDefect`**: a `NeckFormCmp` from two-sided bounds on the **neck defect**
  `2π ⟪A U φ, U φ⟫ − ⟪N φ, φ⟫`;
* **`sU_constVec4`**, **`sU_wv`**: the twist-`0` trace identification `sU τ` swaps the two cut
  circles on the constants, so `sU τ (x g + y h) = −(x g + y h)` (`σ = −1`);
* **`matched_hX₁`**, `matched_hX₀`: the splitting for the scalar fibre / capped forms of a
  `ScalarCutData` at matched radii (`ScalarCmpPair.scalar_hX` with `scalarExtTraceIso`);
* **`scalarConstNeckResidual_of_defect`**: `ScalarConstNeckResidual D` for matched radii from
  explicit bounds on the neck defects `neckDefect₁ D m λ φ`, `neckDefect₀ D m λ φ` (twist-`0`
  annulus of length `ℓ_m = log(ρ₂ m/ρ₁ m)` against the scalar cap pair, transported by
  `sU (τ_m)`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarCut ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarLim ArithCoh.Jorgenson.JoLu.ScalarExtIso
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarZero

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarNeck

/-! ### `sU τ` on the constants -/

theorem sU_constVec4 (τ : Parameter) :
    sU τ (constVec4 0) = constVec4 1 ∧ sU τ (constVec4 1) = constVec4 0 ∧
      sU τ (constVec4 2) = constVec4 3 ∧ sU τ (constVec4 3) = constVec4 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  refine two_ext (fun n => ?_) (fun n => ?_) <;>
  simp [sU, swapRelabel_apply, swapRelabelLin_fst, swapRelabelLin_snd, realifyIso_apply,
    modeRelabel_apply, constVec4, constIdx4, twoVec, circleVec, phase₀, lp.single_apply,
    Pi.single_apply] <;>
  (try split_ifs) <;> simp_all [down_zero]

theorem sU_wv (τ : Parameter) (x y : ℝ) :
    sU τ (wv constVec4 x y) = (-1 : ℝ) • wv constVec4 x y := by
  obtain ⟨h0, h1, h2, h3⟩ := sU_constVec4 τ
  simp only [wv, gvec, hvec, map_add, map_smul, map_sub, h0, h1, h2, h3]
  module

/-! ### The splitting and the neck defect -/

section Split

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

theorem inner_conjL_apply (U : B ≃ₗᵢ[ℝ] B) (T : B →L[ℝ] B) (φ : B) :
    ⟪conjL U T (U φ), U φ⟫_ℝ = ⟪T φ, φ⟫_ℝ := by
  simp only [conjL, ContinuousLinearMap.comp_apply]
  change ⟪U (T (U.symm (U φ))), U φ⟫_ℝ = _
  rw [U.symm_apply_apply, U.inner_map_map]

/-- **The splitting as a form identity**: `⟪R_f U φ, U φ⟫ = ⟪R_c φ, φ⟫ + neck defect`. -/
theorem inner_R_U_eq_of_split {F : ClosedForm V B W} {C : ClosedForm V' B W'} {U : B ≃ₗᵢ[ℝ] B}
    {A N : B →L[ℝ] B} {μ : ℝ} (hX : F.R μ - (2 * π) • A = conjL U (C.R μ - N)) (φ : B) :
    ⟪F.R μ (U φ), U φ⟫_ℝ = ⟪C.R μ φ, φ⟫_ℝ + (2 * π * ⟪A (U φ), U φ⟫_ℝ - ⟪N φ, φ⟫_ℝ) := by
  have h := congrArg (fun T => ⟪T (U φ), U φ⟫_ℝ) hX
  simp only [inner_conjL_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    inner_sub_left, real_inner_smul_left] at h
  linarith

/-- **`NeckFormCmp` from two-sided bounds on the neck defect** `2π⟪A U φ, U φ⟫ − ⟪N φ, φ⟫`. -/
def NeckFormCmp.ofDefect {F : ClosedForm V B W} {C : ClosedForm V' B W'} {e : Fin 4 → B}
    {η a : ℝ} (U : B ≃ₗᵢ[ℝ] B) {σ : ℝ} (hσ : σ ^ 2 = 1) (hU : ∀ x y, U (wv e x y) = σ • wv e x y)
    (b : ℝ → ℝ) (hb : Tendsto b (𝓝[>] 0) (𝓝 0)) (A N : ℝ → B →L[ℝ] B)
    (hX : ∀ μ, 0 < μ → F.R μ - (2 * π) • A μ = conjL U (C.R μ - N μ))
    (hdup : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, 2 * π * ⟪A lam (U φ), U φ⟫_ℝ - ⟪N lam φ, φ⟫_ℝ ≤
      η * ⟪C.R lam φ, φ⟫_ℝ + a * (⟪gvec e, φ⟫_ℝ ^ 2 + ⟪hvec e, φ⟫_ℝ ^ 2) + b lam * ‖φ‖ ^ 2)
    (hdlo : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, -(η * ⟪C.R lam φ, φ⟫_ℝ) - b lam * ‖φ‖ ^ 2 ≤
      2 * π * ⟪A lam (U φ), U φ⟫_ℝ - ⟪N lam φ, φ⟫_ℝ) :
    NeckFormCmp F C e η a where
  U := U
  σ := σ
  hσ := hσ
  hU := hU
  b := b
  hb := hb
  hup := by
    filter_upwards [hdup, self_mem_nhdsWithin] with lam h (hlam : 0 < lam) φ
    rw [inner_R_U_eq_of_split (hX lam hlam)]
    linarith [h φ]
  hlo := by
    filter_upwards [hdlo, self_mem_nhdsWithin] with lam h (hlam : 0 < lam) φ
    rw [inner_R_U_eq_of_split (hX lam hlam)]
    linarith [h φ]

end Split

/-! ### The pair at matched radii -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)

/-- The neck length `ℓ_m = log(ρ₂ m / ρ₁ m)`. -/
abbrev neckLength (m : ℕ) : ℝ := Real.log (D.ρ₂ m / D.ρ₁ m)

/-- The scalar cap pair of member 1 at cap length `Lcap m`. -/
abbrev capPair₁ (m : ℕ) :=
  scalarCapPair p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m) (D.hr₁ m) D.hr₂
    (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)

/-- The scalar cap pair of member 0 at cap length `Lcap m`. -/
abbrev capPair₀ (m : ℕ) :=
  scalarCapPair p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m) (D.hr₁ m) D.hr₂
    (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)

/-- **The neck defect of member 1**: `2π ⟪A_ℓ U φ, U φ⟫ − ⟪R_cp φ, φ⟫`
(twist-`0` annulus of length `ℓ_m` against the cap pair, `U = sU τ_m`). -/
def neckDefect₁ (m : ℕ) (lam : ℝ) (φ : TwoCircleTraceSpace) : ℝ :=
  2 * π * ⟪annulusDtNOp 0 lam (neckLength D m) (sU (p.τ m) φ), sU (p.τ m) φ⟫_ℝ -
    ⟪(capPair₁ D m).R lam φ, φ⟫_ℝ

/-- **The neck defect of member 0.** -/
def neckDefect₀ (m : ℕ) (lam : ℝ) (φ : TwoCircleTraceSpace) : ℝ :=
  2 * π * ⟪annulusDtNOp 0 lam (neckLength D m) (sU (p.τ m) φ), sU (p.τ m) φ⟫_ℝ -
    ⟪(capPair₀ D m).R lam φ, φ⟫_ℝ

set_option maxHeartbeats 4000000 in
/-- **The splitting of member 1 at matched radii.** -/
theorem matched_hX₁ (hD : MatchedRadii D) (m : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    (D.F₁ m).R μ - (2 * π) • annulusDtNOp 0 μ (neckLength D m) =
      conjL (sU (p.τ m)) ((D.C₁ m).R μ - (capPair₁ D m).R μ) :=
  scalar_hX p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
    (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.Lcap m) (D.hr₁ m) D.hr₂
    (scalarExtTraceIso p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      (D.Lcap m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ (hD m).1 (hD m).2) μ hμ

set_option maxHeartbeats 4000000 in
/-- **The splitting of member 0 at matched radii.** -/
theorem matched_hX₀ (hD : MatchedRadii D) (m : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    (D.F₀ m).R μ - (2 * π) • annulusDtNOp 0 μ (neckLength D m) =
      conjL (sU (p.τ m)) ((D.C₀ m).R μ - (capPair₀ D m).R μ) :=
  scalar_hX p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
    (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.Lcap m) (D.hr₁ m) D.hr₂
    (scalarExtTraceIso p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      (D.Lcap m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ (hD m).1 (hD m).2) μ hμ

/-- **The member-1 neck form comparison from neck defect bounds** (matched radii). -/
def neckFormCmp₁ (hD : MatchedRadii D) (m : ℕ) {η a : ℝ} (b : ℝ → ℝ)
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (hup : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, neckDefect₁ D m lam φ ≤ η * ⟪(D.C₁ m).R lam φ, φ⟫_ℝ +
      a * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) + b lam * ‖φ‖ ^ 2)
    (hlo : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      -(η * ⟪(D.C₁ m).R lam φ, φ⟫_ℝ) - b lam * ‖φ‖ ^ 2 ≤ neckDefect₁ D m lam φ) :
    NeckFormCmp (D.F₁ m) (D.C₁ m) constVec4 η a :=
  NeckFormCmp.ofDefect (sU (p.τ m)) (σ := -1) (by norm_num) (sU_wv (p.τ m)) b hb
    (fun μ => annulusDtNOp 0 μ (neckLength D m)) (fun μ => (capPair₁ D m).R μ)
    (matched_hX₁ D hD m) hup hlo

/-- **The member-0 neck form comparison from neck defect bounds** (matched radii). -/
def neckFormCmp₀ (hD : MatchedRadii D) (m : ℕ) {η a : ℝ} (b : ℝ → ℝ)
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (hup : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, neckDefect₀ D m lam φ ≤ η * ⟪(D.C₀ m).R lam φ, φ⟫_ℝ +
      a * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) + b lam * ‖φ‖ ^ 2)
    (hlo : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      -(η * ⟪(D.C₀ m).R lam φ, φ⟫_ℝ) - b lam * ‖φ‖ ^ 2 ≤ neckDefect₀ D m lam φ) :
    NeckFormCmp (D.F₀ m) (D.C₀ m) constVec4 η a :=
  NeckFormCmp.ofDefect (sU (p.τ m)) (σ := -1) (by norm_num) (sU_wv (p.τ m)) b hb
    (fun μ => annulusDtNOp 0 μ (neckLength D m)) (fun μ => (capPair₀ D m).R μ)
    (matched_hX₀ D hD m) hup hlo

variable [ConnectedSpace X₁] [ConnectedSpace X₀]

/-- **`ScalarConstNeckResidual D` at matched radii from the neck defect bounds**: for both members
and every `m`, for all small `λ > 0` and all traces `φ`,
`−η_m ⟪R_c φ, φ⟫ − b_m(λ) ‖φ‖² ≤ neckDefect(m, λ, φ) ≤ η_m ⟪R_c φ, φ⟫ + a_m (⟪g, φ⟫² + ⟪h, φ⟫²)
+ b_m(λ) ‖φ‖²`, with `b_m(λ) → 0` (`λ → 0⁺`), `η_m ∈ [0, 1)`, `η_m → 0`, `a_m ≥ 0` and
`a_m (D_g^c(0⁺) + D_h^c(0⁺))(m) → 0`. -/
theorem scalarConstNeckResidual_of_defect (hD : MatchedRadii D) {η a₁ a₀ : ℕ → ℝ}
    {b₁ b₀ : ℕ → ℝ → ℝ} (hη0 : ∀ m, 0 ≤ η m) (hη1 : ∀ m, η m < 1) (ha₁ : ∀ m, 0 ≤ a₁ m)
    (ha₀ : ∀ m, 0 ≤ a₀ m) (hη : Tendsto η atTop (𝓝 0))
    (hθ₁ : Tendsto (fun m => a₁ m * (((scalarConstZeroModes4 D).Y₁' m).D0v
      (((scalarConstZeroModes4 D).Y₁' m).ψ 1) + ((scalarConstZeroModes4 D).Y₁' m).D0v
      (((scalarConstZeroModes4 D).Y₁' m).ψ 3))) atTop (𝓝 0))
    (hθ₀ : Tendsto (fun m => a₀ m * (((scalarConstZeroModes4 D).Y₀' m).D0v
      (((scalarConstZeroModes4 D).Y₀' m).ψ 1) + ((scalarConstZeroModes4 D).Y₀' m).D0v
      (((scalarConstZeroModes4 D).Y₀' m).ψ 3))) atTop (𝓝 0))
    (hb₁ : ∀ m, Tendsto (b₁ m) (𝓝[>] 0) (𝓝 0)) (hb₀ : ∀ m, Tendsto (b₀ m) (𝓝[>] 0) (𝓝 0))
    (hup₁ : ∀ m, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, neckDefect₁ D m lam φ ≤
      η m * ⟪(D.C₁ m).R lam φ, φ⟫_ℝ +
        a₁ m * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) + b₁ m lam * ‖φ‖ ^ 2)
    (hlo₁ : ∀ m, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      -(η m * ⟪(D.C₁ m).R lam φ, φ⟫_ℝ) - b₁ m lam * ‖φ‖ ^ 2 ≤ neckDefect₁ D m lam φ)
    (hup₀ : ∀ m, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, neckDefect₀ D m lam φ ≤
      η m * ⟪(D.C₀ m).R lam φ, φ⟫_ℝ +
        a₀ m * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) + b₀ m lam * ‖φ‖ ^ 2)
    (hlo₀ : ∀ m, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      -(η m * ⟪(D.C₀ m).R lam φ, φ⟫_ℝ) - b₀ m lam * ‖φ‖ ^ 2 ≤ neckDefect₀ D m lam φ) :
    ScalarConstNeckResidual D :=
  scalarConstNeckResidual_of_cmp D hη0 hη1 ha₁ ha₀ hη hθ₁ hθ₀
    (fun m => neckFormCmp₁ D hD m (b₁ m) (hb₁ m) (hup₁ m) (hlo₁ m))
    (fun m => neckFormCmp₀ D hD m (b₀ m) (hb₀ m) (hup₀ m) (hlo₀ m))

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarNeck
