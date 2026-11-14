module

public import RequestProject.Jorgenson.JoLu.ScalarCoercForms

/-!
# R3e on `C⊥`: the trace bound `hM` of `ScalarCmpData`, reduced to the exterior

`hM` asks for `‖Q R_fib′(λ) Q‖₁ ≤ M` for all `λ > 0` (`Q = 1 − proj constFrame`), uniformly in
the member `m`. The fibre form itself has **no** uniform Dirichlet gap (the flat annulus of length
`ℓ_m → ∞` has Dirichlet eigenvalue `¼ (π/ℓ_m)² → 0`), so the spin route
(`traceNorm_deriv_R_le_of_gap`) does not apply to `R_fib`. By the splitting
`R_fib = R_out + 2π annulusDtNOp 0 μ ℓ`, the annulus contributes an **absolute** constant on `C⊥`
(`|perpEntry (twEntryDeriv 0 λ ℓ)| ≤ (9/2) n⁻²` for `ℓ ≥ 1`, all `λ > 0`), and only the exterior
remains:

* **`traceNorm_compress_deriv_le_of_split`**: for any closed form with
  `R(μ) = R_o(μ) + 2π annulusDtNOp 0 μ ℓ` (`μ > 0`, `ℓ ≥ 1`), `R_o` differentiable at `λ`, and
  `Q R_o′(λ) Q` nuclear with `‖Q R_o′(λ) Q‖₁ ≤ M₀`:
  `‖Q R′(λ) Q‖₁ ≤ M₀ + 2π · annDerivConst`, `annDerivConst = 8 Σₙ (9/2) n⁻²`;
* **`scalarFibre_hM_of_outside`**: the field `hM` for the scalar fibre form, from the same bound on
  the exterior `X°_fib` (whose DtN is the `U`-conjugate of the capped exterior's, `TraceIso`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarCut
open ArithCoh.Jorgenson.JoLu.ScalarDirichlet
open ArithCoh.Jorgenson.JoLu.ScalarCmp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCoerc

/-- The absolute annulus constant `8 Σₙ (9/2) n⁻²` of `‖Q A′(λ) Q‖₁`. -/
def annDerivConst : ℝ := 8 * ∑' n : ℤ, 9 / 2 * scalarInvSq n

theorem traceNorm_compress_annulusDeriv_le {ℓ lam : ℝ} (hℓ : 1 ≤ ℓ) (hlam : 0 < lam) :
    IsNuclear (modeBlockOp (perpEntry (twEntryDeriv 0 lam ℓ))) ∧
      traceNorm (modeBlockOp (perpEntry (twEntryDeriv 0 lam ℓ))) ≤ annDerivConst :=
  traceNorm_modeBlockOp_le_of_bound (summable_scalarInvSq.mul_left (9 / 2))
    (fun i j n => abs_perp_twEntryDeriv_le hlam hℓ i j n)

section Abstract

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hM` from the exterior**: `‖Q R′(λ) Q‖₁ ≤ M₀ + 2π · annDerivConst` under the twist-`0`
annulus splitting and the bound `M₀` on the exterior. -/
theorem traceNorm_compress_deriv_le_of_split (F : ClosedForm V TwoCircleTraceSpace H)
    {Ro : ℝ → TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace} {ℓ lam M₀ : ℝ} (hℓ : 1 ≤ ℓ)
    (hlam : 0 < lam)
    (hX : ∀ μ, 0 < μ → F.R μ = Ro μ + (2 * π) • annulusDtNOp 0 μ ℓ)
    (hRo : DifferentiableAt ℝ Ro lam)
    (hn : IsNuclear ((1 - proj constFrame) * deriv Ro lam * (1 - proj constFrame)))
    (hb : traceNorm ((1 - proj constFrame) * deriv Ro lam * (1 - proj constFrame)) ≤ M₀) :
    traceNorm ((1 - proj constFrame) * deriv F.R lam * (1 - proj constFrame)) ≤
      M₀ + 2 * π * annDerivConst := by
  have hpi := Real.two_pi_pos
  have hev : (fun μ => annulusDtNOp 0 μ ℓ) =ᶠ[𝓝 lam]
      fun μ => (2 * π)⁻¹ • (F.R μ - Ro μ) := by
    filter_upwards [lt_mem_nhds hlam] with μ hμ
    have h := hX μ hμ
    have h2 : F.R μ - Ro μ = (2 * π) • annulusDtNOp 0 μ ℓ := by rw [h]; abel
    rw [h2, smul_smul, inv_mul_cancel₀ hpi.ne', one_smul]
  have hF : DifferentiableAt ℝ F.R lam := (F.hasDerivAt_R hlam).differentiableAt
  have hA := ((hF.sub hRo).const_smul (2 * π)⁻¹).congr_of_eventuallyEq hev
  have hev2 : F.R =ᶠ[𝓝 lam] fun μ => Ro μ + (2 * π) • annulusDtNOp 0 μ ℓ := by
    filter_upwards [lt_mem_nhds hlam] with μ hμ using hX μ hμ
  have hd' := (hRo.hasDerivAt.add (hA.hasDerivAt.const_smul (2 * π))).congr_of_eventuallyEq hev2
  have hQA := compress_deriv_annulus hℓ hlam hA
  obtain ⟨hn₁, hb₁⟩ := traceNorm_compress_annulusDeriv_le hℓ hlam
  have e : (1 - proj constFrame) * deriv F.R lam * (1 - proj constFrame) =
      (1 - proj constFrame) * deriv Ro lam * (1 - proj constFrame) +
        (2 * π) • ((1 - proj constFrame) * deriv (fun μ => annulusDtNOp 0 μ ℓ) lam *
          (1 - proj constFrame)) := by
    rw [hd'.deriv]; simp only [mul_add, add_mul, mul_smul_comm]
    congr 1
  rw [e, hQA]
  refine (traceNorm_add_le hn (hn₁.smul _)).trans ?_
  rw [traceNorm_smul, abs_of_pos hpi]
  have := mul_le_mul_of_nonneg_left hb₁ hpi.le
  linarith

end Abstract

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

set_option maxHeartbeats 4000000 in
/-- **`hM` for the scalar fibre form, from the exterior `X°_fib`**: if the exterior DtN family is
differentiable on `(0, ∞)` with `‖Q R_out′(λ) Q‖₁ ≤ M₀` for all `λ > 0`, and `ℓ = log(ρ₂/ρ₁) ≥ 1`,
then `‖Q R_fib′(λ) Q‖₁ ≤ M₀ + 2π · annDerivConst` for all `λ > 0`. -/
theorem scalarFibre_hM_of_outside (hℓ : 1 ≤ Real.log (ρ₂ / ρ₁)) {M₀ : ℝ}
    (hRo : ∀ lam, 0 < lam →
      DifferentiableAt ℝ (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam)
    (hn : ∀ lam, 0 < lam → IsNuclear ((1 - proj constFrame) *
      deriv (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)))
    (hb : ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ M₀) :
    ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ M₀ + 2 * π * annDerivConst := fun lam hlam =>
  traceNorm_compress_deriv_le_of_split _ hℓ hlam
    (fun _ hμ => R_eq_add_two_pi_annulusDtNOp 0 (annLength_pos' (rho₁_pos τ h₁) h₁₂)
      (scalarFibreKerSplitting B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) hμ)
    (hRo lam hlam) (hn lam hlam) (hb lam hlam)

end Fibre

end ArithCoh.Jorgenson.JoLu.ScalarCoerc
