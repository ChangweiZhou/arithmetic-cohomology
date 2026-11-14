module

public import RequestProject.Jorgenson.JoLu.ScalarCoerc
public import RequestProject.Jorgenson.JoLu.ScalarCapMode

/-!
# R3e on `C⊥`: the coercivity fields `hcf`, `hcc` of `ScalarCmpData` for the scalar forms

For the scalar fibre form (two circles `|z| = ρ₁ < ρ₂` in the flat neck, `ℓ = log(ρ₂/ρ₁)`) and the
scalar capped form (cut `|z| = r₀`, cap length `L`, `T = capCutLength L r₀`):

* `KerClosedForm.inner_R_self_nonneg`: a `KerClosedForm` with `q ≥ 0` everywhere has `R ≥ 0`;
  the two exterior pieces `X°_fib`, `X°_cap` are such (`scalarFibreOutside_q_nonneg`,
  `scalarCapOutside_q_nonneg`: their form is `⟪π_q x, π_q x⟫`);
* **`scalarFibre_hcf`**: `R_fib = R_out + 2π annulusDtNOp 0 μ ℓ` (`scalarFibreKerSplitting`) and a
  form-level conjugation (`FormConj`) give, for `ℓ ≥ 2`,
  `∀ λ > 0, ∀ φ ∈ C⊥, (π/4) ‖φ‖² ≤ ⟪R_fib(λ) φ, φ⟫`;
* **`scalarCapped_hcc`**: `R_cap = R_out + R_cp` (`scalarCapSplitting`), the cap-pair identification
  `ScalarCapPairDtNIdentity` (`R_cp = scInnerDtN T μ b b`, `b = scRobin ≥ 0`) and a form-level
  conjugation give, for `T ≥ 1`, the same bound with `c = π/4`;
* **`ScalarCmpData.ofTraceIsoCapConj`**: `ScalarCmpData` with `c = π/4` from the trace isometry,
  the cap identity, the two conjugations and the trace bound `hM` only.

The constant `π/4` depends on neither `λ`, `τ`, `L`, `ρ₁`, `ρ₂`, `r₀`, nor the surfaces.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology MeasureTheory
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.CapRobinDeriv
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarCut
open ArithCoh.Jorgenson.JoLu.ScalarDirichlet
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarCapMode

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCoerc

/-- A `KerClosedForm` whose form is nonnegative everywhere has a nonnegative DtN map. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.KerForm.KerClosedForm.inner_R_self_nonneg
    {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : KerClosedForm V B) (hq : ∀ u, 0 ≤ F.q u u) {t : ℝ} (ht : 0 < t) (ψ : B) :
    0 ≤ ⟪F.R t ψ, ψ⟫_ℝ := by
  rw [F.inner_R ht, F.qt_apply]
  have h1 := hq (F.E t ψ)
  have h2 := F.m_nonneg (F.E t ψ)
  positivity

/-- The outside piece of a splitting has a nonnegative form. -/
theorem outsideKerClosedForm_q_nonneg {V B H Va : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
    (F : ClosedForm V B H) (Fa : KerClosedForm Va B) (ρa : V →L[ℝ] Va)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2) (u) :
    0 ≤ (outsideKerClosedForm F Fa ρa hq hm).q u u := by
  rw [outsideKerClosedForm_q, outQV_apply]; exact real_inner_self_nonneg

/-- Retracing keeps the form. -/
theorem retraceForm_q_nonneg {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (M : B →L[ℝ] B) (hinj : Function.Injective M) (hsurj : Function.Surjective M)
    {G : KerClosedForm V B} (h : ∀ u, 0 ≤ G.q u u) (u) :
    0 ≤ (retraceForm M hinj hsurj G).q u u := h u

/-! ### The fibre -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

theorem scalarFibreOutside_q_nonneg (u) :
    0 ≤ (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).q u u :=
  outsideKerClosedForm_q_nonneg _ _ _ _ _ u

set_option maxHeartbeats 4000000 in
/-- **`hcf` for the scalar fibre form**: under a form-level conjugation and `ℓ = log(ρ₂/ρ₁) ≥ 2`,
`(π/4) ‖φ‖² ≤ ⟪R_fib(λ) φ, φ⟫` for every `λ > 0` and `φ ∈ C⊥`. -/
theorem scalarFibre_hcf
    (J : FormConj (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))
    (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁)) :
    ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → π / 4 * ‖φ‖ ^ 2 ≤
      ⟪(scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam φ, φ⟫_ℝ := by
  intro lam hlam φ hφ
  exact perp_coercive_annulus hlam hℓ
    (R_eq_add_two_pi_annulusDtNOp 0 (annLength_pos' (rho₁_pos τ h₁) h₁₂)
      (scalarFibreKerSplitting B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) hlam)
    (KerClosedForm.inner_R_self_nonneg _
      (scalarFibreOutside_q_nonneg B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) hlam)
    (J.inner_R_traceConj_le hlam) φ hφ

end Fibre

/-! ### The capped base -/

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

theorem scalarCapOutside_q_nonneg (u) :
    0 ≤ (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
      (CitedInputs.basePartition S hcharts A)).q u u :=
  retraceForm_q_nonneg _ _ _ (outsideKerClosedForm_q_nonneg _ _ _ _ _) u

set_option maxHeartbeats 4000000 in
/-- **`hcc` for the scalar capped form**: under the cap-pair DtN identification, a form-level
conjugation and `T = capCutLength L r₀ ≥ 1`, `(π/4) ‖φ‖² ≤ ⟪R_cap(λ) φ, φ⟫` for every `λ > 0` and
`φ ∈ C⊥`. -/
theorem scalarCapped_hcc
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
    (J : FormConj (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂))
    (hT : 1 ≤ capCutLength L r₀) :
    ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → π / 4 * ‖φ‖ ^ 2 ≤
      ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R lam φ, φ⟫_ℝ := by
  intro lam hlam φ hφ
  have hc := (scalarCapSplitting B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R_eq hlam
  rw [KerClosedForm.ofClosedForm_R, hId lam hlam] at hc
  exact perp_coercive_cap hlam hT (fun n => scRobin_nonneg _ _ n) (fun n => scRobin_nonneg _ _ n)
    hc (KerClosedForm.inner_R_self_nonneg _
      (scalarCapOutside_q_nonneg B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) hlam)
    (J.inner_R_traceConj_le hlam) φ hφ

end Capped

/-! ### `ScalarCmpData` with `c = π/4` -/

section Data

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
/-- **`ScalarCmpData` with the coercivity constant `c = π/4`**: from the trace isometry of the
exteriors (`U = scFibreIso p q`), the cap-pair DtN identification, `T = capCutLength L r₀ ≥ 4`,
`ℓ = log(ρ₂/ρ₁) ≥ 2`, form-level conjugations of both forms, and the trace bound `hM`. -/
def ScalarCmpData.ofTraceIsoCapConj {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (IT : TraceIso
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) (scFibreIso hp hq))
    (hT : 4 ≤ capCutLength L r₀) (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁))
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
    (Jf : FormConj (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))
    (Jc : FormConj (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)) {M : ℝ}
    (hM : ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ M) :
    ScalarCmpData (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
      (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) (Real.log (ρ₂ / ρ₁))
      (capCutLength L r₀) (capRobinConst 1) (π / 4) M :=
  ScalarCapMode.ScalarCmpData.ofTraceIsoCap B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂
    L hr₁ hr₂ hp hq IT hT hId
    (scalarFibre_hcf B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ Jf hℓ)
    (scalarCapped_hcc B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hId Jc (by linarith)) hM

end Data

end ArithCoh.Jorgenson.JoLu.ScalarCoerc
