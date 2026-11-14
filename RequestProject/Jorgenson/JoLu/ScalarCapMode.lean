module

public import RequestProject.Jorgenson.JoLu.ScalarCapModeExist
public import RequestProject.Jorgenson.JoLu.ScalarCmpPair

/-!
# R3e cap side, part 3: the cap fields `hN`, `ha`, `hb` of `ScalarCmpData`

For the scalar cap pair `N = (scalarCapPair …).R` (cut radius `r₀`, cap length `L`,
`T = capCutLength L r₀`) and the twist-`0` identification `U = scFibreIso p q` (any unit phases;
the scalar exterior identification `sU τ` is of this form):

* `ScalarCapPairDtNIdentity`: the scalar analogue of `GluingAssembly.CapPairDtNIdentity` —
  `N(μ) = scInnerDtN T μ b b` for every `μ > 0`, with `b = scRobin (capRadius_pos L) μ` the Robin
  data of the scalar cap mode solutions (`ScalarCapModeExist`);
* under it, **`scalarCapPair_hN`**, **`scalarCapPair_ha`**, **`scalarCapPair_hb`** in the exact
  shapes of the fields `hN`, `ha`, `hb` of `ScalarCmpData` (`D = capRobinConst 1`,
  `T = capCutLength L r₀ ≥ 4`);
* `ScalarCmpData.ofTraceIsoCap`: `ScalarCmpData` from the trace isometry, the identity and the
  remaining (non-cap) fields `hcf`, `hcc`, `hM`.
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
open ArithCoh.Jorgenson.JoLu.ScalarCmp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCapMode

section Cap

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

/-- **The scalar cap-pair DtN identification** (the scalar `CapPairDtNIdentity`): for every
`μ > 0` the DtN of the scalar cap pair is the twist-`0` cap inner DtN with flat-cylinder length
`capCutLength L r₀` and the Robin data of the scalar cap mode solutions. -/
def ScalarCapPairDtNIdentity : Prop :=
  ∀ μ, 0 < μ →
    (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A)).R μ =
      scInnerDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ) (scRobin (capRadius_pos L) μ)

set_option maxHeartbeats 1000000 in
/-- **`hN`** for the scalar cap pair. -/
theorem scalarCapPair_hN (hT : 4 ≤ capCutLength L r₀)
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) :
    ∀ lam, 0 < lam → DifferentiableAt ℝ (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
      (CitedInputs.basePartition S hcharts A)).R lam :=
  hN_of_scInnerDtN hT capRobinConst_one_nonneg (scRobin_hyps (capRadius_pos L))
    (scRobin_hyps (capRadius_pos L)) hId

set_option maxHeartbeats 1000000 in
/-- **`ha`** for the scalar cap pair. -/
theorem scalarCapPair_ha {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hT : 2 ≤ capCutLength L r₀)
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) :
    ∀ lam, 0 < lam → ‖(1 - proj constFrame) *
      ((2 * π) • modeBlockOp (halfCylEntry 0 lam) - conjL (scFibreIso hp hq)
        ((scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R lam)) * (1 - proj constFrame)‖ ≤
      capPartA (capCutLength L r₀) lam :=
  ha_of_scInnerDtN hp hq hT (fun y _ n => scRobin_nonneg (capRadius_pos L) y n)
    (fun y _ n => scRobin_nonneg (capRadius_pos L) y n) hId

set_option maxHeartbeats 1000000 in
/-- **`hb`** for the scalar cap pair (`D = capRobinConst 1`). -/
theorem scalarCapPair_hb {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hT : 4 ≤ capCutLength L r₀)
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) :
    ∀ lam, 0 < lam →
      IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL (scFibreIso hp hq) (deriv (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R lam)) * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) *
        ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL (scFibreIso hp hq) (deriv (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R lam)) * (1 - proj constFrame)) ≤
        capPartB (capCutLength L r₀) (capRobinConst 1) lam :=
  hb_of_scInnerDtN hp hq hT capRobinConst_one_nonneg (scRobin_hyps (capRadius_pos L))
    (scRobin_hyps (capRadius_pos L)) hId

end Cap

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
/-- **`ScalarCmpData` with the cap fields discharged**: from a trace isometry of the exteriors
with the twist-`0` identification `U = scFibreIso p q`, the scalar cap-pair DtN identification,
`T = capCutLength L r₀ ≥ 4`, and the non-cap fields `hcf`, `hcc`, `hM`
(`D = capRobinConst 1`). -/
def ScalarCmpData.ofTraceIsoCap {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (IT : TraceIso
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) (scFibreIso hp hq))
    (hT : 4 ≤ capCutLength L r₀)
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) {c M : ℝ}
    (hcf : ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤
      ⟪(scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam φ, φ⟫_ℝ)
    (hcc : ∀ lam, 0 < lam → ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤
      ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R lam φ, φ⟫_ℝ)
    (hM : ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ M) :
    ScalarCmpData (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
      (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) (Real.log (ρ₂ / ρ₁))
      (capCutLength L r₀) (capRobinConst 1) c M :=
  ScalarCmpData.ofTraceIso B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ L hr₁ hr₂ IT
    (scFibreIso_conjL_proj hp hq)
    (scalarCapPair_hN B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hT hId) hcf hcc hM
    (scalarCapPair_ha B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hp hq (by linarith) hId)
    (scalarCapPair_hb B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hp hq hT hId)

end Data

end ArithCoh.Jorgenson.JoLu.ScalarCapMode
