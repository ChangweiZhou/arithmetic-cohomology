module

public import RequestProject.Jorgenson.JoLu.ScalarRate
public import RequestProject.Jorgenson.JoLu.ScalarCapDtN
public import RequestProject.Jorgenson.JoLu.ScalarCoercForms
public import RequestProject.Jorgenson.JoLu.ScalarInfGate

/-!
# R-inf for the scalar cap pair: the field `hrate` of `toSchurBlockDataInf`

* **`ScalarCmpData.tendsto_rate_of_scInnerDtN`**: for any `ScalarCmpData` whose unitary is a
  twist-`0` identification `scFibreIso p q` and whose `N` is the cap inner DtN with Robin data
  `b ≥ 0` on `(0, ∞)` (`ℓ, T ≥ 1`), `λ² ‖2π annulusDtNOp 0 λ ℓ − U N(λ) U⁻¹‖ → 0`;
* **`scalarCapPair_hrate`**: the same for `N = (scalarCapPair …).R` (via the committed
  `ScalarCapDtN.scalarCapPairDtNIdentity`, `T = capCutLength L r₀`);
* **`ofTraceIsoCap_hrate`**, **`ofTraceIsoCapConj_hrate`**: the rate
  for the committed constructions `ScalarCapMode.ScalarCmpData.ofTraceIsoCap` and
  `ScalarCoerc.ScalarCmpData.ofTraceIsoCapConj` (`ℓ = log(ρ₂/ρ₁) ≥ 1`, `T ≥ 4`);
* **`toSchurBlockDataInfOfId`**: `toSchurBlockDataInf` with `hrate₁`, `hrate₀` discharged from
  the identifications `Z.U = scFibreIso p q`, `Z.N = scInnerDtN T (b) (b)`.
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
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarCut
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarCapMode
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarSchurGate ArithCoh.Jorgenson.JoLu.ScalarInf

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarRate

/-! ### Abstract `ScalarCmpData` -/

section Abstract

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **`hrate` for a `ScalarCmpData` identified with the cap inner DtN.** -/
theorem _root_.ArithCoh.Jorgenson.JoLu.ScalarCmp.ScalarCmpData.tendsto_rate_of_scInnerDtN {Ff : ClosedForm V TwoCircleTraceSpace H}
    {Fc : ClosedForm V' TwoCircleTraceSpace H'} {ℓ T' D c M : ℝ}
    (Z : ScalarCmpData Ff Fc ℓ T' D c M) {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) (hU : Z.U = scFibreIso hp hq) {T : ℝ} (hℓ : 1 ≤ ℓ) (hT : 1 ≤ T)
    {b₁ b₂ : ℝ → ℤ → ℝ} (hb₁ : ∀ y, 0 < y → ∀ n, 0 ≤ b₁ y n)
    (hb₂ : ∀ y, 0 < y → ∀ n, 0 ≤ b₂ y n)
    (hId : ∀ μ, 0 < μ → Z.N μ = scInnerDtN T μ (b₁ μ) (b₂ μ)) :
    Tendsto (fun t => t ^ 2 * ‖(2 * π) • annulusDtNOp 0 t ℓ - conjL Z.U (Z.N t)‖) atTop
      (𝓝 0) := by
  rw [hU]
  exact ArithCoh.Jorgenson.JoLu.ScalarRate.tendsto_rate_of_scInnerDtN hp hq hℓ hT hb₁ hb₂ hId

end Abstract

/-! ### The scalar cap pair -/

section Cap

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

set_option maxHeartbeats 1000000 in
/-- **R-inf for the scalar cap pair**: for `ℓ ≥ 1`, `T = capCutLength L r₀ ≥ 1` and any unit
phases, `λ² ‖2π annulusDtNOp 0 λ ℓ − U (scalarCapPair …).R(λ) U⁻¹‖ → 0`. -/
theorem scalarCapPair_hrate {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hT : 1 ≤ capCutLength L r₀) :
    Tendsto (fun t => t ^ 2 * ‖(2 * π) • annulusDtNOp 0 t ℓ - conjL (scFibreIso hp hq)
      ((scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
        (CitedInputs.basePartition S hcharts A)).R t)‖) atTop (𝓝 0) :=
  tendsto_rate_of_scInnerDtN hp hq hℓ hT (fun y _ n => scRobin_nonneg (capRadius_pos L) y n)
    (fun y _ n => scRobin_nonneg (capRadius_pos L) y n)
    (ScalarCapDtN.scalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)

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
/-- **`hrate` for `ScalarCmpData.ofTraceIsoCap`** (`ℓ = log(ρ₂/ρ₁) ≥ 1`). -/
theorem ofTraceIsoCap_hrate {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1)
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
        (1 - proj constFrame)) ≤ M)
    (hℓ : 1 ≤ Real.log (ρ₂ / ρ₁)) :
    Tendsto (fun t => t ^ 2 * ‖(2 * π) • annulusDtNOp 0 t (Real.log (ρ₂ / ρ₁)) -
      conjL (ScalarCapMode.ScalarCmpData.ofTraceIsoCap B τ S hcharts hfirst hsecond A e₁ e₂ he₁
        he₂ h₁ h₁₂ h₂ L hr₁ hr₂ hp hq IT hT hId hcf hcc hM).U
      ((ScalarCapMode.ScalarCmpData.ofTraceIsoCap B τ S hcharts hfirst hsecond A e₁ e₂ he₁
        he₂ h₁ h₁₂ h₂ L hr₁ hr₂ hp hq IT hT hId hcf hcc hM).N t)‖) atTop (𝓝 0) :=
  scalarCapPair_hrate B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hp hq hℓ (by linarith)

set_option maxHeartbeats 4000000 in
/-- **`hrate` for `ScalarCmpData.ofTraceIsoCapConj`** (`ℓ = log(ρ₂/ρ₁) ≥ 2`). -/
theorem ofTraceIsoCapConj_hrate {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1)
    (IT : TraceIso
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ (CitedInputs.basePartition S hcharts A))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) (scFibreIso hp hq))
    (hT : 4 ≤ capCutLength L r₀) (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁))
    (hId : ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
    (Jf : ScalarCoerc.FormConj (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))
    (Jc : ScalarCoerc.FormConj (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)) {M : ℝ}
    (hM : ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ M) :
    Tendsto (fun t => t ^ 2 * ‖(2 * π) • annulusDtNOp 0 t (Real.log (ρ₂ / ρ₁)) -
      conjL (ScalarCoerc.ScalarCmpData.ofTraceIsoCapConj B τ S hcharts hfirst hsecond A e₁ e₂ he₁
        he₂ h₁ h₁₂ h₂ L hr₁ hr₂ hp hq IT hT hℓ hId Jf Jc hM).U
      ((ScalarCoerc.ScalarCmpData.ofTraceIsoCapConj B τ S hcharts hfirst hsecond A e₁ e₂ he₁
        he₂ h₁ h₁₂ h₂ L hr₁ hr₂ hp hq IT hT hℓ hId Jf Jc hM).N t)‖) atTop (𝓝 0) :=
  scalarCapPair_hrate B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hp hq (by linarith) (by linarith)

end Data

/-! ### The gate -/

section Gate

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} {D : ScalarCutData p}

set_option maxHeartbeats 4000000 in
/-- **`SchurBlockData` with `ℓ = 0` and the rates discharged**: `toSchurBlockDataInf` with
`hrate₁`, `hrate₀` from the identifications of the unitaries with `scFibreIso` and of `N` with the
cap inner DtN (Robin data `b ≥ 0`, `T ≥ 1`). Remaining: `Φ`-integrability and the `m → ∞`
limit. -/
def toSchurBlockDataInfOfId (Y : ScalarConstZeroModes4 D)
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (ℓ T : ℕ → ℝ)
    {c M₀ D₀ : ℝ} (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀) (hℓ : ∀ m, 8 ≤ ℓ m)
    (hT : ∀ m, 4 ≤ T m)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (ℓ m) (T m) D₀ c M₀)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (ℓ m) (T m) D₀ c M₀)
    (p₁ q₁ p₀ q₀ : ℕ → ℤ → ℂ) (hp₁ : ∀ m n, ‖p₁ m n‖ = 1) (hq₁ : ∀ m n, ‖q₁ m n‖ = 1)
    (hp₀ : ∀ m n, ‖p₀ m n‖ = 1) (hq₀ : ∀ m n, ‖q₀ m n‖ = 1)
    (hU₁ : ∀ m, (Z₁ m).U = scFibreIso (hp₁ m) (hq₁ m))
    (hU₀ : ∀ m, (Z₀ m).U = scFibreIso (hp₀ m) (hq₀ m))
    (Tc : ℕ → ℝ) (hTc : ∀ m, 1 ≤ Tc m) (b₁ b₀ : ℕ → ℝ → ℤ → ℝ)
    (hb₁ : ∀ m y, 0 < y → ∀ n, 0 ≤ b₁ m y n) (hb₀ : ∀ m y, 0 < y → ∀ n, 0 ≤ b₀ m y n)
    (hN₁ : ∀ m μ, 0 < μ → (Z₁ m).N μ = scInnerDtN (Tc m) μ (b₁ m μ) (b₁ m μ))
    (hN₀ : ∀ m μ, 0 < μ → (Z₀ m).N μ = scInnerDtN (Tc m) μ (b₀ m μ) (b₀ m μ))
    (hlim : Tendsto (fun m => (1 / 2) * (((Real.log (Y.Y₁ m).mass₀ + Real.log (Y.Y₁ m).mass₁) -
        (Real.log (Y.Y₀ m).mass₀ + Real.log (Y.Y₀ m).mass₁) -
        (Real.log (Y.Y₁' m).mass₀ + Real.log (Y.Y₁' m).mass₁) +
        (Real.log (Y.Y₀' m).mass₀ + Real.log (Y.Y₀' m).mass₁)) -
      (Real.log (Y.Y₁ m).Δ0 - Real.log (Y.Y₀ m).Δ0 - Real.log (Y.Y₁' m).Δ0 +
        Real.log (Y.Y₀' m).Δ0)) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0)) :
    SchurBlockData p D.Lcap (scalarConstFrames4 D).χ₄ :=
  ScalarInf.ScalarConstZeroModes4.toSchurBlockDataInf Y hΦ ℓ T hc hM hD hℓ hT Z₁ Z₀
    (fun m => (Z₁ m).tendsto_rate_of_scInnerDtN (hp₁ m) (hq₁ m) (hU₁ m)
      (by linarith [hℓ m]) (hTc m) (hb₁ m) (hb₁ m) (hN₁ m))
    (fun m => (Z₀ m).tendsto_rate_of_scInnerDtN (hp₀ m) (hq₀ m) (hU₀ m)
      (by linarith [hℓ m]) (hTc m) (hb₀ m) (hb₀ m) (hN₀ m)) hlim

end Gate

end ArithCoh.Jorgenson.JoLu.ScalarRate
