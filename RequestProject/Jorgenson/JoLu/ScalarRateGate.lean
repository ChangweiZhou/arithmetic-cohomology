module

public import RequestProject.Jorgenson.JoLu.ScalarRateCap
public import RequestProject.Jorgenson.JoLu.ScalarRatePhi

/-!
# `toSchurBlockDataInf` with `hrate` and `hΦ` discharged

**`toSchurBlockDataInfHeat`**: `SchurBlockData p D.Lcap χ₄` with the rates `hrate₁`, `hrate₀`
from the cap inner DtN identifications (`ScalarRateCap`) and `hΦ` from the Laplace identity with
zero modes (`ScalarRatePhi.hΦ_of_heat`: R3c and the heat-coefficient cancellations T7).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarRate

open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarSchurGate ArithCoh.Jorgenson.JoLu.ScalarCmp
open ArithCoh.Jorgenson.JoLu.ScalarCapMode

section Gate

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} {D : ScalarCutData p}

set_option maxHeartbeats 4000000 in
/-- **`SchurBlockData` with `ℓ = 0`, the rates and `Φ`-integrability discharged.** Remaining:
R3c (`hδ`), the heat-coefficient cancellations, the `ScalarCmpData` with their identifications,
and the `m → ∞` limit. -/
def toSchurBlockDataInfHeat [ConnectedSpace X₁] [ConnectedSpace X₀]
    (Y : ScalarConstZeroModes4 D) (hδ : ScalarHδ D)
    (hlead : ∀ m, scalarHeatLeadDD D m = 0) (hconst : ∀ m, scalarHeatConstDD D m = 0)
    (ℓ T : ℕ → ℝ) {c M₀ D₀ : ℝ} (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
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
  toSchurBlockDataInfOfId Y (hΦ_of_heat D hδ hlead hconst) ℓ T hc hM hD hℓ hT Z₁ Z₀
    p₁ q₁ p₀ q₀ hp₁ hq₁ hp₀ hq₀ hU₁ hU₀ Tc hTc b₁ b₀ hb₁ hb₀ hN₁ hN₀ hlim

end Gate

end ArithCoh.Jorgenson.JoLu.ScalarRate
