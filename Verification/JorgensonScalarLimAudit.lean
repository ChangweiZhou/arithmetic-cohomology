
import RequestProject.Jorgenson.JoLu.ScalarLim
import RequestProject.Jorgenson.JoLu.ScalarInfGate

/-!
# R3e, 4-mode constant block: `hlim` of `ScalarConstZeroModes4.toSchurBlockDataInf`

With the large-`λ` limit `ℓ m = 0` (`ScalarInf.hinf_zero`), the `m → ∞` input of
`toSchurBlockDataInf` is `½ (Σ± (log m₀ + log m₁) − Σ± log Δᵢ(0⁺)) − scalarLogVolDD → 0`.
For `scalarConstZeroModes4 D`:

* **`hlimInf_iff`**: it is equivalent to `Σ± log Δᵢ(0⁺) → 0` (the mass part cancels
  `scalarLogVolDD` exactly, `ScalarLim.half_altMass_eq`);
* **`hlimInf_of_neckResidual`**: it follows from the per-member residual
  `ScalarLim.ScalarConstNeckResidual D`;
* **`toSchurBlockDataInf_of_neckResidual`**: the `SchurBlockData` with `hlim` discharged from the
  residual.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarLim

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.GluingAssembly ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate
open ArithCoh.Jorgenson.JoLu.ScalarPerp ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarSchurGate
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarZero ArithCoh.Jorgenson.JoLu.ScalarInf
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}
  (D : ScalarCutData p) [ConnectedSpace X₁] [ConnectedSpace X₀]

/-- **`hlim` of `toSchurBlockDataInf` for `scalarConstZeroModes4 D`** is equivalent to
`Σ± log Δᵢ(0⁺) → 0`. -/
theorem hlimInf_iff :
    Tendsto (fun m => (1 / 2) * (((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) -
      (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 +
        Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0)) - scalarLogVolDD p D.Lcap m)
      atTop (𝓝 0) ↔ Tendsto (altLogΔ0 D) atTop (𝓝 0) := by
  have h := hlim_iff D (fun _ => 0)
  simp only [sub_zero, add_zero] at h
  exact h

/-- **`hlim` of `toSchurBlockDataInf` from the per-member residual.** -/
theorem hlimInf_of_neckResidual (R : ScalarConstNeckResidual D) :
    Tendsto (fun m => (1 / 2) * (((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) -
      (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 +
        Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0)) - scalarLogVolDD p D.Lcap m)
      atTop (𝓝 0) :=
  (hlimInf_iff D).2 R.tendsto_altLogΔ0

/-- **`toSchurBlockDataInf` with `hlim` discharged from the per-member residual.** -/
def toSchurBlockDataInf_of_neckResidual (R : ScalarConstNeckResidual D)
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (ℓ T : ℕ → ℝ)
    {c M₀ D₀ : ℝ} (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀) (hℓ : ∀ m, 8 ≤ ℓ m)
    (hT : ∀ m, 4 ≤ T m)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (ℓ m) (T m) D₀ c M₀)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (ℓ m) (T m) D₀ c M₀)
    (hrate₁ : ∀ m, Tendsto (fun t => t ^ 2 *
      ‖(2 * π) • annulusDtNOp 0 t (ℓ m) - conjL (Z₁ m).U ((Z₁ m).N t)‖) atTop (𝓝 0))
    (hrate₀ : ∀ m, Tendsto (fun t => t ^ 2 *
      ‖(2 * π) • annulusDtNOp 0 t (ℓ m) - conjL (Z₀ m).U ((Z₀ m).N t)‖) atTop (𝓝 0)) :
    SchurBlockData p D.Lcap (scalarConstFrames4 D).χ₄ :=
  ScalarInf.ScalarConstZeroModes4.toSchurBlockDataInf (scalarConstZeroModes4 D) hΦ ℓ T hc hM hD hℓ hT Z₁ Z₀ hrate₁ hrate₀
    (hlimInf_of_neckResidual D R)

end ArithCoh.Jorgenson.JoLu.ScalarLim

#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.half_altMass_eq
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hlim_expr_eq
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hlim_iff
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.constGram_eq
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.T_eq_T₀
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.Δ_eq_constGram
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.tendsto_constGram
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.abs_Δ0_sub_le
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.tendsto_log_sub_log_of_rel
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.atlasZeroModeData4_T
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.T_Y₁
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.T_Y₀'
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.tendsto_constGram_F₁
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.tendsto_constGram_C₀
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.ScalarConstNeckResidual.of_rel
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.ScalarConstNeckResidual.tendsto_altLogΔ0
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hlim_of_neckResidual
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hlim_iff_of_neckResidual
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.toSchurBlockData_of_neckResidual
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hzero_of_neckResidual
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hlimInf_iff
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.hlimInf_of_neckResidual
#print axioms ArithCoh.Jorgenson.JoLu.ScalarLim.toSchurBlockDataInf_of_neckResidual
