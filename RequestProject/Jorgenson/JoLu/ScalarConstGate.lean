module

public import RequestProject.Jorgenson.JoLu.ScalarConst
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtAnnulus

/-!
# R3e, constant mode: the frames of the four scalar forms and `SchurBlockData`

* **`constFrame F`**: for any closed form with trace space `TwoCircleTraceSpace` (the twist-0
  two-circle and two-chart cuts), the orthonormal pair `e i = twoVec (i, 0, false)`: the real
  `n = 0` Fourier mode (the normalized real constant) on cut circle `i`;
* **`scalarConstFrames D`**: `ScalarSchurFrames D` for any `D : ScalarCutData p` (task 1);
* **`ScalarConstZeroModes D`**: zero-mode data (`ScalarConst.ZeroModeData`, i.e. the constant
  function, its imaginary partner, and the Poincaré gap) for the four forms at every `m`;
* **`ScalarConstZeroModes.h₁` … `h₀'`**: `det sᵢ(λ)/λ → cᵢ = mᵢ / Dᵢ(0⁺) > 0` (task 2, small `λ`);
* **`ScalarConstZeroModes.toSchurBlockData`**: `SchurBlockData p D.Lcap χ` with `dᵢ`, `cᵢ`,
  positivity, `hderiv` and the four small-`λ` limits supplied; the remaining inputs are
  integrability of `χ`, the large-`λ` limit `hinf` and the `m → ∞` limit `hlim`, now stated with
  the explicit `log cᵢ = log mᵢ − log Dᵢ(0⁺)` (`ScalarConstZeroModes.hlim_iff`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarConstGate

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate ArithCoh.Jorgenson.JoLu.ScalarSchurGate
open ArithCoh.Jorgenson.JoLu.ScalarConst ArithCoh.Jorgenson.JoLu.ScalarForms
open ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

/-- The constant modes `e i = twoVec (i, 0, false)` of the two cut circles. -/
def constVec (i : Fin 2) : TwoCircleTraceSpace := twoVec (i, 0, false)

theorem orthonormal_constVec : Orthonormal ℝ constVec :=
  orthonormal_twoVec.comp (fun i : Fin 2 => ((i, 0, false) : TwoIdx))
    (fun _ _ h => congrArg Prod.fst h)

section Form

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **The constant-mode frame** of a closed form on `TwoCircleTraceSpace`. -/
def constFrame (F : ClosedForm V TwoCircleTraceSpace W) : ConstModeFrame F where
  e := constVec
  orthonormal := orthonormal_constVec

@[simp] theorem constFrame_e (F : ClosedForm V TwoCircleTraceSpace W) :
    (constFrame F).e = constVec := rfl

end Form

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- **Task 1: the constant-mode frames on the four scalar forms of any `ScalarCutData`.** -/
def scalarConstFrames (D : ScalarCutData p) : ScalarSchurFrames D where
  E₁ m := constFrame (D.F₁ m)
  E₀ m := constFrame (D.F₀ m)
  E₁' m := constFrame (D.C₁ m)
  E₀' m := constFrame (D.C₀ m)

/-- **Residual R3e-C0 (zero modes and Poincaré gap)**: zero-mode data of the four scalar forms
relative to the constant modes, at every `m`. -/
structure ScalarConstZeroModes (D : ScalarCutData p) where
  Y₁ : ∀ m, ZeroModeData (D.F₁ m) constVec
  Y₀ : ∀ m, ZeroModeData (D.F₀ m) constVec
  Y₁' : ∀ m, ZeroModeData (D.C₁ m) constVec
  Y₀' : ∀ m, ZeroModeData (D.C₀ m) constVec

namespace ScalarConstZeroModes

variable {D : ScalarCutData p} (Y : ScalarConstZeroModes D)

/-- `c_{1,m} = m / D(0⁺)` on the fibre of member 1. -/
def c₁ (m : ℕ) : ℝ := (Y.Y₁ m).constLimit
def c₀ (m : ℕ) : ℝ := (Y.Y₀ m).constLimit
def c₁' (m : ℕ) : ℝ := (Y.Y₁' m).constLimit
def c₀' (m : ℕ) : ℝ := (Y.Y₀' m).constLimit

theorem h₁ (m : ℕ) : Tendsto (fun x => ((scalarConstFrames D).E₁ m).schurDet x / x) (𝓝[>] 0)
    (𝓝 (Y.c₁ m)) := (Y.Y₁ m).tendsto_schurDet_div _ rfl
theorem h₀ (m : ℕ) : Tendsto (fun x => ((scalarConstFrames D).E₀ m).schurDet x / x) (𝓝[>] 0)
    (𝓝 (Y.c₀ m)) := (Y.Y₀ m).tendsto_schurDet_div _ rfl
theorem h₁' (m : ℕ) : Tendsto (fun x => ((scalarConstFrames D).E₁' m).schurDet x / x) (𝓝[>] 0)
    (𝓝 (Y.c₁' m)) := (Y.Y₁' m).tendsto_schurDet_div _ rfl
theorem h₀' (m : ℕ) : Tendsto (fun x => ((scalarConstFrames D).E₀' m).schurDet x / x) (𝓝[>] 0)
    (𝓝 (Y.c₀' m)) := (Y.Y₀' m).tendsto_schurDet_div _ rfl

theorem hc₁ (m : ℕ) : 0 < Y.c₁ m := (Y.Y₁ m).constLimit_pos orthonormal_constVec
theorem hc₀ (m : ℕ) : 0 < Y.c₀ m := (Y.Y₀ m).constLimit_pos orthonormal_constVec
theorem hc₁' (m : ℕ) : 0 < Y.c₁' m := (Y.Y₁' m).constLimit_pos orthonormal_constVec
theorem hc₀' (m : ℕ) : 0 < Y.c₀' m := (Y.Y₀' m).constLimit_pos orthonormal_constVec

theorem altLog_div {m₁ m₀ m₁' m₀' d₁ d₀ d₁' d₀' : ℝ} (h₁ : 0 < m₁) (h₀ : 0 < m₀)
    (h₁' : 0 < m₁') (h₀' : 0 < m₀') (k₁ : 0 < d₁) (k₀ : 0 < d₀) (k₁' : 0 < d₁') (k₀' : 0 < d₀') :
    Real.log (m₁ / d₁) - Real.log (m₀ / d₀) - Real.log (m₁' / d₁') + Real.log (m₀' / d₀') =
      (Real.log m₁ - Real.log m₀ - Real.log m₁' + Real.log m₀') -
      (Real.log d₁ - Real.log d₀ - Real.log d₁' + Real.log d₀') := by
  rw [Real.log_div h₁.ne' k₁.ne', Real.log_div h₀.ne' k₀.ne', Real.log_div h₁'.ne' k₁'.ne',
    Real.log_div h₀'.ne' k₀'.ne']
  ring

/-- `Σ± log cᵢ = Σ± log mᵢ − Σ± log Dᵢ(0⁺)`: the masses (areas) enter here. -/
theorem altLog_c (m : ℕ) :
    Real.log (Y.c₁ m) - Real.log (Y.c₀ m) - Real.log (Y.c₁' m) + Real.log (Y.c₀' m) =
      (Real.log (Y.Y₁ m).mass - Real.log (Y.Y₀ m).mass - Real.log (Y.Y₁' m).mass +
        Real.log (Y.Y₀' m).mass) -
      (Real.log (Y.Y₁ m).D0 - Real.log (Y.Y₀ m).D0 - Real.log (Y.Y₁' m).D0 +
        Real.log (Y.Y₀' m).D0) := by
  have o := orthonormal_constVec
  exact altLog_div (Y.Y₁ m).mass_pos (Y.Y₀ m).mass_pos (Y.Y₁' m).mass_pos (Y.Y₀' m).mass_pos
    ((Y.Y₁ m).D0_pos o) ((Y.Y₀ m).D0_pos o) ((Y.Y₁' m).D0_pos o) ((Y.Y₀' m).D0_pos o)

/-- The `hlim` input in explicit form: `½(Σ± log mᵢ − Σ± log Dᵢ(0⁺) − ℓ) − Σ± log vol → 0`. -/
theorem hlim_iff (ℓ : ℕ → ℝ) :
    Tendsto (fun m => (1 / 2) * (Real.log (Y.c₁ m) - Real.log (Y.c₀ m) - Real.log (Y.c₁' m) +
      Real.log (Y.c₀' m) - ℓ m) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0) ↔
    Tendsto (fun m => (1 / 2) * ((Real.log (Y.Y₁ m).mass - Real.log (Y.Y₀ m).mass -
        Real.log (Y.Y₁' m).mass + Real.log (Y.Y₀' m).mass) -
      (Real.log (Y.Y₁ m).D0 - Real.log (Y.Y₀ m).D0 - Real.log (Y.Y₁' m).D0 +
        Real.log (Y.Y₀' m).D0) - ℓ m) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0) := by
  refine tendsto_congr fun m => ?_
  rw [Y.altLog_c m]

variable (hHSf₁ : ∀ m, PoissonHS (D.F₁ m)) (hHSf₀ : ∀ m, PoissonHS (D.F₀ m))
  (hHSc₁ : ∀ m, PoissonHS (D.C₁ m)) (hHSc₀ : ∀ m, PoissonHS (D.C₀ m))

/-- **`SchurBlockData` from the zero-mode data** (tasks 1–2): the remaining inputs are the
integrability of `χ`, the large-`λ` limit `hinf` and the `m → ∞` limit `hlim`. -/
def toSchurBlockData
    (hχ : ∀ m, MeasureTheory.IntegrableOn ((scalarConstFrames D).χ m) (Ioi 0)) (ℓ : ℕ → ℝ)
    (hinf : ∀ m, Tendsto (altLog ((scalarConstFrames D).E₁ m).schurDet
      ((scalarConstFrames D).E₀ m).schurDet ((scalarConstFrames D).E₁' m).schurDet
      ((scalarConstFrames D).E₀' m).schurDet) atTop (𝓝 (ℓ m)))
    (hlim : Tendsto (fun m => (1 / 2) * ((Real.log (Y.Y₁ m).mass - Real.log (Y.Y₀ m).mass -
        Real.log (Y.Y₁' m).mass + Real.log (Y.Y₀' m).mass) -
      (Real.log (Y.Y₁ m).D0 - Real.log (Y.Y₀ m).D0 - Real.log (Y.Y₁' m).D0 +
        Real.log (Y.Y₀' m).D0) - ℓ m) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0)) :
    SchurBlockData p D.Lcap (scalarConstFrames D).χ :=
  (scalarConstFrames D).toSchurBlockData hHSf₁ hHSf₀ hHSc₁ hHSc₀ hχ Y.c₁ Y.c₀ Y.c₁' Y.c₀' ℓ
    Y.hc₁ Y.hc₀ Y.hc₁' Y.hc₀' Y.h₁ Y.h₀ Y.h₁' Y.h₀' hinf ((Y.hlim_iff ℓ).2 hlim)

end ScalarConstZeroModes

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarConstGate
