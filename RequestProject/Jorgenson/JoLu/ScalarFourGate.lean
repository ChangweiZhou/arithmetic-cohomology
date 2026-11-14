module

public import RequestProject.Jorgenson.JoLu.ScalarFourConst
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtAnnulus

/-!
# R3e, 4-mode constant block: the frames of the four scalar forms and `SchurBlockData`

* **`constVec4`**: `twoVec (i, 0, r)` for circle `i ∈ {0, 1}`, real (`r = false`, indices
  `0, 1`) then imaginary (`r = true`, indices `2, 3`) `n = 0` mode; orthonormal;
* **`scalarConstFrames4 D`**: `ScalarSchurFrames4 D` for any `D : ScalarCutData p`;
* **`ScalarConstZeroModes4 D`**: 4-mode zero-mode data (`ZeroModeData4`: `u₀ = 1`, `u₁ = i·1`,
  Poincaré gap) for the four forms at every `m`;
* `ScalarConstZeroModes4.h₁` … `h₀'`: `det sᵢ(λ)/λ² → cᵢ = m₀ m₁/Δᵢ(0⁺) > 0`;
* **`ScalarConstZeroModes4.toSchurBlockData`**: `SchurBlockData p D.Lcap χ₄` with
  `dᵢ(λ) = det sᵢ(λ)/λ` (the `Σ± log λ` cancels, so `∂ Σ± log dᵢ = χ₄` still holds),
  `dᵢ/λ → cᵢ`, positivity and `hderiv` supplied. Remaining inputs: integrability of `χ₄`, the
  large-`λ` limit of `Σ± log det sᵢ` and the `m → ∞` limit, stated explicitly with
  `log cᵢ = log m₀ᵢ + log m₁ᵢ − log Δᵢ(0⁺)`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarFour

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.JoLu.ScalarSchurGate ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

/-- The index of the 4 constant modes: real on circles 0, 1, then imaginary on circles 0, 1. -/
def constIdx4 : Fin 4 → TwoIdx := ![(0, 0, false), (1, 0, false), (0, 0, true), (1, 0, true)]

theorem constIdx4_injective : Function.Injective constIdx4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [constIdx4]

/-- **The four real constant modes** `twoVec (i, 0, r)` of the two cut circles. -/
def constVec4 (k : Fin 4) : TwoCircleTraceSpace := twoVec (constIdx4 k)

theorem orthonormal_constVec4 : Orthonormal ℝ constVec4 :=
  orthonormal_twoVec.comp constIdx4 constIdx4_injective

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- **The 4-mode constant frames on the four scalar forms of any `ScalarCutData`.** -/
def scalarConstFrames4 (D : ScalarCutData p) : ScalarSchurFrames4 D where
  e₁ _ := constVec4
  e₀ _ := constVec4
  e₁' _ := constVec4
  e₀' _ := constVec4
  h₁ _ := orthonormal_constVec4
  h₀ _ := orthonormal_constVec4
  h₁' _ := orthonormal_constVec4
  h₀' _ := orthonormal_constVec4

/-- `Σ± log (dᵢ/λ) = Σ± log dᵢ` for `λ > 0` and `dᵢ(λ) ≠ 0`. -/
theorem altLog_div_self {d₁ d₀ d₁' d₀' : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) (h₁ : d₁ x ≠ 0)
    (h₀ : d₀ x ≠ 0) (h₁' : d₁' x ≠ 0) (h₀' : d₀' x ≠ 0) :
    altLog (fun y => d₁ y / y) (fun y => d₀ y / y) (fun y => d₁' y / y) (fun y => d₀' y / y) x =
      altLog d₁ d₀ d₁' d₀' x := by
  simp only [altLog]
  rw [Real.log_div h₁ hx, Real.log_div h₀ hx, Real.log_div h₁' hx, Real.log_div h₀' hx]
  ring

/-- **Residual R3e-C0, 4-mode version**: zero-mode data of the four scalar forms relative to the
four constant modes, at every `m`. -/
structure ScalarConstZeroModes4 (D : ScalarCutData p) where
  Y₁ : ∀ m, ZeroModeData4 (D.F₁ m) constVec4
  Y₀ : ∀ m, ZeroModeData4 (D.F₀ m) constVec4
  Y₁' : ∀ m, ZeroModeData4 (D.C₁ m) constVec4
  Y₀' : ∀ m, ZeroModeData4 (D.C₀ m) constVec4

namespace ScalarConstZeroModes4

variable {D : ScalarCutData p} (Y : ScalarConstZeroModes4 D)

/-- `cᵢ = m₀ m₁ / Δ(0⁺)`. -/
def c₁ (m : ℕ) : ℝ := (Y.Y₁ m).constLimit4
def c₀ (m : ℕ) : ℝ := (Y.Y₀ m).constLimit4
def c₁' (m : ℕ) : ℝ := (Y.Y₁' m).constLimit4
def c₀' (m : ℕ) : ℝ := (Y.Y₀' m).constLimit4

theorem hc₁ (m : ℕ) : 0 < Y.c₁ m := (Y.Y₁ m).constLimit4_pos orthonormal_constVec4
theorem hc₀ (m : ℕ) : 0 < Y.c₀ m := (Y.Y₀ m).constLimit4_pos orthonormal_constVec4
theorem hc₁' (m : ℕ) : 0 < Y.c₁' m := (Y.Y₁' m).constLimit4_pos orthonormal_constVec4
theorem hc₀' (m : ℕ) : 0 < Y.c₀' m := (Y.Y₀' m).constLimit4_pos orthonormal_constVec4

/-- The `SchurBlockData` determinants `dᵢ(λ) = det sᵢ(λ)/λ`. -/
def dd₁ (m : ℕ) (x : ℝ) : ℝ := (scalarConstFrames4 D).d₁ m x / x
def dd₀ (m : ℕ) (x : ℝ) : ℝ := (scalarConstFrames4 D).d₀ m x / x
def dd₁' (m : ℕ) (x : ℝ) : ℝ := (scalarConstFrames4 D).d₁' m x / x
def dd₀' (m : ℕ) (x : ℝ) : ℝ := (scalarConstFrames4 D).d₀' m x / x

theorem div_div_self_eq (f : ℝ → ℝ) (x : ℝ) : f x / x / x = f x / x ^ 2 := by
  rw [div_div, sq]

include Y in
theorem h₁ (m : ℕ) : Tendsto (fun x => dd₁ (D := D) m x / x) (𝓝[>] 0) (𝓝 (Y.c₁ m)) := by
  simp only [dd₁, div_div_self_eq]
  exact (Y.Y₁ m).tendsto_frameSchurDet_div_sq orthonormal_constVec4
include Y in
theorem h₀ (m : ℕ) : Tendsto (fun x => dd₀ (D := D) m x / x) (𝓝[>] 0) (𝓝 (Y.c₀ m)) := by
  simp only [dd₀, div_div_self_eq]
  exact (Y.Y₀ m).tendsto_frameSchurDet_div_sq orthonormal_constVec4
include Y in
theorem h₁' (m : ℕ) : Tendsto (fun x => dd₁' (D := D) m x / x) (𝓝[>] 0) (𝓝 (Y.c₁' m)) := by
  simp only [dd₁', div_div_self_eq]
  exact (Y.Y₁' m).tendsto_frameSchurDet_div_sq orthonormal_constVec4
include Y in
theorem h₀' (m : ℕ) : Tendsto (fun x => dd₀' (D := D) m x / x) (𝓝[>] 0) (𝓝 (Y.c₀' m)) := by
  simp only [dd₀', div_div_self_eq]
  exact (Y.Y₀' m).tendsto_frameSchurDet_div_sq orthonormal_constVec4

theorem altLog_dd_eq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    altLog (dd₁ (D := D) m) (dd₀ (D := D) m) (dd₁' (D := D) m) (dd₀' (D := D) m) x =
      altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
        ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m) x :=
  altLog_div_self hx.ne'
    (frameSchurDet_ne_zero _ orthonormal_constVec4 (scalarCutData_hHSf₁ D m) hx)
    (frameSchurDet_ne_zero _ orthonormal_constVec4 (scalarCutData_hHSf₀ D m) hx)
    (frameSchurDet_ne_zero _ orthonormal_constVec4 (scalarCutData_hHSc₁ D m) hx)
    (frameSchurDet_ne_zero _ orthonormal_constVec4 (scalarCutData_hHSc₀ D m) hx)

/-- `∂_λ Σ± log (det sᵢ/λ) = χ₄` on `(0, ∞)`. -/
theorem hderiv_dd : ∀ m, ∀ x ∈ Ioi (0 : ℝ),
    HasDerivAt (altLog (dd₁ (D := D) m) (dd₀ (D := D) m) (dd₁' (D := D) m) (dd₀' (D := D) m))
      ((scalarConstFrames4 D).χ₄ m x) x := by
  intro m x (hx : 0 < x)
  refine ((scalarConstFrames4 D).hderiv m x hx).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact altLog_dd_eq m hy

theorem hinf_dd {ℓ : ℕ → ℝ} (m : ℕ)
    (h : Tendsto (altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
      ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m)) atTop (𝓝 (ℓ m))) :
    Tendsto (altLog (dd₁ (D := D) m) (dd₀ (D := D) m) (dd₁' (D := D) m) (dd₀' (D := D) m))
      atTop (𝓝 (ℓ m)) := by
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (altLog_dd_eq m hx).symm

theorem altLog_c_aux {c₁ c₀ c₁' c₀' a₁ a₀ a₁' a₀' b₁ b₀ b₁' b₀' q₁ q₀ q₁' q₀' : ℝ}
    (h₁ : Real.log c₁ = a₁ + b₁ - q₁) (h₀ : Real.log c₀ = a₀ + b₀ - q₀)
    (h₁' : Real.log c₁' = a₁' + b₁' - q₁') (h₀' : Real.log c₀' = a₀' + b₀' - q₀') :
    Real.log c₁ - Real.log c₀ - Real.log c₁' + Real.log c₀' =
      ((a₁ + b₁) - (a₀ + b₀) - (a₁' + b₁') + (a₀' + b₀')) - (q₁ - q₀ - q₁' + q₀') := by
  rw [h₁, h₀, h₁', h₀']; ring

/-- `Σ± log cᵢ = Σ± (log m₀ᵢ + log m₁ᵢ) − Σ± log Δᵢ(0⁺)`. -/
theorem altLog_c (m : ℕ) :
    Real.log (Y.c₁ m) - Real.log (Y.c₀ m) - Real.log (Y.c₁' m) + Real.log (Y.c₀' m) =
      ((Real.log (Y.Y₁ m).mass₀ + Real.log (Y.Y₁ m).mass₁) -
        (Real.log (Y.Y₀ m).mass₀ + Real.log (Y.Y₀ m).mass₁) -
        (Real.log (Y.Y₁' m).mass₀ + Real.log (Y.Y₁' m).mass₁) +
        (Real.log (Y.Y₀' m).mass₀ + Real.log (Y.Y₀' m).mass₁)) -
      (Real.log (Y.Y₁ m).Δ0 - Real.log (Y.Y₀ m).Δ0 - Real.log (Y.Y₁' m).Δ0 +
        Real.log (Y.Y₀' m).Δ0) := by
  have o := orthonormal_constVec4
  have h₁ := (Y.Y₁ m).log_constLimit4 o
  have h₀ := (Y.Y₀ m).log_constLimit4 o
  have h₁' := (Y.Y₁' m).log_constLimit4 o
  have h₀' := (Y.Y₀' m).log_constLimit4 o
  exact altLog_c_aux h₁ h₀ h₁' h₀'

/-- **`SchurBlockData` from the 4-mode zero-mode data**: `dᵢ = det sᵢ/λ`, `χ = χ₄`. The
remaining inputs: integrability of `χ₄`, the large-`λ` limit `hinf` of `Σ± log det sᵢ`, and
the `m → ∞` limit, with `log cᵢ` written out. -/
def toSchurBlockData
    (hχ : ∀ m, MeasureTheory.IntegrableOn ((scalarConstFrames4 D).χ₄ m) (Ioi 0)) (ℓ : ℕ → ℝ)
    (hinf : ∀ m, Tendsto (altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
      ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m)) atTop (𝓝 (ℓ m)))
    (hlim : Tendsto (fun m => (1 / 2) * (((Real.log (Y.Y₁ m).mass₀ + Real.log (Y.Y₁ m).mass₁) -
        (Real.log (Y.Y₀ m).mass₀ + Real.log (Y.Y₀ m).mass₁) -
        (Real.log (Y.Y₁' m).mass₀ + Real.log (Y.Y₁' m).mass₁) +
        (Real.log (Y.Y₀' m).mass₀ + Real.log (Y.Y₀' m).mass₁)) -
      (Real.log (Y.Y₁ m).Δ0 - Real.log (Y.Y₀ m).Δ0 - Real.log (Y.Y₁' m).Δ0 +
        Real.log (Y.Y₀' m).Δ0) - ℓ m) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0)) :
    SchurBlockData p D.Lcap (scalarConstFrames4 D).χ₄ where
  d₁ := dd₁
  d₀ := dd₀
  d₁' := dd₁'
  d₀' := dd₀'
  c₁ := Y.c₁
  c₀ := Y.c₀
  c₁' := Y.c₁'
  c₀' := Y.c₀'
  ℓ := ℓ
  hc₁ := Y.hc₁
  hc₀ := Y.hc₀
  hc₁' := Y.hc₁'
  hc₀' := Y.hc₀'
  hderiv := hderiv_dd
  hint := hχ
  h₁ := Y.h₁
  h₀ := Y.h₀
  h₁' := Y.h₁'
  h₀' := Y.h₀'
  hinf m := hinf_dd m (hinf m)
  hlim := hlim.congr fun m => by rw [Y.altLog_c m]

/-- **`hzero`** of the scalar pair residuals, from the 4-mode zero-mode data. -/
theorem hzero
    (hχ : ∀ m, MeasureTheory.IntegrableOn ((scalarConstFrames4 D).χ₄ m) (Ioi 0)) (ℓ : ℕ → ℝ)
    (hinf : ∀ m, Tendsto (altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
      ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m)) atTop (𝓝 (ℓ m)))
    (hlim : Tendsto (fun m => (1 / 2) * (((Real.log (Y.Y₁ m).mass₀ + Real.log (Y.Y₁ m).mass₁) -
        (Real.log (Y.Y₀ m).mass₀ + Real.log (Y.Y₀ m).mass₁) -
        (Real.log (Y.Y₁' m).mass₀ + Real.log (Y.Y₁' m).mass₁) +
        (Real.log (Y.Y₀' m).mass₀ + Real.log (Y.Y₀' m).mass₁)) -
      (Real.log (Y.Y₁ m).Δ0 - Real.log (Y.Y₀ m).Δ0 - Real.log (Y.Y₁' m).Δ0 +
        Real.log (Y.Y₀' m).Δ0) - ℓ m) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0)) :
    Tendsto (fun m => -(1 / 2) * (∫ lam in Ioi 0, (scalarConstFrames4 D).χ₄ m lam) -
      scalarLogVolDD p D.Lcap m) atTop (𝓝 0) :=
  (Y.toSchurBlockData hχ ℓ hinf hlim).hzero

end ScalarConstZeroModes4

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarFour
