module

public import RequestProject.Jorgenson.Gluing.CapRobinDerivPair

/-!
# Gluing assembly, part 2: the cap Robin constant is independent of the cap length

`capRobinConst δ = 8 ∫_{-∞}^{log(√2 δ)} e^{2 φ_δ}` (the constant `D` of the `b`-component bound
`derivDecay … D`). The cap profile is scale invariant: `φ_δ(u + log δ) = φ_1(u)`, so the
substitution `t = u + log δ` gives

* **`capRobinConst_eq_one`**: `capRobinConst δ = capRobinConst 1` for every `δ > 0`.

Hence `D` is one constant for all cap lengths `L` (`δ = capRadius L`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

namespace ArithCoh.Jorgenson.Gluing.CapRobinDeriv

open ArithCoh.Jorgenson.Gluing

theorem capTau_add_log {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    capTau δ (u + Real.log δ) = capTau 1 u := by
  unfold capTau
  rw [mul_add, Real.exp_add, show 2 * Real.log δ = Real.log (δ ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hδ 2)]
  field_simp

theorem capPhi_add_log {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    capPhi δ (u + Real.log δ) = capPhi 1 u := by
  unfold capPhi
  rw [capTau_add_log hδ, Real.log_one]
  ring

theorem capE_add_log {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : capE δ (u + Real.log δ) = capE 1 u := by
  unfold capE; rw [capPhi_add_log hδ]

theorem capS₀_eq {δ : ℝ} (hδ : 0 < δ) : capS₀ δ = capS₀ 1 + Real.log δ := by
  unfold capS₀
  rw [mul_one, Real.log_mul (Real.sqrt_pos.2 (by norm_num)).ne' hδ.ne']

/-- **The cap Robin constant does not depend on the cap radius.** -/
theorem capRobinConst_eq_one {δ : ℝ} (hδ : 0 < δ) : capRobinConst δ = capRobinConst 1 := by
  unfold capRobinConst
  congr 1
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self _ (Real.log δ)]
  congr 1
  funext u
  simp only [indicator, mem_Iic, capS₀_eq hδ, add_le_add_iff_right, capE_add_log hδ]

end ArithCoh.Jorgenson.Gluing.CapRobinDeriv
