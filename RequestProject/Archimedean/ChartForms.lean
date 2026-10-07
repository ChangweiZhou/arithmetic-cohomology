module

public import RequestProject.Archimedean.ChartWirtinger
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Literal chart one-forms and the orientation convention

One-forms here are continuous real-linear maps on the actual tangent plane
`ℂ`; two-forms are continuous alternating maps on two tangent vectors.
`dz` and `dbarz` have their ordinary coordinate meanings. The positive real
frame is `(1,i)`, so `dbarz ∧ dz` has coefficient `2i` in that frame.
These identities precede, and fix the sign of, the local integration pairing.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

/-- The actual coordinate one-form `dz`. -/
def dz : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ

/-- The actual anti-holomorphic coordinate one-form `dbarz`. -/
def dbarz : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

@[simp] theorem dz_apply (v : ℂ) : dz v = v := rfl
@[simp] theorem dbarz_apply (v : ℂ) : dbarz v = star v := rfl

/-- Wedge of two actual one-forms, with the unscaled alternating convention. -/
def wedgeOne (α β : ℂ →L[ℝ] ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℂ where
  toFun v := α (v 0) * β (v 1) - α (v 1) * β (v 0)
  map_update_add' := by
    intro inst v i x y
    fin_cases i <;> simp [map_add] <;> ring
  map_update_smul' := by
    intro inst v i c x
    have hα : α ((c : ℂ) * x) = (c : ℂ) * α x := by
      simpa only [Complex.real_smul] using α.map_smul c x
    have hβ : β ((c : ℂ) * x) = (c : ℂ) * β x := by
      simpa only [Complex.real_smul] using β.map_smul c x
    fin_cases i <;> simp [hα, hβ] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j h hij
    fin_cases i <;> fin_cases j <;> simp_all
  cont := by fun_prop

@[simp] theorem wedgeOne_apply (α β : ℂ →L[ℝ] ℂ) (v : Fin 2 → ℂ) :
    wedgeOne α β v = α (v 0) * β (v 1) - α (v 1) * β (v 0) := rfl

/-- Coefficient of an actual two-form in the positively oriented real frame. -/
def orientedCoefficient (ω : ℂ [⋀^Fin 2]→L[ℝ] ℂ) : ℂ := ω ![1, Complex.I]

theorem dbarz_wedge_dz_orientation :
    orientedCoefficient (wedgeOne dbarz dz) = 2 * Complex.I := by
  simp [orientedCoefficient]
  ring

theorem dz_wedge_dbarz_orientation :
    orientedCoefficient (wedgeOne dz dbarz) = -(2 * Complex.I) := by
  simp [orientedCoefficient]
  ring

/-- A literal `(0,1)` form in the coordinate chart. -/
def form01 (a : ℂ) : ℂ →L[ℝ] ℂ := a • dbarz

/-- A literal complementary `(1,0)` form in the coordinate chart. -/
def form10 (t : ℂ) : ℂ →L[ℝ] ℂ := t • dz

theorem form01_antilinear (a v : ℂ) :
    form01 a (Complex.I * v) = -Complex.I * form01 a v := by
  simp [form01, map_mul]
  ring

theorem form10_complex_linear (t v : ℂ) :
    form10 t (Complex.I * v) = Complex.I * form10 t v := by
  simp [form10]
  ring

/-- The density comes from the actual wedge, rather than an assigned sign. -/
theorem complementary_wedge_coefficient (a t : ℂ) :
    orientedCoefficient (wedgeOne (form01 a) (form10 t)) = 2 * Complex.I * (a * t) := by
  simp [orientedCoefficient, form01, form10]
  ring

/-- Two anti-holomorphic coordinate one-forms wedge to zero on a complex curve. -/
theorem form01_wedge_form01 (a b : ℂ) :
    wedgeOne (form01 a) (form01 b) = 0 := by
  ext v
  simp [form01]
  ring

/-- Literal Dolbeault differential of a scalar function, in bidegree `(0,1)`. -/
def localDbarForm (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ := form01 (localDbar f z)

/-- The next local Dolbeault differential, before using the dimension-one vanishing. -/
def localDbar01 (a : ℂ → ℂ) (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  wedgeOne (form01 (localDbar a z)) dbarz

theorem localDbar01_eq_zero (a : ℂ → ℂ) (z : ℂ) : localDbar01 a z = 0 := by
  simpa [localDbar01, form01] using form01_wedge_form01 (localDbar a z) 1

/-- Nilpotence follows from the literal `(0,2)`-form vanishing on the chart. -/
theorem localDbar_squared (f : ℂ → ℂ) (z : ℂ) :
    localDbar01 (localDbar f) z = 0 := localDbar01_eq_zero _ _

/-- Differential of the complementary form `t dz`, in the order `dbarz ∧ dz`. -/
def localDbarComplementary (t : ℂ → ℂ) (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  wedgeOne (form01 (localDbar t z)) dz

theorem localDbarComplementary_coefficient (t : ℂ → ℂ) (z : ℂ) :
    orientedCoefficient (localDbarComplementary t z) = 2 * Complex.I * localDbar t z := by
  simpa [localDbarComplementary, form10] using
    complementary_wedge_coefficient (localDbar t z) 1

end ArithCoh.Archimedean
