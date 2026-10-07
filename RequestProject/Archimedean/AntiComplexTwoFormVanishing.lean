module

public import RequestProject.Archimedean.ChartForms

/-!
# Genuine complex-dimension-one vanishing for `(0,2)` forms

This is a source-only candidate. It has not been elaborated or compiled.
The ambient objects are actual continuous alternating real-bilinear forms.
Their `(0,2)` type is imposed by anti-complex-linearity in each argument,
not by requiring that the form be zero or lie in a prescribed span.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

/-- A real-bilinear alternating two-form has type `(0,2)` when multiplying
either argument by a complex scalar multiplies its value by the conjugate
scalar. The pair notation records the two actual tangent vectors. -/
def IsAntiComplexTwoForm (η : ℂ [⋀^Fin 2]→L[ℝ] ℂ) : Prop :=
  (∀ c u v : ℂ, η ![c * u, v] = star c * η ![u, v]) ∧
  (∀ c u v : ℂ, η ![u, c * v] = star c * η ![u, v])

theorem isAntiComplexTwoForm_zero :
    IsAntiComplexTwoForm (0 : ℂ [⋀^Fin 2]→L[ℝ] ℂ) := by
  constructor <;> intro c u v <;> simp

theorem isAntiComplexTwoForm_add
    (η θ : ℂ [⋀^Fin 2]→L[ℝ] ℂ)
    (hη : IsAntiComplexTwoForm η) (hθ : IsAntiComplexTwoForm θ) :
    IsAntiComplexTwoForm (η + θ) := by
  constructor
  · intro c u v
    change η ![c * u, v] + θ ![c * u, v] =
      star c * (η ![u, v] + θ ![u, v])
    rw [hη.1 c u v, hθ.1 c u v, mul_add]
  · intro c u v
    change η ![u, c * v] + θ ![u, c * v] =
      star c * (η ![u, v] + θ ![u, v])
    rw [hη.2 c u v, hθ.2 c u v, mul_add]

theorem isAntiComplexTwoForm_smul
    (b : ℂ) (η : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (hη : IsAntiComplexTwoForm η) :
    IsAntiComplexTwoForm (b • η) := by
  constructor
  · intro c u v
    change b * η ![c * u, v] = star c * (b * η ![u, v])
    rw [hη.1 c u v]
    ring
  · intro c u v
    change b * η ![u, c * v] = star c * (b * η ![u, v])
    rw [hη.2 c u v]
    ring

/-- In one complex dimension, the value on any two tangent vectors is
determined by the value on the repeated complex basis vector `(1,1)`. -/
theorem antiComplexTwoForm_apply
    (η : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (hη : IsAntiComplexTwoForm η) (u v : ℂ) :
    η ![u, v] = star u * (star v * η ![1, 1]) := by
  have hfirst : η ![u, v] = star u * η ![1, v] := by
    simpa only [mul_one] using hη.1 u 1 v
  have hsecond : η ![1, v] = star v * η ![1, 1] := by
    simpa only [mul_one] using hη.2 v 1 1
  rw [hfirst, hsecond]

/-- Every genuine `(0,2)` form on a complex line vanishes.
The dimension-one step is the preceding reduction to the complex basis `1`;
alternation then kills the repeated basis vector. -/
theorem antiComplexTwoForm_eq_zero
    (η : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (hη : IsAntiComplexTwoForm η) : η = 0 := by
  have hdiag : η ![(1 : ℂ), 1] = 0 :=
    η.map_eq_zero_of_eq ![1, 1] (i := (0 : Fin 2)) (j := 1) (by rfl) (by decide)
  apply ContinuousAlternatingMap.ext
  intro v
  change η v = 0
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  calc
    η v = η ![v 0, v 1] := congrArg η hv
    _ = star (v 0) * (star (v 1) * η ![1, 1]) :=
      antiComplexTwoForm_apply η hη (v 0) (v 1)
    _ = 0 := by rw [hdiag, mul_zero, mul_zero]

/-- The literal wedge of two anti-complex-linear one-forms has type `(0,2)`.
This proves the type property directly from the wedge formula. -/
theorem wedgeOne_isAntiComplexTwoForm
    (α β : ℂ →L[ℝ] ℂ)
    (hα : ∀ c v : ℂ, α (c * v) = star c * α v)
    (hβ : ∀ c v : ℂ, β (c * v) = star c * β v) :
    IsAntiComplexTwoForm (wedgeOne α β) := by
  constructor
  · intro c u v
    simp only [wedgeOne_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα c u, hβ c u]
    ring
  · intro c u v
    simp only [wedgeOne_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα c v, hβ c v]
    ring

/-- Full conjugate-scalar linearity of the literal coordinate `(0,1)` form. -/
theorem form01_smul_antilinear (a c v : ℂ) :
    form01 a (c * v) = star c * form01 a v := by
  simp [form01, map_mul] <;> ring

/-- The actual next Dolbeault differential satisfies the `(0,2)` type
condition before dimension-one vanishing is invoked. -/
theorem localDbar01_isAntiComplexTwoForm (a : ℂ → ℂ) (z : ℂ) :
    IsAntiComplexTwoForm (localDbar01 a z) := by
  simpa only [localDbar01, form01, one_smul] using
    wedgeOne_isAntiComplexTwoForm
      (form01 (localDbar a z)) (form01 1)
      (form01_smul_antilinear (localDbar a z)) (form01_smul_antilinear 1)

/-- An independent proof of the local vanishing through genuine type and
complex dimension one; it does not use `localDbar01_eq_zero`. -/
theorem localDbar01_eq_zero_from_antilinearity (a : ℂ → ℂ) (z : ℂ) :
    localDbar01 a z = 0 :=
  antiComplexTwoForm_eq_zero _ (localDbar01_isAntiComplexTwoForm a z)

end ArithCoh.Archimedean
