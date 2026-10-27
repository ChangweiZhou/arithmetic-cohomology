import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Sign kernels for `x`-equalities on a generalized Weierstrass curve

Small, self-contained algebra lemmas behind the corrected sign argument:

* `y_factor`: two `y`-values over the same `x` satisfy
  `(y₁ - y₂) * (y₁ - negY x y₂) = 0` in any commutative ring, where
  `negY x y = -y - a₁ x - a₃`.
* `sign_global_of_domain`: in an integral domain (e.g. a function field) the sign is global.
* `sign_idempotent`, `y_eq_sign_mix`: in an arbitrary commutative ring, if `2y₂ + a₁x + a₃`
  is a unit, the "sign" is an idempotent `e`, and `y₁ = e*y₂ + (1-e)*negY x y₂`.
* `sign_global_of_connected`: with only trivial idempotents, one global sign.
* `point_eq_or_eq_neg_of_X_eq`: for points over a field, equal `x` means `P = Q` or `P = -Q`.
* `pointwise_sign_counterexample`: over `ℚ × ℚ` a pair of `y`-values over the same `x` that is
  in neither branch; so a componentwise sign does not give one global sign.
* `label_positive_branch`: `(t*u^2)^ℓ = u^(2ℓ)` whenever `t^ℓ = 1`.
-/

noncomputable section

namespace GateAKernels.SignDescent

open WeierstrassCurve WeierstrassCurve.Affine

section CommRing

variable {R : Type*} [CommRing R] (W : Affine R)

/-- Two `y`-values over the same `x` on a generalized Weierstrass curve:
`(y₁ - y₂) (y₁ - negY x y₂) = 0`, with `negY x y = -y - a₁ x - a₃`. Any commutative ring. -/
theorem y_factor {x y₁ y₂ : R} (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂) :
    (y₁ - y₂) * (y₁ - W.negY x y₂) = 0 := by
  rw [equation_iff] at h₁ h₂
  simp only [negY]
  linear_combination h₁ - h₂

/-- Pure ring kernel: if `a b = 0` and `b - a` is a unit with inverse `v`, then `e = b v` is an
idempotent with `e a = 0` and `(1 - e) b = 0`. -/
theorem idem_of_mul_eq_zero {a b v : R} (hab : a * b = 0) (hv : (b - a) * v = 1) :
    IsIdempotentElem (b * v) ∧ (b * v) * a = 0 ∧ (1 - b * v) * b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsIdempotentElem
    linear_combination (v ^ 2) * hab + (b * v) * hv
  · linear_combination v * hab
  · linear_combination (-v) * hab - b * hv

/-- The sign is an idempotent: if `y₂ - negY x y₂ = 2y₂ + a₁x + a₃` is a unit, there is an
idempotent `e` with `e (y₁ - y₂) = 0` (positive branch on `e`) and
`(1 - e) (y₁ - negY x y₂) = 0` (negative branch on `1 - e`). -/
theorem sign_idempotent {x y₁ y₂ : R} (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂)
    (hu : IsUnit (y₂ - W.negY x y₂)) :
    ∃ e : R, IsIdempotentElem e ∧ e * (y₁ - y₂) = 0 ∧ (1 - e) * (y₁ - W.negY x y₂) = 0 := by
  obtain ⟨u, hu⟩ := hu
  have hv : ((y₁ - W.negY x y₂) - (y₁ - y₂)) * ↑u⁻¹ = 1 := by
    rw [show (y₁ - W.negY x y₂) - (y₁ - y₂) = (u : R) by rw [hu]; ring]
    exact u.mul_inv
  exact ⟨_, idem_of_mul_eq_zero (y_factor W h₁ h₂) hv⟩

/-- Sign-mixed form: with the idempotent `e` of `sign_idempotent`,
`y₁ = e * y₂ + (1 - e) * negY x y₂`. -/
theorem y_eq_sign_mix {x y₁ y₂ : R} (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂)
    (hu : IsUnit (y₂ - W.negY x y₂)) :
    ∃ e : R, IsIdempotentElem e ∧ y₁ = e * y₂ + (1 - e) * W.negY x y₂ := by
  obtain ⟨e, he, hp, hn⟩ := sign_idempotent W h₁ h₂ hu
  exact ⟨e, he, by linear_combination hp + hn⟩

/-- If the ring has only the trivial idempotents (connected), the sign is global. -/
theorem sign_global_of_connected
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    {x y₁ y₂ : R} (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂)
    (hu : IsUnit (y₂ - W.negY x y₂)) :
    y₁ = y₂ ∨ y₁ = W.negY x y₂ := by
  obtain ⟨e, he, hm⟩ := y_eq_sign_mix W h₁ h₂ hu
  rcases hconn e he with rfl | rfl
  · right; simpa using hm
  · left; simpa using hm

/-- In an integral domain (for instance a function field, or a normal domain inside one), the
sign is global; no unit hypothesis is needed. -/
theorem sign_global_of_domain [IsDomain R] {x y₁ y₂ : R}
    (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂) :
    y₁ = y₂ ∨ y₁ = W.negY x y₂ := by
  rcases mul_eq_zero.mp (y_factor W h₁ h₂) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Positive branch for the generic `μ_ℓ` label: `(t u²)^ℓ = u^(2ℓ)` whenever `t^ℓ = 1`. -/
theorem label_positive_branch (ℓ : ℕ) {t : R} (ht : t ^ ℓ = 1) (u : R) :
    (t * u ^ 2) ^ ℓ = u ^ (2 * ℓ) := by
  rw [mul_pow, ht, one_mul, ← pow_mul]

end CommRing

section Field

variable {F : Type*} [Field F] (W : Affine F)

/-- Points over a field with the same `x`-coordinate: `P = Q` or `P = -Q`, where `-` is the
generalized Weierstrass negation `(x, y) ↦ (x, -y - a₁ x - a₃)`. -/
theorem point_eq_or_eq_neg_of_X_eq {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁)
    (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ = x₂) :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ ∨
      Point.some x₁ y₁ h₁ = -Point.some x₂ y₂ h₂ := by
  subst hx
  rcases Y_eq_of_X_eq h₁.1 h₂.1 rfl with h | h
  · subst h; exact Or.inl rfl
  · subst h; exact Or.inr (by rw [Point.neg_some])

end Field

/-- The curve `y² = x³ + 1` (`a₁ = a₂ = a₃ = a₄ = 0`, `a₆ = 1`) over `ℚ × ℚ`. -/
def wProd : Affine (ℚ × ℚ) := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 1 }

/-- In the product algebra `ℚ × ℚ`, the `y`-values `(3,3)` and `(3,-3)` over `x = (2,2)` both satisfy
the equation, and `2y₂` is a unit, yet `y₁` is in neither branch. So with more than one
component the sign is a vector of signs (an idempotent), not one global sign. -/
theorem pointwise_sign_counterexample :
    wProd.Equation (2, 2) (3, 3) ∧ wProd.Equation (2, 2) (3, -3) ∧
      IsUnit (((3, -3) : ℚ × ℚ) - wProd.negY (2, 2) (3, -3)) ∧
      ((3, 3) : ℚ × ℚ) ≠ (3, -3) ∧ ((3, 3) : ℚ × ℚ) ≠ wProd.negY (2, 2) (3, -3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [equation_iff]; simp only [wProd]; ext <;> norm_num
  · rw [equation_iff]; simp only [wProd]; ext <;> norm_num
  · refine ⟨⟨(6, -6), (1/6, -1/6), ?_, ?_⟩, ?_⟩
    · ext <;> norm_num
    · ext <;> norm_num
    · simp only [negY, wProd]; ext <;> norm_num
  · intro h; have := congrArg Prod.snd h; norm_num at this
  · intro h; have := congrArg Prod.fst h; simp only [negY, wProd] at this; norm_num at this

end GateAKernels.SignDescent
