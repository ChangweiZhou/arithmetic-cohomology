module

public import Mathlib

/-!
# Residue coordinates and exact integral interpolation for the Frey quartic (Frey.04)

For positive coprime integers `a, b` and `c = a + b`, branch values `(t₀, t_a, t_{-b}, t_∞)` have
residue coordinates
`U = -t₀/(ab) + t_a/(ac) + t_{-b}/(bc)`, `V = (t_a - t_{-b})/c`, `W₀ = (a t_a + b t_{-b})/c - t_∞`.
We verify the inverse map in the gauge `t_∞ = 0`, the determinant `-abc` of the integral inverse
matrix `T_{a,b}`, the plane congruences characterizing the coordinate module
`ℤ[x]/(x(x-a)(x+b))`, the unimodular triangular change of variables showing that the residue
coordinate lattice is `ℤ³`, and the Smith normal form `diag(1, 1, abc)` of `T_{a,b}`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ArithCoh

section Residues

variable (a b : ℚ)

/-- The residue coordinate `U = -t₀/(ab) + t_a/(ac) + t_{-b}/(bc)`, `c = a + b`. -/
def freyU (t0 ta tb : ℚ) : ℚ := -t0 / (a * b) + ta / (a * (a + b)) + tb / (b * (a + b))

/-- The residue coordinate `V = (t_a - t_{-b})/c`. -/
def freyV (ta tb : ℚ) : ℚ := (ta - tb) / (a + b)

/-- The residue coordinate `W₀ = (a t_a + b t_{-b})/c - t_∞`. -/
def freyW (ta tb tinf : ℚ) : ℚ := (a * ta + b * tb) / (a + b) - tinf

/-- **Frey (inverse map).** In the gauge `t_∞ = 0`,
`t₀ = -abU + (b-a)V + W₀`, `t_a = bV + W₀`, `t_{-b} = -aV + W₀`. -/
theorem frey_inverse {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (t0 ta tb : ℚ) :
    t0 = -(a * b) * freyU a b t0 ta tb + (b - a) * freyV a b ta tb + freyW a b ta tb 0 ∧
    ta = b * freyV a b ta tb + freyW a b ta tb 0 ∧
    tb = -a * freyV a b ta tb + freyW a b ta tb 0 := by
  have hc : a + b ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [freyU, freyV, freyW] <;> field_simp <;> ring

/-- **Frey.04 (residues of interpolating polynomials).** For branch values of a polynomial
`u + v x + w x²`, i.e. `t₀ = u`, `t_a = u + av + a²w`, `t_{-b} = u - bv + b²w`, the residue
coordinates are `U = w`, `V = v + (a-b)w`, `W₀ = u - t_∞ + (a-b)v + (a²-ab+b²)w`. -/
theorem frey_residues_of_poly {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (u v w tinf : ℚ) :
    freyU a b u (u + a * v + a ^ 2 * w) (u - b * v + b ^ 2 * w) = w ∧
    freyV a b (u + a * v + a ^ 2 * w) (u - b * v + b ^ 2 * w) = v + (a - b) * w ∧
    freyW a b (u + a * v + a ^ 2 * w) (u - b * v + b ^ 2 * w) tinf =
      u - tinf + (a - b) * v + (a ^ 2 - a * b + b ^ 2) * w := by
  have hc : a + b ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [freyU, freyV, freyW] <;> field_simp <;> ring

end Residues

/-- The integral inverse residue matrix `T_{a,b}`, sending `(U, V, W₀)` to `(t₀, t_a, t_{-b})`
in the gauge `t_∞ = 0`. -/
def freyT (a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-(a * b), b - a, 1; 0, b, 1; 0, -a, 1]

/-- `det T_{a,b} = -abc`. -/
theorem freyT_det (a b : ℤ) : (freyT a b).det = -(a * b * (a + b)) := by
  simp [freyT, Matrix.det_fin_three]
  ring

/-- **Frey.04 (plane congruences).** For coprime positive `a, b` and `c = a + b`, an integral
branch tuple `(t₀, t_a, t_{-b})` comes from the coordinate module `ℤ[x]/(x(x-a)(x+b))`, i.e. from
a polynomial `u + v x + w x²` with integer coefficients, exactly when
`a ∣ t_a - t₀`, `b ∣ t_{-b} - t₀` and `c ∣ t_a - t_{-b}`. -/
theorem frey_plane_congruences {a b : ℤ} (hab : IsCoprime a b)
    (t0 ta tb : ℤ) :
    (∃ u v w : ℤ, t0 = u ∧ ta = u + a * v + a ^ 2 * w ∧ tb = u - b * v + b ^ 2 * w) ↔
      (a ∣ ta - t0 ∧ b ∣ tb - t0 ∧ (a + b) ∣ ta - tb) := by
  constructor
  · rintro ⟨u, v, w, rfl, rfl, rfl⟩
    refine ⟨⟨v + a * w, by ring⟩, ⟨-v + b * w, by ring⟩, ⟨v + (a - b) * w, by ring⟩⟩
  · rintro ⟨⟨A1, hA1⟩, ⟨B1, hB1⟩, ⟨C1, hC1⟩⟩
    -- `A1 + B1 ≡ 0 (mod c)`
    have hsum : (a + b) ∣ A1 + B1 := by
      have hac : IsCoprime a (a + b) := by
        have := hab.add_mul_left_right 1
        simpa [add_comm] using this
      have h1 : a * (A1 + B1) = (a + b) * (C1 + B1) := by linear_combination -hA1 + hC1 + hB1
      have : (a + b) ∣ a * (A1 + B1) := ⟨C1 + B1, h1⟩
      exact hac.symm.dvd_of_dvd_mul_left this
    obtain ⟨w, hw⟩ := hsum
    refine ⟨t0, A1 - a * w, w, rfl, ?_, ?_⟩
    · linear_combination hA1
    · linear_combination hB1 + b * hw

/-- **Frey.04 (the residue-coordinate lattice is `ℤ³`).** The change of variables
`(w, v, u - t_∞) ↦ (U, V, W₀) = (w, v + (a-b)w, u - t_∞ + (a-b)v + (a²-ab+b²)w)` is a unimodular
triangular transformation of `ℤ³`: every integer triple `(U, V, W₀)` arises from a unique integer
triple `(u, v, w)` for any fixed integer `t_∞`. -/
theorem frey_residue_lattice (a b tinf : ℤ) (U V W : ℤ) :
    ∃! p : ℤ × ℤ × ℤ, p.2.2 = U ∧ p.2.1 + (a - b) * p.2.2 = V ∧
      p.1 - tinf + (a - b) * p.2.1 + (a ^ 2 - a * b + b ^ 2) * p.2.2 = W := by
  refine ⟨(W + tinf - (a - b) * (V - (a - b) * U) - (a ^ 2 - a * b + b ^ 2) * U,
    V - (a - b) * U, U), ⟨rfl, by ring, by ring⟩, ?_⟩
  rintro ⟨u, v, w⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  subst h1
  have hv : v = V - (a - b) * w := by linarith
  subst hv
  ext <;> simp; linarith

/-- If `x a - y b = 1`, explicit unimodular matrices `P = P₂ P₁` and `Q = Q₁ Q₂ Q₃ Q₄` bring
`T_{a,b}` to `diag(1, 1, abc)`. -/
lemma freyT_smith_of_bezout {a b x y : ℤ} (hxy : x * a - y * b = 1) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) ℤ, IsUnit P.det ∧ IsUnit Q.det ∧
      P * freyT a b * Q = Matrix.diagonal ![1, 1, a * b * (a + b)] := by
  let P : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, x, y; 0, b, a] * !![1, 0, 0; -1, 1, 0; -1, 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, 1, 0; a * b, -(b - a), 1] * !![1, 0, 0; -b, 1, 0; 0, 0, 1] *
      !![1, 0, 0; -(y * b * (a + b)), 1, 0; 0, 0, 1] * !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · have : P.det = 1 := by
      simp only [P, Matrix.det_mul, Matrix.det_fin_three]
      simp
      exact hxy
    rw [this]; exact isUnit_one
  · have : Q.det = -1 := by
      simp only [Q, Matrix.det_mul, Matrix.det_fin_three]
      simp
    rw [this]; exact isUnit_one.neg
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, freyT, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;>
      ring_nf <;>
      first
        | exact hxy
        | linear_combination (y * b * (a + b)) * hxy
        | linear_combination (-(y * b * (a + b))) * hxy

/-- **Frey.04 (Smith invariants).** For coprime `a, b`, the matrix `T_{a,b}` has Smith normal
form `diag(1, 1, abc)`: there are integer matrices `P, Q` with unit determinant such that
`P T_{a,b} Q = diag(1, 1, abc)`. -/
theorem freyT_smith {a b : ℤ} (hab : IsCoprime a b) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) ℤ, IsUnit P.det ∧ IsUnit Q.det ∧
      P * freyT a b * Q = Matrix.diagonal ![1, 1, a * b * (a + b)] := by
  obtain ⟨x, y, hxy⟩ := hab
  exact freyT_smith_of_bezout (x := x) (y := -y) (by linear_combination hxy)

end ArithCoh
