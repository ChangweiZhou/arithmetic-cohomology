module

public import RequestProject.Jorgenson.ForwardHyperellipticInfinityChart
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Genuine genus-two hyperelliptic differential forms: the infinity transition

This is the SAME original smoothing
  C_t: y² = (x²-t)(1-x²)(4-x²)
as the Jorgenson forward geometric family. On the two affine
double-cover charts x and u=1/x with w=y/x³, the canonical differentials

  ω₀ = dx/y,        ω₁ = x dx/y

have exactly these infinity-chart expressions

  ω₀ = -u du / w,   ω₁ = -du / w.

They are regular at BOTH infinity points (u,w)=(0,±1), a concrete
canonical-bundle transition required before global periods can even
be defined. The algebra below is the coordinate Jacobian calculation,
not an assumption that the differentials extend.

As in the previous round, we DO NOT claim here that the proper
scheme has been glued, that branch-point local forms are regular,
that these span H⁰(K_C), or that a symplectic homology/period/spin marking
has been built. No Lean compilation was performed: source-level draft.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def affineCanonical0 (x y : ℂ) : ℂ := 1 / y
def affineCanonical1 (x y : ℂ) : ℂ := x / y

def infinityCanonical0 (u w : ℂ) : ℂ := -u / w
def infinityCanonical1 (u w : ℂ) : ℂ := -1 / w

/-- Pullback of dx/y under x=1/u, y=w/u³ and dx/du=-1/u². -/
theorem canonical0_infinity_transition (u w : ℂ)
    (hu : u ≠ 0) (hw : w ≠ 0) :
    (-1 / u ^ 2) *
      affineCanonical0 (1 / u) (w / u ^ 3) =
        infinityCanonical0 u w := by
  unfold affineCanonical0 infinityCanonical0
  field_simp [hu, hw]
  ring

/-- Pullback of x dx/y under the same actual overlap map. -/
theorem canonical1_infinity_transition (u w : ℂ)
    (hu : u ≠ 0) (hw : w ≠ 0) :
    (-1 / u ^ 2) *
      affineCanonical1 (1 / u) (w / u ^ 3) =
        infinityCanonical1 u w := by
  unfold affineCanonical1 infinityCanonical1
  field_simp [hu, hw]
  ring

/-- The first basis form has a zero at both compactifying points. -/
theorem canonical0_at_infinity_plus : infinityCanonical0 0 1 = 0 := by
  norm_num [infinityCanonical0]

theorem canonical0_at_infinity_minus : infinityCanonical0 0 (-1) = 0 := by
  norm_num [infinityCanonical0]

/-- The second basis form has nonzero leading value at the two infinity points. -/
theorem canonical1_at_infinity_plus : infinityCanonical1 0 1 = -1 := by
  norm_num [infinityCanonical1]

theorem canonical1_at_infinity_minus : infinityCanonical1 0 (-1) = 1 := by
  norm_num [infinityCanonical1]

/-- The two infinity coefficients are honest rational functions regular at
their chart points because w=±1 there. Their values are independent of t. -/
theorem canonical_infinity_values :
    (infinityCanonical0 0 1 = 0 ∧
      infinityCanonical1 0 1 = -1) ∧
    (infinityCanonical0 0 (-1) = 0 ∧
      infinityCanonical1 0 (-1) = 1) :=
  ⟨⟨canonical0_at_infinity_plus, canonical1_at_infinity_plus⟩,
   ⟨canonical0_at_infinity_minus, canonical1_at_infinity_minus⟩⟩

/-- The inverse affine-overlap coordinate transformation, with the exact
weight-three transition for the canonical double-cover model. -/
theorem doubleCover_chart_inverse (x y : ℂ) (hx : x ≠ 0) :
    ((1 / (1 / x) : ℂ), (y / x ^ 3) / (1 / x) ^ 3) = (x, y) := by
  apply Prod.ext <;> dsimp <;> field_simp [hx] <;> ring

/-- The same overlap transition is involutive on the infinity chart. -/
theorem doubleCover_chart_inverse_infinity (u w : ℂ) (hu : u ≠ 0) :
    ((1 / (1 / u) : ℂ), (w / u ^ 3) / (1 / u) ^ 3) = (u, w) :=
  doubleCover_chart_inverse u w hu

/-- Equivalence of the *actual polynomial chart equations* on the
nonzero-coordinate overlap (without an abstract gluing postulate). -/
theorem genusTwo_affine_chart_transition (t u w : ℂ) (hu : u ≠ 0) :
    genusTwoInfinityEquation t u w / u ^ 6 =
      genusTwoEquation t (1 / u) (w / u ^ 3) := by
  unfold genusTwoInfinityEquation genusTwoInfinitySextic
    genusTwoEquation genusTwoSextic ellipticQuartic
  field_simp [hu]
  ring

theorem genusTwo_affine_on_infinity_curve (t u w : ℂ)
    (hu : u ≠ 0) (hcurve : genusTwoInfinityEquation t u w = 0) :
    genusTwoEquation t (1 / u) (w / u ^ 3) = 0 := by
  rw [← genusTwo_affine_chart_transition t u w hu, hcurve]
  simp

end ArithCoh.Jorgenson.ForwardHyperelliptic
