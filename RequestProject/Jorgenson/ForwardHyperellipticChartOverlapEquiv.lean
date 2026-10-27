module

public import RequestProject.Jorgenson.ForwardHyperellipticHolomorphicDifferentials
public import Mathlib.Tactic.FieldSimp

/-!
# Constructed atlas overlap for the original genus-two smoothing

The original curve is not replaced by an abstract "compact family" record.
For every parameter t we use the two literal algebraic charts:

  y²=(x²-t)(1-x²)(4-x²),
  w²=(1-tu²)(u²-1)(4u²-1).

This module constructs an explicit equivalence of the nonzero-coordinate
overlaps, using u=1/x and w=y/x³, and proves both inverse laws and
their equation-preservation from the original polynomial identities.

It is an actual atlas *overlap identification* and a genuine next step
toward geometric compactification. The quotient/gluing topology,
properness, Riemann-surface structure, integral homology marking and
spin-characteristic transport remain separate mathematical tasks.
No Lean compilation, CI, or kernel audit was run in this round.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

/-- Nonzero-x locus of the actual affine chart. -/
def originalGenusTwoAffineOverlap (t : ℂ) : Type :=
  {p : ℂ × ℂ // genusTwoEquation t p.1 p.2 = 0 ∧ p.1 ≠ 0}

/-- Nonzero-u locus of the actual infinity chart. -/
def originalGenusTwoInfinityOverlap (t : ℂ) : Type :=
  {p : ℂ × ℂ // genusTwoInfinityEquation t p.1 p.2 = 0 ∧ p.1 ≠ 0}

/-- The explicit change of coordinates between the literal curve
charts, with no period-matrix or compactification assumption. -/
def originalGenusTwoAtlasOverlapEquiv (t : ℂ) :
    originalGenusTwoAffineOverlap t ≃ originalGenusTwoInfinityOverlap t where
  toFun := fun p => by
    rcases p with ⟨⟨x,y⟩, hcurve, hx⟩
    exact ⟨⟨1 / x, y / x ^ 3⟩,
      ⟨genusTwo_infinity_chart_on_curve t x y hx hcurve,
       one_div_ne_zero hx⟩⟩
  invFun := fun p => by
    rcases p with ⟨⟨u,w⟩, hcurve, hu⟩
    exact ⟨⟨1 / u, w / u ^ 3⟩,
      ⟨genusTwo_affine_on_infinity_curve t u w hu hcurve,
       one_div_ne_zero hu⟩⟩
  left_inv := by
    rintro ⟨⟨x,y⟩, hcurve, hx⟩
    apply Subtype.ext
    exact doubleCover_chart_inverse x y hx
  right_inv := by
    rintro ⟨⟨u,w⟩, hcurve, hu⟩
    apply Subtype.ext
    exact doubleCover_chart_inverse_infinity u w hu

/-- The actual curve's two charts agree on the common coordinate locus.
This is an equivalence of solution sets, not a mere isomorphism assumed
in the inputs. -/
theorem originalGenusTwoAtlasOverlap_equation_iff (t x y : ℂ)
    (hx : x ≠ 0) :
    genusTwoEquation t x y = 0 ↔
      genusTwoInfinityEquation t (1 / x) (y / x ^ 3) = 0 := by
  constructor
  · intro hcurve
    exact genusTwo_infinity_chart_on_curve t x y hx hcurve
  · intro hcurve
    have hu : (1 / x : ℂ) ≠ 0 := one_div_ne_zero hx
    have hback := genusTwo_affine_on_infinity_curve
      t (1 / x) (y / x ^ 3) hu hcurve
    have hinv := doubleCover_chart_inverse x y hx
    have hid := congrArg
      (fun p : ℂ × ℂ => genusTwoEquation t p.1 p.2) hinv
    simp only at hid
    rw [hid] at hback
    exact hback
  
end ArithCoh.Jorgenson.ForwardHyperelliptic
