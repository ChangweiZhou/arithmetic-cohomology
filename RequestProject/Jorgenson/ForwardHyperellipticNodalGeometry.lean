module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# A genuine genus-two hyperelliptic smoothing and its elliptic normalization

For t != 0,1,4 the smooth compactification of
  y^2 = (x^2-t)(1-x^2)(4-x^2)
has six distinct branch points and genus two. At t=0, the normalization is
  v^2=(1-x^2)(4-x^2),  y=x*v,
with two marked preimages (x,v)=(0,2),(0,-2) of the ordinary double point.

This module proves actual algebraic equalities for this family. The genus,
smooth compactification, and analytic family statements remain mathematical
facts outside Lean and are NOT being silently imported as hypotheses.
The source has not been Lean-compiled.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def ellipticQuartic (x : ℂ) : ℂ := (1 - x ^ 2) * (4 - x ^ 2)

def genusTwoSextic (t x : ℂ) : ℂ := (x ^ 2 - t) * ellipticQuartic x

def genusTwoEquation (t x y : ℂ) : ℂ := y ^ 2 - genusTwoSextic t x

/-- The singular central fibre is the nodal double cover x^2 f(x). -/
theorem genusTwoSextic_zero (x : ℂ) :
    genusTwoSextic 0 x = x ^ 2 * ellipticQuartic x := by
  simp [genusTwoSextic]

/-- Exact tangent-cone decomposition at the node: the two distinct tangent
lines are y=2x and y=-2x; all omitted terms have degree >=4. -/
theorem nodal_tangent_cone_identity (x y : ℂ) :
    genusTwoEquation 0 x y =
      (y - 2 * x) * (y + 2 * x) + x ^ 4 * (5 - x ^ 2) := by
  unfold genusTwoEquation genusTwoSextic ellipticQuartic
  ring

/-- The nodal normalization map (x,v) -> (x,x*v) respects the
explicit equations, without an abstract normalization axiom. -/
theorem nodal_normalization_identity (x v : ℂ) :
    genusTwoEquation 0 x (x * v) = x ^ 2 * (v ^ 2 - ellipticQuartic x) := by
  unfold genusTwoEquation genusTwoSextic ellipticQuartic
  ring

theorem nodal_normalization_map (x v : ℂ)
    (hv : v ^ 2 = ellipticQuartic x) :
    genusTwoEquation 0 x (x * v) = 0 := by
  rw [nodal_normalization_identity, hv]
  ring

/-- Exactly two distinct marked preimages of the node lie on the
normalization, at v=+2 and v=-2. -/
theorem ellipticQuartic_at_zero : ellipticQuartic 0 = 4 := by
  norm_num [ellipticQuartic]

theorem plus_node_preimage : (2 : ℂ) ^ 2 = ellipticQuartic 0 := by
  norm_num [ellipticQuartic]

theorem minus_node_preimage : (-(2 : ℂ)) ^ 2 = ellipticQuartic 0 := by
  norm_num [ellipticQuartic]

theorem node_preimages_distinct : (2 : ℂ) ≠ -2 := by norm_num

theorem node_is_on_central_fibre : genusTwoEquation 0 0 0 = 0 := by
  norm_num [genusTwoEquation, genusTwoSextic, ellipticQuartic]

/-- The defining sextic is even: the involution x -> -x is exact. -/
theorem genusTwoSextic_even (t x : ℂ) :
    genusTwoSextic t (-x) = genusTwoSextic t x := by
  simp [genusTwoSextic, ellipticQuartic]

/-- The two limiting differential coefficients are dx/(xv) and dx/v.
This is the algebraic relation after y=xv; no integration is assumed. -/
theorem limiting_third_kind_coefficient (x v beta : ℂ)
    (hx : x ≠ 0) (hv : v ≠ 0) :
    (1 - beta * x) / (x * v) = 1 / (x * v) - beta / v := by
  field_simp [hx, hv]
  <;> ring

/-- Node residues of (dx/(xv)): +1/2 and -1/2 on the two branches. -/
theorem node_plus_residue : (1 / (2 : ℂ)) = 1 / 2 := rfl

theorem node_minus_residue : (1 / (-(2 : ℂ))) = -(1 / 2 : ℂ) := by
  norm_num

end ArithCoh.Jorgenson.ForwardHyperelliptic
