module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RequestProject.Faltings.Calculus.NoetherFormula_Defs

/-!
# §6 Noether's formula — the bundle/moduli side

The paper's moduli argument: over the stack of stable curves the
Riemann–Roch computation gives an isomorphism
`λ(Rp_* ω_X)^{⊗12} ≅ λ(Rp_* O_X) ⊗ (⊗_j O(A_j)^{⊗c_j})`
with rational coefficients `c_j` on the boundary divisors `A_j`
(`A_0` = irreducible singular locus, `A_j` for `j > 0` = reducible locus
with components of genera `j`, `g−j`).

The coefficients are all `1`: the paper checks this by degenerating to a
curve with one double point and components of genera `j`, `g−j`. On the
singular fibre, with components `Y`, `Z`: `Y² = Z² = −1`, `Y·Z = +1`
(so `(Y+Z)² = 0`, the fibre class), and a general line bundle of bidegree
`(j, g−j)` has no sections and no `H¹`. The abstract core of the
coefficient computation is `boundary_coeff_one`; the intersection
computation is `fiber_class_sq_zero`.

The passage from the bundle isomorphism to the degree identity (via the
Jacobian/theta coverings `Q`, `P` and Riemann–Roch Theorem 3) is the
paper's deep argument; its *conclusion* — the degree form of the Noether
identity — is recorded as the NAMED hypothesis `ArithmeticNoetherIdentity`.
What we prove here: the coefficient determination and its formal
consequences.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

open ArithCoh.Archimedean.Wentworth

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : ArakelovSetup X Div}
variable {HP : HermPic} [AddCommGroup HP.L]

/-- NAMED HYPOTHESIS (paper §6, conclusion of the moduli/theta argument):
    the degree form of the arithmetic Noether identity,
    `12·λ̂(ω_X) = (ω_X, ω_X) + δ`. -/
public structure ArithmeticNoetherIdentity (D : NoetherData X Div S HP)
    (hd : HermDeg HP) : Prop where
  deg_eq : 12 * hd.hdeg D.lambdaOmega
    = S.pair S.omega S.omega + noetherDelta D.places

/-- Abstract core of the `c_j = 1` computation (§6): the degeneration
    changes `(S·χ − Θ)` from `4(ω_X,ω_X)` to `4((ω_X,ω_X)+1)`, so the
    boundary contribution `d` is nonzero; from `c·d = d` we get `c = 1`. -/
public theorem boundary_coeff_one (c : ℚ) (d : ℝ) (hd : d ≠ 0)
    (h : (c : ℝ) * d = d) : c = 1 := by
  have hc : (c : ℝ) = 1 := by
    have h2 : ((c : ℝ) - 1) * d = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hd
  have h1 : (c : ℝ) = ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; exact hc
  exact Rat.cast_inj.mp h1

/-- On the degenerate fibre with components `Y` (genus `j`), `Z`
    (genus `g−j`): `Y² = Z² = −1`, `Y·Z = +1`, so the fibre class
    `Y + Z` has self-intersection `0`. -/
public theorem fiber_class_sq_zero (ip : CalcPairing Div)
    (Y Z : Div)
    (hYY : ip.pair Y Y = -1) (hZZ : ip.pair Z Z = -1)
    (hYZ : ip.pair Y Z = 1) :
    ip.pair (Y + Z) (Y + Z) = 0 := by
  rw [ip.pair_add_add, hYY, hZZ, hYZ, ip.symm Z Y, hYZ]; ring

/-- The paper's degeneration conclusion packaged: if for every boundary
    component the coefficient equation `c_j·d_j = d_j` holds with
    `d_j ≠ 0` (from the `(S·χ − Θ)` change computation), then every
    `c_j = 1`. -/
public theorem degen_coeffs_one (D : NoetherData X Div S HP)
    (d : Fin D.nBdry → ℝ)
    (hd : ∀ j, d j ≠ 0)
    (h : ∀ j, (D.bdryCoeff j : ℝ) * d j = d j) :
    ∀ j, D.bdryCoeff j = 1 :=
  fun j => boundary_coeff_one (D.bdryCoeff j) (d j) (hd j) (h j)

end ArithCoh.Faltings.Calculus.Formal
