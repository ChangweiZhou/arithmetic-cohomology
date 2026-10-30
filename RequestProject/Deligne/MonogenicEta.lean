import RequestProject.Deligne.MonogenicWeierstrass

/-!
# `Θ` against the invariant differential on the Weierstrass family (worker D, MG4)

* `coeffXi_eq_theta`: `coeff_{x²y⁻¹}(a) = Res_{z=0}(Θ(a) dz)` (`Θ = (wOmega W).Θ`).
* **`wRes_eq_theta`**: D4b-2b's residue pairing `wRes`, i.e. the Čech data of `ω` in the frame
  of the invariant differential `η = dx/(2y + a₁x + a₃) = dy/∂ₓzPoly`, equals
  `Res_{z=0}(Θ(c c') dz)`, the pairing of MG2's `wOmega` (`traceDualOf_pairing`). So `η = Θ·dz`
  exactly (no sign, no unit): the trivialization `ω = L_1` of MG2 is the invariant
  differential's.

**Instance only** (Weierstrass). Both proofs are definitional unfolding (`rfl`).
-/

noncomputable section
open Polynomial ArithCoh.UniversalWeierstrass

namespace ArithCoh.Deligne.Mgc

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- `coeff_{x² y⁻¹} = Res_{z=0}(Θ(·) dz)`. -/
theorem coeffXi_eq_theta (a : OvRing W) :
    coeffXi W a = ((wOmega W).Θ a) (-1) := by
  change _ = ((wData W).theta a) (-1)
  rw [MonoData.theta_apply, T_mul_apply, LaurentPolynomial.invert_apply, ell,
    Module.Basis.coord_apply]
  rfl

/-- **The invariant differential is `Θ dz`**: D4b-2b's residue pairing `wRes` (Čech data of `ω`
in the frame of the invariant differential `η`) is `Res_{z=0}(Θ(c c') dz)`, the pairing that
`traceDualOf` uses on the monogenic cover. -/
theorem wRes_eq_theta (c c' : OvRing W) :
    wRes W c c' = ((wOmega W).Θ (c * c')) (-1) := by
  rw [wRes_apply, coeffXi_eq_theta]

end ArithCoh.Deligne.Mgc
