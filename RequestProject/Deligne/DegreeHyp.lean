import RequestProject.Deligne.MonogenicHyperelliptic
import RequestProject.Deligne.Degree

/-!
# Regression: `deg ω = 2g − 2` on hyperelliptic curves (worker H, 3a)

* `MonoData.cover_xU`, `xPow_add`, `xPow_eq_zpow`: on a monogenic cover, `xPow k = xᵏ`.
* `hypOmega_w`: MG6's `ω` of `y² = f(x)` is `L_{x^{g−1}}`.
* **`hyp_degL_omega`**: `deg ω = 2g − 2`, for every genus `g` (the degree of `degL` in `Degree`,
  `χ(L_ω) − χ(𝒪)`, with `d = 2`).
-/
noncomputable section
open Polynomial Module
open LaurentPolynomial (T T_add T_zero)
universe u
namespace ArithCoh.Deligne.Mgc
variable {R : Type u} [CommRing R]

theorem MonoData.cover_xU (D : MonoData R) : D.cover.xU = D.xPow 1 :=
  Units.ext (by
    show D.rho0 (AdjoinRoot.of _ X) = AdjoinRoot.of _ (T (-1))
    rw [D.rho0_of, D.base0_eq, toLaurent_X, LaurentPolynomial.invert_T])

theorem MonoData.xPow_add (D : MonoData R) (a b : ℤ) : D.xPow (a + b) = D.xPow a * D.xPow b :=
  Units.ext (by
    show AdjoinRoot.of _ (T (-(a + b))) = AdjoinRoot.of _ (T (-a)) * AdjoinRoot.of _ (T (-b))
    rw [← map_mul, ← T_add, neg_add])

theorem MonoData.xPow_eq_zpow (D : MonoData R) (k : ℤ) : D.xPow k = D.cover.xU ^ k := by
  have h0 : D.xPow 0 = 1 := Units.ext (by
    show AdjoinRoot.of _ (T (-0)) = 1
    rw [neg_zero, T_zero, map_one])
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, h0]
  | succ k ih => rw [D.xPow_add, ih, ← D.cover_xU, zpow_add_one]
  | pred k ih =>
    have := D.xPow_add (-(k : ℤ) - 1) 1
    rw [sub_add_cancel, ih, ← D.cover_xU] at this
    rw [zpow_sub_one, this, mul_inv_cancel_right]

theorem hypOmega_w [Nontrivial R] (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2) :
    (hypOmega g f hf).w = (hyp g f hf).cover.xU ^ ((g : ℤ) - 1) := by
  rw [← MonoData.xPow_eq_zpow]
  show (hyp g f hf).xPow (((g + 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - 2) = _
  congr 1; push_cast; ring

/-- **`deg ω = 2g − 2`** for the hyperelliptic curve `y² = f(x)` of genus `g` (MG6's `hypOmega`). -/
theorem hyp_degL_omega [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] (g : ℕ) (f : R[X])
    (hf : f.natDegree ≤ 2 * g + 2) :
    (hyp g f hf).cover.degL (hypOmega g f hf).w = 2 * (g : ℤ) - 2 := by
  rw [hypOmega_w, P1Cover.degL_xU_zpow]
  show ((g : ℤ) - 1) * ((1 + 1 : ℕ) : ℤ) = _
  push_cast; ring

end ArithCoh.Deligne.Mgc
