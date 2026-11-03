import RequestProject.Deligne.MonogenicBCData
import RequestProject.Deligne.MonogenicOmega

/-!
# Hyperelliptic curves of every genus as monogenic covers (worker D, MG6)

Over any nontrivial commutative ring `R` (no smoothness, no `2` inverted):
* `toLaurent_reflect`: `toLaurent (reflect N f) = x^N f(x⁻¹)` for `deg f ≤ N`.
* **`hyp g f hf : MonoData R`**: `y² = f(x)`, `deg f ≤ 2g + 2`, degree `2` over `ℙ¹_x`. The chart
  at infinity is `y'² = f̃(x')`, `f̃ = reflect (2g+2) f = x'^{2g+2} f(1/x')`, `y' = x^{-(g+1)} y`
  (`m = g + 1`); `hrel` is `x^{2g+2} f̃(1/x) = f(x)`. This is the correct chart for both
  `deg f = 2g + 1` (one point at infinity) and `deg f = 2g + 2` (two).
* `MonoData.xPow D k = xᵏ`; `xPow_hw`: it is `MonoData.omega`'s `w` for `k = mn − 2`.
* `hypOmega`: `ω = L_{x^{g−1}}` (`w = x^{mn−2}`, `mn = g + 1`; degree `2g − 2`), `Θ = Tr(·/2y)`.
* **`hypRR12`**, **`hypTheta`**: Theorem 9.9(iii) and the theta form for every genus;
  `hyp_theta_odd`, `hypThetaOdd`: for `g = 2h + 1`, `S = L_{x^h}` is a theta characteristic.
  **Mumford `μ` is the only hypothesis.** For `g ≥ 2` it stays a hypothesis: Mumford's
  isomorphism is constructed on this branch only for `g = 0` (`p1Mumford`) and `g = 1`
  (`wMumford`).

**General** in `g` and `f` (instance family: hyperelliptic curves).
-/

noncomputable section
open Polynomial TensorProduct
open LaurentPolynomial (T T_add T_zero)
open scoped LaurentPolynomial
universe u

namespace ArithCoh.Deligne.Mgc

variable {R : Type u} [CommRing R]

/-- `x^N f(1/x)` in Laurent form: `toLaurent (reflect N f) = x^N · f(x⁻¹)` for `deg f ≤ N`. -/
theorem toLaurent_reflect (N : ℕ) (f : R[X]) (hf : f.natDegree ≤ N) :
    toLaurent (reflect N f) = T N * LaurentPolynomial.invert (toLaurent f) := by
  ext j
  rw [toL_apply, T_mul_apply, LaurentPolynomial.invert_apply, toL_apply]
  by_cases hj : 0 ≤ j
  · rw [if_pos hj, coeff_reflect]
    by_cases hjN : j.toNat ≤ N
    · rw [revAt_le hjN, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), show (revAt N) j.toNat = j.toNat by
        simp [revAt, hjN], coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [if_neg hj, coeff_eq_zero_of_natDegree_lt (by omega)]
    split_ifs <;> rfl

variable [Nontrivial R]

/-- **The hyperelliptic curve `y² = f(x)` of genus `g`** (`deg f ≤ 2g + 2`) over `ℙ¹_x`, degree
`2`: chart `y² = f(x)` over `R[x]`, chart at infinity `y'² = f̃(x')`, `f̃ = x'^{2g+2} f(1/x')`
(`reflect`), `y' = x^{-(g+1)} y` (`m = g + 1`). -/
def hyp (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2) : MonoData R where
  n := 1
  m := g + 1
  F0 := X ^ 2 - C f
  F1 := X ^ 2 - C (reflect (2 * g + 2) f)
  hF0 := monic_X_pow_sub_C _ two_ne_zero
  hF1 := monic_X_pow_sub_C _ two_ne_zero
  hd0 := natDegree_X_pow_sub_C
  hd1 := natDegree_X_pow_sub_C
  hrel := by
    rw [eval_subst]
    have hr : AdjoinRoot.root (ovP (X ^ 2 - C (reflect (2 * g + 2) f))) ^ 2 =
        AdjoinRoot.of _ (toLaurent (reflect (2 * g + 2) f)) := by
      have h : (X ^ 2 - C (reflect (2 * g + 2) f)).eval₂
          ((AdjoinRoot.of (ovP (X ^ 2 - C (reflect (2 * g + 2) f)))).comp toLaurent)
          (AdjoinRoot.root _) = 0 := by
        rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _
      simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, sub_eq_zero] using h
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      sub_comp, pow_comp, X_comp, C_comp, map_sub, map_pow, map_mul, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, mul_pow, hr, toLaurent_reflect _ f hf]
    have key : (T (-((g + 1 : ℕ) : ℤ)) : R[T;T⁻¹]) ^ 2 *
        (T ((2 * g + 2 : ℕ) : ℤ) * LaurentPolynomial.invert (toLaurent f)) = MonoData.phi0 f := by
      rw [← mul_assoc, LaurentPolynomial.T_pow, ← T_add,
        show ((2 : ℕ) : ℤ) * -((g + 1 : ℕ) : ℤ) + ((2 * g + 2 : ℕ) : ℤ) = 0 by push_cast; ring,
        T_zero, one_mul]
      rfl
    have h2 := congrArg (AdjoinRoot.of (ovP (X ^ 2 - C (reflect (2 * g + 2) f)))) key
    simp only [map_mul, map_pow] at h2 ⊢
    linear_combination h2


omit [Nontrivial R] in
/-- `xᵏ` as a unit of the overlap of a monogenic cover (`x = y⁻¹`, so the value is `y^{-k}`). -/
def MonoData.xPow (D : MonoData R) (k : ℤ) : D.A01ˣ where
  val := AdjoinRoot.of _ (T (-k))
  inv := AdjoinRoot.of _ (T k)
  val_inv := by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  inv_val := by rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]

omit [Nontrivial R] in
/-- The canonical `w = x^{mn−2}` of `MonoData.omega`. -/
theorem MonoData.xPow_hw (D : MonoData R) :
    ((D.xPow ((D.m : ℤ) * D.n - 2) : D.A01ˣ) : D.A01) =
      AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n)) := by
  change AdjoinRoot.of _ (T (-((D.m : ℤ) * D.n - 2))) = _
  rw [neg_sub]

variable (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2)

/-- `ω` of the hyperelliptic curve as the trace dual, `Θ = Tr(·/2y)`, `ω = L_{x^{g−1}}`
(`w = x^{mn−2}`, `m = g + 1`, `n = 1`; degree `2g − 2`). -/
def hypOmega : RR.P1C.OmegaData (hyp g f hf).cover :=
  (hyp g f hf).omega _ (hyp g f hf).xPow_hw

variable [PreconnectedSpace (PrimeSpectrum R)]

/-- **Theorem 9.9(iii) for hyperelliptic curves of every genus `g`**: Mumford `μ` is the only
hypothesis (for `g ≥ 2` it is not constructed on this branch). -/
def hypRR12 (t : (hyp g f hf).cover.A01ˣ) {LE : Type u} [AddCommGroup LE] [Module R LE]
    [Module.Invertible R LE] (r : ℕ)
    (μ : RR.MumfordIso R ((hyp g f hf).cover.L 1).lam
      ((hyp g f hf).cover.pr (hypOmega g f hf).w (hypOmega g f hf).w)) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (RR.ic2 R LE ((hyp g f hf).cover.L 1).lam ((hyp g f hf).cover.L t).lam r)
      ≃ₗ[R] ⨂[R]^r ((hyp g f hf).cover.pr (hypOmega g f hf).w (hypOmega g f hf).w) ⊗[R]
        ⨂[R]^6 ((hyp g f hf).cover.pr t (t * (hypOmega g f hf).w⁻¹)) :=
  (hyp g f hf).rr12Mono _ (hyp g f hf).xPow_hw t r μ

/-- **The theta form for hyperelliptic curves of every genus**, `S = L_s`, `s² = w`; Mumford `μ`
is the only other hypothesis. -/
def hypTheta {s : (hyp g f hf).cover.A01ˣ} (hs : s * s = (hypOmega g f hf).w)
    (μ : RR.MumfordIso R ((hyp g f hf).cover.L 1).lam
      ((hyp g f hf).cover.pr (hypOmega g f hf).w (hypOmega g f hf).w)) :
    ⨂[R]^4 ((((hyp g f hf).cover.L s).lam ⊗[R] ((hyp g f hf).cover.L s).lam) ⊗[R]
      ((hyp g f hf).cover.L 1).lam) ≃ₗ[R] R :=
  (hyp g f hf).thetaMono _ (hyp g f hf).xPow_hw hs μ

omit [PreconnectedSpace (PrimeSpectrum R)] in
/-- For odd genus `g = 2h + 1`, `S = L_{x^h}` is a theta characteristic: `(x^h)² = x^{g−1}`. -/
theorem hyp_theta_odd (h : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * (2 * h + 1) + 2) :
    (hyp (2 * h + 1) f hf).xPow h * (hyp (2 * h + 1) f hf).xPow h =
      (hypOmega (2 * h + 1) f hf).w := by
  apply Units.ext
  change AdjoinRoot.of _ (T (-(h : ℤ))) * AdjoinRoot.of _ (T (-(h : ℤ))) =
    AdjoinRoot.of _ (T (-(((2 * h + 1 + 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - 2)))
  rw [← map_mul, ← T_add]
  congr 2; push_cast; ring

/-- **Odd genus `g = 2h + 1`**: the theta form for `S = L_{x^h}`, Mumford the only hypothesis. -/
def hypThetaOdd (h : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * (2 * h + 1) + 2)
    (μ : RR.MumfordIso R ((hyp (2 * h + 1) f hf).cover.L 1).lam
      ((hyp (2 * h + 1) f hf).cover.pr (hypOmega (2 * h + 1) f hf).w
        (hypOmega (2 * h + 1) f hf).w)) :
    ⨂[R]^4 ((((hyp (2 * h + 1) f hf).cover.L ((hyp (2 * h + 1) f hf).xPow h)).lam ⊗[R]
      ((hyp (2 * h + 1) f hf).cover.L ((hyp (2 * h + 1) f hf).xPow h)).lam) ⊗[R]
      ((hyp (2 * h + 1) f hf).cover.L 1).lam) ≃ₗ[R] R :=
  hypTheta (2 * h + 1) f hf (hyp_theta_odd h f hf) μ

end ArithCoh.Deligne.Mgc
