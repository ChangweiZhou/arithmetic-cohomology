import RequestProject.Deligne.SymmDeligne
import RequestProject.Deligne.MonogenicHyperelliptic
import RequestProject.Deligne.ProjectiveLine

/-!
# Regression on `ℙ¹_R` (`P1Cover.self`) for Deligne's symmetry (worker H, 3b)

* `monicSec hf`: the moving section `(f, y^{deg f} f(1/y))` of `L_{x^{deg f}}` for monic `f`;
  `monicSec_d`: `deg div = deg f` (from `degL_self`); `Nm_monicSec`: the symbol norms are D3's
  `EffDiv.nm` (`N_{V(f)}(g)`).
* **`p1_prComm_symbE`**: for coprime monic `f`, `g`, the plain `prComm` swaps the unit symbols of
  `(f, ·)` and `(g, ·)`. So the sign `(−1)^{deg·deg}` of `prComm_dSymb` is exactly D3's
  `weil_reciprocity` sign; this is the regression of the general `P1Cover` theorem against D3.
* `prSymmDeg_self_of_deg_one`, **`p1_prSymmDeg_O1`**: on `⟨𝒪(1), 𝒪(1)⟩`, Deligne's symmetry is
  `−1 = (−1)^{deg 𝒪(1)}` (D3's `symmetry_sign`, §6.2), whereas `prComm` is the identity.
  `secLin`, `secLin_coprime`: the disjoint sections `x`, `x + 1`, so `isDeligneSymm_unique`
  applies there.
-/

noncomputable section
open TensorProduct Module Polynomial
open LaurentPolynomial (T T_add T_zero)
universe u

namespace ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

lemma self_xU_pow_val (n : ℕ) :
    (((P1Cover.self (R := R)).xU ^ n : (P1Cover.self (R := R)).A01ˣ) :
      (P1Cover.self (R := R)).A01) = T n := by
  rw [Units.val_pow_eq_pow_val]
  show (Polynomial.toLaurent (X : R[X])) ^ n = T n
  rw [Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]

lemma self_ρ0 (p : R[X]) : (P1Cover.self (R := R)).ρ0 p = toLaurent p := rfl

lemma self_ρ1 (p : R[X]) :
    (P1Cover.self (R := R)).ρ1 p = LaurentPolynomial.invert (toLaurent p) := rfl

lemma self_y1 : (P1Cover.self (R := R)).y1 = (X : R[X]) := rfl

/-- `c` with `1 + y c = y^{deg f} f(1/y)`. -/
def monicC (f : R[X]) : (P1Cover.self (R := R)).A1 := (reflect f.natDegree f).divX

lemma self_eq_monic {f : R[X]} (hf : f.Monic) :
    (P1Cover.self (R := R)).ρ0 f = ↑((P1Cover.self (R := R)).xU ^ f.natDegree) *
      (P1Cover.self (R := R)).ρ1 (1 + (P1Cover.self (R := R)).y1 * monicC f) := by
  have h1 : (1 : R[X]) + X * (reflect f.natDegree f).divX = reflect f.natDegree f := by
    have := X_mul_divX_add (reflect f.natDegree f)
    rw [coeff_reflect, revAt_zero, ← Polynomial.leadingCoeff, hf.leadingCoeff, map_one] at this
    rw [add_comm]; exact this
  rw [self_xU_pow_val, self_y1, monicC, self_ρ1, self_ρ0, h1, Mgc.toLaurent_reflect _ f le_rfl,
    map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.involutive_invert, ← mul_assoc, ← T_add,
    add_neg_cancel, T_zero, one_mul]

/-- The moving section `(f, y^{deg f} f(1/y))` of `L_{x^{deg f}} = 𝒪(deg f)` on `ℙ¹_R`. -/
def monicSec {f : R[X]} (hf : f.Monic) :
    (P1Cover.self (R := R)).MovSec ((P1Cover.self (R := R)).xU ^ f.natDegree) :=
  MovSec.ofEq _ _ (self_eq_monic hf)

lemma monicSec_s0 {f : R[X]} (hf : f.Monic) : (monicSec hf).s0 = f := rfl

lemma monicSec_d {f : R[X]} (hf : f.Monic) : (monicSec hf).d = f.natDegree := by
  have h := degL_mov (monicSec hf)
  have h2 := degL_self (R := R) (f.natDegree : ℤ)
  rw [zpow_natCast] at h2
  exact_mod_cast h.symm.trans h2

omit [PreconnectedSpace (PrimeSpectrum R)] in
lemma Nm_congr' {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
    {n n' : ℕ} (hA : HasRank (R := R) A n) (hA' : HasRank (R := R) A n') (a : A) :
    Nm hA a = Nm hA' a := by
  obtain rfl := HasRank.unique hA hA'; rfl

/-- The symbol norms on `ℙ¹_R` are D3's norms `N_{V(f)}(g)`. -/
lemma Nm_monicSec {f : R[X]} (hf : f.Monic) (g : R[X]) :
    Nm (monicSec hf).hd (Ideal.Quotient.mk _ g) = (EffDiv.ofMonic f hf).nm g := by
  haveI : Module.Finite R (R[X] ⧸ Ideal.span {f}) := (EffDiv.ofMonic f hf).fin
  haveI : Module.Projective R (R[X] ⧸ Ideal.span {f}) := (EffDiv.ofMonic f hf).proj
  exact Nm_congr' (A := R[X] ⧸ Ideal.span {f}) _ _ _

/-- **Regression on `ℙ¹_R` against D3's Weil reciprocity**: for coprime monic `f`, `g`, the unit
symbols of `(f, ·)` and `(g, ·)` are swapped by the **plain** `prComm`. Equivalently the sign
`(−1)^{deg f · deg g}` of `prComm_dSymb` is exactly D3's `weil_reciprocity` sign
(`N_{V(f)}(g) = (−1)^{deg f deg g} N_{V(g)}(f)`), so Deligne's symmetry
`⟨f, g⟩ ↦ ⟨g, f⟩` is `prSymmDeg`, consistent with D3's `symmetry_sign`. -/
theorem p1_prComm_symbE {f g : R[X]} (hf : f.Monic) (hg : g.Monic) {a b : R[X]}
    (hab : a * f + b * g = 1) :
    (P1Cover.self (R := R)).prComm _ _ (symbE (monicSec hf) _).toLinearMap =
      (symbE (monicSec hg) _).toLinearMap := by
  have h := prComm_dSymb (monicSec hf) (monicSec hg) (a := a) (b := b) hab
  have hu := isUnit_Nm_of_coprime (monicSec hg) (monicSec hf) (a := b) (b := a)
    (by rw [add_comm]; exact hab)
  rw [dSymb, dSymb, LinearEquiv.map_smul, Nm_monicSec, Nm_monicSec, monicSec_d, monicSec_d,
    monicSec_s0, monicSec_s0, weil_reciprocity f g hf hg, smul_smul] at h
  rw [Nm_monicSec, monicSec_s0] at hu
  obtain ⟨u, hu⟩ := ((isUnit_one.neg).pow (f.natDegree * g.natDegree) : IsUnit ((-1 : R) ^ (f.natDegree * g.natDegree))).mul hu
  rw [← hu] at h
  have h2 := congrArg (fun z => ((u⁻¹ : Rˣ) : R) • z) h
  simpa only [smul_smul, Units.inv_mul, one_smul] using h2

/-- The sections `x` and `x + 1` of `𝒪(1) = L_x` on `ℙ¹_R`; their divisors `0`, `−1` are disjoint. -/
def secLin (r : R) : (P1Cover.self (R := R)).MovSec ((P1Cover.self (R := R)).xU ^ 1) :=
  MovSec.ofEq _ _ (s0 := X + Polynomial.C r) (c := monicC (X + Polynomial.C r)) (by
    have := self_eq_monic (monic_X_add_C r)
    rwa [natDegree_X_add_C] at this)

lemma degL_self_one : (P1Cover.self (R := R)).degL ((P1Cover.self (R := R)).xU ^ 1) = 1 := by
  rw [pow_one, ← zpow_one (P1Cover.self (R := R)).xU, degL_self]

omit [PreconnectedSpace (PrimeSpectrum R)] in
/-- On the diagonal, `prSymmDeg` is `(−1)^{deg L_w}`; for `deg L_w = 1` it is `−1` (while
`prComm_self`: `prComm` is the identity). -/
theorem prSymmDeg_self_of_deg_one {C : P1Cover R} [PreconnectedSpace (PrimeSpectrum R)]
    {w : C.A01ˣ} (hw : C.degL w = 1) (φ : C.pr w w) : C.prSymmDeg w w φ = -φ := by
  have h : C.prSymmDeg w w φ = ((-1 : Rˣ) ^ (C.degL w * C.degL w) : Rˣ) • φ := by
    rw [prSymmDeg, prComm_self, LinearEquiv.refl_trans]; rfl
  rw [h, hw, mul_one, zpow_one, Units.smul_def, Units.val_neg, Units.val_one]
  exact neg_one_smul R φ

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma lin_coprime : (-1 : R[X]) * (X + Polynomial.C 0) + 1 * (X + Polynomial.C 1) = 1 := by
  rw [map_zero, map_one]; ring

/-- The disjointness of `x` and `x + 1`. -/
lemma secLin_coprime : (-1 : (P1Cover.self (R := R)).A0) * (secLin (R := R) 0).s0 +
    1 * (secLin (R := R) 1).s0 = 1 := lin_coprime

/-- **On `⟨𝒪(1), 𝒪(1)⟩` over `ℙ¹_R`, Deligne's symmetry is `−1`** (`(−1)^{deg 𝒪(1)}`, §6.2), the
branch's `prComm` being the identity there. By `isDeligneSymm_unique` with the disjoint sections
`x`, `x + 1` (`secLin`, `secLin_coprime`), `prSymmDeg` is the only isomorphism with the symbol
property. -/
theorem p1_prSymmDeg_O1 (φ : (P1Cover.self (R := R)).pr (P1Cover.self.xU ^ 1) (P1Cover.self.xU ^ 1)) :
    (P1Cover.self (R := R)).prSymmDeg _ _ φ = -φ :=
  prSymmDeg_self_of_deg_one degL_self_one φ

end ArithCoh.Deligne.P1Cover
