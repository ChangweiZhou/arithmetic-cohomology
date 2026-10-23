import ActualQuadraticThetaDivisor
/-!
# Gate A3 (first algebraic step): cusp local equations on the original chain charts

EtTh 1.1 (pp. 15-16) builds `R_N` by extracting an `N`-th root of `s1`, the section of
`L_1` whose zeros are the cusps, each of order one. This module works in the ORIGINAL
node chart coordinates of the actual chain: `x y = r`, with forward branch `x = T, y = r/T`
and backward (inversion) branch `x = rT, y = 1/T`, the same maps
`ActualQuadraticThetaDivisor.forward/backward` used by the quadratic divisor.

Take an exponent `M` (on `Y_M`, the cusps over the cusp `U = 1` of `Y` are `x^M = 1`).
The polynomial cusp equation `P = (x^M - 1)(y^M - 1)` glues across each node by `-T^M`, up to
the explicit overlap units `(1 - r^M T^{±M})`:

  `forward P * (1 - r^M T^M) = -T^M * (1 - r^M T^{-M}) * backward P`   (`cusp_transition`).

The truncated Jacobi-type correction `h_n = ∏_{k=1}^n (1 - r^{kM} x^M)(1 - r^{kM} y^M)`
telescopes (`thetaCorrection_telescope`). So the truncated product `e_n = P · h_n`
satisfies the exact identity

  `forward e_n * (1 - r^{(n+1)M} T^M) = -T^M * backward e_n * (1 - r^{(n+1)M} T^{-M})`
                                                         (`truncatedCusp_transition_aux`, stated with the common factor `(1 - r^M T^M)(1 - r^M T^{-M})` kept on both sides).

The remaining error factors are `≡ 1` modulo `r^{(n+1)M}`.

SCOPE / REMAINING: this module is exact Laurent-polynomial algebra only. It does not yet do
the following:
* pass to the adic limit `n → ∞` in the completed node rings, where the factors
  `1 - r^{kM} x^M` are units and the product converges;
* identify the cusp normalization `x^M = 1` with the original Tate-parameter coordinate;
* construct `s1` on the glued chain or the comparison `O(cusps) ≅ L^{⊗M}`.
No assumption of any of these is made.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACuspLocalEquation
open NumberField Iut.LocalConstruct LaurentPolynomial ActualNativeTateBase
  ActualQuadraticThetaDivisor
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

local notation "r" => parameter D w htwo hw

/-- The polynomial cusp equation `(x^M - 1)(y^M - 1)` in the original node chart. -/
def cuspPoly (M : ℕ) : MvPolynomial (Fin 2) (Integers D w) :=
  (MvPolynomial.X 0 ^ M - 1) * (MvPolynomial.X 1 ^ M - 1)

/-- One factor `(1 - r^{kM} x^M)(1 - r^{kM} y^M)` of the theta correction. -/
def thetaFactor (M k : ℕ) : MvPolynomial (Fin 2) (Integers D w) :=
  (1 - MvPolynomial.C (r ^ (k * M)) * MvPolynomial.X 0 ^ M) *
    (1 - MvPolynomial.C (r ^ (k * M)) * MvPolynomial.X 1 ^ M)

/-- The truncated correction `∏_{k=1}^n`. -/
def thetaCorrection (M n : ℕ) : MvPolynomial (Fin 2) (Integers D w) :=
  ∏ k ∈ Finset.range n, thetaFactor D w htwo hw M (k + 1)

/-- The truncated theta-product cusp equation `e_n = P · h_n`. -/
def truncatedCusp (M n : ℕ) : MvPolynomial (Fin 2) (Integers D w) :=
  cuspPoly D w M * thetaCorrection D w htwo hw M n

theorem forward_X0_pow (M : ℕ) :
    forward D w htwo hw (MvPolynomial.X 0 ^ M) = T (M : ℤ) := by
  simp [forward, T_pow]

theorem forward_X1_pow (M : ℕ) :
    forward D w htwo hw (MvPolynomial.X 1 ^ M) = C (r ^ M) * T (-(M : ℤ)) := by
  simp [forward, mul_pow, T_pow]

theorem backward_X0_pow (M : ℕ) :
    backward D w htwo hw (MvPolynomial.X 0 ^ M) = C (r ^ M) * T (M : ℤ) := by
  simp [backward, mul_pow, T_pow]

theorem backward_X1_pow (M : ℕ) :
    backward D w htwo hw (MvPolynomial.X 1 ^ M) = T (-(M : ℤ)) := by
  simp [backward, T_pow]

theorem forward_C (a : Integers D w) :
    forward D w htwo hw (MvPolynomial.C a) = C a := by
  simp [forward]

theorem backward_C (a : Integers D w) :
    backward D w htwo hw (MvPolynomial.C a) = C a := by
  simp [backward]

theorem T_mul_T_neg (M : ℕ) :
    (T (M : ℤ) * T (-(M : ℤ)) : LaurentPolynomial (Integers D w)) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

/-- **Cusp transition**: across each original node the polynomial cusp equation changes by
`-T^M`, up to the explicit overlap factors `(1 - r^M T^{±M})`. -/
theorem cusp_transition (M : ℕ) :
    forward D w htwo hw (cuspPoly D w M) * (1 - C (r ^ M) * T (M : ℤ)) =
      -T (M : ℤ) * (1 - C (r ^ M) * T (-(M : ℤ))) *
        backward D w htwo hw (cuspPoly D w M) := by
  simp only [cuspPoly, map_mul, map_sub, map_one, forward_X0_pow, forward_X1_pow,
    backward_X0_pow, backward_X1_pow]
  linear_combination (1 - C (r ^ M) * T (-(M : ℤ))) * (C (r ^ M) * T (M : ℤ) - 1) *
    T_mul_T_neg D w M

theorem C_pow_mul (M k : ℕ) :
    (C (r ^ (k * M)) * C (r ^ M) : LaurentPolynomial (Integers D w)) =
      C (r ^ ((k + 1) * M)) := by
  rw [← map_mul, ← pow_add]
  congr 2
  ring

theorem forward_thetaFactor (M k : ℕ) :
    forward D w htwo hw (thetaFactor D w htwo hw M k) =
      (1 - C (r ^ (k * M)) * T (M : ℤ)) * (1 - C (r ^ ((k + 1) * M)) * T (-(M : ℤ))) := by
  simp only [thetaFactor, map_mul, map_sub, map_one, forward_C, forward_X0_pow,
    forward_X1_pow, ← mul_assoc, C_pow_mul]

theorem backward_thetaFactor (M k : ℕ) :
    backward D w htwo hw (thetaFactor D w htwo hw M k) =
      (1 - C (r ^ ((k + 1) * M)) * T (M : ℤ)) * (1 - C (r ^ (k * M)) * T (-(M : ℤ))) := by
  simp only [thetaFactor, map_mul, map_sub, map_one, backward_C, backward_X0_pow,
    backward_X1_pow, ← mul_assoc, C_pow_mul]

/-- **Telescoping of the truncated theta correction** across each original node. -/
theorem thetaCorrection_telescope (M n : ℕ) :
    forward D w htwo hw (thetaCorrection D w htwo hw M n) *
        (1 - C (r ^ (1 * M)) * T (-(M : ℤ))) * (1 - C (r ^ ((n + 1) * M)) * T (M : ℤ)) =
      backward D w htwo hw (thetaCorrection D w htwo hw M n) *
        (1 - C (r ^ (1 * M)) * T (M : ℤ)) * (1 - C (r ^ ((n + 1) * M)) * T (-(M : ℤ))) := by
  induction n with
  | zero => simp [thetaCorrection]; ring
  | succ n ih =>
    simp only [thetaCorrection, Finset.prod_range_succ, map_mul] at ih ⊢
    rw [forward_thetaFactor, backward_thetaFactor]
    linear_combination (1 - C (r ^ ((n + 1 + 1) * M)) * T (-(M : ℤ))) *
      (1 - C (r ^ ((n + 1 + 1) * M)) * T (M : ℤ)) * ih

/-- **Truncated theta-product cusp transition**, with the cancellable overlap factors kept. -/
theorem truncatedCusp_transition_aux (M n : ℕ) :
    forward D w htwo hw (truncatedCusp D w htwo hw M n) *
        ((1 - C (r ^ M) * T (M : ℤ)) * (1 - C (r ^ M) * T (-(M : ℤ)))) *
        (1 - C (r ^ ((n + 1) * M)) * T (M : ℤ)) =
      -T (M : ℤ) * backward D w htwo hw (truncatedCusp D w htwo hw M n) *
        ((1 - C (r ^ M) * T (M : ℤ)) * (1 - C (r ^ M) * T (-(M : ℤ)))) *
        (1 - C (r ^ ((n + 1) * M)) * T (-(M : ℤ))) := by
  have hc := cusp_transition D w htwo hw M
  have ht := thetaCorrection_telescope D w htwo hw M n
  rw [one_mul] at ht
  simp only [truncatedCusp, map_mul]
  linear_combination
    (forward D w htwo hw (thetaCorrection D w htwo hw M n) *
      (1 - C (r ^ M) * T (-(M : ℤ))) * (1 - C (r ^ ((n + 1) * M)) * T (M : ℤ))) * hc +
    (-T (M : ℤ) * (1 - C (r ^ M) * T (-(M : ℤ))) *
      backward D w htwo hw (cuspPoly D w M)) * ht

end Iut.SourceFaithful.GateACuspLocalEquation
#print axioms Iut.SourceFaithful.GateACuspLocalEquation.cusp_transition
#print axioms Iut.SourceFaithful.GateACuspLocalEquation.thetaCorrection_telescope
#print axioms Iut.SourceFaithful.GateACuspLocalEquation.truncatedCusp_transition_aux
