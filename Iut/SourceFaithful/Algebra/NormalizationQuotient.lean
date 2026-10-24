
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Field.Basic

/-!
# Normalization quotient identities (standalone, Lean/Mathlib 4.28 scratch check)

Generic commutative-group and field algebra only.  These identities support the rescaled
root maps of `IutBridge428.RescaledRoot`; they are *not* statements about algebraicity or
periodicity of theta functions, and no theta function / Tate parameter is defined here.

* `Iut.SourceFaithful.Algebra.NormalizationQuotient.F_eq_F_mul_lambda_pow` :
  `F_N = F_Nk * lambda_Nk ^ N`.
* `Iut.SourceFaithful.Algebra.NormalizationQuotient.lambda_transitivity` :
  `dNkk^(k*j)/dN = (dNkk^j/dNk)^k * (dNk^k/dN)`.
* `Iut.SourceFaithful.Algebra.NormalizationQuotient.root_coordinate` :
  `sigma^(N*k) = F_Nk → (sigma^k * lambda_Nk)^N = F_N`.
* `Iut.SourceFaithful.Algebra.NormalizationQuotient.quotient_invariant` : the cancellation lemma
  `(f / g^N)(d x) = (f / g^N)(x)` from `f (d x) = a x ^ N * f x`, `g (d x) = a x * g x`,
  `a x ≠ 0`.

Positivity of `N, k, j` is not needed for any of the group identities, so it is not assumed.
For units of a ring, instantiate `G := Rˣ`.
-/

noncomputable section

namespace Iut.SourceFaithful.Algebra.NormalizationQuotient

section CommGroupIdentities

variable {G : Type*} [CommGroup G]

/-- Normalized quotient at level `N`: `F_N = T / dN ^ N`. -/
def normF (T d : G) (N : ℕ) : G := T / d ^ N

/-- Comparison constant `lambda_Nk = dNk ^ k / dN`. -/
def normLambda (dN dNk : G) (k : ℕ) : G := dNk ^ k / dN

/-- `F_N = F_Nk * lambda_Nk ^ N`, where `F_Nk = T / dNk ^ (N * k)`. -/
theorem F_eq_F_mul_lambda_pow (T dN dNk : G) (N k : ℕ) :
    normF T dN N = normF T dNk (N * k) * normLambda dN dNk k ^ N := by
  unfold normF normLambda
  rw [div_pow, ← pow_mul, Nat.mul_comm k N, div_mul_div_cancel]

/-- Transitivity of the comparison constants:
`dNkk^(k*j)/dN = (dNkk^j/dNk)^k * (dNk^k/dN)`. -/
theorem lambda_transitivity (dN dNk dNkk : G) (k j : ℕ) :
    dNkk ^ (k * j) / dN = (dNkk ^ j / dNk) ^ k * (dNk ^ k / dN) := by
  rw [div_pow, ← pow_mul, Nat.mul_comm j k, div_mul_div_cancel]

/-- Same statement phrased with `normLambda`. -/
theorem normLambda_transitivity (dN dNk dNkk : G) (k j : ℕ) :
    normLambda dN dNkk (k * j) = normLambda dNk dNkk j ^ k * normLambda dN dNk k :=
  lambda_transitivity dN dNk dNkk k j

/-- Root coordinate: if `sigma ^ (N * k) = F_Nk` then `(sigma ^ k * lambda_Nk) ^ N = F_N`. -/
theorem root_coordinate (T dN dNk sigma : G) (N k : ℕ)
    (hsigma : sigma ^ (N * k) = normF T dNk (N * k)) :
    (sigma ^ k * normLambda dN dNk k) ^ N = normF T dN N := by
  rw [F_eq_F_mul_lambda_pow T dN dNk N k, ← hsigma, mul_pow, ← pow_mul, Nat.mul_comm k N]

end CommGroupIdentities

section FieldCancellation

variable {X : Type*} {K : Type*} [Field K]

/-- Pointwise cancellation lemma (field-valued functions on a domain `X`, endomorphism
`d : X → X`).  If `f (d x) = a x ^ N * f x`, `g (d x) = a x * g x`, and `a x ≠ 0`, then
`f (d x) / g (d x) ^ N = f x / g x ^ N`.

Note: with Lean's convention `y / 0 = 0`, the hypothesis `g x ≠ 0` is not needed for
this equality (if `g x = 0` both sides are `0`); see `quotient_invariant_of_ne_zero` for the
version with the additional (unused) nonvanishing hypothesis on `g`. -/
theorem quotient_invariant (f g a : X → K) (d : X → X) (N : ℕ) (x : X)
    (hf : f (d x) = a x ^ N * f x) (hg : g (d x) = a x * g x) (ha : a x ≠ 0) :
    f (d x) / g (d x) ^ N = f x / g x ^ N := by
  rw [hf, hg, mul_pow, mul_div_mul_left _ _ (pow_ne_zero N ha)]

/-- Version of `quotient_invariant` with the hypotheses as requested (both `a x` and `g x`
nonzero).  The hypothesis `hg0` is not used by the proof; see `quotient_invariant`. -/
theorem quotient_invariant_of_ne_zero (f g a : X → K) (d : X → X) (N : ℕ) (x : X)
    (hf : f (d x) = a x ^ N * f x) (hg : g (d x) = a x * g x) (ha : a x ≠ 0)
    (_hg0 : g x ≠ 0) :
    f (d x) / g (d x) ^ N = f x / g x ^ N :=
  quotient_invariant f g a d N x hf hg ha

/-- Global form: if the automorphy equations hold everywhere and `a` never vanishes,
the quotient `x ↦ f x / g x ^ N` is invariant under `d`. -/
theorem quotient_comp_eq (f g a : X → K) (d : X → X) (N : ℕ)
    (hf : ∀ x, f (d x) = a x ^ N * f x) (hg : ∀ x, g (d x) = a x * g x)
    (ha : ∀ x, a x ≠ 0) :
    (fun x => f x / g x ^ N) ∘ d = fun x => f x / g x ^ N := by
  funext x
  exact quotient_invariant f g a d N x (hf x) (hg x) (ha x)

end FieldCancellation

end Iut.SourceFaithful.Algebra.NormalizationQuotient
