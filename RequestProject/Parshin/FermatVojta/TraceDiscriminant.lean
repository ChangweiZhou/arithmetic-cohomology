module
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-!
# Trace discriminants of scaled power families

The algebraic identity proved here uses the actual matrix of a linear trace
functional: scaling its `i`-th vector by `π^(N*i)` scales row `i` and column `i`
by that factor. Taking the determinant gives `π^(N*p*(p-1))`.

The specialization to `Algebra.trace` is the usual discriminant of a family,
as defined by mathlib's `Algebra.discr`. For a DVR, a unit discriminant of the
unscaled family is an explicit input, and the additive valuation of the
scaled discriminant is then computed from the proved determinant identity.

Existence of a tame Kummer power basis, and the assertion that an unramified
order has unit discriminant, are separate arithmetic inputs. This module
does not assert either of them or a global discriminant saving theorem.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace ArithCoh.Parshin.FermatVojta

/-- Twice the sum of the exponents in a power family of size `p`. -/
theorem sumFin_mul_two (p : ℕ) :
    (∑ i : Fin p, i.val) * 2 = p * (p - 1) := by
  rw [← @Finset.sum_range ℕ _ p (fun i => i)]
  exact Finset.sum_range_id_mul_two p

section LinearTrace

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {p : ℕ}

/-- The Gram matrix of the pairing `(x,y) ↦ τ(x*y)`. In the field-extension
specialization, `τ` is the actual field trace. -/
def traceGram (τ : S →ₗ[R] R) (b : Fin p → S) : Matrix (Fin p) (Fin p) R :=
  fun i j => τ (b i * b j)

/-- Row and column scaling of the trace pairing, before taking determinants. -/
theorem traceGram_scale (τ : S →ₗ[R] R) (b : Fin p → S) (d : Fin p → R) :
    traceGram τ (fun i => d i • b i) =
      Matrix.diagonal d * traceGram τ b * Matrix.diagonal d := by
  ext i j
  simp only [traceGram, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hmul : (d i • b i) * (d j • b j) = (d i * d j) • (b i * b j) := by
    simp [Algebra.smul_def, mul_mul_mul_comm]
  rw [hmul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- The determinant scales by the square of the product of vector scalars. -/
theorem det_traceGram_scale (τ : S →ₗ[R] R) (b : Fin p → S) (d : Fin p → R) :
    (traceGram τ (fun i => d i • b i)).det =
      (∏ i, d i) ^ 2 * (traceGram τ b).det := by
  rw [traceGram_scale, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring

/-- Powers of the scaled generator agree with the diagonally scaled power
family. This identity does not require that the family is a basis. -/
theorem scaledPowerFamily_eq (α : S) (π : R) (N : ℕ) :
    (fun i : Fin p => (algebraMap R S (π ^ N) * α) ^ i.val) =
      (fun i : Fin p => π ^ (N * i.val) • α ^ i.val) := by
  ext i
  simp [Algebra.smul_def, mul_pow, pow_mul]

/-- The trace-pairing matrix of powers of `β = π^N α` is obtained by
diagonal congruence from the matrix of powers of `α`. -/
theorem traceGram_scaledPower (τ : S →ₗ[R] R) (α : S) (π : R) (N : ℕ) :
    traceGram τ (fun i : Fin p => (algebraMap R S (π ^ N) * α) ^ i.val) =
      Matrix.diagonal (fun i : Fin p => π ^ (N * i.val)) *
        traceGram τ (fun i : Fin p => α ^ i.val) *
          Matrix.diagonal (fun i : Fin p => π ^ (N * i.val)) := by
  rw [scaledPowerFamily_eq]
  exact traceGram_scale τ _ _

/-- The square of the diagonal determinant, including the exact exponent. -/
theorem squared_product_powerScalars (π : R) (N p : ℕ) :
    (∏ i : Fin p, π ^ (N * i.val)) ^ 2 = π ^ (N * p * (p - 1)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← pow_mul]
  congr 1
  calc
    (N * ∑ i : Fin p, i.val) * 2 = N * ((∑ i : Fin p, i.val) * 2) := by ac_rfl
    _ = N * (p * (p - 1)) := by rw [sumFin_mul_two]
    _ = N * p * (p - 1) := by ac_rfl

/-- The discriminant scaling exponent is derived from the trace matrix and
the finite sum; it is not an assumed discriminant gap. -/
theorem det_traceGram_scaledPower (τ : S →ₗ[R] R) (α : S) (π : R) (N : ℕ) :
    (traceGram τ (fun i : Fin p => (algebraMap R S (π ^ N) * α) ^ i.val)).det =
      π ^ (N * p * (p - 1)) * (traceGram τ (fun i : Fin p => α ^ i.val)).det := by
  rw [scaledPowerFamily_eq, det_traceGram_scale, squared_product_powerScalars]

/-- The general matrix specializes definitionally to mathlib's trace matrix. -/
theorem traceGram_algebraTrace (b : Fin p → S) :
    traceGram (Algebra.trace R S) b = Algebra.traceMatrix R b := by
  rfl

/-- Scaling formula for mathlib's actual algebra discriminant. In particular
this applies to a finite field extension and its genuine field trace. -/
theorem algebra_discr_scaledPower (α : S) (π : R) (N : ℕ) :
    Algebra.discr R (fun i : Fin p => (algebraMap R S (π ^ N) * α) ^ i.val) =
      π ^ (N * p * (p - 1)) * Algebra.discr R (fun i : Fin p => α ^ i.val) := by
  simpa only [traceGram_algebraTrace, Algebra.discr_def] using
    det_traceGram_scaledPower (p := p) (Algebra.trace R S) α π N

/-- The same determinant identity for the actual basis of a power-basis
algebra. Supplying a power basis is separate from the scaling calculation. -/
theorem powerBasis_discr_scaled (pb : PowerBasis R S) (π : R) (N : ℕ) :
    Algebra.discr R
        (fun i : Fin pb.dim => (algebraMap R S (π ^ N) * pb.gen) ^ i.val) =
      π ^ (N * pb.dim * (pb.dim - 1)) * Algebra.discr R pb.basis := by
  have hpow : (pb.basis : Fin pb.dim → S) = fun i => pb.gen ^ i.val := by
    funext i
    exact pb.basis_eq_pow i
  simpa only [hpow] using
    algebra_discr_scaledPower (p := pb.dim) pb.gen π N

end LinearTrace

section DiscreteValuation

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing S] [Algebra R S] {p : ℕ}

/-- The actual additive valuation of the determinant after scaling by a DVR
uniformizer. The unscaled determinant may have any valuation, including `⊤`. -/
theorem addVal_discr_scaledPower (α : S) {π : R} (hπ : Irreducible π) (N : ℕ) :
    IsDiscreteValuationRing.addVal R
        (Algebra.discr R (fun i : Fin p => (algebraMap R S (π ^ N) * α) ^ i.val)) =
      ((N * p * (p - 1) : ℕ) : ℕ∞) +
        IsDiscreteValuationRing.addVal R (Algebra.discr R (fun i : Fin p => α ^ i.val)) := by
  rw [algebra_discr_scaledPower, IsDiscreteValuationRing.addVal_mul, hπ.addVal_pow]

/-- A unit discriminant of the original power family supplies valuation zero;
the valuation of the scaled family's actual discriminant is then computed. -/
theorem addVal_discr_scaledPower_of_isUnit (α : S) {π : R}
    (hπ : Irreducible π) (N : ℕ)
    (hunit : IsUnit (Algebra.discr R (fun i : Fin p => α ^ i.val))) :
    IsDiscreteValuationRing.addVal R
        (Algebra.discr R (fun i : Fin p => (algebraMap R S (π ^ N) * α) ^ i.val)) =
      ((N * p * (p - 1) : ℕ) : ℕ∞) := by
  rw [addVal_discr_scaledPower α hπ N,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hunit, add_zero]

/-- DVR specialization with a supplied power basis and supplied unit
discriminant of that basis. Both arithmetic inputs remain explicit. -/
theorem addVal_powerBasis_discr_scaled_of_isUnit (pb : PowerBasis R S) {π : R}
    (hπ : Irreducible π) (N : ℕ) (hunit : IsUnit (Algebra.discr R pb.basis)) :
    IsDiscreteValuationRing.addVal R
        (Algebra.discr R
          (fun i : Fin pb.dim => (algebraMap R S (π ^ N) * pb.gen) ^ i.val)) =
      ((N * pb.dim * (pb.dim - 1) : ℕ) : ℕ∞) := by
  apply addVal_discr_scaledPower_of_isUnit pb.gen hπ N
  have hpow : (pb.basis : Fin pb.dim → S) = fun i => pb.gen ^ i.val := by
    funext i
    exact pb.basis_eq_pow i
  simpa only [hpow] using hunit

end DiscreteValuation

end ArithCoh.Parshin.FermatVojta
