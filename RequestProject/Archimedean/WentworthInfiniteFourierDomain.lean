module

public import RequestProject.Archimedean.WentworthGalerkinTransferIdentity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# An honest infinite Fourier domain for Wentworth's unbounded continuation

The source describes E_R(eps) as an *unbounded* radial harmonic continuation
but uses an everywhere defined bounded inverse on L². A domain and range
model are essential: an unbounded operator cannot be an everywhere-defined
continuous linear map L² → L².

For the exterior-disk *diagonal* model (P=|V| on every real Fourier mode),
logarithmic inward propagation through t≥0 multiplies frequency n by
exp(n*t). The zero/constant Fourier coefficient is unchanged. The inverse
multiplies by exp(-n*t), which is bounded on square-summable coefficients.

This file constructs these functions on all sequences and a genuine
bijection from the *weighted graph domain* onto the square-summable
sequences, proves its inverse remains square-summable with energy bound
≤1, and proves constant-mode invariance.

The coefficient square-summability here models positive real Fourier
frequencies. It is not yet the circle's complex ±n Hilbert isometry,
and this pure diagonal case is NOT the full punctured compact-surface
Dirichlet-to-Neumann operator, which mixes frequencies.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierDomain

/-- The norm-square summability predicate for infinite real Fourier data. -/
def SquareSummable (f : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ => (f n)^2)

/-- Exterior-disk harmonic inward multiplier at log-radius t. -/
def inwardWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) * t)

/-- Outward inverse multiplier (always nonzero). -/
def outwardWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) * t))

def inward (t : ℝ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun n => inwardWeight t n * f n

def outward (t : ℝ) (g : ℕ → ℝ) : ℕ → ℝ :=
  fun n => outwardWeight t n * g n

/-- Domain of the generally unbounded inward continuation, defined
without asserting it acts on every square-summable sequence. -/
def InwardDomain (t : ℝ) (f : ℕ → ℝ) : Prop :=
  SquareSummable (inward t f)

theorem weight_mul_inverse (t : ℝ) (n : ℕ) :
    inwardWeight t n * outwardWeight t n = 1 := by
  unfold inwardWeight outwardWeight
  rw [← Real.exp_add]
  simp

theorem inward_outward (t : ℝ) (g : ℕ → ℝ) :
    inward t (outward t g) = g := by
  funext n
  change inwardWeight t n * (outwardWeight t n * g n) = g n
  rw [← mul_assoc, weight_mul_inverse, one_mul]

theorem outward_inward (t : ℝ) (f : ℕ → ℝ) :
    outward t (inward t f) = f := by
  funext n
  change outwardWeight t n * (inwardWeight t n * f n) = f n
  rw [← mul_assoc, mul_comm (outwardWeight t n) (inwardWeight t n),
    weight_mul_inverse, one_mul]

/-- This proof *includes the constant Fourier mode*, rather than
silently excluding n=0 as in the positive-frequency scalar formulas. -/
theorem inward_constant_mode (t : ℝ) (f : ℕ → ℝ) :
    inward t f 0 = f 0 := by
  simp [inward, inwardWeight]

theorem outward_constant_mode (t : ℝ) (g : ℕ → ℝ) :
    outward t g 0 = g 0 := by
  simp [outward, outwardWeight]

theorem outwardWeight_le_one (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ outwardWeight t n ∧ outwardWeight t n ≤ 1 := by
  constructor
  · exact (Real.exp_pos _).le
  · unfold outwardWeight
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) ht))

theorem outward_square_le (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (n : ℕ) :
    (outward t g n)^2 ≤ (g n)^2 := by
  obtain ⟨hw0, hw1⟩ := outwardWeight_le_one t ht n
  have hp : (outwardWeight t n)^2 ≤ 1 := pow_le_one₀ hw0 hw1
  change (outwardWeight t n * g n)^2 ≤ (g n)^2
  rw [mul_pow]
  calc
    (outwardWeight t n)^2 * (g n)^2 ≤ 1 * (g n)^2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = (g n)^2 := one_mul _

/-- The inverse is an actual total map on Fourier ℓ² coefficients. -/
theorem outward_squareSummable (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (hg : SquareSummable g) :
    SquareSummable (outward t g) := by
  change Summable (fun n : ℕ => (outward t g n)^2)
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => outward_square_le t ht g n) hg

/-- The inverse's squared ℓ² norm is at most that of its input.
Unlike the finite Galerkin contraction, no finite-dimensional
rank-nullity argument is used here. -/
theorem outward_energy_le (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (hg : SquareSummable g) :
    (∑' n : ℕ, (outward t g n)^2) ≤
      ∑' n : ℕ, (g n)^2 := by
  exact (outward_squareSummable t ht g hg).tsum_le_tsum
    (fun n => outward_square_le t ht g n) hg

/-- The specified graph domain lies inside ℓ² for nonnegative inward
time. No false assertion that every ℓ² input lies in the domain. -/
theorem domain_squareSummable (t : ℝ) (ht : 0 ≤ t)
    (f : ℕ → ℝ) (hf : InwardDomain t f) :
    SquareSummable f := by
  have h := outward_squareSummable t ht (inward t f) hf
  simpa only [outward_inward] using h

/-- Every ℓ² output has an inward preimage, explicitly produced
by the bounded outward multiplier. This is the desired
range-surjectivity for the *diagonal weighted graph model*. -/
theorem outward_mem_domain (t : ℝ) (g : ℕ → ℝ)
    (hg : SquareSummable g) :
    InwardDomain t (outward t g) := by
  change SquareSummable (inward t (outward t g))
  rw [inward_outward]
  exact hg

/-- The abstract Fourier ℓ² coefficient space. -/
def FourierL2 := {g : ℕ → ℝ // SquareSummable g}

/-- The weighted graph domain of the unbounded inward operator. -/
def FourierDomain (t : ℝ) := {f : ℕ → ℝ // InwardDomain t f}

/-- A genuine bijection from the correct unbounded-operator domain
onto ℓ², with explicit inverse. No continuity of the forward operator
on ℓ² is asserted. -/
def inwardDomainEquiv (t : ℝ) : FourierDomain t ≃ FourierL2 where
  toFun f := ⟨inward t f.val, f.property⟩
  invFun g := ⟨outward t g.val, outward_mem_domain t g.val g.property⟩
  left_inv f := by
    apply Subtype.ext
    exact outward_inward t f.val
  right_inv g := by
    apply Subtype.ext
    exact inward_outward t g.val

/-- The inverse of the domain equivalence is ℓ²-valued and contractive. -/
theorem inwardDomainEquiv_inverse_energy_le (t : ℝ) (ht : 0 ≤ t)
    (g : FourierL2) :
    (∑' n : ℕ, ((inwardDomainEquiv t).symm g).val n ^ 2) ≤
      ∑' n : ℕ, (g.val n)^2 := by
  exact outward_energy_le t ht g.val g.property

end ArithCoh.Archimedean.WentworthFourierDomain

end
