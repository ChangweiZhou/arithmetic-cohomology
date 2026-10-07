import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Parshin.PrymAdelicPacket

/-!
Two actual local obstructions relevant to extending generic two-torsion.
The first uses a DVR and its fraction field. An odd uniformizer exponent
cannot be a unit times a square, even after a fractional change of frame.
The second uses actual linear actions and their tensor product: the sign
line has square-trivial action but has no equivariant trivialization when
2 is nonzero. A coefficient line with that stabilizer action cannot be
identified with a line having trivial stabilizer action merely because its
square, or a determinant power, has trivial action.

This file constructs no semistable family, root stack, global eta extension,
coarse pushforward, or descent theorem. In particular, an extension with
square O(V) for a vertical divisor V remains a geometric producer to build.
The passage from these local calculations to line sheaves is external.

Primary references for that geometric passage and its limitations:
* Chiodo, Stable twisted curves and their r-spin structures, Example 1.2.1,
  Theorem 4.2.3, and Remark 4.2.5: https://arxiv.org/pdf/math/0603687 .
* Chiodo, Quantitative Neron theory for torsion bundles, Remark 2.4.2,
  the local chart in section 5.4, and Example 5.6.2:
  https://arxiv.org/pdf/math/0603689 .
Those tame root statements assume that the torsion order is invertible.
The characteristic-two equality for the ordinary sign operator below does
not identify representations of the nonreduced group scheme mu2.
-/

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- An actual odd Kummer class is not a unit-square class. The denominator
y permits changes of trivialization by a fraction x/y. -/
theorem odd_uniformizer_cross_square_ne (pi : R) (hpi : Irreducible pi)
    (k : ℕ) (u : Rˣ) (x y : R) (hy : y ≠ 0) :
    pi ^ (2 * k + 1) * y ^ 2 ≠ (u : R) * x ^ 2 := by
  intro h
  have hleft : pi ^ (2 * k + 1) * y ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hpi.ne_zero) (pow_ne_zero _ hy)
  have hx : x ≠ 0 := by
    intro hx
    apply hleft
    rw [h, hx]
    simp
  obtain ⟨nx, ux, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hpi
  obtain ⟨ny, uy, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hpi
  have hpower :
      ((uy ^ 2 : Rˣ) : R) * pi ^ ((2 * k + 1) + ny * 2) =
        ((u * ux ^ 2 : Rˣ) : R) * pi ^ (nx * 2) := by
    convert h using 1 <;>
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_add, pow_mul, mul_pow] <;> ring
  have hexponents := IsDiscreteValuationRing.unit_mul_pow_congr_pow hpi hpi
    (uy ^ 2) (u * ux ^ 2) ((2 * k + 1) + ny * 2) (nx * 2) hpower
  omega

theorem uniformizer_ne_unit_times_square (pi : R) (hpi : Irreducible pi)
    (u : Rˣ) (x : R) : pi ≠ (u : R) * x ^ 2 := by
  simpa using odd_uniformizer_cross_square_ne pi hpi 0 u x 1 one_ne_zero

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The obstruction is proved in the actual fraction field, rather than
postulated as a valuation assigned to an abstract root label. -/
theorem odd_uniformizer_ne_unit_times_fraction_square
    (pi : R) (hpi : Irreducible pi) (k : ℕ) (u : Rˣ) (z : K) :
    algebraMap R K (pi ^ (2 * k + 1)) ≠
      algebraMap R K (u : R) * z ^ 2 := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  intro h
  have hyK : algebraMap R K y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  rw [div_pow, ← mul_div_assoc] at h
  have hcross := (eq_div_iff (pow_ne_zero 2 hyK)).mp h
  have hR : pi ^ (2 * k + 1) * y ^ 2 = (u : R) * x ^ 2 := by
    apply IsFractionRing.injective R K
    simpa only [map_mul, map_pow] using hcross
  exact odd_uniformizer_cross_square_ne pi hpi k u x y (nonZeroDivisors.ne_zero hy) hR

theorem uniformizer_ne_unit_times_fraction_square
    (pi : R) (hpi : Irreducible pi) (u : Rˣ) (z : K) :
    algebraMap R K pi ≠ algebraMap R K (u : R) * z ^ 2 := by
  simpa using odd_uniformizer_ne_unit_times_fraction_square pi hpi 0 u z

end DVR

section Sign

variable (K : Type*) [Field K]

/-- The nonidentity stabilizer element acts by the actual negative map. -/
def signLineAction : K ≃ₗ[K] K := LinearEquiv.neg K

theorem sign_line_action_involutive :
    (signLineAction K).trans (signLineAction K) = LinearEquiv.refl K K := by
  ext x
  simp [signLineAction]

/-- The induced action on the actual tensor square of the line. -/
def signTensorSquareAction : K ⊗[K] K →ₗ[K] K ⊗[K] K :=
  TensorProduct.map (signLineAction K).toLinearMap (signLineAction K).toLinearMap

theorem sign_tensor_square_action_trivial :
    signTensorSquareAction K = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp [signTensorSquareAction, signLineAction, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg]

/-- This action is killed by tensoring twice, but is not killed by an
equivariant change of line frame when the residue characteristic is odd. -/
theorem sign_line_no_equivariant_trivialization (hTwo : (2 : K) ≠ 0)
    (e : K ≃ₗ[K] K) :
    ¬ ∀ x, e (signLineAction K x) = e x := by
  intro he
  have hOne : -(1 : K) = 1 := by
    exact e.injective (by simpa [signLineAction] using he 1)
  apply hTwo
  linear_combination -hOne

variable {K}
variable {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- More generally, every equivariant linear map from a sign module to a
trivial module vanishes when 2 is nonzero. -/
theorem sign_to_trivial_linear_map_zero (hTwo : (2 : K) ≠ 0)
    (f : M →ₗ[K] N) (hf : ∀ x, f (-x) = f x) : f = 0 := by
  ext x
  have hneg : -f x = f x := by simpa only [map_neg] using hf x
  have hadd : f x + f x = 0 := by
    have h := congrArg (fun y : N => y + f x) hneg
    simpa only [neg_add_cancel] using h.symm
  have hsmul : (2 : K) • f x = 0 := by
    simpa only [two_smul] using hadd
  exact (smul_eq_zero.mp hsmul).resolve_left hTwo

/-- Ordinary negative-point actions become trivial in characteristic two.
This is not a statement about the weight-one group-scheme mu2 action. -/
theorem sign_line_action_char_two (hTwo : (2 : K) = 0) :
    signLineAction K = LinearEquiv.refl K K := by
  ext x
  change -x = x
  have h : x + x = 0 := by
    have hx := congrArg (fun c : K => c * x) hTwo
    simpa only [two_mul, zero_mul] using hx
  exact neg_eq_iff_add_eq_zero.mpr h

end Sign

end ArithCoh.Parshin.PrymAdelicPacket
