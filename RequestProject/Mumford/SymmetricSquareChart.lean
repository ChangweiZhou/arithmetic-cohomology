module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Tactic

/-!
# The actual affine symmetric-square chart of the line

For `B = R[s,p]`, the concrete quadratic algebra with relation
`θ² = sθ - p` is isomorphic, as an `R`-algebra, to `R[x₁,x₂]`.
The coefficient map sends `s` to `x₁+x₂` and `p` to `x₁*x₂`, and the
inverse sends `x₁` to `θ` and `x₂` to `s-θ`. Both inverse laws are proved
inside these actual algebras. Quadratic conjugation corresponds to swapping
the ordered factors. The quadratic algebra has its actual two-element
free basis over `B`. None of these statements requires that `2` be invertible.

The coefficient variables use `Fin 2`; the ordered variables use `Bool`
(`false` for `x₁`, `true` for `x₂`) to keep their algebra structures distinct.
This file asserts no global symmetric-square gluing or determinant identity.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace ArithCoh.Mumford.SymmetricSquareChart

variable (R : Type*) [CommRing R]

abbrev CoefficientRing := MvPolynomial (Fin 2) R
abbrev OrderedRing := MvPolynomial Bool R

def sumCoefficient : CoefficientRing R := X 0
def productCoefficient : CoefficientRing R := X 1

abbrev CoverRing := QuadraticAlgebra (CoefficientRing R)
  (-productCoefficient R) (sumCoefficient R)

def theta : CoverRing R := QuadraticAlgebra.omega

def sumLift : CoverRing R := algebraMap (CoefficientRing R) (CoverRing R) (sumCoefficient R)
def productLift : CoverRing R := algebraMap (CoefficientRing R) (CoverRing R) (productCoefficient R)

def coefficients : CoefficientRing R →ₐ[R] OrderedRing R :=
  aeval ![X false + X true, X false * X true]

@[simp] theorem coefficients_sum : coefficients R (sumCoefficient R) = X false + X true := by
  simp [coefficients, sumCoefficient]

@[simp] theorem coefficients_product : coefficients R (productCoefficient R) = X false * X true := by
  simp [coefficients, productCoefficient]

/-- The quadratic equation is proved in the concrete two-coordinate algebra. -/
theorem theta_relation : theta R * theta R = sumLift R * theta R - productLift R := by
  apply QuadraticAlgebra.ext <;> simp [theta, sumLift, productLift]

theorem roots_product : theta R * (sumLift R - theta R) = productLift R := by
  rw [mul_sub, theta_relation]
  ring

/-- The explicit coordinate map, without a supplied algebra equivalence. -/
def toOrdered : CoverRing R →ₐ[R] OrderedRing R where
  toFun z := coefficients R z.re + coefficients R z.im * X false
  map_zero' := by
    change coefficients R 0 + coefficients R 0 * X false = 0
    simp
  map_one' := by
    change coefficients R 1 + coefficients R 0 * X false = 1
    simp
  map_add' z z' := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' z z' := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      map_add, map_mul, map_neg, coefficients_sum, coefficients_product]
    ring
  commutes' r := by
    change coefficients R (C r) + coefficients R 0 * X false = C r
    simp

@[simp] theorem toOrdered_apply (z : CoverRing R) :
    toOrdered R z = coefficients R z.re + coefficients R z.im * X false := rfl

@[simp] theorem toOrdered_theta : toOrdered R (theta R) = X false := by simp [theta]

@[simp] theorem toOrdered_coefficient (b : CoefficientRing R) :
    toOrdered R (algebraMap (CoefficientRing R) (CoverRing R) b) = coefficients R b := by simp

@[simp] theorem toOrdered_sum : toOrdered R (sumLift R) = X false + X true := by simp [sumLift]

@[simp] theorem toOrdered_product : toOrdered R (productLift R) = X false * X true := by
  simp [productLift]

def fromOrdered : OrderedRing R →ₐ[R] CoverRing R :=
  aeval (fun i : Bool => if i then sumLift R - theta R else theta R)

@[simp] theorem fromOrdered_first : fromOrdered R (X false) = theta R := by simp [fromOrdered]

@[simp] theorem fromOrdered_second :
    fromOrdered R (X true) = sumLift R - theta R := by simp [fromOrdered]

theorem fromOrdered_coefficients (b : CoefficientRing R) :
    fromOrdered R (coefficients R b) = algebraMap (CoefficientRing R) (CoverRing R) b := by
  have h : (fromOrdered R).comp (coefficients R) =
      IsScalarTower.toAlgHom R (CoefficientRing R) (CoverRing R) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change fromOrdered R (coefficients R (sumCoefficient R)) = sumLift R
      rw [coefficients_sum, map_add, fromOrdered_first, fromOrdered_second]
      ring
    · change fromOrdered R (coefficients R (productCoefficient R)) = productLift R
      rw [coefficients_product, map_mul, fromOrdered_first, fromOrdered_second, roots_product]
  exact AlgHom.congr_fun h b

theorem fromOrdered_toOrdered (z : CoverRing R) : fromOrdered R (toOrdered R z) = z := by
  rw [toOrdered_apply, map_add, map_mul, fromOrdered_coefficients,
    fromOrdered_coefficients, fromOrdered_first]
  apply QuadraticAlgebra.ext <;> simp [theta]

theorem toOrdered_fromOrdered (f : OrderedRing R) : toOrdered R (fromOrdered R f) = f := by
  have h : (toOrdered R).comp (fromOrdered R) = AlgHom.id R (OrderedRing R) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · simp only [AlgHom.comp_apply, fromOrdered_first, toOrdered_theta, AlgHom.id_apply]
    · simp only [AlgHom.comp_apply, fromOrdered_second, map_sub, toOrdered_sum,
        toOrdered_theta, AlgHom.id_apply]
      ring
  exact AlgHom.congr_fun h f

/-- The actual affine double-cover chart, with both inverse laws verified. -/
def chartEquiv : CoverRing R ≃ₐ[R] OrderedRing R :=
  { toOrdered R with
    invFun := fromOrdered R
    left_inv := fromOrdered_toOrdered R
    right_inv := toOrdered_fromOrdered R }

@[simp] theorem chartEquiv_apply (z : CoverRing R) : chartEquiv R z = toOrdered R z := rfl

@[simp] theorem chartEquiv_symm_apply (f : OrderedRing R) :
    (chartEquiv R).symm f = fromOrdered R f := rfl

def swapVariables : OrderedRing R ≃ₐ[R] OrderedRing R :=
  MvPolynomial.renameEquiv R (Equiv.swap false true)

@[simp] theorem swapVariables_first : swapVariables R (X false) = X true := by
  simp [swapVariables]

@[simp] theorem swapVariables_second : swapVariables R (X true) = X false := by
  simp [swapVariables]

theorem swapVariables_coefficients (b : CoefficientRing R) :
    swapVariables R (coefficients R b) = coefficients R b := by
  have h : (swapVariables R).toAlgHom.comp (coefficients R) = coefficients R := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change swapVariables R (coefficients R (sumCoefficient R)) = coefficients R (sumCoefficient R)
      rw [coefficients_sum, map_add, swapVariables_first, swapVariables_second, add_comm]
    · change swapVariables R (coefficients R (productCoefficient R)) =
        coefficients R (productCoefficient R)
      rw [coefficients_product, map_mul, swapVariables_first, swapVariables_second, mul_comm]
  exact AlgHom.congr_fun h b

/-- The involution is the actual transposition of the ordered factors. -/
theorem chartEquiv_star (z : CoverRing R) :
    chartEquiv R (star z) = swapVariables R (chartEquiv R z) := by
  simp only [chartEquiv_apply, toOrdered_apply, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, map_add, map_mul, map_neg, coefficients_sum,
    swapVariables_coefficients, swapVariables_first]
  ring

/-- This basis is the concrete coordinate frame of the quadratic algebra. -/
def coverBasis : Module.Basis (Fin 2) (CoefficientRing R) (CoverRing R) :=
  QuadraticAlgebra.basis (-productCoefficient R) (sumCoefficient R)

@[simp] theorem coverBasis_repr (z : CoverRing R) :
    (coverBasis R).repr z = ![z.re, z.im] := rfl

theorem cover_moduleFinite : Module.Finite (CoefficientRing R) (CoverRing R) := inferInstance

theorem cover_moduleFree : Module.Free (CoefficientRing R) (CoverRing R) := inferInstance

/-- A two-element free basis works over every `R`; the numerical finrank statement
uses the usual nontrivial-ring rank convention. -/
theorem cover_finrank [Nontrivial R] :
    Module.finrank (CoefficientRing R) (CoverRing R) = 2 :=
  QuadraticAlgebra.finrank_eq_two (-productCoefficient R) (sumCoefficient R)

@[simp] theorem coverBasis_first : coverBasis R 0 = 1 := by
  simp [coverBasis, QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun,
    QuadraticAlgebra.linearEquivTuple_symm_apply]
  rfl

@[simp] theorem coverBasis_second : coverBasis R 1 = theta R := by
  simp [coverBasis, QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun,
    QuadraticAlgebra.linearEquivTuple_symm_apply, theta]
  rfl

theorem elementary_sum : esymm Bool R 1 = (X false + X true : OrderedRing R) := by
  rw [esymm_one, Fintype.sum_bool, add_comm]

theorem elementary_product : esymm Bool R 2 = (X false * X true : OrderedRing R) := by
  have hc : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [esymm, ← hc, Finset.powersetCard_self, Finset.sum_singleton, Fintype.prod_bool, mul_comm]

/-- The actual symmetric invariant subalgebra is precisely the coefficient ring. -/
def invariantEquiv : CoefficientRing R ≃ₐ[R] MvPolynomial.symmetricSubalgebra Bool R :=
  MvPolynomial.esymmAlgEquiv Bool R (by decide)

/-- The invariant identification has exactly the coefficient map used in the chart. -/
theorem invariantEquiv_coe (b : CoefficientRing R) :
    (invariantEquiv R b : OrderedRing R) = coefficients R b := by
  have h : (MvPolynomial.symmetricSubalgebra Bool R).val.comp (invariantEquiv R).toAlgHom =
      coefficients R := by
    apply MvPolynomial.algHom_ext
    intro i
    change (MvPolynomial.esymmAlgHom Bool R 2 (X i)).val = coefficients R (X i)
    rw [MvPolynomial.esymmAlgHom_apply, aeval_X]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change esymm Bool R 1 = coefficients R (sumCoefficient R)
      rw [elementary_sum, coefficients_sum]
    · change esymm Bool R 2 = coefficients R (productCoefficient R)
      rw [elementary_product, coefficients_product]
  exact AlgHom.congr_fun h b

theorem symmetric_iff_coefficient_image (f : OrderedRing R) :
    f.IsSymmetric ↔ ∃ b : CoefficientRing R, coefficients R b = f := by
  constructor
  · intro hf
    obtain ⟨b, hb⟩ := (invariantEquiv R).surjective ⟨f, hf⟩
    refine ⟨b, ?_⟩
    rw [← invariantEquiv_coe, hb]
  · rintro ⟨b, rfl⟩
    rw [← invariantEquiv_coe]
    exact (invariantEquiv R b).property

end ArithCoh.Mumford.SymmetricSquareChart
