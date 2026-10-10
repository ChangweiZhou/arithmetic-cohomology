import RequestProject.Parshin.PicardNodeWeierstrass.IntegralPolynomial
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# The genuine quadratic algebra equals the *actual* monic root quotient

This is an isomorphism of constructed rings, not a similarity of two
quadratic equations. Both inverse homomorphisms are built from the universal
properties of AdjoinRoot and QuadraticAlgebra, then checked on generators.

No assumption that either ring is integrally closed is made.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

open Polynomial

variable {A : Type*} [CommRing A]

def twoCoordinatePolynomial (w s : A) : Polynomial A :=
  Polynomial.X^2 - Polynomial.C w * Polynomial.X + Polynomial.C s

/-- The distinguished quadratic class really satisfies the monic relation
in the original polynomial root algebra. -/
theorem twoCoordinate_root_relation (w s : A) :
    (AdjoinRoot.root (twoCoordinatePolynomial w s))^2 =
      -(algebraMap A (AdjoinRoot (twoCoordinatePolynomial w s)) s) +
        algebraMap A (AdjoinRoot (twoCoordinatePolynomial w s)) w *
          AdjoinRoot.root (twoCoordinatePolynomial w s) := by
  have h := AdjoinRoot.eval₂_root (twoCoordinatePolynomial w s)
  simp only [twoCoordinatePolynomial, Polynomial.eval₂_add,
    Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_C] at h
  change (AdjoinRoot.root (twoCoordinatePolynomial w s))^2 -
      (algebraMap A (AdjoinRoot (twoCoordinatePolynomial w s)) w) *
        AdjoinRoot.root (twoCoordinatePolynomial w s) +
      algebraMap A (AdjoinRoot (twoCoordinatePolynomial w s)) s = 0 at h
  linear_combination h

/-- A faithful quadratic coordinate model of the actual monic root algebra.
The coordinates have the same sign convention as the Picard polynomial
`T²-W*T+s`, so omega² = -s + W*omega. -/
def twoCoordinateEquiv (w s : A) :
    AdjoinRoot (twoCoordinatePolynomial w s) ≃ₐ[A]
      QuadraticAlgebra A (-s) w := by
  let Q := QuadraticAlgebra A (-s) w
  let P := AdjoinRoot (twoCoordinatePolynomial w s)
  have hω : Polynomial.eval₂ (algebraMap A Q) (QuadraticAlgebra.omega : Q)
      (twoCoordinatePolynomial w s) = 0 := by
    simp only [twoCoordinatePolynomial, Polynomial.eval₂_add,
      Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C]
    have he := QuadraticAlgebra.omega_mul_omega_eq_add (R:=A) (a:=(-s)) (b:=w)
    have hω² : (QuadraticAlgebra.omega : Q)^2 =
        (algebraMap A Q) (-s) +
          (algebraMap A Q) w * QuadraticAlgebra.omega := by
      simpa only [pow_two, Algebra.smul_def, mul_one] using he
    rw [hω², map_neg]
    ring
  let f : P →ₐ[A] Q :=
    AdjoinRoot.liftAlgHom (twoCoordinatePolynomial w s)
      (Algebra.ofId A Q) (QuadraticAlgebra.omega : Q) hω
  let root : P := AdjoinRoot.root _
  have hrel : root * root = (-s) • (1:P) + w • root := by
    have hh := twoCoordinate_root_relation w s
    change root^2 =
      -(algebraMap A P s) + algebraMap A P w * root at hh
    calc
      root * root = root^2 := (pow_two root).symm
      _ = -(algebraMap A P s) + algebraMap A P w * root := hh
      _ = (-s) • (1:P) + w • root := by
        simp only [Algebra.smul_def, map_neg, mul_one]
  let g : Q →ₐ[A] P :=
    QuadraticAlgebra.lift
      (R:=A) (a:=(-s)) (b:=w)
      (A:=P) ⟨root,hrel⟩
  have hfroot : f root = (QuadraticAlgebra.omega : Q) := by
    simp [f,root]
  have hgroot : g (QuadraticAlgebra.omega : Q) = root := by
    change (QuadraticAlgebra.lift (R:=A) (a:=(-s)) (b:=w)
      (A:=P) ⟨root,hrel⟩) QuadraticAlgebra.omega = root
    exact congr($(QuadraticAlgebra.lift.symm_apply_apply ⟨root,hrel⟩).val)
  apply AlgEquiv.ofAlgHom f g
  · apply QuadraticAlgebra.algHom_ext
    change f (g (QuadraticAlgebra.omega : Q)) = QuadraticAlgebra.omega
    rw [hgroot,hfroot]
  · apply AdjoinRoot.algHom_ext
    change g (f root) = root
    rw [hfroot,hgroot]

end ArithCoh.Parshin.PicardNodeWeierstrass
