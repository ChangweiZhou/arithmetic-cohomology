import RequestProject.Parshin.PrymFixedModelRealization.GeometricPiecesFrozen
import RequestProject.Parshin.PrymFixedModelRealization.ReesPencil
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.Rev
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# Regularity of the actual pencil away from the central parameter

The weighted variable is turned into an ordinary polynomial variable by
an actual polynomial-ring equivalence. Evaluation at `r(XZ−Y²)` has the
standard polynomial evaluation kernel `(X-rq)`. Transport and a checked
unit scalar identify that kernel with the actual equation `(q-s*w)`.
The frozen second equation has nonzero image, with a coordinate evaluation
witness. Thus the actual pair is regular when `s*r=1` over a field, and the
proved two-generator Rees presentation applies to it.

The central conic quotient, the eight-basepoint transversality, and the
stable weighted-Proj family and its direct-image descent are not claimed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MvPolynomial
open ArithCoh.Parshin.PrymDoubleConic

namespace ArithCoh.Parshin.PrymFixedModelRealization

variable {K : Type*} [Field K]

/-- Reverse the four variables and separate the weighted variable as the
univariate variable. This is an actual algebra equivalence. -/
def pencilEliminationEquiv :
    MvPolynomial (Fin 4) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
  (MvPolynomial.renameEquiv K (Fin.revPerm : Equiv.Perm (Fin 4))).trans
    (MvPolynomial.finSuccEquiv K 3)

@[simp] theorem pencilEliminationEquiv_X_zero :
    pencilEliminationEquiv (K := K) (X 0) = Polynomial.C (X 2) := by
  simp only [pencilEliminationEquiv, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change MvPolynomial.finSuccEquiv K 3 (X (2 : Fin 3).succ) = _
  exact MvPolynomial.finSuccEquiv_X_succ

@[simp] theorem pencilEliminationEquiv_X_one :
    pencilEliminationEquiv (K := K) (X 1) = Polynomial.C (X 1) := by
  simp only [pencilEliminationEquiv, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change MvPolynomial.finSuccEquiv K 3 (X (1 : Fin 3).succ) = _
  exact MvPolynomial.finSuccEquiv_X_succ

@[simp] theorem pencilEliminationEquiv_X_two :
    pencilEliminationEquiv (K := K) (X 2) = Polynomial.C (X 0) := by
  simp only [pencilEliminationEquiv, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change MvPolynomial.finSuccEquiv K 3 (X (0 : Fin 3).succ) = _
  exact MvPolynomial.finSuccEquiv_X_succ

@[simp] theorem pencilEliminationEquiv_X_three :
    pencilEliminationEquiv (K := K) (X 3) = Polynomial.X := by
  simp only [pencilEliminationEquiv, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change MvPolynomial.finSuccEquiv K 3 (X 0) = _
  exact MvPolynomial.finSuccEquiv_X_zero

@[simp] theorem pencilEliminationEquiv_C (c : K) :
    pencilEliminationEquiv (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [pencilEliminationEquiv, MvPolynomial.renameEquiv_apply,
    MvPolynomial.finSuccEquiv_apply]

/-- Actual substitution `w=rq`, with the ordinary coordinates reversed. -/
def pencilElimination (r : K) :
    MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 3) K :=
  (Polynomial.evalRingHom (MvPolynomial.C r * infinityConic)).comp
    (pencilEliminationEquiv (K := K)).toRingHom

@[simp] theorem pencilElimination_X_zero (r : K) :
    pencilElimination r (X 0) = X 2 := by simp [pencilElimination]

@[simp] theorem pencilElimination_X_one (r : K) :
    pencilElimination r (X 1) = X 1 := by simp [pencilElimination]

@[simp] theorem pencilElimination_X_two (r : K) :
    pencilElimination r (X 2) = X 0 := by simp [pencilElimination]

@[simp] theorem pencilElimination_X_three (r : K) :
    pencilElimination r (X 3) = C r * infinityConic := by simp [pencilElimination]

@[simp] theorem pencilElimination_C (r c : K) :
    pencilElimination r (C c) = C c := by simp [pencilElimination]

/-- The actual first equation becomes a unit multiple of the standard
linear elimination equation. -/
theorem pencilEliminationEquiv_quadratic (s r : K) (hsr : s * r = 1) :
    pencilEliminationEquiv (quadraticEquation s) =
      -Polynomial.C (MvPolynomial.C s) *
        (Polynomial.X - Polynomial.C (MvPolynomial.C r * infinityConic)) := by
  have hu : Polynomial.C (MvPolynomial.C s) * Polynomial.C (MvPolynomial.C r) =
      (1 : Polynomial (MvPolynomial (Fin 3) K)) := by
    rw [← map_mul, ← map_mul, hsr, map_one, map_one]
  simp only [quadraticEquation, map_sub, map_mul, map_pow,
    pencilEliminationEquiv_X_zero, pencilEliminationEquiv_X_one,
    pencilEliminationEquiv_X_two, pencilEliminationEquiv_X_three,
    pencilEliminationEquiv_C]
  have hc : Polynomial.C (MvPolynomial.C s) *
      (Polynomial.C (MvPolynomial.C r) * Polynomial.C (infinityConic (R := K))) =
        Polynomial.C (infinityConic (R := K)) := by rw [← mul_assoc, hu, one_mul]
  unfold infinityConic at hc ⊢
  simp only [map_sub, map_mul, map_pow] at hc ⊢
  linear_combination -hc

/-- Vanishing under actual elimination is equivalent to membership in
the actual first-equation ideal. The standard eval kernel is used only
in its generic polynomial form. -/
theorem pencilElimination_eq_zero_iff (s r : K) (hsr : s * r = 1)
    (b : MvPolynomial (Fin 4) K) :
    pencilElimination r b = 0 ↔ b ∈ Ideal.span ({quadraticEquation s} : Set _) := by
  let e := pencilEliminationEquiv (K := K)
  let z : MvPolynomial (Fin 3) K := C r * infinityConic
  have hq := pencilEliminationEquiv_quadratic s r hsr
  constructor
  · intro hb
    have hb' : e b ∈ RingHom.ker (Polynomial.evalRingHom z) := hb
    rw [Polynomial.ker_evalRingHom] at hb'
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hb'
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨e.symm (-Polynomial.C (MvPolynomial.C r) * g), ?_⟩
    apply e.injective
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    change -Polynomial.C (MvPolynomial.C r) * g *
      pencilEliminationEquiv (quadraticEquation s) = e b
    rw [hq]
    have hu : Polynomial.C (MvPolynomial.C r) * Polynomial.C (MvPolynomial.C s) =
        (1 : Polynomial (MvPolynomial (Fin 3) K)) := by
      rw [← map_mul, ← map_mul, mul_comm r s, hsr, map_one, map_one]
    change g * (Polynomial.X - Polynomial.C z) = e b at hg
    calc
      -Polynomial.C (MvPolynomial.C r) * g *
          (-Polynomial.C (MvPolynomial.C s) * (Polynomial.X - Polynomial.C z)) =
          (Polynomial.C (MvPolynomial.C r) * Polynomial.C (MvPolynomial.C s)) *
            (g * (Polynomial.X - Polynomial.C z)) := by ring
      _ = e b := by rw [hu, one_mul, hg]
  · rintro hb
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hb
    rw [← hg, map_mul]
    have hz : pencilElimination r (quadraticEquation s) = 0 := by
      change Polynomial.eval z (pencilEliminationEquiv (quadraticEquation s)) = 0
      rw [hq]
      simp [z]
    rw [hz, mul_zero]

/-- A frozen-coordinate witness for the nonzero image of the second
actual equation under elimination, at every invertible parameter. -/
theorem pencilElimination_quartic_eval (r : K) :
    MvPolynomial.eval ![1, 0, 0]
      (pencilElimination r (quarticEquation (R := K))) = -1 := by
  simp [quarticEquation, pencilQuartic, infinityConic]

theorem pencilElimination_quartic_ne_zero (r : K) :
    pencilElimination r (quarticEquation (R := K)) ≠ 0 := by
  intro hz
  have he := pencilElimination_quartic_eval r
  rw [hz, map_zero] at he
  exact neg_ne_zero.mpr one_ne_zero he.symm

/-- The actual frozen defining equations form a regular pair away from
`s=0`, without assuming pencil-specific regularity. -/
def frozenRegularPencilPair (s r : K) (hsr : s * r = 1) :
    RegularPencilPair (quadraticEquation s) (quarticEquation (R := K)) where
  first_regular := by
    intro b hb
    exact (quadraticEquation_isSMulRegular s).right_eq_zero_of_smul hb
  second_regular := by
    intro b hb
    apply (pencilElimination_eq_zero_iff s r hsr b).mp
    have hz := (pencilElimination_eq_zero_iff s r hsr
      (b * quarticEquation (R := K))).mpr hb
    rw [map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pencilElimination_quartic_ne_zero r)

/-- The actual frozen incidence quotient is its actual two-generator
Rees algebra at every nonzero field parameter. -/
def frozenPencilReesPresentation (s : K) (hs : s ≠ 0) :
    (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K) ⧸
      Ideal.span ({pencilIncidenceRelation (quadraticEquation s)
        (quarticEquation (R := K))} : Set _)) ≃ₐ[MvPolynomial (Fin 4) K]
      reesAlgebra (pencilIdeal (quadraticEquation s) (quarticEquation (R := K))) :=
  regularPencilReesPresentation _ _ (frozenRegularPencilPair s s⁻¹ (mul_inv_cancel₀ hs))

end ArithCoh.Parshin.PrymFixedModelRealization
