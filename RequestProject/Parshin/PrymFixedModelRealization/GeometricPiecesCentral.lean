import RequestProject.Parshin.PrymFixedModelRealization.GeometricPiecesElimination
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Monic

/-!
# Central fibre and regularity for every field parameter

The second equation is monic in the separated weighted variable. It
remains monic after reducing the coefficient ring by the conic equation,
so it is regular without requiring that conic quotient to be a domain.
Together with the noncentral elimination proof this gives an actual
regular pair of the two frozen defining equations for every field
parameter, with no pencil-specific regularity input.

This proves complete-intersection algebra of the fibre equations. It is
not local regularity of `(q,w)` on the double plane at the pencil base
points; nor does it construct flat graded pieces, stable Proj, adjunction,
or the global direct images.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MvPolynomial
open ArithCoh.Parshin.PrymDoubleConic

namespace ArithCoh.Parshin.PrymFixedModelRealization

/-- A monic polynomial is regular even modulo an arbitrary constant
coefficient ideal. The quotient need not be a domain. -/
theorem polynomial_monic_regular_mod_constant {B : Type*} [CommRing B]
    (q : B) (f : Polynomial B) (hf : f.Monic) (b : Polynomial B)
    (hb : b * f ∈ Ideal.span ({Polynomial.C q} : Set (Polynomial B))) :
    b ∈ Ideal.span ({Polynomial.C q} : Set (Polynomial B)) := by
  let J : Ideal B := Ideal.span ({q} : Set B)
  let π : B →+* B ⧸ J := Ideal.Quotient.mk J
  let φ : Polynomial B →+* Polynomial (B ⧸ J) := Polynomial.mapRingHom π
  have hker : RingHom.ker φ = Ideal.span ({Polynomial.C q} : Set (Polynomial B)) := by
    dsimp [φ, π, J]
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  have hbf : φ (b * f) = 0 := by
    have hm : b * f ∈ RingHom.ker φ := by rw [hker]; exact hb
    exact hm
  rw [map_mul] at hbf
  have hb0 : φ b = 0 := (hf.map π).mul_left_eq_zero_iff.mp hbf
  have hm : b ∈ RingHom.ker φ := hb0
  rwa [hker] at hm

variable {K : Type*} [Field K]

/-- The frozen coefficient polynomial after reversing `X,Y,Z`, following
exactly the actual variable equivalence used to separate `w`. -/
def reversedFrozenQuartic : MvPolynomial (Fin 3) K :=
  X 2 ^ 4 + X 1 ^ 4 + X 0 ^ 4 + X 2 ^ 3 * X 1 +
    C 2 * (X 2 * X 1 * X 0 ^ 2) + C 3 * (X 1 * X 0 ^ 3) + X 1 ^ 3 * X 0

/-- The actual weighted polynomial becomes a constant coefficient
polynomial under the constructed variable equivalence. -/
theorem pencilEliminationEquiv_frozenQuartic :
    pencilEliminationEquiv (pencilQuartic (R := K)) =
      Polynomial.C (reversedFrozenQuartic (K := K)) := by
  simp [pencilQuartic, reversedFrozenQuartic]

/-- The actual second equation becomes an explicitly monic polynomial. -/
theorem pencilEliminationEquiv_quartic_monic :
    (pencilEliminationEquiv (quarticEquation (R := K))).Monic := by
  rw [quarticEquation, map_sub, map_pow, pencilEliminationEquiv_X_three,
    pencilEliminationEquiv_frozenQuartic]
  exact Polynomial.monic_X_pow_sub_C _ (by decide)

/-- The actual central conic equation is independent of the separated
weighted variable. -/
theorem pencilEliminationEquiv_quadratic_zero :
    pencilEliminationEquiv (quadraticEquation (0 : K)) =
      Polynomial.C (infinityConic (R := K)) := by
  simp only [quadraticEquation, map_sub, map_mul, map_pow,
    pencilEliminationEquiv_X_zero, pencilEliminationEquiv_X_one,
    pencilEliminationEquiv_X_two, pencilEliminationEquiv_X_three,
    pencilEliminationEquiv_C, map_zero, zero_mul, sub_zero]
  simp only [infinityConic, map_sub, map_mul, map_pow]
  ring

/-- Actual central complete-intersection regularity, using monicity over
the conic coefficient quotient rather than an assumed quotient domain. -/
def frozenCentralRegularPair :
    RegularPencilPair (quadraticEquation (0 : K)) (quarticEquation (R := K)) where
  first_regular := by
    intro b hb
    exact (quadraticEquation_isSMulRegular (0 : K)).right_eq_zero_of_smul hb
  second_regular := by
    intro b hb
    let e := pencilEliminationEquiv (K := K)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hb
    have hb' : e b * e (quarticEquation (R := K)) ∈
        Ideal.span ({Polynomial.C (infinityConic (R := K))} : Set _) := by
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨e g, ?_⟩
      simpa only [e, map_mul, pencilEliminationEquiv_quadratic_zero] using congrArg e hg
    have he := polynomial_monic_regular_mod_constant (infinityConic (R := K))
      (e (quarticEquation (R := K))) pencilEliminationEquiv_quartic_monic (e b) hb'
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp he
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨e.symm t, ?_⟩
    apply e.injective
    simpa only [e, map_mul, AlgEquiv.apply_symm_apply,
      pencilEliminationEquiv_quadratic_zero] using ht

/-- All frozen finite-fibre defining equations form actual regular pairs
over every field, including parameter zero and positive characteristic. -/
def frozenDefiningEquationsRegularPair (s : K) :
    RegularPencilPair (quadraticEquation s) (quarticEquation (R := K)) := by
  by_cases hs : s = 0
  · subst s
    exact frozenCentralRegularPair
  · exact frozenRegularPencilPair s s⁻¹ (mul_inv_cancel₀ hs)

/-- The positive-degree frozen equations generate a proper ideal,
checked by evaluation at the affine homogeneous origin. -/
theorem frozenDefiningIdeal_ne_top (s : K) : weightedPencilIdeal s ≠ ⊤ := by
  let ε : MvPolynomial (Fin 4) K →+* K := MvPolynomial.eval ![0, 0, 0, 0]
  have hle : weightedPencilIdeal s ≤ RingHom.ker ε := by
    rw [weightedPencilIdeal, Ideal.span_le]
    intro p hp
    have hp' : p = quadraticEquation s ∨ p = quarticEquation (R := K) := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp
    rcases hp' with rfl | rfl
    · change ε (quadraticEquation s) = 0
      simp [ε, quadraticEquation]
    · change ε (quarticEquation (R := K)) = 0
      simp [ε, quarticEquation, pencilQuartic]
  intro htop
  have ht : (⊤ : Ideal (MvPolynomial (Fin 4) K)) ≤ RingHom.ker ε := htop ▸ hle
  exact RingHom.ker_ne_top ε (top_unique ht)

/-- Actual regularity of the second equation on the first-equation
quotient for every field parameter. -/
theorem frozenQuartic_regular_on_quadratic_quotient (s : K) :
    IsSMulRegular (MvPolynomial (Fin 4) K ⧸
      Ideal.span ({quadraticEquation s} : Set _)) (quarticEquation (R := K)) :=
  (second_regular_iff _ _).mpr (frozenDefiningEquationsRegularPair s).second_regular

/-- The complete algebraic Rees presentation can now be instantiated for
the actual pair of defining equations at every field parameter. -/
def frozenDefiningEquationsReesPresentation (s : K) :
    (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K) ⧸
      Ideal.span ({pencilIncidenceRelation (quadraticEquation s)
        (quarticEquation (R := K))} : Set _)) ≃ₐ[MvPolynomial (Fin 4) K]
      reesAlgebra (pencilIdeal (quadraticEquation s) (quarticEquation (R := K))) :=
  regularPencilReesPresentation _ _ (frozenDefiningEquationsRegularPair s)

end ArithCoh.Parshin.PrymFixedModelRealization
