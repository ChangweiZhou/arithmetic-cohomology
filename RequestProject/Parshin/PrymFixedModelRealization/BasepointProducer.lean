import RequestProject.Parshin.PrymFixedModelRealization.BasepointCensus
import RequestProject.Parshin.PrymFixedModelRealization.GeometricPiecesFrozen

/-! Connection to the repository's original homogeneous equations.
Every nonzero homogeneous basepoint tuple is in the checked affine chart
and produces its regular-parameter pair without a regularity premise.
The global weighted-Proj atlas and its chart-identification isomorphisms
are still separate scheme-theoretic obligations. -/

noncomputable section
set_option autoImplicit false

namespace ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
open MvPolynomial
open ArithCoh.Parshin.PrymDoubleConic
variable {K : Type} [Field K] [CharZero K]

theorem homogeneousQuartic_repository (a : Fin 4 → K) :
    MvPolynomial.eval a (pencilQuartic (R := K)) = homogeneousQuartic (a 0) (a 1) (a 2) := by
  simp [pencilQuartic, homogeneousQuartic]
  ring

theorem frozen_basepoint_Z_ne_zero (a : Fin 4 → K)
    (hq : MvPolynomial.eval a (quadraticEquation (0 : K)) = 0)
    (hf : MvPolynomial.eval a (quarticEquation (R := K)) = 0)
    (hw : a 3 = 0) (hp : ∃ i, a i ≠ 0) : a 2 ≠ 0 := by
  have hq' : a 0 * a 2 - (a 1)^2 = 0 := by simpa [quadraticEquation] using hq
  have hf' : homogeneousQuartic (a 0) (a 1) (a 2) = 0 := by
    have he : MvPolynomial.eval a (pencilQuartic (R := K)) = 0 := by
      have hz : -MvPolynomial.eval a (pencilQuartic (R := K)) = 0 := by
        simpa [quarticEquation, hw] using hf
      exact neg_eq_zero.mp hz
    rwa [homogeneousQuartic_repository] at he
  have hxyz : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨i, hi⟩ := hp
    fin_cases i
    · exact hi hn.1
    · exact hi hn.2.1
    · exact hi hn.2.2
    · exact hi hw
  exact basepoint_Z_ne_zero _ _ _ hq' hf' hxyz

theorem frozen_basepoint_branch (a : Fin 4 → K)
    (hq : MvPolynomial.eval a (quadraticEquation (0 : K)) = 0)
    (hf : MvPolynomial.eval a (quarticEquation (R := K)) = 0)
    (hw : a 3 = 0) (hp : ∃ i, a i ≠ 0) :
    (branch (K := K)).eval (a 1 / a 2) = 0 := by
  apply normalized_basepoint_branch _ _ _ (frozen_basepoint_Z_ne_zero a hq hf hw hp)
  · simpa [quadraticEquation] using hq
  · have he : MvPolynomial.eval a (pencilQuartic (R := K)) = 0 := by
      have hz : -MvPolynomial.eval a (pencilQuartic (R := K)) = 0 := by
        simpa [quarticEquation, hw] using hf
      exact neg_eq_zero.mp hz
    rwa [homogeneousQuartic_repository] at he

/-- The actual frozen equations discharge the local regularity input
used by the existing fixed-model Rees consumer. -/
theorem frozen_basepoint_parameters (a : Fin 4 → K)
    (hq : MvPolynomial.eval a (quadraticEquation (0 : K)) = 0)
    (hf : MvPolynomial.eval a (quarticEquation (R := K)) = 0)
    (hw : a 3 = 0) (hp : ∃ i, a i ≠ 0) :
    let ha := frozen_basepoint_branch a hq hf hw hp
    RegularPencilPair (localQ (a 1 / a 2) ha) (localW (a 1 / a 2) ha) ∧
      IsLocalRing.maximalIdeal (LocalSurface (a 1 / a 2) ha) =
        Ideal.span {localQ (a 1 / a 2) ha, localW (a 1 / a 2) ha} :=
  basepoint_regular_parameters _ (frozen_basepoint_branch a hq hf hw hp)

/-- A normalized basepoint is defined by the original frozen equations,
not by regularity or by the asserted number of points. -/
def NormalizedBasepoints := {a : Fin 4 → K //
  a 2 = 1 ∧ a 3 = 0 ∧
    MvPolynomial.eval a (quadraticEquation (0 : K)) = 0 ∧
    MvPolynomial.eval a (quarticEquation (R := K)) = 0}

theorem root_is_frozen_basepoint (a : K) (ha : (branch (K := K)).eval a = 0) :
    MvPolynomial.eval ![a^2, a, 1, 0] (quadraticEquation (0 : K)) = 0 ∧
      MvPolynomial.eval ![a^2, a, 1, 0] (quarticEquation (R := K)) = 0 := by
  constructor
  · simp [quadraticEquation]
  · have h := ha
    simp only [branch, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at h
    simp [quarticEquation, pencilQuartic]
    linear_combination -h

def normalizedBasepointEquiv [IsAlgClosed K] :
    GeometricBasepoints (K := K) ≃ NormalizedBasepoints (K := K) where
  toFun a := ⟨![a.val^2, a.val, 1, 0], by
    exact ⟨rfl, rfl, root_is_frozen_basepoint a.val (geometricBasepoint_root a)⟩⟩
  invFun a := ⟨a.val 1, by
    have hp : ∃ i, a.val i ≠ 0 := ⟨2, by simp [a.property.1]⟩
    have ha := frozen_basepoint_branch a.val a.property.2.2.1 a.property.2.2.2 a.property.2.1 hp
    have he : (branch (K := K)) ≠ 0 := by
      intro hz
      have := branch_natDegree (K := K)
      rw [hz, Polynomial.natDegree_zero] at this
      exact Nat.zero_ne_add_one 7 this
    apply (Polynomial.mem_rootSet_of_ne he).mpr
    simpa [a.property.1, Polynomial.aeval_def] using ha⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    have hx : a.val 0 = (a.val 1)^2 := by
      have hq := a.property.2.2.1
      simpa [quadraticEquation, a.property.1] using sub_eq_zero.mp (by
        simpa [quadraticEquation, a.property.1] using hq)
    fin_cases i
    · exact hx.symm
    · rfl
    · exact a.property.1.symm
    · exact a.property.2.1.symm

instance normalizedBasepoints_fintype [IsAlgClosed K] : Fintype (NormalizedBasepoints (K := K)) :=
  Fintype.ofEquiv (GeometricBasepoints (K := K)) normalizedBasepointEquiv

/-- The actual normalized solution set has exactly eight geometric points. -/
theorem normalizedBasepoints_card [IsAlgClosed K] :
    Fintype.card (NormalizedBasepoints (K := K)) = 8 := by
  rw [← Fintype.card_congr normalizedBasepointEquiv]
  exact geometricBasepoints_card

end ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
