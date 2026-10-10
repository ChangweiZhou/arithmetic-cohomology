import RequestProject.Parshin.PicardXLB.NodeAlgebra
import Mathlib.NumberTheory.Padics.Hensel

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB
open Polynomial

def branchPolynomial {R : Type*} [CommRing R] (v : R) : R[X] :=
  X^3-X+C (v^3)

lemma branch_eval {R : Type*} [CommRing R] (v q : R) :
    (branchPolynomial v).aeval q=v^3-q*nodeUnit q := by
  simp [branchPolynomial,nodeUnit]
  ring

lemma branch_derivative {R : Type*} [CommRing R] (v q : R) :
    (branchPolynomial v).derivative.aeval q=3*q^2-1 := by
  simp [branchPolynomial,derivative_pow]

/-- Actual unique p-adic solution near the node, for every prime, from Hensel.
This pointwise branch does not yet eliminate q in a completed local ring. -/
theorem hensel_node_branch {p : ℕ} [Fact p.Prime] (v : ℤ_[p]) (hv : ‖v‖<1) :
    ∃ q : ℤ_[p], v^3=q*nodeUnit q ∧ ‖q‖<1 ∧ IsUnit (nodeUnit q) ∧
      ‖3*q^2-1‖=1 ∧
      ∀ q' : ℤ_[p], v^3=q'*nodeUnit q' → ‖q'‖<1 → q'=q := by
  have hd : (branchPolynomial v).derivative.aeval (0:ℤ_[p]) = -1 := by
    rw [branch_derivative];ring
  have hs : ‖(branchPolynomial v).aeval (0:ℤ_[p])‖ <
      ‖(branchPolynomial v).derivative.aeval (0:ℤ_[p])‖^2 := by
    rw [branch_eval,hd]
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg v) hv (by decide : (3:ℕ)≠0)
  obtain ⟨q,hq,hclose,hder,huniq⟩ := hensels_lemma hs
  have hqn : ‖q‖<1 := by simpa [hd] using hclose
  have hA : ‖nodeUnit q‖=1 := by
    have hq2 : ‖-q^2‖<1 := by
      simpa only [norm_neg,norm_pow] using
        (pow_lt_one₀ (norm_nonneg q) hqn (by decide : (2:ℕ)≠0))
    have hn := PadicInt.norm_add_eq_max_of_ne
      (show ‖(1:ℤ_[p])‖≠‖-q^2‖ by simpa using hq2.ne.symm)
    rw [max_eq_left (by simpa only [norm_one] using hq2.le)] at hn
    simpa only [nodeUnit,sub_eq_add_neg,norm_one] using hn
  refine ⟨q,sub_eq_zero.mp (by rwa [branch_eval] at hq),hqn,
    PadicInt.isUnit_iff.mpr hA,?_,?_⟩
  · simpa [hd,branch_derivative] using hder
  · intro q' hq' hn
    apply huniq q'
    · rw [branch_eval,hq'];ring
    · simpa [hd] using hn

theorem branch_jacobian_at_origin {R : Type*} [CommRing R] :
    (branchPolynomial (0:R)).derivative.aeval (0:R) = -1 := by
  rw [branch_derivative];ring

end ArithCoh.Parshin.PicardXLB
