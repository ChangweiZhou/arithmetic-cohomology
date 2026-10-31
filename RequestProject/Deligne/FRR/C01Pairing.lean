import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # C01 on FRR's actual pairing: the bookkeeping of `(D, D) + (D, K)` (worker wF1)

FRR's arithmetic-surface pairing (`faltingsModuliPairing N X = actualRRIntersection …`) is
`arakelovInfinityExtension (finiteKernelAdditiveIntersection κ _) (finiteGenericDegreeHom deg)`, whose value
on a prime `p` and a divisor `E = (E_f, E_∞)` unfolds to
`Σ_{p'} a_{p'} Σ_q b_q κ(p', q) + deg(p)·mass(E_∞) + deg(E_f)·mass(0)` with `(a) = single p 1`.
This file evaluates these finite sums (no geometry):
* `frrC01_single_kernelPair`: `(single p 1).sum (a · E.sum (b · κ p' q)) = Σ_{q ∈ supp E} E q · κ p q`, written
  as the list sum over `E.support.toList` (the shape of FRR's
  `actualRRVerticalDivisorRestrictionDegree_intersection`);
* `frrC01_single_degree`: `(single p 1).sum (a · deg q) = deg p`;
* **`frrC01_self_add_canonical`**: if `deg_ω·L = Σ_{q ∈ supp K} K_q κ(p,q)` (FRR: restriction degree of `O(K)|_p` is
  the intersection number) and `deg_ω·L + κ(p,p) = −2χ·L` (FRR: native adjunction
  `actualRRCanonicalNativeWeightedDegree_add_self`), then `κ(p,p) + Σ K_q κ(p,q) = −2χ·L`.
The FRR-side bridge from these sums to `(faltingsModuliPairing N X).pair` is in
`docs/consumer_patches/FaltingsC01VerticalAdjunction.lean` (compiled against FRR's calculus files).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Deligne.FRR

section Pairing
variable {Pr : Type*}

theorem frrC01_sum_eq_toList_sum (f : Pr → ℤ → ℝ) (E : Pr →₀ ℤ) :
    E.sum f = (E.support.toList.map (fun q => f q (E q))).sum := by
  classical
  rw [Finsupp.sum, ← Finset.sum_map_toList]

theorem frrC01_single_kernelPair (κ : Pr → Pr → ℝ) (p : Pr) (E : Pr →₀ ℤ) :
    (Finsupp.single p (1 : ℤ)).sum (fun p' a => (a : ℝ) * E.sum (fun q b => (b : ℝ) * κ p' q)) =
      (E.support.toList.map (fun q => (E q : ℝ) * κ p q)).sum := by
  rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul,
    frrC01_sum_eq_toList_sum (fun q b => (b : ℝ) * κ p q)]

theorem frrC01_single_degree (deg : Pr → ℝ) (p : Pr) :
    (Finsupp.single p (1 : ℤ)).sum (fun q a => (a : ℝ) * deg q) = deg p := by
  rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]

theorem frrC01_single_self (κ : Pr → Pr → ℝ) (p : Pr) :
    (Finsupp.single p (1 : ℤ)).sum
        (fun p' a => (a : ℝ) * (Finsupp.single p (1 : ℤ)).sum (fun q b => (b : ℝ) * κ p' q)) =
      κ p p := by
  rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul,
    Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]

/-- **C01 adjunction identity, pairing form.** -/
theorem frrC01_self_add_canonical (κ : Pr → Pr → ℝ) (p : Pr) (E : Pr →₀ ℤ) (dω χ : ℤ) (L : ℝ)
    (hword : (dω : ℝ) * L = (E.support.toList.map (fun q => (E q : ℝ) * κ p q)).sum)
    (hadj : (dω : ℝ) * L + κ p p = -2 * (χ : ℝ) * L) :
    κ p p + (E.support.toList.map (fun q => (E q : ℝ) * κ p q)).sum = -2 * (χ : ℝ) * L := by
  rw [← hword, add_comm]
  exact hadj

end Pairing
end ArithCoh.Deligne.FRR
