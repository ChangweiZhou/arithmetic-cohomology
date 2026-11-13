import RequestProject.Faltings.Calculus.ArakelovFiniteKernelInfinityGluing
import RequestProject.Deligne.FRR.C01Pairing

/-! # C01: FRR's Arakelov pairing against a vertical prime (worker wF1)

On FRR's pairing shape `arakelovInfinityExtension (finiteKernelAdditiveIntersection κ hκ) (finiteGenericDegreeHom deg)`
(`actualRRIntersection` is literally this, rr/FaltingsRRActualIntersection.lean), for a prime `p` with `deg p = 0`
(vertical: `RR.primeGenericDegree_vertical`):
* `frrC01_extension_pair_finitePrime`: `(p, E) = Σ_{q ∈ supp E_f} E_f(q)·κ(p, q)` (list sum over `E.1.support.toList`);
* `frrC01_extension_pair_self`: `(p, p) = κ(p, p)`;
* `frrC01_extension_self_add_canonical`: `(p, p) + (p, E) = −2χ·L` from FRR's two native vertical identities.
Compiled against byte-identical copies of FRR's calculus files (receipt `RECEIPT_2026-10-31_C01P_pairing.txt`).
-/

set_option autoImplicit false
noncomputable section
open ArithCoh.Faltings ArithCoh.Faltings.Calculus

namespace ArithCoh.Deligne.FRR
variable {K : Type*} [Field K] [NumberField K] {Pr : Type*}

theorem frrC01_extension_pair_finitePrime (κ : Pr → Pr → ℝ) (hκ : ∀ p q, κ p q = κ q p)
    (deg : Pr → ℝ) (p : Pr) (hp : deg p = 0)
    (E : FormalArakelovDivisor Pr (NumberField.InfinitePlace K)) :
    (arakelovInfinityExtension (K := K) (finiteKernelAdditiveIntersection κ hκ)
        (finiteGenericDegreeHom deg)).pair (finitePrime Pr (NumberField.InfinitePlace K) p) E =
      (E.1.support.toList.map (fun q => (E.1 q : ℝ) * κ p q)).sum := by
  change finiteKernelPair κ (Finsupp.single p (1 : ℤ)) E.1 +
      finiteGenericDegree deg (Finsupp.single p (1 : ℤ)) * archFibreMass E.2 +
      finiteGenericDegree deg E.1 * archFibreMass (0 : NumberField.InfinitePlace K → ℝ) = _
  rw [archFibreMass_zero, mul_zero, add_zero]
  unfold finiteKernelPair finiteGenericDegree
  rw [frrC01_single_kernelPair, frrC01_single_degree, hp, zero_mul, add_zero]

theorem frrC01_extension_pair_self (κ : Pr → Pr → ℝ) (hκ : ∀ p q, κ p q = κ q p)
    (deg : Pr → ℝ) (p : Pr) :
    (arakelovInfinityExtension (K := K) (finiteKernelAdditiveIntersection κ hκ)
        (finiteGenericDegreeHom deg)).pair (finitePrime Pr (NumberField.InfinitePlace K) p)
        (finitePrime Pr (NumberField.InfinitePlace K) p) = κ p p := by
  change finiteKernelPair κ (Finsupp.single p (1 : ℤ)) (Finsupp.single p (1 : ℤ)) +
      finiteGenericDegree deg (Finsupp.single p (1 : ℤ)) *
        archFibreMass (0 : NumberField.InfinitePlace K → ℝ) +
      finiteGenericDegree deg (Finsupp.single p (1 : ℤ)) *
        archFibreMass (0 : NumberField.InfinitePlace K → ℝ) = _
  rw [archFibreMass_zero, mul_zero, add_zero, add_zero]
  unfold finiteKernelPair
  exact frrC01_single_self κ p

/-- **C01 adjunction identity on FRR's pairing.** `hword`, `hadj` are FRR's
`actualRRVerticalDivisorRestrictionDegree_intersection` and
`actualRRCanonicalNativeWeightedDegree_add_self` (with `κ p p` the vertical self restriction degree). -/
theorem frrC01_extension_self_add_canonical (κ : Pr → Pr → ℝ) (hκ : ∀ p q, κ p q = κ q p)
    (deg : Pr → ℝ) (p : Pr) (hp : deg p = 0)
    (E : FormalArakelovDivisor Pr (NumberField.InfinitePlace K)) (dω χ : ℤ) (L : ℝ)
    (hword : (dω : ℝ) * L = (E.1.support.toList.map (fun q => (E.1 q : ℝ) * κ p q)).sum)
    (hadj : (dω : ℝ) * L + κ p p = -2 * (χ : ℝ) * L) :
    (arakelovInfinityExtension (K := K) (finiteKernelAdditiveIntersection κ hκ)
          (finiteGenericDegreeHom deg)).pair (finitePrime Pr (NumberField.InfinitePlace K) p)
          (finitePrime Pr (NumberField.InfinitePlace K) p) +
      (arakelovInfinityExtension (K := K) (finiteKernelAdditiveIntersection κ hκ)
          (finiteGenericDegreeHom deg)).pair (finitePrime Pr (NumberField.InfinitePlace K) p) E =
      -2 * (χ : ℝ) * L := by
  rw [frrC01_extension_pair_self κ hκ deg p, frrC01_extension_pair_finitePrime κ hκ deg p hp E]
  exact frrC01_self_add_canonical κ p E.1 dω χ L hword hadj

end ArithCoh.Deligne.FRR
