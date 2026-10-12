import RequestProject.Faltings.Calculus.DivisorZetaAllResidueDegrees
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Faltings 1984 Theorem 9(b), p.424: exact infinite partition by μ

The finite counting partition in DivisorZetaAllResidueDegrees must also
hold for the *actual infinite arithmetic divisor series*.
To avoid circular summability assumptions, we work in ℝ≥0∞.
Nonnegative series have unconditional sums and Fubini over a sigma type.

Given an original relative residue-degree map μ(E) on base divisors,
we build a literal EQUIVALENCE between the exceptional divisors and
the disjoint union of exact-μ divisor fibres. It is not an assumed
partition; it is a constructed inverse pair. Consequently the
exceptional weighted Dirichlet series is EXACTLY the sum of its
fixed-μ series, without an exceptional union bound axiom.

Later use with real exponential weights requires the separate
Theorem 8/convergence bridge and actual finite-cover geometric map.
This file has neither invented divisor geometry nor used theta/DRR.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

namespace ArithCoh.Faltings.Calculus

/-- The precise finite-index partition of ALL exceptional divisors.
No choice of lifts, finite support or finiteness of BaseDiv is needed. -/
def smallResidueSigmaEquiv {BaseDiv : Type*}
    (relativeDegree : BaseDiv → ℕ) (m : ℕ) :
    {D : BaseDiv // relativeDegree D ∈ smallResidueDegrees m} ≃
      (Σ μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        {D : BaseDiv // relativeDegree D = μ.val}) where
  toFun D :=
    ⟨⟨relativeDegree D.val, D.property⟩, ⟨D.val, rfl⟩⟩
  invFun p :=
    ⟨p.2.val, by
      have hDegree : relativeDegree p.2.val = p.1.val := p.2.property
      rw [hDegree]
      exact p.1.property⟩
  left_inv := by
    intro D
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨⟨μ, hμ⟩, ⟨D, hD⟩⟩
    cases hD
    rfl

/-- Exact disjoint-union expansion of ANY nonnegative infinite divisor
series. No convergence hypothesis and no assumed 'exceptional series
≤ sum of components': the identity follows by reindexing and
ENNReal's unconditional Tonelli theorem for a sigma index.

When instantiated with w(E)=exp(-s(L,E)) ≥0, this produces the
missing set-theoretic union of all fixed residue degrees in §8. -/
theorem smallResidue_tsum_partition
    {BaseDiv : Type*}
    (relativeDegree : BaseDiv → ℕ) (m : ℕ)
    (weight : BaseDiv → ℝ≥0∞) :
    (∑' E : {D : BaseDiv //
        relativeDegree D ∈ smallResidueDegrees m}, weight E.val) =
      ∑' μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        ∑' E : {D : BaseDiv // relativeDegree D = μ.val},
          weight E.val := by
  let e := smallResidueSigmaEquiv relativeDegree m
  calc
    (∑' E : {D : BaseDiv //
        relativeDegree D ∈ smallResidueDegrees m}, weight E.val) =
      ∑' p : (Σ μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        {D : BaseDiv // relativeDegree D = μ.val}),
          weight (e.symm p).val := by
      exact
        (e.symm.tsum_eq (fun E : {D : BaseDiv //
          relativeDegree D ∈ smallResidueDegrees m} => weight E.val)).symm
    _ = ∑' μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        ∑' E : {D : BaseDiv // relativeDegree D = μ.val},
          weight E.val := by
      exact ENNReal.tsum_sigma (fun (μ : {μ : ℕ // μ ∈ smallResidueDegrees m}) (E : {D : BaseDiv //
        relativeDegree D = μ.val}) => weight E.val)

end ArithCoh.Faltings.Calculus
