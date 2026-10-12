import RequestProject.Faltings.Calculus.Section1SurfaceGeometryReverse
import RequestProject.Faltings.Calculus.ArakelovPairingReverse

/-!
# Faltings 1984 §1 -> §2: finite-support and chart-refinement descent

This discharges a genuine reverse-path bookkeeping problem. The
actual Weil divisor group is indexed by all scheme-theoretic height-one
points, but local Cartier intersection coefficients are known only on
finite collections of points and stalks. The value of the source
pairing must NOT depend on which larger chart was used.

We prove two noncircular facts from the literal Finsupp definitions:
(1) changing the kernel/degree OUTSIDE the finite divisor support
    does not change the arithmetic intersection;
(2) relabelling a finite chart, via Finsupp.mapDomain, transports
    the arithmetic pairing exactly with the pulled-back kernel
    and degree, including infinite-place terms.

No equality of complete global pairings is assumed. The remaining
geometric hypothesis for §2 is only the explicit compatibility of
the ACTUAL local Cartier/Green numbers ON their overlaps. A true
height-one Cartier/Weil comparison and regularity of the model are
still §1 conditional inputs, not hidden fields or fabricated proofs.

This file is outside the umbrella import until typechecked and
kernel-audited under the repository's pinned Lean/Mathlib.
-/

set_option autoImplicit false
noncomputable section

open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Small Large : Type*}

/-- Only finitely many entries of each divisor are read. In particular,
kernel values outside supp(D) x supp(E) are irrelevant. -/
theorem finiteKernelPair_congr_on_support
    (kernel₁ kernel₂ : Prime → Prime → ℝ)
    (D E : FiniteWeilFormal Prime)
    (h : ∀ p ∈ D.support, ∀ q ∈ E.support,
      kernel₁ p q = kernel₂ p q) :
    finiteKernelPair kernel₁ D E = finiteKernelPair kernel₂ D E := by
  unfold finiteKernelPair Finsupp.sum
  apply Finset.sum_congr rfl
  intro p hp
  change (D p : ℝ) * (∑ q ∈ E.support, (E q : ℝ) * kernel₁ p q) =
    (D p : ℝ) * (∑ q ∈ E.support, (E q : ℝ) * kernel₂ p q)
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  change (E q : ℝ) * kernel₁ p q = (E q : ℝ) * kernel₂ p q
  rw [h p hp q hq]

/-- Generic-fibre degrees only read their input on finite support. -/
theorem finiteGenericDegree_congr_on_support
    (degree₁ degree₂ : Prime → ℝ)
    (D : FiniteWeilFormal Prime)
    (h : ∀ p ∈ D.support, degree₁ p = degree₂ p) :
    finiteGenericDegree degree₁ D = finiteGenericDegree degree₂ D := by
  unfold finiteGenericDegree Finsupp.sum
  apply Finset.sum_congr rfl
  intro p hp
  change (D p : ℝ) * degree₁ p = (D p : ℝ) * degree₂ p
  rw [h p hp]

/-- This is the actual conditional chart-INDEPENDENCE theorem for the
§2 numerical pairing. The assumptions are ONLY local kernel/degree
compatibilities on the finite supports, not a global intersection
comparison or an isometry. -/
theorem arakelovPairingReverse_congr_on_support
    (kernel₁ kernel₂ : Prime → Prime → ℝ)
    (degree₁ degree₂ : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hKernel : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      kernel₁ p q = kernel₂ p q)
    (hDegreeD : ∀ p ∈ D.1.support, degree₁ p = degree₂ p)
    (hDegreeE : ∀ p ∈ E.1.support, degree₁ p = degree₂ p) :
    arakelovPairingReverse kernel₁ degree₁ D E =
      arakelovPairingReverse kernel₂ degree₂ D E := by
  unfold arakelovPairingReverse
  rw [finiteKernelPair_congr_on_support kernel₁ kernel₂ D.1 E.1 hKernel,
    finiteGenericDegree_congr_on_support degree₁ degree₂ D.1 hDegreeD,
    finiteGenericDegree_congr_on_support degree₁ degree₂ E.1 hDegreeE]

/-- Original surface specialization. Height-one points here are
LITERALLY geometric scheme points, not abstract labels supplied by
an ArithmeticSurface numerical metadata record. -/
theorem section1_arithmeticPairing_chart_independent
    (C : ProjectiveFlatRelativeCurve K)
    (kernel₁ kernel₂ :
      section1HeightOnePoint C.X → section1HeightOnePoint C.X → ℝ)
    (degree₁ degree₂ : section1HeightOnePoint C.X → ℝ)
    (D E : section1ArakelovDivisor C)
    (hKernel : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      kernel₁ p q = kernel₂ p q)
    (hDegreeD : ∀ p ∈ D.1.support, degree₁ p = degree₂ p)
    (hDegreeE : ∀ p ∈ E.1.support, degree₁ p = degree₂ p) :
    arakelovPairingReverse kernel₁ degree₁ D E =
      arakelovPairingReverse kernel₂ degree₂ D E :=
  arakelovPairingReverse_congr_on_support
    kernel₁ kernel₂ degree₁ degree₂ D E
    hKernel hDegreeD hDegreeE

/-- The sum of a Weil divisor after changing the prime labels is
the sum of its original coefficients against the pulled-back weight.
This uses Mathlib's actual Finsupp.mapDomain theorem; no injection
or support-counting assumption is hidden. -/
theorem finiteGenericDegree_mapDomain
    (f : Small → Large) (degree : Large → ℝ)
    (D : FiniteWeilFormal Small) :
    finiteGenericDegree degree (D.mapDomain f) =
      finiteGenericDegree (degree ∘ f) D := by
  unfold finiteGenericDegree
  apply Finsupp.sum_mapDomain_index
  · intro p
    simp
  · intro p a b
    push_cast
    ring

/-- The finite INTERSECTION of two pushed-forward Weil divisors equals
the original intersection with the kernel restricted to the chart.
This is a real bilinear double-sum identity, and it works even when
the relabelling map merges indices. -/
theorem finiteKernelPair_mapDomain
    (f : Small → Large)
    (kernel : Large → Large → ℝ)
    (D E : FiniteWeilFormal Small) :
    finiteKernelPair kernel (D.mapDomain f) (E.mapDomain f) =
      finiteKernelPair (fun p q => kernel (f p) (f q)) D E := by
  have hOuter :
      (D.mapDomain f).sum
        (fun p a => (a : ℝ) *
          (E.mapDomain f).sum (fun q b => (b : ℝ) * kernel p q)) =
        D.sum
        (fun p a => (a : ℝ) *
          (E.mapDomain f).sum (fun q b => (b : ℝ) * kernel (f p) q)) := by
    apply Finsupp.sum_mapDomain_index
    · intro p
      simp
    · intro p a b
      push_cast
      ring
  have hInner (p : Small) :
      (E.mapDomain f).sum (fun q b => (b : ℝ) * kernel (f p) q) =
        E.sum (fun q b => (b : ℝ) * kernel (f p) (f q)) := by
    apply Finsupp.sum_mapDomain_index
    · intro q
      simp
    · intro q a b
      push_cast
      ring
  calc
    finiteKernelPair kernel (D.mapDomain f) (E.mapDomain f) =
        D.sum (fun p a => (a : ℝ) *
          (E.mapDomain f).sum (fun q b => (b : ℝ) * kernel (f p) q)) :=
      hOuter
    _ = finiteKernelPair (fun p q => kernel (f p) (f q)) D E := by
      change
        D.support.sum (fun p => (D p : ℝ) *
          (E.mapDomain f).sum (fun q b => (b : ℝ) * kernel (f p) q)) =
        D.support.sum (fun p => (D p : ℝ) *
          E.sum (fun q b => (b : ℝ) * kernel (f p) (f q)))
      apply Finset.sum_congr rfl
      intro p hp
      rw [hInner p]

/-- Extend both integral Weil coefficients and infinity fibres along
an arbitrary relabelling of prime divisors. In the geometric
application, f is the inclusion of a finite height-one support chart. -/
def pushArakelovDivisor
    (f : Small → Large)
    (D : FormalArakelovDivisor Small (NumberField.InfinitePlace K)) :
    FormalArakelovDivisor Large (NumberField.InfinitePlace K) :=
  (D.1.mapDomain f, D.2)

/-- Both finite intersections and arithmetic degrees commute EXACTLY
with prime relabelling. In particular real/complex multiplicities and
infinite-fibre terms are preserved without a separate hypothesis. -/
theorem arakelovPairingReverse_mapDomain
    (f : Small → Large)
    (kernel : Large → Large → ℝ) (degree : Large → ℝ)
    (D E : FormalArakelovDivisor Small (NumberField.InfinitePlace K)) :
    arakelovPairingReverse kernel degree
        (pushArakelovDivisor f D) (pushArakelovDivisor f E) =
      arakelovPairingReverse
        (fun p q => kernel (f p) (f q)) (degree ∘ f) D E := by
  unfold arakelovPairingReverse pushArakelovDivisor
  dsimp only
  rw [finiteKernelPair_mapDomain,
    finiteGenericDegree_mapDomain,
    finiteGenericDegree_mapDomain]

/-- The desired inclusion-of-chart corollary. Agreement of the
geometric local kernels and degrees is required only where the
particular divisors are supported. Their actual global symmetry,
additivity, and inclusion invariance follow from the preceding
finite-sum producer instead of being formal assumptions. -/
theorem arakelovPairingReverse_chart_refinement
    (f : Small ↪ Large)
    (bigKernel : Large → Large → ℝ) (bigDegree : Large → ℝ)
    (smallKernel : Small → Small → ℝ) (smallDegree : Small → ℝ)
    (D E : FormalArakelovDivisor Small (NumberField.InfinitePlace K))
    (hKernel : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      bigKernel (f p) (f q) = smallKernel p q)
    (hDegreeD : ∀ p ∈ D.1.support, bigDegree (f p) = smallDegree p)
    (hDegreeE : ∀ p ∈ E.1.support, bigDegree (f p) = smallDegree p) :
    arakelovPairingReverse bigKernel bigDegree
        (pushArakelovDivisor f D) (pushArakelovDivisor f E) =
      arakelovPairingReverse smallKernel smallDegree D E := by
  rw [arakelovPairingReverse_mapDomain]
  exact arakelovPairingReverse_congr_on_support
    (fun p q => bigKernel (f p) (f q)) smallKernel
    (bigDegree ∘ f) smallDegree D E hKernel hDegreeD hDegreeE


/-- End-to-end conditional §1/§2 chart result on the ORIGINAL arithmetic
surface's actual height-one scheme points. A finite chart's injection and
the local intersection/degree comparisons on the two finite supports are
the ONLY hypotheses. The equality of global arithmetic pairings is
DERIVED via Finsupp reindexing and the support-congruence theorem.
The local comparison hypotheses must ultimately come from finite Cartier
lengths, adjunction/Green diagonal regularization and the real/complex
infinite-place metric; we do not assume the goal as a premise. -/
theorem section1_arithmeticPairing_of_geometric_chart
    (C : ProjectiveFlatRelativeCurve K)
    (f : Small ↪ section1HeightOnePoint C.X)
    (bigKernel :
      section1HeightOnePoint C.X → section1HeightOnePoint C.X → ℝ)
    (bigDegree : section1HeightOnePoint C.X → ℝ)
    (chartKernel : Small → Small → ℝ)
    (chartDegree : Small → ℝ)
    (D E : FormalArakelovDivisor Small (NumberField.InfinitePlace K))
    (hKernel : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      bigKernel (f p) (f q) = chartKernel p q)
    (hDegreeD : ∀ p ∈ D.1.support, bigDegree (f p) = chartDegree p)
    (hDegreeE : ∀ p ∈ E.1.support, bigDegree (f p) = chartDegree p) :
    arakelovPairingReverse bigKernel bigDegree
        (pushArakelovDivisor f D) (pushArakelovDivisor f E) =
      arakelovPairingReverse chartKernel chartDegree D E :=
  arakelovPairingReverse_chart_refinement f bigKernel bigDegree
    chartKernel chartDegree D E hKernel hDegreeD hDegreeE

end ArithCoh.Faltings.Calculus
