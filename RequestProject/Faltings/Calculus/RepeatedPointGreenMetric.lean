import RequestProject.Faltings.Calculus.ReducedGreenMetricProduct
import RequestProject.Faltings.IntersectionMatrix
import Mathlib.Tactic

/-!
# Faltings (1984), pp. 390--396: repeated-point Green insertion

Previous work constructs the off-diagonal Green factor only for
**reduced** effective divisors.  The actual insertion argument must
also allow repeated points: G(p,p)=0, so log G(p,p) is NOT defined.

Fix a finite set of points (the support of the divisor) and an
*independently supplied* finite diagonal logarithmic norm `rho p`,
corresponding to the residue/tangent-fibre metric on O(p)[p].
We complete the logarithmic Green kernel by using rho on the diagonal
and log G only for DISTINCT points.

The corrected pair potential subtracts the diagonal once, so
inserting the first occurrence of p contributes zero self-pair energy,
whereas inserting the second contributes precisely rho p.

All recurrences, insertion-order consistency and positivity of the
exponential scale are *proved* from this explicit potential, with no
assumed metric isometry. The input rho is NOT constructed from
Arakelov's Green function: proving its geometric residue normalization,
identifying these scales with metrics on ACTUAL determinant-of-cohomology
lines, and theta descent are still independent obligations.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings.Arithmetic

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A single labelled occurrence of p, allowing multiple insertions
at the same underlying point. -/
def pointMass (p : P) : P → ℝ :=
  fun q => if q = p then 1 else 0

def insertPointWeight (D : P → ℝ) (p : P) : P → ℝ :=
  D + pointMass p

private theorem pairing_add_left (M : P → P → ℝ)
    (u v w : P → ℝ) :
    componentIntersection M (u + v) w =
      componentIntersection M u w + componentIntersection M v w := by
  simp [componentIntersection, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pairing_add_right (M : P → P → ℝ)
    (u v w : P → ℝ) :
    componentIntersection M u (v + w) =
      componentIntersection M u v + componentIntersection M u w := by
  simp [componentIntersection, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem pairing_mass_left (M : P → P → ℝ)
    (D : P → ℝ) (p : P) :
    componentIntersection M (pointMass p) D =
      ∑ q : P, M p q * D q := by
  simp [componentIntersection, pointMass, Finset.sum_ite_eq', Finset.mem_univ]

private theorem pairing_mass_right (M : P → P → ℝ)
    (D : P → ℝ) (p : P) :
    componentIntersection M D (pointMass p) =
      ∑ q : P, D q * M q p := by
  simp [componentIntersection, pointMass, Finset.sum_ite_eq', Finset.mem_univ]

private theorem pairing_mass_mass (M : P → P → ℝ) (p : P) :
    componentIntersection M (pointMass p) (pointMass p) = M p p := by
  rw [pairing_mass_left]
  simp [pointMass, Finset.sum_ite_eq', Finset.mem_univ]

/-- Count every unordered pair of distinct *occurrences* once, even
when occurrences lie at the same point. The correction -sum D_i M_ii
excludes the artificial self-pair of each individual occurrence. -/
def pairOccurrencePotential (M : P → P → ℝ) (D : P → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (componentIntersection M D D - ∑ p : P, D p * M p p)

theorem pairOccurrencePotential_zero (M : P → P → ℝ) :
    pairOccurrencePotential M (fun _ => 0) = 0 := by
  simp [pairOccurrencePotential, componentIntersection]

/-- The exact insertion increment is the pairing against all PREEXISTING
occurrences, including repeated occurrences at the insertion point.
Nothing is inferred by postulating a determinant-line isometry. -/
theorem pairOccurrencePotential_insert (M : P → P → ℝ)
    (hSym : ∀ p q, M p q = M q p)
    (D : P → ℝ) (p : P) :
    pairOccurrencePotential M (insertPointWeight D p) =
      pairOccurrencePotential M D + ∑ q : P, D q * M p q := by
  have hQuad :
      componentIntersection M (insertPointWeight D p) (insertPointWeight D p) =
        componentIntersection M D D +
          componentIntersection M D (pointMass p) +
          componentIntersection M (pointMass p) D +
          componentIntersection M (pointMass p) (pointMass p) := by
    simp only [insertPointWeight, pairing_add_left, pairing_add_right]
    ring
  have hDiagonal :
      (∑ q : P, insertPointWeight D p q * M q q) =
        (∑ q : P, D q * M q q) + M p p := by
    simp only [insertPointWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp [pointMass, Finset.sum_ite_eq', Finset.mem_univ]
  have hCross :
      componentIntersection M D (pointMass p) =
        componentIntersection M (pointMass p) D := by
    rw [pairing_mass_right, pairing_mass_left]
    apply Finset.sum_congr rfl
    intro q _
    rw [hSym q p]
    ring
  unfold pairOccurrencePotential
  rw [hQuad, hDiagonal, hCross, pairing_mass_mass]
  simp only [pairing_mass_left]
  have hComm :
      (∑ q : P, M p q * D q) = (∑ q : P, D q * M p q) := by
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hComm]
  ring

/-- A divisor with exactly one occurrence has no Green pair energy. -/
theorem pairOccurrencePotential_single (M : P → P → ℝ)
    (p : P) :
    pairOccurrencePotential M (pointMass p) = 0 := by
  have hDiagonal :
      (∑ q : P, pointMass p q * M q q) = M p p := by
    simp [pointMass, Finset.sum_ite_eq', Finset.mem_univ]
  unfold pairOccurrencePotential
  rw [pairing_mass_mass, hDiagonal]
  ring

/-- Two occurrences at p contribute the diagonal regularization rho(p)
ONCE. In particular the construction does not use log G(p,p). -/
theorem pairOccurrencePotential_double (M : P → P → ℝ)
    (hSym : ∀ p q, M p q = M q p) (p : P) :
    pairOccurrencePotential M (insertPointWeight (pointMass p) p) = M p p := by
  rw [pairOccurrencePotential_insert M hSym (pointMass p) p,
    pairOccurrencePotential_single]
  simp [pointMass, Finset.sum_ite_eq', Finset.mem_univ]

/-- A total finite logarithmic kernel: use the independent
residue/tangent metric rho at p=q, and the Green logarithm otherwise. -/
def diagonalRegularizedGreenLog
    (G : P → P → ℝ) (rho : P → ℝ) (p q : P) : ℝ :=
  if p = q then rho p else Real.log (G p q)

theorem diagonalRegularizedGreenLog_symm
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p) (p q : P) :
    diagonalRegularizedGreenLog G rho p q =
      diagonalRegularizedGreenLog G rho q p := by
  by_cases h : p = q
  · subst q
    rfl
  · simp [diagonalRegularizedGreenLog, h, Ne.symm h, hSym p q]

/-- This linear term is independent of the pair energy. It is the
basic tangent/residue contribution already present in the fibre
O(p)[p] for the FIRST insertion. -/
def tangentFibreLogContribution (rho : P → ℝ) (D : P → ℝ) : ℝ :=
  ∑ p : P, D p * rho p

theorem tangentFibreLogContribution_insert
    (rho : P → ℝ) (D : P → ℝ) (p : P) :
    tangentFibreLogContribution rho (insertPointWeight D p) =
      tangentFibreLogContribution rho D + rho p := by
  simp only [tangentFibreLogContribution, insertPointWeight,
    Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp [pointMass, Finset.sum_ite_eq', Finset.mem_univ]

/-- The full finite-support INSERTION FACTOR includes both:
(1) the pair energy, with diagonal terms regularized by rho;
(2) the tangent-fibre contribution for EACH occurrence.
For n copies of p alone this is n(n+1)/2 * rho(p), since
O(nP)|_P is the n-th power of the tangent line at P. -/
def repeatedPointGreenLogMetric
    (G : P → P → ℝ) (rho : P → ℝ) (D : P → ℝ) : ℝ :=
  pairOccurrencePotential (diagonalRegularizedGreenLog G rho) D +
    tangentFibreLogContribution rho D

/-- The resulting logarithmic norm on O(D+P)|_P:
(n_p+1)*rho(p) plus sum over distinct q of n_q*log G(p,q).
The self-pair term from the previous n_p occurrences is finite. -/
def greenInsertionFibreLog
    (G : P → P → ℝ) (rho : P → ℝ) (D : P → ℝ) (p : P) : ℝ :=
  rho p + ∑ q : P, D q * diagonalRegularizedGreenLog G rho p q

theorem repeatedPointGreenLogMetric_insert
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (D : P → ℝ) (p : P) :
    repeatedPointGreenLogMetric G rho (insertPointWeight D p) =
      repeatedPointGreenLogMetric G rho D +
        greenInsertionFibreLog G rho D p := by
  unfold repeatedPointGreenLogMetric greenInsertionFibreLog
  rw [pairOccurrencePotential_insert
        (diagonalRegularizedGreenLog G rho)
        (diagonalRegularizedGreenLog_symm G rho hSym) D p,
      tangentFibreLogContribution_insert]
  ring

/-- Insertion of a FIRST copy of p already carries the canonical
tangent/residue norm. It cannot be omitted when claiming a fibre metric. -/
theorem repeatedPointGreenLogMetric_single
    (G : P → P → ℝ) (rho : P → ℝ) (p : P) :
    repeatedPointGreenLogMetric G rho (pointMass p) = rho p := by
  have hLin :
      tangentFibreLogContribution rho (pointMass p) = rho p := by
    simp [tangentFibreLogContribution, pointMass, Finset.sum_ite_eq', Finset.mem_univ]
  simp [repeatedPointGreenLogMetric, pairOccurrencePotential_single, hLin]

/-- Two successive insertions of the SAME point use one first-copy
tangent factor and two second-copy tangent factors. The result is
three copies of rho(p), never log G(p,p). -/
theorem repeatedPointGreenLogMetric_double
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p) (p : P) :
    repeatedPointGreenLogMetric G rho
      (insertPointWeight (pointMass p) p) = 3 * rho p := by
  have hDiagSum :
      (∑ q : P, pointMass p q *
        diagonalRegularizedGreenLog G rho p q) = rho p := by
    calc
      _ = (∑ q : P, if q = p then rho p else 0) := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases h : q = p
        · subst q
          simp [pointMass, diagonalRegularizedGreenLog]
        · simp [pointMass, h]
      _ = rho p := by simp [Finset.sum_ite_eq', Finset.mem_univ]
  rw [repeatedPointGreenLogMetric_insert G rho hSym (pointMass p) p,
    repeatedPointGreenLogMetric_single]
  simp only [greenInsertionFibreLog, hDiagSum]
  ring

/-- Positive exponential of the EXPLICIT fibre/pair potential.
A genuine norm on geometric determinant cohomology is NOT constructed:
the residue metric input rho and the actual theta/Jacobian comparison
have separate analytic obligations. -/
def repeatedPointGreenNormScale
    (G : P → P → ℝ) (rho : P → ℝ) (D : P → ℝ) : ℝ :=
  Real.exp (repeatedPointGreenLogMetric G rho D)

theorem repeatedPointGreenNormScale_pos
    (G : P → P → ℝ) (rho : P → ℝ) (D : P → ℝ) :
    0 < repeatedPointGreenNormScale G rho D := by
  exact Real.exp_pos _

theorem repeatedPointGreenNormScale_insert
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (D : P → ℝ) (p : P) :
    repeatedPointGreenNormScale G rho (insertPointWeight D p) =
      repeatedPointGreenNormScale G rho D *
        Real.exp (greenInsertionFibreLog G rho D p) := by
  unfold repeatedPointGreenNormScale
  rw [repeatedPointGreenLogMetric_insert G rho hSym, Real.exp_add]

end ArithCoh.Faltings.Calculus
