module

public import RequestProject.Archimedean.HilbertBasisDiagonalHeat

/-!
# Equality of bounded operators on a complete Hilbert basis

The Hilbert basis can have an infinite or non-countable index type; the
actual reconstruction has a HasSum certificate. Every continuous linear
operator commutes with this genuine summation. Therefore checking each
basis vector is sufficient for equality of bounded operators.

No finite-dimensional truncation, chosen basis-index bijection or
new density hypothesis is introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {ι E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two continuous linear operators agreeing on the actual Hilbert basis
agree everywhere, by transport of the complete Hilbert-series expansion.
The index need not be finite or countable. -/
theorem continuousLinearMap_eq_of_hilbertBasis
    (b : HilbertBasis ι ℂ E) (A B : E →L[ℂ] E)
    (h : ∀ i, A (b i) = B (b i)) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have hA : HasSum (fun i => b.repr x i • A (b i)) (A x) := by
    simpa only [map_smul] using A.hasSum (b.hasSum_repr x)
  have hB : HasSum (fun i => b.repr x i • B (b i)) (B x) := by
    simpa only [map_smul] using B.hasSum (b.hasSum_repr x)
  have hcoeff :
      (fun i => b.repr x i • A (b i)) =
        (fun i => b.repr x i • B (b i)) := by
    funext i
    rw [h i]
  rw [hcoeff] at hA
  exact hA.unique hB

/-- The already-constructed diagonal heat acts by its literal heat
weight on every vector of its own complete Hilbert basis. -/
theorem hilbertBasisDiagonalHeat_apply_basis
    (b : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) (i : ι) :
    hilbertBasisDiagonalHeat b ev hev t (b i) =
      (Real.exp (-(t : ℝ) * ev i) : ℂ) • b i := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [hilbertBasisDiagonalHeat_repr, map_smul]
  change (Real.exp (-(t : ℝ) * ev j) : ℂ) * b.repr (b i) j =
    (Real.exp (-(t : ℝ) * ev i) : ℂ) * b.repr (b i) j
  rw [b.repr_self]
  by_cases hji : j = i
  · subst j
    simp
  · simp [lp.single_apply, Pi.single_apply, hji]

/-- Scaling a nonnegative eigenvalue family is exactly a time change
for the *same* completed Hilbert-basis heat operator. The target
operator remains the already constructed Hilbert-space CLM. -/
theorem hilbertBasisDiagonalHeat_scale_eigenvalues
    (b : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (hev : ∀ i, 0 ≤ ev i) (r : ℝ) (hr : 0 ≤ r) (t : ℝ≥0) :
    hilbertBasisDiagonalHeat b (fun i => r * ev i)
      (fun i => mul_nonneg hr (hev i)) t =
    hilbertBasisDiagonalHeat b ev hev (t * Real.toNNReal r) := by
  apply ContinuousLinearMap.ext
  intro x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [hilbertBasisDiagonalHeat_repr, hilbertBasisDiagonalHeat_repr]
  have he :
      -(t : ℝ) * (r * ev i) =
        -((t * Real.toNNReal r : ℝ≥0) : ℝ) * ev i := by
    rw [NNReal.coe_mul, Real.coe_toNNReal r hr]
    ring
  rw [he]

end ArithCoh.Archimedean
