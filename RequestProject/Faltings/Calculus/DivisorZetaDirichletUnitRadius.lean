module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Faltings (1984), §8 p.421: a genuine Dirichlet unit covering radius

Faltings divides its fixed-class section sum by K-units. Previous
reverse-§8 work exposed an archimedean balancing hypothesis; here the
basic *existence* of a uniformly bounded logarithmic unit translate
is constructed from the pinned Mathlib NumberField.Units.unitLattice.

Mathlib already proves:
  * unitLattice K is the actual image of (O_K)^× under logEmbedding;
  * that lattice is discrete, full-rank, and has basisUnitLattice K;
  * ZSpan.floor and norm_fract_le give fundamental-parallelepiped
    rounding with radius sum of the norms of the basis vectors.

The theorem below derives the covering radius of the ACTUAL
number-field unit logarithm lattice without supplying a unit
balance or a compact fundamental domain as a hypothesis.

Note: logSpace K omits one distinguished infinite place. Extension
to ALL weighted infinite places, including real/complex multiplicity,
must use the number-field product formula and is a subsequent gate.
No arithmetic-divisor zeta or Green-section theorem is claimed here.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

open NumberField NumberField.Units
open scoped BigOperators

/-- An explicit covering radius for the real logarithmic space
of the *actual* number-field unit lattice. The lattice point is
produced by rounding the coordinates in its Mathlib-proved basis. -/
theorem numberField_unitLogLattice_covering
    (K : Type*) [Field K] [NumberField K]
    (x : logSpace K) :
    ∃ y : unitLattice K,
      ‖x - (y : logSpace K)‖ ≤
        ∑ i : Fin (Units.rank K),
          ‖((basisUnitLattice K).ofZLatticeBasis ℝ) i‖ := by
  let b : Basis (Fin (Units.rank K)) ℝ (logSpace K) :=
    (basisUnitLattice K).ofZLatticeBasis ℝ
  let w := ZSpan.floor b x
  have hw : (w : logSpace K) ∈ unitLattice K := by
    rw [← (basisUnitLattice K).ofZLatticeBasis_span ℝ]
    exact w.property
  refine ⟨⟨(w : logSpace K), hw⟩, ?_⟩
  simpa only [ZSpan.fract_apply] using ZSpan.norm_fract_le b x

end ArithCoh.Faltings.Calculus
