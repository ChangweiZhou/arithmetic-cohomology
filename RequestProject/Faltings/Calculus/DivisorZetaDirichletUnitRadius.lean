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
@[expose] public noncomputable section

namespace ArithCoh.Faltings.Calculus

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped BigOperators Classical

/-- An explicit covering radius for the real logarithmic space
of the *actual* number-field unit lattice. The lattice point is
produced by rounding the coordinates in its Mathlib-proved basis. -/
theorem numberField_unitLogLattice_covering
    (K : Type*) [Field K] [NumberField K]
    (x : logSpace K) :
    ∃ y : unitLattice K,
      ‖x - (y : logSpace K)‖ ≤
        ∑ i : Fin (Units.rank K),
          ‖((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)) i‖ := by
  let b : Module.Basis (Fin (Units.rank K)) ℝ (logSpace K) :=
    (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let w := ZSpan.floor b x
  have hw : (w : logSpace K) ∈ unitLattice K := by
    rw [← (basisUnitLattice K).ofZLatticeBasis_span ℝ (unitLattice K)]
    exact w.property
  refine ⟨⟨(w : logSpace K), hw⟩, ?_⟩
  simpa only [ZSpan.fract_apply] using ZSpan.norm_fract_le b x


/-- The covering lattice point above is the logarithm of a *genuine*
integral number-field unit, not an arbitrary element of real logSpace.
This explicitly discharges the unit-existence part of the §8 balancing
input, using the actual image description of unitLattice in Mathlib. -/
theorem numberField_unitLog_exists_balanced
    (K : Type*) [Field K] [NumberField K]
    (x : logSpace K) :
    ∃ u : (𝓞 K)ˣ,
      ‖x - logEmbedding K (Additive.ofMul u)‖ ≤
        ∑ i : Fin (Units.rank K),
          ‖((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)) i‖ := by
  obtain ⟨y, hy⟩ := numberField_unitLogLattice_covering K x
  have hmem : (y : logSpace K) ∈
      Submodule.map (logEmbedding K).toIntLinearMap ⊤ := y.property
  obtain ⟨a, _, ha⟩ := hmem
  refine ⟨Additive.toMul a, ?_⟩
  change ‖x - logEmbedding K a‖ ≤ _
  rw [← ha] at hy
  exact hy

end ArithCoh.Faltings.Calculus
