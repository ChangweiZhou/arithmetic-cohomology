module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalCompactness

set_option autoImplicit false

/-!
# Compact original separating-plumbing fibres for one FIXED complex parameter disk

Earlier new source:
  - constructs actual cut-and-sewn global carrier X_t^cut for a
    single t from the two ORIGINAL compact curve point spaces;
  - proves each such fibre carrier compact from the original
    projective complex-point compactness in arithmetic-cohomology;
  - constructs one FIXED pair of original curves and charts for
    ALL sufficiently small t != 0, with balanced a(t)=log(sqrt(||t||)).

This file joins these two geometric producers into the precise
parametrized claim:
  For EVERY actual nonzero complex parameter t in ONE OPEN
  punctured disk, the cut-and-sewn fibre X_t^cut is COMPACT.

No new compactness, smoothness, projectivity, holomorphic atlas,
or flatness assumption is supplied. The parameter domain is
proved open in the usual complex topology and is not merely an
arbitrary index set.

The TOTAL space has not been given a holomorphic family topology
or a scheme structure, so this is a family of actual COMPACT
TOPOLOGICAL FIBRES, not yet Wentworth's global holomorphic
separating degeneration.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The ORIGINAL set of small NONCENTRAL complex parameters
on which the SAME TWO compact projective complex fibres
can be cut and physically sewn is an OPEN punctured disk. -/
theorem OriginalFixedTwoCurvePlumbing.admissible_isOpen :
    IsOpen {t : ℂ | P.admissible t} := by
  have hSet :
      {t : ℂ | P.admissible t} =
        ({0} : Set ℂ)ᶜ ∩
          Metric.ball (0 : ℂ) ((Real.exp a0)^2) := by
    ext t
    simp only [OriginalFixedTwoCurvePlumbing.admissible,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
  rw [hSet]
  exact isClosed_singleton.isOpen_compl.inter Metric.isOpen_ball

/-- Every fibre of the SAME original two-curve family over
its small punctured t-disk is COMPACT in the actual
quotient topology induced from the two ORIGINAL curve cuts.
This is a proved property of the constructed cut-and-sewn
point carrier, not an imposed condition on abstract fibres. -/
theorem OriginalFixedTwoCurvePlumbing.fibre_compactSpace
    (t : P.Parameter) :
    letI : TopologicalSpace (P.Fibre t) :=
      (P.fibreData t.val t.property).gluedTopology
    CompactSpace (P.Fibre t) :=
  (P.fibreData t.val t.property).glued_compactSpace

/-- At every admissible t the ORIGINAL physical inverse-chart
seam pairing on both curves satisfies the actual noncentral
complex plumbing equation and retains distinct points in
each original compact cut component. -/
theorem OriginalFixedTwoCurvePlumbing.fibre_compact_and_nocollapse
    (t : P.Parameter) :
    (letI : TopologicalSpace (P.Fibre t) :=
      (P.fibreData t.val t.property).gluedTopology
      CompactSpace (P.Fibre t)) ∧
    Function.Injective (P.fibreData t.val t.property).inclPlus ∧
    Function.Injective (P.fibreData t.val t.property).inclMinus :=
  ⟨P.fibre_compactSpace t,
    P.all_fibres_plus_nocollapse t,
    P.all_fibres_minus_nocollapse t⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
