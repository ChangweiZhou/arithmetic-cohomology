import RequestProject.Faltings.Calculus.DivisorZetaInfiniteResiduePartition

/-!
# Faltings 1984 Theorem 9(b): cover-lift witnesses and overlapping μ

IMPORTANT: a base divisor E can have MORE THAN ONE lift E' and
different relative residue degrees μ. So 'μ(E)' is not canonically
defined on base divisors. One cannot partition the exceptional
divisors by all their possible lift degrees: this double-counts.

We repair this actual geometric issue explicitly:
  * start with a genuine exceptional predicate on base divisors;
  * assume only existence of one cover divisor mapping to E with
    1 ≤ [E':E] and [E':E]² < cover degree m;
  * choose ONE witness cover divisor for each exceptional E;
  * PROVE the chosen degree satisfies the exact finite cutoff and
    the chosen lift really recovers E;
  * partition the exceptional divisor set by the CHOSEN degree,
    yielding a genuine bijection and exact ℝ≥0∞ series equality.

There is no assumption that the possible lift degree is unique.
Geometric construction of the original finite-morphism cover type,
recovery map, residue extension and height projection remains open.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

namespace ArithCoh.Faltings.Calculus

variable {BaseDiv CoverDiv : Type*}
variable (exceptional : BaseDiv → Prop)
variable (recover : CoverDiv → Option BaseDiv)
variable (coverRelativeDegree : CoverDiv → ℕ)
variable (m : ℕ)
variable (hExists : ∀ E : {D : BaseDiv // exceptional D},
  ∃ E' : CoverDiv,
    recover E' = some E.val ∧
      coverRelativeDegree E' ∈ smallResidueDegrees m)

/-- Exactly one chosen witness, with the choice visible rather than
silently pretending residue degree is a function of a base divisor. -/
noncomputable def selectedLowResidueLift
    (E : {D : BaseDiv // exceptional D}) : CoverDiv :=
  Classical.choose (hExists E)

theorem selectedLowResidueLift_image
    (E : {D : BaseDiv // exceptional D}) :
    recover (selectedLowResidueLift exceptional recover
      coverRelativeDegree m hExists E) = some E.val :=
  (Classical.choose_spec (hExists E)).1

theorem selectedLowResidueLift_small
    (E : {D : BaseDiv // exceptional D}) :
    coverRelativeDegree (selectedLowResidueLift exceptional recover
      coverRelativeDegree m hExists E) ∈ smallResidueDegrees m :=
  (Classical.choose_spec (hExists E)).2

/-- The chosen relative residue degree, now an actual total function
on the EXCEPTIONAL base divisors rather than a fictional invariant
on every base divisor. -/
noncomputable def selectedLowResidueDegree
    (E : {D : BaseDiv // exceptional D}) : ℕ :=
  coverRelativeDegree (selectedLowResidueLift
    exceptional recover coverRelativeDegree m hExists E)

/-- No double-counting: each exceptional divisor appears in precisely
one chosen-μ bucket even if it admits several different lifts. -/
noncomputable def selectedBadSigmaEquiv :
    {D : BaseDiv // exceptional D} ≃
      (Σ μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        {E : {D : BaseDiv // exceptional D} //
          selectedLowResidueDegree exceptional recover
            coverRelativeDegree m hExists E = μ.val}) where
  toFun E :=
    ⟨⟨selectedLowResidueDegree
         exceptional recover coverRelativeDegree m hExists E,
       selectedLowResidueLift_small exceptional recover
         coverRelativeDegree m hExists E⟩, ⟨E, rfl⟩⟩
  invFun p := p.2.val
  left_inv := by intro E; rfl
  right_inv := by
    rintro ⟨⟨μ, hμ⟩, ⟨E, hDegree⟩⟩
    cases hDegree
    rfl

/-- Full nonnegative infinite-series partition by CHOSEN lift degree.
The existence and recovery of lifts are proper geometric hypotheses;
the finite index set, disjointness and rearrangement are outputs.
This replaces a silently assumed union estimate by exact Tonelli. -/
theorem selectedLowResidue_tsum_partition
    (weight : BaseDiv → ℝ≥0∞) :
    (∑' E : {D : BaseDiv // exceptional D}, weight E.val) =
      ∑' μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        ∑' E : {D : {P : BaseDiv // exceptional P} //
          selectedLowResidueDegree exceptional recover
            coverRelativeDegree m hExists D = μ.val},
          weight E.val.val := by
  let e := selectedBadSigmaEquiv
    exceptional recover coverRelativeDegree m hExists
  calc
    (∑' E : {D : BaseDiv // exceptional D}, weight E.val) =
      ∑' p : (Σ μ : {μ : ℕ // μ ∈ smallResidueDegrees m},
        {E : {D : BaseDiv // exceptional D} //
          selectedLowResidueDegree exceptional recover
            coverRelativeDegree m hExists E = μ.val}),
        weight (e.symm p).val := by
        exact (e.symm.tsum_eq
          (fun E : {D : BaseDiv // exceptional D} => weight E.val)).symm
    _ = _ := by
      exact ENNReal.tsum_sigma
        (fun (μ : {μ : ℕ // μ ∈ smallResidueDegrees m})
          (E : {D : {P : BaseDiv // exceptional P} //
            selectedLowResidueDegree exceptional recover
              coverRelativeDegree m hExists D = μ.val}) => weight E.val.val)

end ArithCoh.Faltings.Calculus
