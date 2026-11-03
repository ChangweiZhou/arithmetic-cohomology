module

public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasNormNaturality
public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges

/-!
# Original omega cross-cover comparison FACTORS through a true common refinement

The two previous modules produced, from two entirely independent finite
affine omega atlases a,b of the same original arithmetic curve C,
a finite affine common refinement carrying the actual restricted frame
families and an original B-linear omega-multiplication square on it.

Here we connect that calculation BACK to the ORIGINAL a and b chart
presentations, using the previously constructed, genuine
`originalOmegaAtlasSheafChange` on the same original finite Cartier
divisor E.

Let m be the mixed common refinement (its A frames are restrictions
of a and its B frames are restrictions of b), and m' the SAME cover
with those two original frame systems swapped.

The canonical actual sheaf comparison a -> b is the composite

 chart(a) -> chart(m) -> chart(m') -> chart(b),

for BOTH omega|E and omega²|E. The proof uses only the already proven
three-atlas coherence of the ORIGINAL sheaf maps, not an assumed
determinant or norm-line comparison. In particular the middle arrow
is exactly the same-cover original frame change for which the
multiplicative norm square was constructed.

All four chart-section determinant data models carry the same
underlying ORIGINAL nonacyclic S6 Q1 / Q2 integral lattices.
This latter fact alone is not an equality of local exterior-norm
maps; the remaining frontier is the normalized tensor/multiplication
naturality of the outer refinement arrows followed by determinant
descent over O_K.

No Mumford-13, metric isometry, or local-order formula is asserted.
SOURCE CANDIDATE; NO compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
    [C.X.IsSeparated]

private noncomputable abbrev mixed := twoAtlasMixedFrames C a b
private noncomputable abbrev reverseMixed :=
  swapOriginalOmegaFrames C (mixed C a b)

/-- Original omega|E chart comparison from the first arbitrary atlas
to the common refinement carrying that very atlas's actual frames. -/
noncomputable def originalOmegaRefineFromLeft :=
  originalOmegaAtlasSheafChange C E a (mixed C a b)

/-- Original omega|E chart comparison from the common refinement
carrying the second atlas's actual frames to that second atlas. -/
noncomputable def originalOmegaRefineToRight :=
  originalOmegaAtlasSheafChange C E (reverseMixed C a b) b

/-- The MIDDLE refinement arrow is the actual original same-cover
omega frame exchange, not a freely chosen chart map. -/
noncomputable def originalOmegaRefineMiddle :=
  originalOmegaAtlasSheafChange C E (mixed C a b)
    (reverseMixed C a b)

/-- The ORIGINAL omega²|E charts on the two separate atlases are
compared through the SAME actual mixed-refinement objects. -/
noncomputable def originalOmegaSquaredRefineFromLeft :=
  originalOmegaSquaredAtlasSheafChange C E a (mixed C a b)

noncomputable def originalOmegaSquaredRefineMiddle :=
  originalOmegaSquaredAtlasSheafChange C E (mixed C a b)
    (reverseMixed C a b)

noncomputable def originalOmegaSquaredRefineToRight :=
  originalOmegaSquaredAtlasSheafChange C E (reverseMixed C a b) b

/-- The true original omega chart comparison across arbitrary covers
FACTORS as three genuine geometric sheaf isomorphisms, with the
already proved same-cover multiplication change in the middle. -/
theorem originalOmegaAtlasChange_factorsThroughCommonRefinement :
    (originalOmegaRefineFromLeft C E a b ≪≫
        originalOmegaRefineMiddle C E a b) ≪≫
      originalOmegaRefineToRight C E a b =
    originalOmegaAtlasSheafChange C E a b := by
  change
    (originalOmegaAtlasSheafChange C E a (mixed C a b) ≪≫
      originalOmegaAtlasSheafChange C E (mixed C a b)
        (reverseMixed C a b)) ≪≫
      originalOmegaAtlasSheafChange C E (reverseMixed C a b) b =
    originalOmegaAtlasSheafChange C E a b
  rw [originalOmegaAtlasSheafChange_trans C E a
    (mixed C a b) (reverseMixed C a b)]
  exact originalOmegaAtlasSheafChange_trans C E a
    (reverseMixed C a b) b

/-- The same explicit THREE-ARROW factorization of the original
omega² chart change. The squared factor is the SAME geometric
tensor-square as in the actual S6 multiplication square. -/
theorem originalOmegaSquaredAtlasChange_factorsThroughCommonRefinement :
    (originalOmegaSquaredRefineFromLeft C E a b ≪≫
        originalOmegaSquaredRefineMiddle C E a b) ≪≫
      originalOmegaSquaredRefineToRight C E a b =
    originalOmegaSquaredAtlasSheafChange C E a b := by
  change
    (originalOmegaSquaredAtlasSheafChange C E a (mixed C a b) ≪≫
      originalOmegaSquaredAtlasSheafChange C E (mixed C a b)
        (reverseMixed C a b)) ≪≫
      originalOmegaSquaredAtlasSheafChange C E
        (reverseMixed C a b) b =
    originalOmegaSquaredAtlasSheafChange C E a b
  rw [originalOmegaSquaredAtlasSheafChange_trans C E a
    (mixed C a b) (reverseMixed C a b)]
  exact originalOmegaSquaredAtlasSheafChange_trans C E a
    (reverseMixed C a b) b

/-- The first arbitrary atlas and its common-refinement presentation
encode exactly the SAME original S6 finite-place Q1 integral lattice.
The analogous comparison to the second arbitrary atlas is retained. -/
theorem originalOmegaRefinement_preserves_S6_Q1 :
    (originalOmegaQuotientChartData C E a).lattice =
        (originalOmegaQuotientChartData C E (mixed C a b)).lattice ∧
    (originalOmegaQuotientChartData C E
      (reverseMixed C a b)).lattice =
        (originalOmegaQuotientChartData C E b).lattice := by
  constructor <;> simp only [originalOmegaQuotientChartData_lattice]

/-- The SAME statement for the second original nonacyclic S6
finite-divisor quotient Q2, without replacing it by a Picard class. -/
theorem originalOmegaRefinement_preserves_S6_Q2 :
    (originalOmegaSquaredQuotientChartData C E a).lattice =
        (originalOmegaSquaredQuotientChartData C E (mixed C a b)).lattice ∧
    (originalOmegaSquaredQuotientChartData C E
      (reverseMixed C a b)).lattice =
        (originalOmegaSquaredQuotientChartData C E b).lattice := by
  constructor <;> simp only [originalOmegaSquaredQuotientChartData_lattice]

end ArithCoh.Mumford.OriginalS6Divisor
