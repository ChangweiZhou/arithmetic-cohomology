import RequestProject.Faltings.RRVariation

/-!
# Faltings 1984: geometric orthogonal decomposition data

The Hodge index endpoint `hodge_index_nonpos_of_vertical_orthogonal_decomposition`
takes as hypotheses:
- `hSplit : total = horizontal + vertical`
- `hOrthogonal : I.pair horizontal vertical = 0`

These are not formal consequences of the bare `AdditiveIntersection` axioms
(biadditivity + symmetry). They require genuine arithmetic geometry: the
vertical subspace (divisors supported on fibres) and the `I`-orthogonal
projection onto it.

This module defines `OrthogonalDecompositionData`, the precise geometric input,
and proves it yields `hSplit` and `hOrthogonal` for every divisor. This refines
the gap from two opaque per-divisor hypotheses into one structured,
mathematically meaningful input: the existence of the orthogonal projection.

The actual production of this data from a regular arithmetic surface
(fibre components, Zariski's lemma giving the projection via the intersection
matrix) is the geometric obligation (Faltings 1984, §2–§4).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- Geometric data for the horizontal/vertical orthogonal decomposition.

For each divisor `total`, `verticalPart total` is its vertical projection
(the component supported on fibres), characterized by the orthogonality
property: the remainder `total - verticalPart total` is `I`-orthogonal to
`verticalPart total`.

In the geometry (Faltings 1984, §2): the vertical subspace is spanned by
fibre components; the projection is constructed via the component
intersection matrix (which has a one-dimensional radical spanned by the
full fibre, Zariski's lemma). The orthogonality is the defining property
of the projection.
-/
structure OrthogonalDecompositionData (I : AdditiveIntersection D) where
  verticalPart : D → D
  /-- The defining property of the orthogonal projection: the horizontal
  remainder is `I`-orthogonal to the vertical part. -/
  orth : ∀ total : D, I.pair (total - verticalPart total) (verticalPart total) = 0

namespace OrthogonalDecompositionData

variable {I : AdditiveIntersection D}
variable (Δ : OrthogonalDecompositionData I)

/-- The horizontal part: `total` minus its vertical projection. -/
def horizontalPart (total : D) : D := total - Δ.verticalPart total

/-- `hSplit`: every divisor is the sum of its horizontal and vertical parts.
This is definitional (`total = (total - v) + v`). -/
theorem split (total : D) :
    total = Δ.horizontalPart total + Δ.verticalPart total := by
  unfold horizontalPart
  abel

/-- `hOrthogonal`: the horizontal and vertical parts are `I`-orthogonal.
This is exactly the defining property of the projection data. -/
theorem orthogonal (total : D) :
    I.pair (Δ.horizontalPart total) (Δ.verticalPart total) = 0 :=
  Δ.orth total

/-- Combined: the decomposition data supplies both `hSplit` and `hOrthogonal`
for the Hodge index endpoint. -/
theorem decomposition (total : D) :
    total = Δ.horizontalPart total + Δ.verticalPart total ∧
    I.pair (Δ.horizontalPart total) (Δ.verticalPart total) = 0 :=
  ⟨Δ.split total, Δ.orthogonal total⟩

end OrthogonalDecompositionData

end ArithCoh.Faltings
