module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawNoncentralHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# THE CENTRAL ORIGINAL RAW STRATUM IS THE TWO FULL OLD CURVES, WITH CONTINUOUS SEWING

The one-piece full-disk raw family is a CLOSED subset of
D×(C_plus⊕C_minus) and each compact base inverse image
is source-proved compact, even for parameter sets meeting t=0.
Its old t!=0 raw stratum has a genuine original open
homeomorphism to the previously built moving-cut prequotient,
and the full physical sewing is continuous there.

The zero stratum must not be mistaken for a separate
isolated topological component. As a SUBSPACE of the same
closed raw family it consists of the two FULL ORIGINAL
compact projective curves with the marked points UN-CUT.

This file constructs an actual homeomorphism between:
  * the real original disjoint sum of BOTH FULL old curves;
  * the central-parameter zero subspace of the ONE raw family.

The forward map sends an original point p to (t=0,p) with
its true full raw membership; the inverse forgets only t
and returns the SAME original curve point.
Both directions are continuous as restrictions of the
unchanged fixed ambient complex curve coordinates.

On this central raw stratum the full physical sewing map
is EXACTLY
  old-original-full-curve-sum
     -- old primitive central marked-node Quot -->
  P.CentralPoints
     -- actual corrected central inclusion -->
  P.ExtendedPoints.
The primitive central Quot map is continuous by its
source-defined final topology, and central inclusion is
continuous in the CORRECTED five-source family topology.
Therefore full physical sewing restricted to the genuine
raw t=0 subspace is continuous.

**Important obstruction:** the central zero raw stratum is
CLOSED, not OPEN, while the nonzero stratum is OPEN but not
CLOSED. Continuity on them separately does NOT establish
joint continuity at zero. The remaining mathematical gap is
uniform continuity of the shrinking physical reciprocal
neck attachment as nonzero seam coordinates tend to zero.

SOURCE ONLY: no Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance rawZeroPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance rawZeroMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance rawZeroFullTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance rawZeroCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The true original zero-parameter raw stratum INSIDE the
same full-disk moving-cut raw family, with the inherited
joint old projective curve topology, not an isolated copy. -/
abbrev OriginalFixedTwoCurvePlumbing.FullRawZero :=
  {x : P.FullRawPoints // P.fullRawParameter x = 0}

/-- Every point in the old disjoint union of the TWO ORIGINAL
FULL compact curves gives an actual zero-parameter raw point
without any positive-radius chart deletion. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralRawIntoFullRawZero
    (x : P.CentralPreglued) : P.FullRawZero :=
  match x with
  | .inl p => ⟨P.centralPlusIntoFullRaw p,rfl⟩
  | .inr q => ⟨P.centralMinusIntoFullRaw q,rfl⟩

/-- The reverse of the actual central raw inclusion merely
forgets the complex parameter t=0 and the cut proof,
retaining the literal same original compact curve point. -/
def OriginalFixedTwoCurvePlumbing.fullRawZeroToCentralRaw
    (x : P.FullRawZero) : P.CentralPreglued :=
  x.val.val.2

theorem OriginalFixedTwoCurvePlumbing.centralRawIntoFullRawZero_left_inverse
    (x : P.CentralPreglued) :
    P.fullRawZeroToCentralRaw (P.centralRawIntoFullRawZero x) = x := by
  cases x <;> rfl

theorem OriginalFixedTwoCurvePlumbing.centralRawIntoFullRawZero_right_inverse
    (x : P.FullRawZero) :
    P.centralRawIntoFullRawZero (P.fullRawZeroToCentralRaw x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact x.property
  · rfl

/-- Inclusion of the ORIGINAL central full-curve raw
points into the zero stratum of the global raw family
is jointly continuous in the true induced topology. -/
theorem OriginalFixedTwoCurvePlumbing.centralRawIntoFullRawZero_continuous :
    Continuous P.centralRawIntoFullRawZero := by
  apply continuous_subtype_mk
  apply continuous_subtype_mk
  exact continuous_const.prodMk continuous_id

/-- Its inverse is continuous, using the second coordinate
of the SAME fixed original compact curve sum product. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawZeroToCentralRaw_continuous :
    Continuous P.fullRawZeroToCentralRaw :=
  continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- Thus the central raw stratum is homeomorphic to
the actual two unchanged original full projective curves,
with the inherited complex point topology. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralRawZeroHomeomorph :
    P.CentralPreglued ≃ₜ P.FullRawZero where
  toEquiv := {
    toFun := P.centralRawIntoFullRawZero
    invFun := P.fullRawZeroToCentralRaw
    left_inv := P.centralRawIntoFullRawZero_left_inverse
    right_inv := P.centralRawIntoFullRawZero_right_inverse
  }
  continuous_toFun := P.centralRawIntoFullRawZero_continuous
  continuous_invFun := P.fullRawZeroToCentralRaw_continuous

/-- The literal ORIGINAL primitive marked-node quotient map
from the old FULL positive and negative complex-fibre points
is continuous in its PREVIOUSLY established final central topology. -/
theorem OriginalFixedTwoCurvePlumbing.centralPrimitiveQuot_continuous :
    Continuous (Quot.mk P.centralNodeRelation :
      P.CentralPreglued → P.CentralPoints) := by
  exact continuous_coinduced_rng

/-- The new global physical full raw sewing restricted to the
ACTUAL central zero raw stratum is EXACTLY the old original
two-full-curve primitive marked-node quotient included
in the corrected extended family. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_centralFactor
    (x : P.FullRawZero) :
    P.fullRawSewing x.val =
      P.centralIntoExtended
        (Quot.mk P.centralNodeRelation
          (P.fullRawZeroToCentralRaw x)) := by
  have hEq :=
    P.centralRawIntoFullRawZero_right_inverse x
  rw [← hEq]
  cases h : P.fullRawZeroToCentralRaw x with
  | inl p =>
    exact P.fullRawSewing_centralPlus p
  | inr q =>
    exact P.fullRawSewing_centralMinus q

/-- SOURCE-LEVEL continuity of ORIGINAL physical sewing
on the ENTIRE central raw stratum. It is the continuous
composite of the SAME original full compact curve sum,
its actual primitive marked-node quotient map, and the
true corrected central inclusion.

This deliberately does NOT assert continuity along the
nonzero-parameter points approaching this closed zero stratum. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_central_continuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous (P.fullRawSewing ∘
      (Subtype.val : P.FullRawZero → P.FullRawPoints)) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hComp : Continuous
      (P.centralIntoExtended ∘
        (Quot.mk P.centralNodeRelation :
          P.CentralPreglued → P.CentralPoints) ∘
        P.fullRawZeroToCentralRaw) :=
    P.centralIntoExtended_continuous_repaired.comp
      (P.centralPrimitiveQuot_continuous.comp
        P.fullRawZeroToCentralRaw_continuous)
  have hEq :
      (P.fullRawSewing ∘
        (Subtype.val : P.FullRawZero → P.FullRawPoints)) =
      (P.centralIntoExtended ∘
        (Quot.mk P.centralNodeRelation :
          P.CentralPreglued → P.CentralPoints) ∘
        P.fullRawZeroToCentralRaw) := by
    funext x
    exact P.fullRawSewing_centralFactor x
  rw [hEq]
  exact hComp

/-- The central original raw subspace is CLOSED inside
the genuine full raw family, since it is the inverse
image of a closed complex singleton under the actual
continuous physical parameter. It need not be OPEN. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawZero_isClosed :
    IsClosed {x : P.FullRawPoints | P.fullRawParameter x = 0} := by
  change IsClosed (P.fullRawParameter ⁻¹' ({0} : Set ℂ))
  exact isClosed_singleton.preimage P.fullRawParameter_continuous

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
