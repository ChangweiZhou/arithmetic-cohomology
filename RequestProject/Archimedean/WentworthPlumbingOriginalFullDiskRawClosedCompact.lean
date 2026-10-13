module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralCompactClosedFibreRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalMovingCutClosed
public import RequestProject.Archimedean.WentworthPlumbingOriginalPuncturedFamilyProper
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# ONE CLOSED ORIGINAL RAW FAMILY OF MOVING CURVE CUTS OVER THE FULL t DISK

The noncentral original separating family already has a real
CLOSED family of moving cuts in the fixed product
  D* × (C_plus(ℂ) ⊕ C_minus(ℂ)).
Properness across t=0 needs ONE RAW original compact source
also containing the full ORIGINAL central curves at t=0.
A disjoint sum of individual compact fibres is insufficient.

Use the SAME two actual smooth projective complex-fibre
curves P.plus.C and P.minus.C, and the FULL unpunctured
complex base D={|t|<exp(2a0)} from the corrected extension.

At EVERY t, including t=0, delete exactly the old marked
chart points satisfying
  |oldMarkedChart(p)| < balancedRadius(t)=sqrt(|t|).
Both deleted subsets are OPEN in the FIXED product topology,
because the original marked charts are continuous on their
own true open sources and sqrt(norm t) is continuous AT ZERO.

Their complement is therefore CLOSED. At t=0 the physical
balanced radius is 0, so NO original marked curve point is
deleted: the raw central fibre is the FULL disjoint sum of the
two ORIGINAL compact projective complex curves. At t!=0 the
retained condition is precisely the SAME earlier cutSet of
the physical original moving-cap construction.

Define the actual full raw carrier as a SUBTYPE of the CLOSED
allowed set, with its true induced fixed-product topology.
Its original parameter is literally the first coordinate.

For EVERY COMPACT K in the FULL base disk D, including compact
sets accumulating at t=0, the raw parameter inverse image
is compact: it is the preimage of the compact fixed product
K × (C_plus ⊕ C_minus) under the CLOSED EMBEDDING of the
allowed original raw family.

This is a genuine nontrivial global-compactness producer.
It does NOT prove properness of the SEWN total family until
a parameter-preserving surjective, JOINTLY CONTINUOUS map
from this compact raw carrier to the actual repaired
five-piece extended total family has been constructed.
Continuity at shrinking physical seams is the next gap.

SOURCE ONLY: no Lean/lake compilation, CI, Actions, axiom audit,
new branch, or conditional abstract properness assumption.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullRawPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullRawMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- ONE unchanged fixed pair of original compact complex-curve
points at every FULL complex parameter including zero. -/
abbrev OriginalFixedTwoCurvePlumbing.FullRawAmbient :=
  P.FullParameter ×
    (ComplexRationalPoint P.plus.C σ ⊕
      ComplexRationalPoint P.minus.C σ)

/-- The actual old positive marked-chart moving deleted disk
as a subset of the FULL parameter product (not a copied cap). -/
def OriginalFixedTwoCurvePlumbing.fullPlusDeleted :
    Set (P.FullParameter × ComplexRationalPoint P.plus.C σ) :=
  {x | x.2 ∈ P.plus.originalChart.source ∧
    ‖P.plus.originalChart x.2‖ < balancedRadius x.1.val}

/-- The exact old negative marked moving disk, with its own
original chart but the SAME complex full-disk parameter. -/
def OriginalFixedTwoCurvePlumbing.fullMinusDeleted :
    Set (P.FullParameter × ComplexRationalPoint P.minus.C σ) :=
  {x | x.2 ∈ P.minus.originalChart.source ∧
    ‖P.minus.originalChart x.2‖ < balancedRadius x.1.val}

/-- Actual original full ambient positive curve summand map,
retaining the exact original complex smoothing parameter. -/
def OriginalFixedTwoCurvePlumbing.fullAmbientPlus :
    P.FullParameter × ComplexRationalPoint P.plus.C σ →
      P.FullRawAmbient :=
  fun x => (x.1,Sum.inl x.2)

def OriginalFixedTwoCurvePlumbing.fullAmbientMinus :
    P.FullParameter × ComplexRationalPoint P.minus.C σ →
      P.FullRawAmbient :=
  fun x => (x.1,Sum.inr x.2)

/-- BOTH unchanged original compact curve summand inclusions
are OPEN embeddings into the one fixed full-parameter ambient. -/
theorem OriginalFixedTwoCurvePlumbing.fullAmbientPlus_isOpenEmbedding :
    IsOpenEmbedding P.fullAmbientPlus := by
  exact Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inl

theorem OriginalFixedTwoCurvePlumbing.fullAmbientMinus_isOpenEmbedding :
    IsOpenEmbedding P.fullAmbientMinus := by
  exact Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr

/-- The positive deleted original moving disk remains open when
t=0 is included: the balanced radius sqrt(norm t) is continuous. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusDeleted_isOpen :
    IsOpen P.fullPlusDeleted := by
  exact movingDeleted_isOpen P.plus.originalChart
    P.FullParameter Subtype.val continuous_subtype_val

theorem OriginalFixedTwoCurvePlumbing.fullMinusDeleted_isOpen :
    IsOpen P.fullMinusDeleted := by
  exact movingDeleted_isOpen P.minus.originalChart
    P.FullParameter Subtype.val continuous_subtype_val

/-- The actual FULL-DISK deleted original moving cut disks,
in ONE fixed complex parameter × two old curve points ambient. -/
def OriginalFixedTwoCurvePlumbing.fullDeletedFixed :
    Set P.FullRawAmbient :=
  (P.fullAmbientPlus '' P.fullPlusDeleted) ∪
    (P.fullAmbientMinus '' P.fullMinusDeleted)

theorem OriginalFixedTwoCurvePlumbing.fullDeletedFixed_isOpen :
    IsOpen P.fullDeletedFixed :=
  (P.fullAmbientPlus_isOpenEmbedding.isOpenMap _
    P.fullPlusDeleted_isOpen).union
    (P.fullAmbientMinus_isOpenEmbedding.isOpenMap _
      P.fullMinusDeleted_isOpen)

/-- The original physical moving cuts kept at EVERY complex
parameter, including TWO entire old projective curves at t=0. -/
def OriginalFixedTwoCurvePlumbing.fullAllowedFixed :
    Set P.FullRawAmbient :=
  P.fullDeletedFixedᶜ

theorem OriginalFixedTwoCurvePlumbing.fullAllowedFixed_isClosed :
    IsClosed P.fullAllowedFixed :=
  P.fullDeletedFixed_isOpen.isClosed_compl

/-- The new original FULL raw family is literally a CLOSED
subset of ONE full complex disk × BOTH fixed old compact curves. -/
abbrev OriginalFixedTwoCurvePlumbing.FullRawPoints :=
  {x : P.FullRawAmbient // x ∈ P.fullAllowedFixed}

/-- The only raw source topology is the INDUCED one from the
unchanged original compact projective-curve product. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullRawTopology :
    TopologicalSpace P.FullRawPoints := inferInstance

/-- The raw original FULL-DISK family is CLOSED EMBEDDED in
the fixed base × original compact-curve sum product. -/
theorem OriginalFixedTwoCurvePlumbing.fullRaw_isClosedEmbedding :
    letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
    IsClosedEmbedding
      (Subtype.val : P.FullRawPoints → P.FullRawAmbient) := by
  letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
  exact P.fullAllowedFixed_isClosed.isClosedEmbedding_subtypeVal

/-- The physical original full raw source parameter is
LITERALLY t, including on its two original central curves. -/
def OriginalFixedTwoCurvePlumbing.fullRawParameter
    (x : P.FullRawPoints) : ℂ :=
  x.val.1.val

theorem OriginalFixedTwoCurvePlumbing.fullRawParameter_continuous :
    Continuous P.fullRawParameter :=
  continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val)

/-- A fixed compact parameter set K in the FULL complex disk
times the two ORIGINAL compact complex curves is compact. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawAmbient_compact_over
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact {x : P.FullRawAmbient | x.1 ∈ D} := by
  letI : CompactSpace
      (ComplexRationalPoint P.plus.C σ ⊕
       ComplexRationalPoint P.minus.C σ) :=
    P.originalFixedCurveSum_compact
  have hProd :
      IsCompact (D ×ˢ
        (Set.univ :
          Set (ComplexRationalPoint P.plus.C σ ⊕
               ComplexRationalPoint P.minus.C σ))) :=
    hD.prod isCompact_univ
  simpa only [Set.prod, Set.mem_setOf_eq, Set.mem_univ,
    and_true] using hProd

/-- FIRST SOURCE-CANDIDATE GLOBAL PROPERNESS INPUT:
for ANY compact subset of the FULL ORIGINAL complex
parameter disk, INCLUDING K CONTAINING ZERO, the whole
ORIGINAL moving-cut RAW family over K is compact.

The proof uses one CLOSED moving family, not only compact
individual fibres or the previously proved D* properness. -/
theorem OriginalFixedTwoCurvePlumbing.fullRaw_compact_over
    (D : Set P.FullParameter) (hD : IsCompact D) :
    letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
    IsCompact {x : P.FullRawPoints | x.val.1 ∈ D} := by
  letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
  have hAmbient : IsCompact
      {x : P.FullRawAmbient | x.1 ∈ D} :=
    P.fullRawAmbient_compact_over D hD
  have hPre :=
    P.fullRaw_isClosedEmbedding.isCompact_preimage hAmbient
  convert hPre using 1
  ext x
  exact Iff.rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
