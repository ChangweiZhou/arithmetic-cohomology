module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskNodeQuotientOpenTest
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewingContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawCentralHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawFixedCoreOpenEmbedding
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# THE REPAIRED ORIGINAL FIVE-SOURCE TOTAL TOPOLOGY IS THE PHYSICAL RAW QUOTIENT TOPOLOGY

The actual full-disk original separating family is constructed
from two unchanged smooth projective compact complex curves,
their genuine t-dependent balanced cuts, and one REAL physical
`fullRawSewing : FullRawPoints -> ExtendedPoints` map.
The preceding sources prove that map jointly CONTINUOUS and
SURJECTIVE, including at t=0, and characterize its exact
equivalence kernel by the old physical reciprocal seam graph.

The target sewn family originally received a CORRECTED
FIVE-SOURCE final topology from:
  1. the old genuine noncentral CutGlued D* family;
  2. the two-FULL-original-curve primitive central marked Quot;
  3. the actual analytic local smoothing node Ω with t=zw;
  4. the positive old original compact curve full-disk fixed core;
  5. the negative old original compact curve full-disk fixed core.

It does NOT follow formally from a continuous surjection
that this target topology equals the final quotient topology
of the new physical `fullRawSewing`. In fact this is the
essential remaining comparison before invoking any closed-
equivalence quotient Hausdorffness theorem.

This file proves the REVERSE OPENNESS implication:
for ANY sewn subset V, if `fullRawSewing⁻¹(V)` is open in
the ACTUAL full raw topology, then V is open in the corrected
target topology. The FIVE source tests are independently
proved as follows:

1. On old D*, the old raw physical quotient is itself FINAL.
   Its preimage of the old inclusion-preimage of V is exactly
   the pullback of the full raw-open set along the previously
   proved continuous ORIGINAL noncentral raw inclusion.

2. At t=0, the old central `Quot.mk` is itself FINAL. Its
   preimage of the central inclusion-preimage of V is the
   pullback of the same full raw-open set along the continuous
   ORIGINAL disjoint-sum-of-full-curves raw inclusion.

3. On Ω, a global raw section cannot exist across the seam.
   Instead the preceding source proved the exact node open
   test by its TWO CLOSED half-node sectors and their
   genuine continuous original positive and negative raw
   sections, including the marked node.

4. On the full positive original fixed compact-curve product,
   the preimage is the pullback of the full raw-open set
   along its actual continuous raw exterior inclusion.

5. The independent negative compact-curve product obeys
   the analogous exact old physical restriction and continuity.

The genuine corrected five-source coinduced topology therefore
gives openness of V. Together with previously proved global
raw sewing continuity this yields
  IsOpen V ↔ IsOpen (fullRawSewing⁻¹(V)),
and the actual physical map is an `IsQuotientMap`, NOT just
an arbitrary continuous surjection onto a possibly different
analytic surface topology.

This is a SOURCE-LEVEL, UNCOMPILED bridge needed to deduce
Hausdorffness from the independently closed actual original
balanced physical seam relation over compact parameter sets.
No abstract quotient topology or T2 assumption is supplied.

SOURCE ONLY; no Lean/lake compilation, CI/Actions, axiom audit
or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance quotientFullPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance quotientFullMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance quotientFullRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance quotientFullOldRawTopology :
    TopologicalSpace P.TotalPreglued := P.totalRawTopology
local instance quotientFullOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance quotientFullCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology
local instance quotientFullExtendedTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- An arbitrary sewn subset whose REAL physical full raw
preimage is open also has open preimage in the PREVIOUS
actual old nonzero CutGlued quotient topology.

No free open mapping property of the old seam projection is
assumed; its original coinduced quotient topology is reused. -/
theorem OriginalFixedTwoCurvePlumbing.old_openPreimage_of_fullRawOpen
    (V : Set P.ExtendedPoints)
    (hRaw : IsOpen (P.fullRawSewing ⁻¹' V)) :
    IsOpen (P.oldIntoExtended ⁻¹' V) := by
  apply (isOpen_coinduced).mpr
  have hEq :
      P.totalSewingProjection ⁻¹'
        (P.oldIntoExtended ⁻¹' V) =
      P.oldRawIntoFullRaw ⁻¹'
        (P.fullRawSewing ⁻¹' V) := by
    ext x
    change P.oldIntoExtended (P.totalSewingProjection x) ∈ V ↔
      P.fullRawSewing (P.oldRawIntoFullRaw x) ∈ V
    rw [P.fullRawSewing_old]
    rfl
  rw [hEq]
  exact hRaw.preimage P.oldRawIntoFullRaw_isOpenEmbedding.continuous

/-- The same raw openness premise gives an OPEN central
old marked-node Quot preimage, by the TRUE continuous
disjoint-union ORIGINAL full compact-curve raw inclusion
and the pre-existing primitive central quotient topology. -/
theorem OriginalFixedTwoCurvePlumbing.central_openPreimage_of_fullRawOpen
    (V : Set P.ExtendedPoints)
    (hRaw : IsOpen (P.fullRawSewing ⁻¹' V)) :
    IsOpen (P.centralIntoExtended ⁻¹' V) := by
  apply (isOpen_coinduced).mpr
  have hC : Continuous
      (fun x : P.CentralPreglued =>
        (P.centralRawIntoFullRawZero x).val) :=
    continuous_subtype_val.comp
      P.centralRawIntoFullRawZero_continuous
  have hEq :
      (Quot.mk P.centralNodeRelation :
        P.CentralPreglued → P.CentralPoints) ⁻¹'
          (P.centralIntoExtended ⁻¹' V) =
      (fun x : P.CentralPreglued =>
        (P.centralRawIntoFullRawZero x).val) ⁻¹'
          (P.fullRawSewing ⁻¹' V) := by
    ext x
    change P.centralIntoExtended
      (Quot.mk P.centralNodeRelation x) ∈ V ↔
      P.fullRawSewing
        (P.centralRawIntoFullRawZero x).val ∈ V
    have h := P.fullRawSewing_centralFactor
      (P.centralRawIntoFullRawZero x)
    rw [h]
    have hInv :=
      P.centralRawIntoFullRawZero_left_inverse x
    rw [hInv]
  rw [hEq]
  exact hRaw.preimage hC

/-- Full old plus compact-curve CORE preimage openness follows
from the actual original full-disk RAW core inclusion,
not from an abstract or chosen relative proper map. -/
theorem OriginalFixedTwoCurvePlumbing.plusCore_openPreimage_of_fullRawOpen
    (V : Set P.ExtendedPoints)
    (hRaw : IsOpen (P.fullRawSewing ⁻¹' V)) :
    IsOpen (P.extendedPlusCoreIntoTotal ⁻¹' V) := by
  have hEq :
      P.extendedPlusCoreIntoTotal ⁻¹' V =
      P.fullPlusCoreIntoRaw ⁻¹'
        (P.fullRawSewing ⁻¹' V) := by
    ext x
    exact (P.fullRawSewing_plusCore x).symm ▸ Iff.rfl
  rw [hEq]
  exact hRaw.preimage P.fullPlusCoreIntoRaw_isOpenEmbedding.continuous

/-- The real original negative full-disk fixed-curve source
passes its separate quotient openness test for the SAME
physical raw sewing map. -/
theorem OriginalFixedTwoCurvePlumbing.minusCore_openPreimage_of_fullRawOpen
    (V : Set P.ExtendedPoints)
    (hRaw : IsOpen (P.fullRawSewing ⁻¹' V)) :
    IsOpen (P.extendedMinusCoreIntoTotal ⁻¹' V) := by
  have hEq :
      P.extendedMinusCoreIntoTotal ⁻¹' V =
      P.fullMinusCoreIntoRaw ⁻¹'
        (P.fullRawSewing ⁻¹' V) := by
    ext x
    exact (P.fullRawSewing_minusCore x).symm ▸ Iff.rfl
  rw [hEq]
  exact hRaw.preimage P.fullMinusCoreIntoRaw_isOpenEmbedding.continuous

/-- The missing REVERSE open-topology theorem:
if a sewn target subset has open preimage in the SINGLE
original physical full-disk RAW carrier, it is OPEN in
the SAME corrected five-source original complex family.

The genuinely difficult node case is the proved TWO CLOSED
sector raw-section test; the other four cases use actual
old/source primitive quotient or full-disk core inclusions. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_rawOpen_implies_targetOpen
    (V : Set P.ExtendedPoints)
    (hRaw : IsOpen (P.fullRawSewing ⁻¹' V)) :
    IsOpen V := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · exact P.old_openPreimage_of_fullRawOpen V hRaw
  · rw [isOpen_sum_iff]
    constructor
    · exact P.central_openPreimage_of_fullRawOpen V hRaw
    · rw [isOpen_sum_iff]
      constructor
      · exact P.node_openPreimage_of_rawOpen V hRaw
      · rw [isOpen_sum_iff]
        exact ⟨P.plusCore_openPreimage_of_fullRawOpen V hRaw,
          P.minusCore_openPreimage_of_fullRawOpen V hRaw⟩

/-- Exact equivalence of the actual original corrected
five-source sewn topology and the quotient-final topology
generated by the literal full physical RAW→SEWN map.

The forward direction is the previous UNCONDITIONAL source
continuity of the real original physical seam map. The
reverse direction checks ALL FIVE old projective-curve/node
original sources, without assuming Hausdorffness. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_isOpen_iff
    (V : Set P.ExtendedPoints) :
    IsOpen V ↔ IsOpen (P.fullRawSewing ⁻¹' V) :=
  ⟨fun h => h.preimage P.fullRawSewing_continuous,
    P.fullRawSewing_rawOpen_implies_targetOpen V⟩

/-- MAIN TOPOLOGY COMPARISON ENDPOINT: the physical ORIGINAL
continuous surjective full-disk moving-cut sewing map is an
ACTUAL QUOTIENT MAP onto the previously source-constructed
CORRECTED five-source original central family.

Only after this result may closed original raw equivalence
relations be used to derive T2/Hausdorff for that SAME target. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_isQuotientMap :
    IsQuotientMap P.fullRawSewing where
  surjective := P.fullRawSewing_surjective
  isCoinducing :=
    .of_isOpen_preimage_iff_isOpen
      (fun V => (P.fullRawSewing_isOpen_iff V).symm)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
