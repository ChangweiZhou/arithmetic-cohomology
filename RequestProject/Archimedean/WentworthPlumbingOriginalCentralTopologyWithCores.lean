module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreNodeCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldFamilyOpenEmbedding
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# REPAIR THE GLOBAL t=0 TOPOLOGY: GLUE THE TWO FULL ORIGINAL CURVE CORE FAMILIES

CRITICAL MATHEMATICAL CORRECTION TO THE PREVIOUS G1C-3E GAP REGISTER.

The earlier extendedTotalTopology was coinduced only from
  (old t≠0 sewn total) ⊔ (original t=0 central Quot) ⊔ (zw=t local Ω).
Those source spaces DO NOT describe t-varying neighborhoods of central
curve points OUTSIDE the node chart. In particular, they do not force
a fixed original curve point p outside the large marked node disk to
be approached by its old points (t,p) as t→0. A proof that the
full-disk fixed-core maps are continuous for that original topology
would therefore require an extra, genuinely unavailable gluing law.

This file REPAIRS THE DEFINITION OF THE TOPOLOGICAL MODEL, not by
declaring the unsupported continuity but by constructing an actual
five-piece final gluing topology from the SAME original objects:

  old ORIGINAL noncentral sewn total
  ⊔ ORIGINAL central full-curve marked-node Quot
  ⊔ ORIGINAL analytic node chart Ω with equation zw=t
  ⊔ (FULL complex disk × ORIGINAL unchanged plus fixed exterior)
  ⊔ (FULL complex disk × ORIGINAL unchanged minus fixed exterior).

Every map into ONE unchanged ExtendedPoints carrier was previously
constructed from real original smooth compact projective curves.
The new final topology tests openness against ALL FIVE actual source
spaces, so both full-disk core maps are JOINTLY CONTINUOUS by construction,
including at t=0 and away from the analytic node.

This fixes the missing t-variation rather than copying a false
family-continuity theorem. It does NOT automatically certify that the
node map and old family maps remain OPEN EMBEDDINGS in this NEW
(coarser) topology: the two additional overlap tests need new proofs.
Do not reuse old `centralLocalIntoExtended_isOpenEmbedding` with the
new topology without checking its two extra full-core preimages.

The original family parameter is continuous in the repaired topology:
on the five sources it equals respectively t, 0, zw, t, t.
The three-way ACTUAL point-set cover is unchanged, since the underlying
original compact curve quotient carriers and their true maps are unchanged.

SOURCE ONLY. No Lean/lake compilation, GitHub CI, kernel check or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance repairedPlusPointTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance repairedMinusPointTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance repairedOldFamilyTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance repairedCentralQuotTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The five ACTUAL original geometric pieces determining a genuine
unpunctured topology, including BOTH needed relative core products. -/
abbrev OriginalFixedTwoCurvePlumbing.ExtendedRawWithCores :=
  P.TotalPoints ⊕
    (P.CentralPoints ⊕
      (P.CentralNodeLocal ⊕
        (P.ExtendedPlusCore ⊕ P.ExtendedMinusCore)))

/-- The five-piece original coordinate gluing onto the SAME point
carrier, without creating a new abstract nodal curve or replacing
the former physical t-dependent sewing equivalence. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedCoreRawProjection :
    P.ExtendedRawWithCores → P.ExtendedPoints
  | .inl x => P.oldIntoExtended x
  | .inr (.inl c) => P.centralIntoExtended c
  | .inr (.inr (.inl zw)) => P.centralLocalIntoExtended zw
  | .inr (.inr (.inr (.inl x))) => P.extendedPlusCoreIntoTotal x
  | .inr (.inr (.inr (.inr x))) => P.extendedMinusCoreIntoTotal x

/-- The five components retain exactly their ORIGINAL product/Quot
topologies, before imposing the genuine cross-parameter gluing. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedRawWithCoresTopology :
    TopologicalSpace P.ExtendedRawWithCores := inferInstance

/-- CORRECTED candidate unpunctured topology: use a FINAL topology
simultaneously for the real old sewn family, real old central node,
actual open local zw=t complex domain, and BOTH uncut original
compact-curve open exterior products varying continuously through 0. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedTotalTopologyWithCores :
    TopologicalSpace P.ExtendedPoints :=
  TopologicalSpace.coinduced P.extendedCoreRawProjection
    P.extendedRawWithCoresTopology

/-- The original FIVE-piece raw map is surjective without requiring
the local analytic chart or either original exterior to cover all
points separately. The unchanged old+central components already do. -/
theorem OriginalFixedTwoCurvePlumbing.extendedCoreRawProjection_surjective :
    Function.Surjective P.extendedCoreRawProjection := by
  intro y
  cases y with
  | inl x => exact ⟨Sum.inl x,rfl⟩
  | inr c => exact ⟨Sum.inr (Sum.inl c),rfl⟩

/-- The whole original five-piece sewing projection is continuous
in the REPAIRED final topology by its literal construction. -/
theorem OriginalFixedTwoCurvePlumbing.extendedCoreRawProjection_continuous :
    letI : TopologicalSpace P.ExtendedRawWithCores :=
      P.extendedRawWithCoresTopology
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.extendedCoreRawProjection := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact continuous_coinduced_rng

/-- The exact OLD noncentral sewn original family remains a
CONTINUOUS input to the revised final gluing topology. Its
open-embedding status requires two added core-overlap tests. -/
theorem OriginalFixedTwoCurvePlumbing.oldIntoExtended_continuous_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.oldIntoExtended := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact P.extendedCoreRawProjection_continuous.comp continuous_inl

/-- The old full compact projective-curve marked-node quotient is
continuous as the ORIGINAL central subset, but need not be OPEN. -/
theorem OriginalFixedTwoCurvePlumbing.centralIntoExtended_continuous_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.centralIntoExtended := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact P.extendedCoreRawProjection_continuous.comp
    (continuous_inr.comp continuous_inl)

/-- The true ORIGINAL complex analytic node local model remains
CONTINUOUS into the repaired topology, including its two axes
and central origin; openness must still be checked separately. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_continuous_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact P.extendedCoreRawProjection_continuous.comp
    (continuous_inr.comp (continuous_inr.comp continuous_inl))

/-- FIRST REPAIRED mathematical endpoint: the genuine FULL-DISK
positive exterior of the SAME old projective compact curve is
now jointly continuous in the actual complex t parameter
INCLUDING t=0, as required for a nodal degeneration. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_continuous_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.extendedPlusCoreIntoTotal := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact P.extendedCoreRawProjection_continuous.comp
    (continuous_inr.comp
      (continuous_inr.comp
        (continuous_inr.comp continuous_inl)))

/-- Independently, the unchanged ORIGINAL negative projective
compact-curve exterior varies continuously across t=0
in the SAME actual repaired unpunctured family topology. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_continuous_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.extendedMinusCoreIntoTotal := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact P.extendedCoreRawProjection_continuous.comp
    (continuous_inr.comp
      (continuous_inr.comp
        (continuous_inr.comp continuous_inr)))

/-- The physical smoothing parameter is STILL continuous across
the real central marked node in the REPAIRED full-core gluing.
The additional old original core products enforce t-variation
rather than violating the original equation t=zw. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_continuous_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous P.extendedParameter := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hOld : Continuous P.parameterProjection :=
    P.parameterProjection_continuous
  have hCentral : Continuous
      (fun _ : P.CentralPoints => (0 : ℂ)) := continuous_const
  have hNode : Continuous P.centralNodeParameter :=
    P.centralNodeParameter_continuous
  have hPlus : Continuous
      (fun x : P.ExtendedPlusCore => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hMinus : Continuous
      (fun x : P.ExtendedMinusCore => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hRaw : Continuous
      (P.extendedParameter ∘ P.extendedCoreRawProjection) := by
    have hSum := hOld.sum_elim
      (hCentral.sum_elim
        (hNode.sum_elim (hPlus.sum_elim hMinus)))
    convert hSum using 1
    funext x
    rcases x with (x | c | zw | p | q)
    · rfl
    · rfl
    · exact P.centralLocalIntoExtended_parameter zw
    · exact P.extendedPlusCore_parameter p
    · exact P.extendedMinusCore_parameter q
  exact (continuous_coinduced_dom).mpr hRaw

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
