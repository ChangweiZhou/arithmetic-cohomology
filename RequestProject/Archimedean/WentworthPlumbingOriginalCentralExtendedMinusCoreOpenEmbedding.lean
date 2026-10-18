module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedMinusCoreNodeAndQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreNoCollapse
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# SECOND TRUE ORIGINAL FULL-DISK CORE OPEN EMBEDDING IN THE CORRECTED FAMILY

The ORIGINAL negative compact projective complex curve has a
different marked coordinate and uses the true t/w reciprocal
on its real physical noncentral sewn neck. The previous
new modules established its OWN source-wide core/node
same-point law and exact overlap iff |w|>R0, including
the independently original central negative Quot component.

For any OPEN subset U of the genuine original full-disk
NEGATIVE compact-curve fixed exterior, all FIVE geometric
tests for openness of its image in the CORRECTED unpunctured
Wentworth family topology are now available:

  old noncentral family: actual original negative fixed
     sewn core open image under the old real D*→D restriction;
  old central two-curve marked Quot: actual old negative
     marked-center-avoiding original curve exterior open slice;
  REAL Ω node: actual open negative overlap |w|>R0, where
     (z,w) ↦ (zw,oldMinusMarkedChart.symm w) is continuous;
  full positive original core: EMPTY, by the previously
     proved actual cross-component ORIGINAL fixed exterior
     disjointness through ALL parameters;
  full negative original core: U itself, by independently
     proved REAL no-collapse injection.

Thus no abstract symmetry equivalence of the two old original
projective curves is assumed: the actual negative physical
marked chart and t/w reciprocity have been checked separately.

The repaired five-piece coinduced topology gives an OPEN IMAGE
for every old negative full-disk core open subset. Together
with the already separately proved CONTINUITY and INJECTIVITY
of that same literal original core map in the corrected
topology, this yields its genuine source-level
`IsOpenEmbedding` through t=0.

Together with the positive result, BOTH original unchanged
full-disk core products and the local analytic node Ω now have
explicitly controlled overlaps. The latter's old
`IsOpenEmbedding` was proved only in the PRIOR defective
three-source topology and MUST STILL BE RECHECKED in this
corrected topology, against BOTH new original core inputs.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance plusNegativeFullCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance minusNegativeFullCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance originalNegativeNonzeroTotalTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance originalNegativeCentralTotalTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The original negative full-disk compact-curve core
map has exact inverse image U under its OWN source map
for arbitrary U, because the TRUE original parameter
and old curve point were proved noncollapsing even at t=0. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_ownPreimage
    (U : Set P.ExtendedMinusCore) :
    P.extendedMinusCoreIntoTotal ⁻¹'
        (P.extendedMinusCoreIntoTotal '' U) = U := by
  ext x
  constructor
  · rintro ⟨y,hy,hValue⟩
    have hYX : y = x :=
      P.extendedMinusCoreIntoTotal_injective hValue
    simpa only [hYX] using hy
  · intro hU
    exact ⟨x,hU,rfl⟩

/-- The ORIGINAL positive full-disk projective curve
fixed exterior can NEVER lie in an arbitrary negative
full-disk core image, since the true original plus
and minus exterior images are disjoint at t=0 and t!=0. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_oppositePreimage
    (U : Set P.ExtendedMinusCore) :
    {x : P.ExtendedPlusCore |
      P.extendedPlusCoreIntoTotal x ∈
        P.extendedMinusCoreIntoTotal '' U} = ∅ := by
  ext x
  constructor
  · rintro ⟨y,hy,hValue⟩
    exact False.elim
      ((Set.disjoint_left.mp P.extendedFullCores_disjoint)
        ⟨x,rfl⟩ ⟨y,hValue⟩)
  · intro h
    exact (Set.not_mem_empty x h).elim

/-- For EVERY open U⊂D×oldNegativeFixedExterior, its
ACTUAL original sewn total-family image is open in the
CORRECTED five-source unpunctured family topology:
old nonzero, old central, node Ω, plus core, minus core
are ALL checked on their TRUE original geometric points. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_openImage_repaired
    (U : Set P.ExtendedMinusCore) (hU : IsOpen U) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpen (P.extendedMinusCoreIntoTotal '' U) := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {y : P.TotalPoints |
      Sum.inl y ∈ P.extendedMinusCoreIntoTotal '' U}
    exact P.extendedMinusCore_oldPreimage_isOpen U hU
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen {c : P.CentralPoints |
        Sum.inr c ∈ P.extendedMinusCoreIntoTotal '' U}
      exact P.extendedMinusCore_centralPreimage_isOpen U hU
    · rw [isOpen_sum_iff]
      constructor
      · change IsOpen {zw : P.CentralNodeLocal |
          P.centralLocalIntoExtended zw ∈
            P.extendedMinusCoreIntoTotal '' U}
        exact P.extendedMinusCore_nodePreimage_isOpen U hU
      · rw [isOpen_sum_iff]
        constructor
        · change IsOpen {x : P.ExtendedPlusCore |
            P.extendedPlusCoreIntoTotal x ∈
              P.extendedMinusCoreIntoTotal '' U}
          rw [P.extendedMinusCore_oppositePreimage]
          exact isOpen_empty
        · change IsOpen
            (P.extendedMinusCoreIntoTotal ⁻¹'
              (P.extendedMinusCoreIntoTotal '' U))
          rw [P.extendedMinusCore_ownPreimage]
          exact hU

/-- SECOND ORIGINAL full-disk core open embedding:
the UNCHANGED original negative projective compact-curve
fixed exterior is topologically embedded OPENLY through
the same central t=0 marked Quot, in the SAME repaired
five-piece final topology as the positive curve. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_isOpenEmbedding_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpenEmbedding P.extendedMinusCoreIntoTotal := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.extendedMinusCore_continuous_repaired
    P.extendedMinusCoreIntoTotal_injective
    (by
      intro U hU
      exact P.extendedMinusCore_openImage_repaired U hU)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
