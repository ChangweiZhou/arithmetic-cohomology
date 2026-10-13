module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedPlusCoreNodeAndQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreNoCollapse
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# FIRST TRUE ORIGINAL FULL-DISK CORE OPEN EMBEDDING IN THE REPAIRED NODE FAMILY

The two actual full-disk compact original projective-curve fixed
exteriors map into ONE original real sewn extended family, with
the same t and same original physical points. The previous
three-piece central topology could not encode t-variation away
from the node, so the corrected topology is coinduced from
FIVE original geometric sources, including BOTH full-disk cores.

Separate original-geometry lemmas now give, for ANY OPEN subset
U of the genuine full-disk PLUS fixed compact-curve exterior,
the following FIVE exact source tests:

  old noncentral family: OPEN from the old original plus-core
     open embedding and true D*→D restriction;
  old central Quot: OPEN since fixed original positive exterior
     points avoid the unique old marked-node cross-identification;
  analytic Ω: OPEN from the source-wide iff of original PLUS
     core/node overlap and continuous (z,w)↦(zw,oldPlusChart.symm z)
     on the true |z|>R0 open annular domain;
  full positive core itself: U, by independently proved real
     injectivity of the original extended plus-core map;
  full negative core: EMPTY, because two opposite ORIGINAL
     fixed exteriors NEVER become equal away from the node
     and neither contains the original marked-node centers.

The last test is proved here from original projective-curve
physical noncollapse on D* and the true original central
marked Quot cross-point equivalence at zero.

Applying the corrected FIVE-source coinduced openness
criterion now proves the original full-disk positive core
image of EVERY open U is OPEN. Together with the
separately proved continuity in that SAME corrected topology
and geometrically proved no-collapse injection, this yields
the FIRST REAL `IsOpenEmbedding` of an original fixed
projective compact-curve exterior through t=0.

The negative full-core open embedding remains its own
symmetric-looking but independently original-geometry
proof obligation. The old source-level complex atlas
and analytic structure sheaf are not inferred yet.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance plusFullCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance minusFullCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance originalNonzeroTotalTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance originalCentralTotalTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The positive and negative UNCHANGED full-disk original
fixed compact-curve exteriors are disjoint in the
ACTUAL extended sewn point carrier, at every t including
the original marked-quotient central fibre. This is
independent of the topology selected on that carrier. -/
theorem OriginalFixedTwoCurvePlumbing.extendedFullCores_disjoint :
    Disjoint (Set.range P.extendedPlusCoreIntoTotal)
      (Set.range P.extendedMinusCoreIntoTotal) := by
  apply Set.disjoint_left.mpr
  intro y ⟨x,hx⟩ ⟨v,hv⟩
  have hSame :
      P.extendedPlusCoreIntoTotal x =
        P.extendedMinusCoreIntoTotal v :=
    hx.trans hv.symm
  have hTx : x.1.val = v.1.val := by
    calc
      x.1.val =
          P.extendedParameter (P.extendedPlusCoreIntoTotal x) :=
        (P.extendedPlusCore_parameter x).symm
      _ = P.extendedParameter (P.extendedMinusCoreIntoTotal v) :=
        congrArg P.extendedParameter hSame
      _ = v.1.val := P.extendedMinusCore_parameter v
  have hSameBase : x.1 = v.1 := Subtype.ext hTx
  obtain ⟨t,p⟩ := x
  obtain ⟨s,q⟩ := v
  cases hSameBase
  by_cases ht : t.val ≠ 0
  · let oldt : P.Parameter := ⟨t.val,ht,t.property⟩
    have hp : P.extendedPlusCoreIntoTotal (t,p) =
        Sum.inl (P.fixedPlusCoreIntoTotal (oldt,p)) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_pos ht]
      rfl
    have hq : P.extendedMinusCoreIntoTotal (t,q) =
        Sum.inl (P.fixedMinusCoreIntoTotal (oldt,q)) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_pos ht]
      rfl
    rw [hp,hq] at hSame
    have hOld : P.fixedPlusCoreIntoTotal (oldt,p) =
        P.fixedMinusCoreIntoTotal (oldt,q) :=
      Sum.inl.inj hSame
    exact (Set.disjoint_left.mp P.fixedPlusMinusCore_disjoint)
      ⟨(oldt,p),rfl⟩ ⟨(oldt,q),hOld.symm⟩
  · have hplus : P.extendedPlusCoreIntoTotal (t,p) =
        Sum.inr (P.centralPlus p.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_neg ht]
    have hminus : P.extendedMinusCoreIntoTotal (t,q) =
        Sum.inr (P.centralMinus q.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_neg ht]
    rw [hplus,hminus] at hSame
    exact P.centralPlus_fixedExterior_not_minus
      p.val p.property q.val (Sum.inr.inj hSame)

/-- The actual preimage of the arbitrary positive full-disk
original exterior image U along its OWN positive
full-core source map is exactly U, by the REAL original
cross-t injectivity and original old central noncollapse. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_ownPreimage
    (U : Set P.ExtendedPlusCore) :
    P.extendedPlusCoreIntoTotal ⁻¹'
        (P.extendedPlusCoreIntoTotal '' U) = U := by
  ext x
  constructor
  · rintro ⟨y,hy,hVal⟩
    have hYX :
        y = x := P.extendedPlusCoreIntoTotal_injective hVal
    simpa only [hYX] using hy
  · intro hU
    exact ⟨x,hU,rfl⟩

/-- The source of the NEGATIVE original full-disk core
never lies in the image of an arbitrary POSITIVE full
core subset, since opposite real original exterior
regions have no seam identification. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_oppositePreimage
    (U : Set P.ExtendedPlusCore) :
    {x : P.ExtendedMinusCore |
      P.extendedMinusCoreIntoTotal x ∈
        P.extendedPlusCoreIntoTotal '' U} = ∅ := by
  ext x
  constructor
  · rintro ⟨y,hy,hValue⟩
    exact False.elim
      ((Set.disjoint_left.mp P.extendedFullCores_disjoint)
        ⟨y,rfl⟩ ⟨x,hValue.symm⟩)
  · intro h
    exact (Set.not_mem_empty x h).elim

/-- The original PLUS full-disk compact-curve core sends
EVERY open subset of its TRUE relative complex source to
an OPEN set in the REPAIRED unpunctured final topology.

No false three-piece continuity claim or supplied abstract
surface-chart openness hypothesis is used. The proof checks
EVERY one of the five original gluing sources individually. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_openImage_repaired
    (U : Set P.ExtendedPlusCore) (hU : IsOpen U) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpen (P.extendedPlusCoreIntoTotal '' U) := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {y : P.TotalPoints |
      Sum.inl y ∈ P.extendedPlusCoreIntoTotal '' U}
    exact P.extendedPlusCore_oldPreimage_isOpen U hU
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen {c : P.CentralPoints |
        Sum.inr c ∈ P.extendedPlusCoreIntoTotal '' U}
      exact P.extendedPlusCore_centralPreimage_isOpen U hU
    · rw [isOpen_sum_iff]
      constructor
      · change IsOpen {zw : P.CentralNodeLocal |
          P.centralLocalIntoExtended zw ∈
            P.extendedPlusCoreIntoTotal '' U}
        exact P.extendedPlusCore_nodePreimage_isOpen U hU
      · rw [isOpen_sum_iff]
        constructor
        · change IsOpen
            (P.extendedPlusCoreIntoTotal ⁻¹'
              (P.extendedPlusCoreIntoTotal '' U))
          rw [P.extendedPlusCore_ownPreimage]
          exact hU
        · change IsOpen {x : P.ExtendedMinusCore |
            P.extendedMinusCoreIntoTotal x ∈
              P.extendedPlusCoreIntoTotal '' U}
          rw [P.extendedPlusCore_oppositePreimage]
          exact isOpen_empty

/-- SOURCE-LEVEL FIRST TRUE full-disk original relative core
OPEN EMBEDDING across the central old marked-node fibre:
same positive original compact projective complex curve,
same old chosen charts, and literal complex smoothing t. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_isOpenEmbedding_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpenEmbedding P.extendedPlusCoreIntoTotal := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.extendedPlusCore_continuous_repaired
    P.extendedPlusCoreIntoTotal_injective
    (by
      intro U hU
      exact P.extendedPlusCore_openImage_repaired U hU)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
