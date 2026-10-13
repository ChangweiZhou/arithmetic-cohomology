module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewing
public import RequestProject.Archimedean.WentworthPlumbingOriginalMovingCutClosed
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldFamilyOpenEmbeddingRepaired
public import Mathlib.Topology.Homeomorph.Defs

set_option autoImplicit false

/-!
# REUSE EXACTLY THE OLD ORIGINAL RAW TOPOLOGY AWAY FROM t=0

The full-disk raw family has been source-constructed as one CLOSED
subset of the product of the FULL complex parameter disk with the
same TWO original compact projective complex curve point carriers.
Its map to the extended sewn family is parameter-preserving and
surjective but has not yet been shown jointly continuous across zero.

The first continuity bisection is to check t!=0. Define the
NONZERO SUBSPACE of the new full raw carrier, and construct an
ACTUAL inverse to the previously existing old raw→full raw map:
  (t,p) from FULL raw, t!=0 ↦ SAME p in old moving-cut at t.
The old physical cutSet membership is guaranteed by the exact
same original balanced-radius inequality already source-proved.

Both directions are CONTINUOUS in their genuine JOINT fixed-ambient
curve product topologies: the nonzero parameter inclusion
D*→D and its inverse are continuous on the true open t!=0 set,
and the unchanged old original curve point coordinate is exactly
the second factor in the SAME fixed ambient complex-curve sum.

Thus the old real moving-cut raw total is HOMEOMORPHIC to the
OPEN noncentral subspace of the new full raw family; the map into
the full raw carrier is an OPEN EMBEDDING. No separate copied
fixed-t family or arbitrary topology is introduced.

Since fullRawSewing agrees literally with the already source-built
old physical sewing projection on all those points, and the old
sewn family is an OPEN SUBSPACE of the corrected extension, the
FULL raw sewing map is CONTINUOUS on its open noncentral subspace.

This isolates the remaining nontrivial continuity issue to
t=0: ordinary original full-curve points outside the node are
handled by the two corrected full-disk core charts, whereas the
singular node needs a UNIFORM reciprocal limit for shrinking
physical seam points. Neither is asserted merely from
noncentral continuity.

SOURCE ONLY. No Lean/lake compilation, CI, axiom audit, or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance rawNZPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance rawNZMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance rawNZOldTopology :
    TopologicalSpace P.TotalPreglued := P.totalRawTopology
local instance rawNZFullTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- The actual noncentral part of the full raw family is
the OPEN condition on the SAME old complex parameter t. -/
def OriginalFixedTwoCurvePlumbing.fullRawNonzeroSet :
    Set P.FullRawPoints :=
  {x | P.fullRawParameter x ≠ 0}

theorem OriginalFixedTwoCurvePlumbing.fullRawNonzeroSet_isOpen :
    IsOpen P.fullRawNonzeroSet := by
  have hNZ : IsOpen ({t : ℂ | t ≠ 0}) :=
    (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  exact hNZ.preimage P.fullRawParameter_continuous

/-- Actual ORIGINAL full raw cut point over nonzero parameter,
viewed in its canonical OPEN subspace. -/
abbrev OriginalFixedTwoCurvePlumbing.FullRawNonzero :=
  {x : P.FullRawPoints // x ∈ P.fullRawNonzeroSet}

/-- The previously existing old original raw moving-cut carrier
maps to the ACTUAL full raw family at the SAME nonzero
parameter, retaining its identical compact-curve summand. -/
noncomputable def OriginalFixedTwoCurvePlumbing.oldRawIntoFullRawNonzero
    (x : P.TotalPreglued) : P.FullRawNonzero :=
  ⟨P.oldRawIntoFullRaw x,by
    change x.1.val ≠ 0
    exact x.1.property.1⟩

/-- The inverse to oldRawIntoFullRawNonzero uses the EXACT
old physical cutSet corresponding to the full raw allowed
condition at the same nonzero parameter. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullRawNonzeroIntoOld
    (x : P.FullRawNonzero) : P.TotalPreglued := by
  let t : P.FullParameter := x.val.val.1
  have ht : t.val ≠ 0 := x.property
  let u : P.Parameter := ⟨t.val,⟨ht,t.property⟩⟩
  have hSame : P.noncentralToFull u = t := Subtype.ext rfl
  cases hSide : x.val.val.2 with
  | inl p =>
    have hAllow :
        (t,Sum.inl p) ∈ P.fullAllowedFixed := by
      simpa only [hSide] using x.val.property
    have hOld : p ∈ (P.fibreData u.val u.property).plus.cutSet :=
      (P.fullAllowed_plus_iff_oldCut u p).mp
        (by simpa only [hSame] using hAllow)
    exact ⟨u,Sum.inl ⟨p,hOld⟩⟩
  | inr q =>
    have hAllow :
        (t,Sum.inr q) ∈ P.fullAllowedFixed := by
      simpa only [hSide] using x.val.property
    have hOld : q ∈ (P.fibreData u.val u.property).minus.cutSet :=
      (P.fullAllowed_minus_iff_oldCut u q).mp
        (by simpa only [hSame] using hAllow)
    exact ⟨u,Sum.inr ⟨q,hOld⟩⟩

/-- Full raw nonzero→old raw→full raw is the IDENTITY,
including the SAME source cut proof and original curve
summand; proof irrelevance handles duplicate cut witnesses. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawNonzero_left_inverse
    (x : P.FullRawNonzero) :
    P.oldRawIntoFullRawNonzero (P.fullRawNonzeroIntoOld x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · cases x.val.val.2 <;> rfl

/-- Old raw→full raw nonzero→old raw is also the exact
IDENTITY on the literal original cut-surface carrier. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawNonzero_right_inverse
    (x : P.TotalPreglued) :
    P.fullRawNonzeroIntoOld (P.oldRawIntoFullRawNonzero x) = x := by
  cases x with
  | mk t v =>
    cases v <;> rfl

/-- The true old raw→full raw inclusion is jointly continuous
because the ACTUAL fixed original curve point coordinate does
not change, and D*→D is continuous on the old complex disk. -/
theorem OriginalFixedTwoCurvePlumbing.oldRawIntoFullRawNonzero_continuous :
    Continuous P.oldRawIntoFullRawNonzero := by
  have hOld : Continuous P.totalRawFixedCoordinates :=
    continuous_induced_dom
  have hNewParameter : Continuous
      (fun x : P.TotalPreglued => P.noncentralToFull x.1) :=
    P.noncentralToFull_continuous.comp
      (continuous_fst.comp hOld)
  have hCurve : Continuous
      (fun x : P.TotalPreglued =>
        (P.totalRawFixedCoordinates x).2) :=
    continuous_snd.comp hOld
  have hFullAmbient : Continuous
      (fun x : P.TotalPreglued =>
        (P.noncentralToFull x.1,
          (P.totalRawFixedCoordinates x).2)) :=
    hNewParameter.prodMk hCurve
  apply continuous_subtype_mk
  apply continuous_subtype_mk
  exact hFullAmbient

/-- The actual full raw nonzero→old raw inverse is jointly
continuous: the inverse D* parameter is continuous on
the original open nonzero locus, and the old original curve
point is the SAME second ambient factor. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawNonzeroIntoOld_continuous :
    Continuous P.fullRawNonzeroIntoOld := by
  have hV : Continuous
      (fun x : P.FullRawNonzero => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hT : Continuous
      (fun x : P.FullRawNonzero =>
        (⟨x.val.val.1.val,
          ⟨x.property,x.val.val.1.property⟩⟩ : P.Parameter)) := by
    apply continuous_subtype_mk
    exact continuous_subtype_val.comp
      (continuous_fst.comp hV)
  have hCurve : Continuous
      (fun x : P.FullRawNonzero => x.val.val.2) :=
    continuous_snd.comp hV
  apply (continuous_induced_rng).mpr
  change Continuous (fun x : P.FullRawNonzero =>
    ((⟨x.val.val.1.val,
      ⟨x.property,x.val.val.1.property⟩⟩ : P.Parameter),
      x.val.val.2))
  exact hT.prodMk hCurve

/-- NONCENTRAL RAW ORIGINAL GEOMETRIC HOMEOMORPHISM:
no extra parameter-independent topological model or
artificial family of separate compact surfaces. -/
noncomputable def OriginalFixedTwoCurvePlumbing.oldRawFullNonzeroHomeomorph :
    P.TotalPreglued ≃ₜ P.FullRawNonzero where
  toEquiv := {
    toFun := P.oldRawIntoFullRawNonzero
    invFun := P.fullRawNonzeroIntoOld
    left_inv := P.fullRawNonzero_right_inverse
    right_inv := P.fullRawNonzero_left_inverse
  }
  continuous_toFun := P.oldRawIntoFullRawNonzero_continuous
  continuous_invFun := P.fullRawNonzeroIntoOld_continuous

/-- The actual original noncentral raw cut space is
OPEN EMBEDDED in the ONE full raw moving-cut family. -/
theorem OriginalFixedTwoCurvePlumbing.oldRawIntoFullRaw_isOpenEmbedding :
    IsOpenEmbedding P.oldRawIntoFullRaw := by
  have hOpen : IsOpen P.fullRawNonzeroSet :=
    P.fullRawNonzeroSet_isOpen
  exact hOpen.isOpenEmbedding_subtypeVal.comp
    P.oldRawFullNonzeroHomeomorph.isOpenEmbedding

/-- On the OPEN full raw t!=0 locus, the actual full raw
physical sewing map is CONTINUOUS into the CORRECTED
five-piece extended family. Its only still-unproved
continuity is across shrinking cuts at central t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_nonzero_continuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous (P.fullRawSewing ∘
      (Subtype.val : P.FullRawNonzero → P.FullRawPoints)) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hOld : Continuous P.totalSewingProjection :=
    P.totalSewingProjection_continuous
  have hExtended : Continuous P.oldIntoExtended :=
    P.oldIntoExtended_continuous_repaired
  have hModel : Continuous
      (P.oldIntoExtended ∘ P.totalSewingProjection ∘
        P.fullRawNonzeroIntoOld) :=
    hExtended.comp (hOld.comp P.fullRawNonzeroIntoOld_continuous)
  have hEq :
      (P.fullRawSewing ∘
        (Subtype.val : P.FullRawNonzero → P.FullRawPoints)) =
      (P.oldIntoExtended ∘ P.totalSewingProjection ∘
        P.fullRawNonzeroIntoOld) := by
    funext x
    have h := P.fullRawSewing_old
      (P.fullRawNonzeroIntoOld x)
    rw [P.fullRawNonzero_left_inverse] at h
    exact h
  rw [hEq]
  exact hModel

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
