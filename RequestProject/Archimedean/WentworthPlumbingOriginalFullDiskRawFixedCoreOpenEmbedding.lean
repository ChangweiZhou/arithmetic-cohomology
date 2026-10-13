module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawPlusMarkedOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawMinusMarkedOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedMinusCoreOpenEmbedding
public import Mathlib.Topology.LocalAtTarget

set_option autoImplicit false

/-!
# UNCHANGED ORIGINAL FIXED EXTERIORS GIVE OPEN RAW NEIGHBORHOODS THROUGH t=0

The physical full-disk RAW→SEWN map has source-level continuity
on the entire open nonzero t stratum, and on the true ORIGINAL
plus/minus marked coordinate node neighborhoods including t=0.
The remaining raw central points are the unchanged original
compact-curve points OUTSIDE the initial closed marked disks.

This file constructs their LITERAL original full-disk raw core maps:
   (t,p in old positive exterior) -> (t, Sum.inl p)
   (t,q in old negative exterior) -> (t, Sum.inr q)
into the SAME closed full-disk moving-cut raw carrier.

They are defined for ALL t in the FULL disk because the
physical moving cut radius r(t)=sqrt(||t||) is always strictly
below the unchanged INITIAL original marked disk radius
R0=exp(a0). Thus a point outside the initial marked closed
disk survives EVERY physical smaller moving cut, including
at zero, without selecting any new projective curve.

The maps are genuine OPEN EMBEDDINGS into the original raw
carrier. Proof factorizes each one through the already
constructed OPEN EMBEDDING of the real original allowed
positive/negative component and an OPEN original exterior
subset inside that component.

Crucially the physical fullRawSewing image of each raw core
point is LITERALLY the prior
`extendedPlusCoreIntoTotal` or `extendedMinusCoreIntoTotal`
at the SAME original curve point and complex t, including
at central zero. These latter maps were independently
proved jointly continuous in the CORRECTED five-source
sewn family topology.

This yields real RAW→SEWN local continuity on both OPEN raw
core images, with no reliance on separate fixed-t surfaces
or a postulated proper holomorphic family.

Together with the true marked raw node neighborhoods and
the old open nonzero stratum, these source regions are now
available to assemble a global continuity cover.

SOURCE ONLY. No Lean/lake compilation, CI/Actions, new branch or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance rawFixedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance rawFixedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance rawFixedRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- The REAL physical balanced cut radius is STRICTLY below
the unchanged initial original closed marked disk radius at
EVERY full complex t, INCLUDING complex t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullRadius_lt_initial
    (t : P.FullParameter) :
    balancedRadius t.val < Real.exp a0 := by
  by_cases ht : t.val = 0
  · rw [ht]
    change Real.sqrt ‖(0 : ℂ)‖ < Real.exp a0
    simpa only [norm_zero, Real.sqrt_zero] using Real.exp_pos a0
  · let u : P.Parameter := ⟨t.val,⟨ht,t.property⟩⟩
    have hLog : P.logRadius t.val < a0 :=
      P.logRadius_lt_initial u.val u.property
    rw [← P.exp_logRadius t.val u.property]
    exact Real.exp_lt_exp.mpr hLog

/-- An old positive projective curve point outside the
INITIAL closed marked disk is retained in the original
moving cut at EVERY complex parameter, including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusExterior_allowed
    (t : P.FullParameter)
    (p : ComplexRationalPoint P.plus.C σ)
    (hp : p ∈ P.plus.originalExteriorOpen) :
    (t,Sum.inl p) ∈ P.fullAllowedFixed := by
  rw [P.fullAllowed_plus_iff]
  intro hDel
  obtain ⟨hChart,hLt⟩ := hDel
  have hDisk : p ∈ P.plus.originalClosedDisk := by
    refine ⟨P.plus.originalChart p,?_,?_⟩
    · change ‖P.plus.originalChart p‖ ≤ Real.exp a0
      exact (hLt.trans (P.fullRadius_lt_initial t)).le
    · exact P.plus.originalChart.left_inv hChart
  exact hp hDisk

theorem OriginalFixedTwoCurvePlumbing.fullMinusExterior_allowed
    (t : P.FullParameter)
    (q : ComplexRationalPoint P.minus.C σ)
    (hq : q ∈ P.minus.originalExteriorOpen) :
    (t,Sum.inr q) ∈ P.fullAllowedFixed := by
  rw [P.fullAllowed_minus_iff]
  intro hDel
  obtain ⟨hChart,hLt⟩ := hDel
  have hDisk : q ∈ P.minus.originalClosedDisk := by
    refine ⟨P.minus.originalChart q,?_,?_⟩
    · change ‖P.minus.originalChart q‖ ≤ Real.exp a0
      exact (hLt.trans (P.fullRadius_lt_initial t)).le
    · exact P.minus.originalChart.left_inv hChart
  exact hq hDisk

/-- A real old full-disk positive compact curve exterior
point gives an actual original allowed FULL RAW point. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullPlusCoreIntoRaw
    (x : P.ExtendedPlusCore) : P.FullRawPoints :=
  ⟨(x.1,Sum.inl x.2.val),
    P.fullPlusExterior_allowed x.1 x.2.val x.2.property⟩

noncomputable def OriginalFixedTwoCurvePlumbing.fullMinusCoreIntoRaw
    (x : P.ExtendedMinusCore) : P.FullRawPoints :=
  ⟨(x.1,Sum.inr x.2.val),
    P.fullMinusExterior_allowed x.1 x.2.val x.2.property⟩

/-- Open positive fixed exterior subset inside the SAME original
physically allowed full positive raw component. -/
def OriginalFixedTwoCurvePlumbing.fullPlusExteriorInAllowed :
    Set P.FullPlusRawAllowed :=
  {x | x.val.2 ∈ P.plus.originalExteriorOpen}

def OriginalFixedTwoCurvePlumbing.fullMinusExteriorInAllowed :
    Set P.FullMinusRawAllowed :=
  {x | x.val.2 ∈ P.minus.originalExteriorOpen}

theorem OriginalFixedTwoCurvePlumbing.fullPlusExteriorInAllowed_isOpen :
    IsOpen P.fullPlusExteriorInAllowed :=
  P.plus.originalExteriorOpen_isOpen.preimage
    (continuous_snd.comp continuous_subtype_val)

theorem OriginalFixedTwoCurvePlumbing.fullMinusExteriorInAllowed_isOpen :
    IsOpen P.fullMinusExteriorInAllowed :=
  P.minus.originalExteriorOpen_isOpen.preimage
    (continuous_snd.comp continuous_subtype_val)

/-- The actual full positive old fixed-curve exterior product
is HOMEOMORPHIC to the open exterior subset of the physically
retained positive raw component; the old curve point and t
are definitionally unchanged. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullPlusCoreAllowedHomeomorph :
    P.ExtendedPlusCore ≃ₜ
      {x : P.FullPlusRawAllowed // x ∈ P.fullPlusExteriorInAllowed} where
  toEquiv := {
    toFun := fun x =>
      ⟨⟨(x.1,x.2.val),
          P.fullPlusExterior_allowed x.1 x.2.val x.2.property⟩,
        x.2.property⟩
    invFun := fun x =>
      (x.val.val.1,⟨x.val.val.2,x.property⟩)
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
  }
  continuous_toFun := by
    apply continuous_subtype_mk
    apply continuous_subtype_mk
    exact continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply continuous_prodMk
    · exact continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · apply continuous_subtype_mk
      exact continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)

noncomputable def OriginalFixedTwoCurvePlumbing.fullMinusCoreAllowedHomeomorph :
    P.ExtendedMinusCore ≃ₜ
      {x : P.FullMinusRawAllowed // x ∈ P.fullMinusExteriorInAllowed} where
  toEquiv := {
    toFun := fun x =>
      ⟨⟨(x.1,x.2.val),
          P.fullMinusExterior_allowed x.1 x.2.val x.2.property⟩,
        x.2.property⟩
    invFun := fun x =>
      (x.val.val.1,⟨x.val.val.2,x.property⟩)
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
  }
  continuous_toFun := by
    apply continuous_subtype_mk
    apply continuous_subtype_mk
    exact continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply continuous_prodMk
    · exact continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · apply continuous_subtype_mk
      exact continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)

/-- The true physical positive full-disk original compact curve
exterior source embeds OPENLY in the entire same global
moving-cut raw family, including the central t=0 fibre. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusCoreIntoRaw_isOpenEmbedding :
    IsOpenEmbedding P.fullPlusCoreIntoRaw := by
  have hOpen : IsOpen P.fullPlusExteriorInAllowed :=
    P.fullPlusExteriorInAllowed_isOpen
  have hEq :
      P.fullPlusCoreIntoRaw =
        P.fullPlusAllowedIntoRaw ∘
          (Subtype.val : {x : P.FullPlusRawAllowed //
            x ∈ P.fullPlusExteriorInAllowed} → P.FullPlusRawAllowed) ∘
          P.fullPlusCoreAllowedHomeomorph := rfl
  rw [hEq]
  exact P.fullPlusAllowedIntoRaw_isOpenEmbedding.comp
    (hOpen.isOpenEmbedding_subtypeVal.comp
      P.fullPlusCoreAllowedHomeomorph.isOpenEmbedding)

theorem OriginalFixedTwoCurvePlumbing.fullMinusCoreIntoRaw_isOpenEmbedding :
    IsOpenEmbedding P.fullMinusCoreIntoRaw := by
  have hOpen : IsOpen P.fullMinusExteriorInAllowed :=
    P.fullMinusExteriorInAllowed_isOpen
  have hEq :
      P.fullMinusCoreIntoRaw =
        P.fullMinusAllowedIntoRaw ∘
          (Subtype.val : {x : P.FullMinusRawAllowed //
            x ∈ P.fullMinusExteriorInAllowed} → P.FullMinusRawAllowed) ∘
          P.fullMinusCoreAllowedHomeomorph := rfl
  rw [hEq]
  exact P.fullMinusAllowedIntoRaw_isOpenEmbedding.comp
    (hOpen.isOpenEmbedding_subtypeVal.comp
      P.fullMinusCoreAllowedHomeomorph.isOpenEmbedding)

/-- EXACT original physical full raw sewing on the positive
unchanged compact curve exterior is the SAME preexisting
corrected FULL-DISK sewn core map, even over t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_plusCore
    (x : P.ExtendedPlusCore) :
    P.fullRawSewing (P.fullPlusCoreIntoRaw x) =
      P.extendedPlusCoreIntoTotal x := by
  by_cases ht : x.1.val = 0
  · simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullPlusCoreIntoRaw,
      OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal,ht]
  · simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullPlusCoreIntoRaw,
      OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal,ht,
      OriginalFixedTwoCurvePlumbing.fixedPlusCoreIntoTotal,
      OriginalFixedTwoCurvePlumbing.fixedPlusCoreRaw]

theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_minusCore
    (x : P.ExtendedMinusCore) :
    P.fullRawSewing (P.fullMinusCoreIntoRaw x) =
      P.extendedMinusCoreIntoTotal x := by
  by_cases ht : x.1.val = 0
  · simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullMinusCoreIntoRaw,
      OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal,ht]
  · simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullMinusCoreIntoRaw,
      OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal,ht,
      OriginalFixedTwoCurvePlumbing.fixedMinusCoreIntoTotal,
      OriginalFixedTwoCurvePlumbing.fixedMinusCoreRaw]

/-- On these genuine OPEN positive/negative original full-disk
raw exterior sources, real physical sewing is continuous
by its exact old fixed-core sewn map identity and the
independently proved corrected relative core continuity. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_plusCore_continuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous (P.fullRawSewing ∘ P.fullPlusCoreIntoRaw) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hEq :
      P.fullRawSewing ∘ P.fullPlusCoreIntoRaw =
      P.extendedPlusCoreIntoTotal := by
    funext x
    exact P.fullRawSewing_plusCore x
  rw [hEq]
  exact P.extendedPlusCore_continuous_repaired

theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_minusCore_continuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous (P.fullRawSewing ∘ P.fullMinusCoreIntoRaw) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hEq :
      P.fullRawSewing ∘ P.fullMinusCoreIntoRaw =
      P.extendedMinusCoreIntoTotal := by
    funext x
    exact P.fullRawSewing_minusCore x
  rw [hEq]
  exact P.extendedMinusCore_continuous_repaired

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
