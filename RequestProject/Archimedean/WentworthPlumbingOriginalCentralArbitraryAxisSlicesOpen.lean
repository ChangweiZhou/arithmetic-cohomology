module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralLocalImageOpen
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralAxesMarkedAttachment
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

/-!
# Arbitrary OPEN original marked-axis slices of the ACTUAL central node quotient

The central family already has ONE final topology joining the old
noncentral sewn compact curves, the real original marked-point
central quotient, and the analytic local smoothing t=z*w.

Showing the image of the WHOLE node chart open is not enough:
the local smoothing map must send every small open U to an open
subset of the real total-family topology. The difficult case
is the central t=0 component, since the two actual original
compact curves are identified at their original marked points.

For any open W in the ACTUAL coordinate plane C², contained
in the original marked-node local domain Ω, define:

  W_plus  = {z∈C | (z,0)∈W}
  W_minus = {w∈C | (0,w)∈W}.

Both are OPEN, since the two genuine complex axis inclusions
are continuous. Because W lies in the original marked cutoff
domain, both are within the targets of the already constructed
ORIGINAL projective complex-fibre marked charts.

Use the ACTUAL inverse marked charts to send W_plus and W_minus
to open subsets of the two original compact complex curves.
Take their images in the same original central marked-point
Quot. These images are SATURATED under the ONLY original central
identification: two marked centers represent the same central
point, and both belong to the slices precisely when
(0,0)∈W. This is proved directly by exact original
central_cross_iff and marked-center coordinate identities.

The resulting central Quot image is therefore OPEN for every
genuine open W⊂Ω, not just for the previous WHOLE marked-disk
neighborhood. This closes the CENTRAL-AXIS part of the new
local chart's arbitrary-open-subset theorem.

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

local instance axisOpenOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance axisOpenOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The genuine positive-axis slice of a specified open
complex TWO-dimensional node coordinate neighborhood W. -/
def OriginalFixedTwoCurvePlumbing.centralPlusAxisSlice
    (W : Set (ℂ × ℂ)) : Set ℂ :=
  {z | (z,(0 : ℂ)) ∈ W}

/-- The corresponding negative-axis slice, inside the SAME
original complex two-dimensional local node coordinate space. -/
def OriginalFixedTwoCurvePlumbing.centralMinusAxisSlice
    (W : Set (ℂ × ℂ)) : Set ℂ :=
  {w | ((0 : ℂ),w) ∈ W}

theorem OriginalFixedTwoCurvePlumbing.centralPlusAxisSlice_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    IsOpen (P.centralPlusAxisSlice W) := by
  exact hW.preimage (continuous_id.prodMk continuous_const)

theorem OriginalFixedTwoCurvePlumbing.centralMinusAxisSlice_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    IsOpen (P.centralMinusAxisSlice W) := by
  exact hW.preimage (continuous_const.prodMk continuous_id)

/-- Every positive-axis coordinate in the true local
complex node region is in the ACTUAL old original marked
projective-fibre chart target, not a newly supplied disk. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusAxisSlice_subset_target
    (W : Set (ℂ × ℂ)) (hW : W ⊆ P.centralNodeLocalSet) :
    P.centralPlusAxisSlice W ⊆ P.plus.originalChart.target := by
  intro z hz
  have hLocal := hW hz
  have hR : ‖z‖ < Real.exp P.plus.b := hLocal.1
  exact P.centralPlusCoordinate_mem_target ⟨z,hR⟩

theorem OriginalFixedTwoCurvePlumbing.centralMinusAxisSlice_subset_target
    (W : Set (ℂ × ℂ)) (hW : W ⊆ P.centralNodeLocalSet) :
    P.centralMinusAxisSlice W ⊆ P.minus.originalChart.target := by
  intro w hw
  have hLocal := hW hw
  have hR : ‖w‖ < Real.exp P.minus.b := hLocal.2.1
  exact P.centralMinusCoordinate_mem_target ⟨w,hR⟩

/-- The positive old compact curve points whose OLD marked
coordinate lies in the genuine specified axis slice. -/
def OriginalFixedTwoCurvePlumbing.centralPlusOriginalSlice
    (W : Set (ℂ × ℂ)) :
    Set (ComplexRationalPoint P.plus.C σ) :=
  P.plus.originalChart.symm '' P.centralPlusAxisSlice W

def OriginalFixedTwoCurvePlumbing.centralMinusOriginalSlice
    (W : Set (ℂ × ℂ)) :
    Set (ComplexRationalPoint P.minus.C σ) :=
  P.minus.originalChart.symm '' P.centralMinusAxisSlice W

/-- OPEN in the unchanged actual positive projective complex
curve, by the PREEXISTING old marked open partial chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusOriginalSlice_isOpen
    (W : Set (ℂ × ℂ))
    (hOpen : IsOpen W) (hSub : W ⊆ P.centralNodeLocalSet) :
    IsOpen (P.centralPlusOriginalSlice W) := by
  exact P.plus.originalChart.isOpen_image_symm_of_subset_target
    (P.centralPlusAxisSlice_isOpen W hOpen)
    (P.centralPlusAxisSlice_subset_target W hSub)

/-- Same actual original negative compact-curve complex
marked-chart open image, with its own unchanged old chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinusOriginalSlice_isOpen
    (W : Set (ℂ × ℂ))
    (hOpen : IsOpen W) (hSub : W ⊆ P.centralNodeLocalSet) :
    IsOpen (P.centralMinusOriginalSlice W) := by
  exact P.minus.originalChart.isOpen_image_symm_of_subset_target
    (P.centralMinusAxisSlice_isOpen W hOpen)
    (P.centralMinusAxisSlice_subset_target W hSub)

/-- ORIGINAL positive marked center belongs to the genuine
axis slice precisely if W contains the TRUE complex origin. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlus_center_slice_iff
    (W : Set (ℂ × ℂ)) (hSub : W ⊆ P.centralNodeLocalSet) :
    P.plus.j.center ∈ P.centralPlusOriginalSlice W ↔
      ((0 : ℂ),(0 : ℂ)) ∈ W := by
  constructor
  · rintro ⟨z,hz,hCenter⟩
    have hTarget : z ∈ P.plus.originalChart.target :=
      P.centralPlusAxisSlice_subset_target W hSub hz
    have hCoord := congrArg P.plus.originalChart hCenter
    rw [P.plus.originalChart.right_inv hTarget,
      P.originalPlusMarked_center_zero] at hCoord
    change (z,(0 : ℂ)) ∈ W at hz
    rw [hCoord] at hz
    exact hz
  · intro h0
    refine ⟨0,h0,?_⟩
    exact P.originalPlusMarked_symm_zero

/-- Both original marked centers see exactly the SAME
membership of the real central node in the open slice. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinus_center_slice_iff
    (W : Set (ℂ × ℂ)) (hSub : W ⊆ P.centralNodeLocalSet) :
    P.minus.j.center ∈ P.centralMinusOriginalSlice W ↔
      ((0 : ℂ),(0 : ℂ)) ∈ W := by
  constructor
  · rintro ⟨w,hw,hCenter⟩
    have hTarget : w ∈ P.minus.originalChart.target :=
      P.centralMinusAxisSlice_subset_target W hSub hw
    have hCoord := congrArg P.minus.originalChart hCenter
    rw [P.minus.originalChart.right_inv hTarget,
      P.originalMinusMarked_center_zero] at hCoord
    change ((0 : ℂ),w) ∈ W at hw
    rw [hCoord] at hw
    exact hw
  · intro h0
    refine ⟨0,h0,?_⟩
    exact P.originalMinusMarked_symm_zero

/-- The honest central marked-node image of arbitrary
complex-axis slices W, in the SAME central primitive quotient
of the two FULL original compact curves. -/
def OriginalFixedTwoCurvePlumbing.centralOriginalAxisQuotSlice
    (W : Set (ℂ × ℂ)) : Set P.CentralPoints :=
  (P.centralPlus '' P.centralPlusOriginalSlice W) ∪
    (P.centralMinus '' P.centralMinusOriginalSlice W)

/-- Preimage of the real original central axis-slice image
under the plus original compact curve inclusion is EXACTLY
the corresponding original positive marked open slice,
including the only potential cross-curve node point. -/
theorem OriginalFixedTwoCurvePlumbing.centralOriginalAxisQuotSlice_plus_iff
    (W : Set (ℂ × ℂ)) (hSub : W ⊆ P.centralNodeLocalSet)
    (p : ComplexRationalPoint P.plus.C σ) :
    P.centralPlus p ∈ P.centralOriginalAxisQuotSlice W ↔
      p ∈ P.centralPlusOriginalSlice W := by
  constructor
  · rintro (⟨q,hq,hEq⟩ | ⟨q,hq,hEq⟩)
    · have hqp : q = p := P.centralPlus_injective hEq
      simpa only [hqp] using hq
    · obtain ⟨hp,hqm⟩ :=
        (P.central_cross_iff p q).mp hEq.symm
      rw [hp]
      exact (P.centralPlus_center_slice_iff W hSub).mpr
        ((P.centralMinus_center_slice_iff W hSub).mp
          (by simpa only [hqm] using hq))
  · intro hp
    exact Or.inl ⟨p,hp,rfl⟩

/-- Exact original negative compact-curve preimage of the
same central quotient axis-slice image. -/
theorem OriginalFixedTwoCurvePlumbing.centralOriginalAxisQuotSlice_minus_iff
    (W : Set (ℂ × ℂ)) (hSub : W ⊆ P.centralNodeLocalSet)
    (q : ComplexRationalPoint P.minus.C σ) :
    P.centralMinus q ∈ P.centralOriginalAxisQuotSlice W ↔
      q ∈ P.centralMinusOriginalSlice W := by
  constructor
  · rintro (⟨p,hp,hEq⟩ | ⟨r,hr,hEq⟩)
    · obtain ⟨hpp,hqq⟩ :=
        (P.central_cross_iff p q).mp hEq
      rw [hqq]
      exact (P.centralMinus_center_slice_iff W hSub).mpr
        ((P.centralPlus_center_slice_iff W hSub).mp
          (by simpa only [hpp] using hp))
    · have hrq : r = q := P.centralMinus_injective hEq
      simpa only [hrq] using hr
  · intro hq
    exact Or.inr ⟨q,hq,rfl⟩

/-- MAIN CENTRAL OPEN-SLICE THEOREM: for EVERY genuine
complex open W⊂Ω the two old marked curve axis images
give an OPEN subset of the SAME ORIGINAL central Quot.
The proof checks the preimage on EACH old projective curve,
with explicit saturation at the two identified old centers. -/
theorem OriginalFixedTwoCurvePlumbing.centralOriginalAxisQuotSlice_isOpen
    (W : Set (ℂ × ℂ))
    (hOpen : IsOpen W) (hSub : W ⊆ P.centralNodeLocalSet) :
    letI : TopologicalSpace P.CentralPoints := P.centralTopology
    IsOpen (P.centralOriginalAxisQuotSlice W) := by
  letI : TopologicalSpace P.CentralPoints := P.centralTopology
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · have hEq :
        (fun p : ComplexRationalPoint P.plus.C σ =>
          P.centralPlus p) ⁻¹' P.centralOriginalAxisQuotSlice W =
        P.centralPlusOriginalSlice W := by
      ext p
      exact P.centralOriginalAxisQuotSlice_plus_iff W hSub p
    change IsOpen
      ((fun p : ComplexRationalPoint P.plus.C σ =>
        P.centralPlus p) ⁻¹' P.centralOriginalAxisQuotSlice W)
    rw [hEq]
    exact P.centralPlusOriginalSlice_isOpen W hOpen hSub
  · have hEq :
        (fun q : ComplexRationalPoint P.minus.C σ =>
          P.centralMinus q) ⁻¹' P.centralOriginalAxisQuotSlice W =
        P.centralMinusOriginalSlice W := by
      ext q
      exact P.centralOriginalAxisQuotSlice_minus_iff W hSub q
    change IsOpen
      ((fun q : ComplexRationalPoint P.minus.C σ =>
        P.centralMinus q) ⁻¹' P.centralOriginalAxisQuotSlice W)
    rw [hEq]
    exact P.centralMinusOriginalSlice_isOpen W hOpen hSub

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
