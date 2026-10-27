module

public import RequestProject.Jorgenson.ForwardSpinEllipticOriginalDiskCharts
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FunProp

/-!
# Original elliptic complex quotient: HOLomorphic local chart changes

The preceding source proves from the TRUE original period lattice
Λ=ℤ+(a+ib)ℤ, b>0, the uniform geometric separation

  ‖ℓ‖≥min(1,b)  for every nonzero ℓ∈Λ,

then constructs ACTUAL homeomorphic complex disk charts from
the original quotient q : ℂ → ℂ/Λ.

This source proves their genuine analytic chart transition
mechanism, not an abstract predetermined manifold atlas:

1. Any CONTINUOUS map to the discrete original lattice Λ
   is LOCALLY CONSTANT. The proof directly uses the
   independently derived minimum nonzero Euclidean period.
2. On an overlap of TWO actual disk images in ℂ/Λ,
   the two inverse complex covering lifts differ at
   every point by a literal ORIGINAL period ℓ∈Λ.
3. That difference varies CONTINUOUSLY and is thus
   LOCALLY CONSTANT on the genuine overlap.
4. Along any complex-parametrized overlap, the
   derivative of one chart coordinate equals the
   derivative of the other, since they differ locally
   by a complex constant. Hence chart changes are
   locally translations z↦z+ℓ with complex derivative 1.

This is the original source-level COMPLEX analytic chart
compatibility producer. A global Mathlib ChartedSpace/
IsManifold instance and geometric spin-section dbar
closure remain separate source targets.

No Lean/Lake compilation, tests, CI, Actions or new branch.
UNCOMPILED SOURCE PROOF CANDIDATES.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The actual ORIGINAL rank-two period lattice is
locally constant under ANY continuous family of its
complex values. The proof is the explicit uniform
period-gap estimate, not a discrete-lattice axiom. -/
theorem originalEllipticLattice_continuous_locally_constant
    {X : Type*} [TopologicalSpace X]
    (a b : ℝ) (hb : 0 < b)
    (f : X → ℂ) (hf : Continuous f)
    (hL : ∀ x, f x ∈ flatComplexPeriodLattice a b hb.ne')
    (x : X) :
    f =ᶠ[𝓝 x] (fun _ => f x) := by
  have hgap := originalEllipticPeriodGap_pos b hb
  have hnbhd :
      f ⁻¹' Metric.ball (f x) (originalEllipticPeriodGap b) ∈ 𝓝 x :=
    hf.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hgap))
  filter_upwards [hnbhd] with y hy
  have hd : f y - f x ∈ flatComplexPeriodLattice a b hb.ne' :=
    (flatComplexPeriodLattice a b hb.ne').sub_mem (hL y) (hL x)
  by_contra hne
  have hSep :=
    originalEllipticPeriod_norm_lower_bound a b hb
      (f y-f x) hd (sub_ne_zero.mpr hne)
  have hsmall : ‖f y-f x‖ < originalEllipticPeriodGap b := by
    simpa [Metric.mem_ball,dist_eq_norm] using hy
  exact not_lt_of_ge hSep hsmall

/-- GENUINE open chart image of the original elliptic
complex disk, not a homeomorphic abstract torus ball. -/
def originalEllipticDiskChartImage
    (a b : ℝ) (hb : 0 < b) (center : ℂ) :
    Set (ℂ ⧸ flatComplexPeriodLattice a b hb.ne') :=
  Set.range (fun z : Metric.ball center (originalEllipticChartRadius b) =>
    (QuotientAddGroup.mk z.val :
      ℂ ⧸ flatComplexPeriodLattice a b hb.ne'))

theorem originalEllipticDiskChartImage_isOpen
    (a b : ℝ) (hb : 0 < b) (center : ℂ) :
    IsOpen (originalEllipticDiskChartImage a b hb center) :=
  (originalEllipticDisk_isOpenEmbedding a b hb center).isOpen_range

/-- Actual simultaneous overlap of TWO complex-disk
charts on the same original elliptic quotient. -/
abbrev OriginalEllipticChartOverlap
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ) :=
  {y : ℂ ⧸ flatComplexPeriodLattice a b hb.ne' //
    y ∈ originalEllipticDiskChartImage a b hb z₁ ∩
      originalEllipticDiskChartImage a b hb z₂}

/-- First ORIGINAL complex covering lift of an overlap
point, obtained from the true inverse homeomorphism
of the first original quotient disk. -/
noncomputable def originalEllipticOverlapFirstCoordinate
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (p : OriginalEllipticChartOverlap a b hb z₁ z₂) : ℂ :=
  ((originalEllipticDiskHomeomorph a b hb z₁).symm
    ⟨p.val,p.property.1⟩).val

/-- Second ORIGINAL complex covering lift of an overlap
point, from the other independently constructed disk. -/
noncomputable def originalEllipticOverlapSecondCoordinate
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (p : OriginalEllipticChartOverlap a b hb z₁ z₂) : ℂ :=
  ((originalEllipticDiskHomeomorph a b hb z₂).symm
    ⟨p.val,p.property.2⟩).val

/-- The first genuine original complex disk inverse
really is a representative of the overlap quotient
point, not an arbitrary periodic Fourier coordinate. -/
theorem originalEllipticOverlapFirst_quotient
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (p : OriginalEllipticChartOverlap a b hb z₁ z₂) :
    (QuotientAddGroup.mk
      (originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ p) :
        ℂ ⧸ flatComplexPeriodLattice a b hb.ne') = p.val := by
  have h :=
    (originalEllipticDiskHomeomorph a b hb z₁).apply_symm_apply ⟨p.val,p.property.1⟩
  exact congrArg Subtype.val h

theorem originalEllipticOverlapSecond_quotient
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (p : OriginalEllipticChartOverlap a b hb z₁ z₂) :
    (QuotientAddGroup.mk
      (originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ p) :
        ℂ ⧸ flatComplexPeriodLattice a b hb.ne') = p.val := by
  have h :=
    (originalEllipticDiskHomeomorph a b hb z₂).apply_symm_apply ⟨p.val,p.property.2⟩
  exact congrArg Subtype.val h

/-- The original first complex lift varies CONTINUOUSLY on
the genuine chart overlap, because it comes from a
proved local disk homeomorphism. -/
theorem originalEllipticOverlapFirst_continuous
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ) :
    Continuous (originalEllipticOverlapFirstCoordinate a b hb z₁ z₂) := by
  unfold originalEllipticOverlapFirstCoordinate
  exact continuous_subtype_val.comp
    ((originalEllipticDiskHomeomorph a b hb z₁).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem originalEllipticOverlapSecond_continuous
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ) :
    Continuous (originalEllipticOverlapSecondCoordinate a b hb z₁ z₂) := by
  unfold originalEllipticOverlapSecondCoordinate
  exact continuous_subtype_val.comp
    ((originalEllipticDiskHomeomorph a b hb z₂).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

/-- On the ACTUAL overlap, the complex difference between
the TWO independently constructed original disk coordinates
lies in the ORIGINAL period lattice, at every single point. -/
theorem originalEllipticOverlap_coordinate_difference_mem_lattice
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (p : OriginalEllipticChartOverlap a b hb z₁ z₂) :
    originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ p -
      originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ p ∈
        flatComplexPeriodLattice a b hb.ne' := by
  apply QuotientAddGroup.eq_iff_sub_mem.mp
  rw [originalEllipticOverlapFirst_quotient,
    originalEllipticOverlapSecond_quotient]

/-- MAIN ORIGINAL HOLOMORPHIC CHART TRANSITION INPUT:
the original two inverse quotient-disk coordinates differ
by a LOCALLY CONSTANT literal period of ℤ+τℤ.
This is proved from the actual complex period separation. -/
theorem originalEllipticOverlap_coordinate_difference_locallyConstant
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (p : OriginalEllipticChartOverlap a b hb z₁ z₂) :
    (fun q : OriginalEllipticChartOverlap a b hb z₁ z₂ =>
      originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ q -
        originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ q)
      =ᶠ[𝓝 p]
      (fun _ =>
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ p -
          originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ p) := by
  apply originalEllipticLattice_continuous_locally_constant
    a b hb
    (fun q : OriginalEllipticChartOverlap a b hb z₁ z₂ =>
      originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ q -
        originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ q)
  · exact (originalEllipticOverlapFirst_continuous a b hb z₁ z₂).sub
      (originalEllipticOverlapSecond_continuous a b hb z₁ z₂)
  · exact originalEllipticOverlap_coordinate_difference_mem_lattice a b hb z₁ z₂

/-- Derivatives in ANY complex local parametrization of
an actual original elliptic quotient chart overlap are
the SAME in the two original complex lifts. Their
difference is locally a literal period CONSTANT, so
the transition is a complex translation with derivative 1.
This does not assume a compatible manifold atlas. -/
theorem originalEllipticOverlap_derivative_transfer
    (a b : ℝ) (hb : 0 < b) (z₁ z₂ : ℂ)
    (φ : ℂ → OriginalEllipticChartOverlap a b hb z₁ z₂)
    (t d : ℂ) (hφ : ContinuousAt φ t)
    (h₁ : HasDerivAt
      (fun w : ℂ =>
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ w))
      d t) :
    HasDerivAt
      (fun w : ℂ =>
        originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ w))
      d t := by
  have hloc :=
    originalEllipticOverlap_coordinate_difference_locallyConstant
      a b hb z₁ z₂ (φ t)
  have hev :
      (fun w : ℂ =>
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ w) -
          originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ w))
          =ᶠ[𝓝 t]
      (fun _ : ℂ =>
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ t) -
          originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ t)) :=
    hφ.tendsto.eventually hloc
  let period : ℂ :=
    originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ t) -
      originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ t)
  have hevent :
      (fun w : ℂ =>
        originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ w))
      =ᶠ[𝓝 t]
      (fun w : ℂ =>
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ w) -
          period) := by
    filter_upwards [hev] with w hw
    change
      originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ w) =
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ w) -
          (originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ t) -
            originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ t))
    have hw' :
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ w) -
          originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ w) =
        originalEllipticOverlapFirstCoordinate a b hb z₁ z₂ (φ t) -
          originalEllipticOverlapSecondCoordinate a b hb z₁ z₂ (φ t) := hw
    rw [← hw']
    abel
  exact (h₁.sub_const period).congr_of_eventuallyEq hevent

end ArithCoh.Jorgenson.ForwardFlatTorus
