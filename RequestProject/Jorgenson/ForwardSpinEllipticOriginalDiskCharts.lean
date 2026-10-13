module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexHomeomorph
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# ORIGINAL elliptic quotient: explicit uniform period separation and complex local charts

For tau=a+i*b with b>0, the original elliptic torus is the
ALREADY CONSTRUCTED quotient ℂ/(ℤ+tau*ℤ). Its original
lattice is not replaced by an abstract two-torus.

Every nonzero original period m+tau*n satisfies the
literal Euclidean lower bound

  min(1,b) ≤ ‖m+tau*n‖.

Proof: for n≠0 the IMAGINARY PART is b*n, of magnitude
at least b; for n=0 the period is a nonzero integer,
of magnitude at least one. This works for arbitrary
real a and ALL b>0, with no compactness shortcut.

Therefore, with rho=min(1,b)/4, the ORIGINAL quotient
projection q:ℂ→ℂ/Λ is injective on the actual complex
disk ball(z,rho). The already independently established
openness/continuity of the true quotient map proves

  ball(z,rho) ≃ₜ q(ball(z,rho)),

and an ACTUAL OpenPartialHomeomorph from the original
quotient into ℂ, with target the Euclidean complex disk.
These are genuine original elliptic local COMPLEX chart
candidates, not smooth structures prescribed to fit theta.

The holomorphic compatibility of OVERLAPPING charts,
the global Mathlib ChartedSpace/IsManifold instance,
and full spin associated holomorphic section carrier
remain distinct downstream declarations.

No Lean/Lake/test/CI/Actions or new branch.
UNCOMPILED SOURCE PROOF CANDIDATES ONLY.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Concrete original lattice period separation, valid for
every b>0 and with no constraint on the real period a. -/
def originalEllipticPeriodGap (b : ℝ) : ℝ := min 1 b

theorem originalEllipticPeriodGap_pos (b : ℝ) (hb : 0 < b) :
    0 < originalEllipticPeriodGap b :=
  lt_min (by norm_num) hb

/-- A literal original complex-period lattice point which is
not zero must have magnitude at least min(1,b). -/
theorem originalEllipticPeriod_norm_lower_bound
    (a b : ℝ) (hb : 0 < b) (z : ℂ)
    (hz : z ∈ flatComplexPeriodLattice a b hb.ne')
    (hzero : z ≠ 0) :
    originalEllipticPeriodGap b ≤ ‖z‖ := by
  obtain ⟨m,n,hrepr⟩ :=
    (flatComplexPeriodLattice_mem_iff a b hb.ne' z).mp hz
  by_cases hn : n=0
  · have hm : m ≠ 0 := by
      intro h
      apply hzero
      rw [hrepr,h,hn]
      simp
    have hInt : (1:ℝ) ≤ ‖(m:ℂ)‖ := by
      rw [Complex.norm_intCast,Int.norm_eq_abs,
        ← Int.cast_abs, ← Int.cast_one]
      exact_mod_cast Int.one_le_abs hm
    calc
      originalEllipticPeriodGap b ≤ 1 := min_le_left _ _
      _ ≤ ‖(m : ℂ)‖ := hInt
      _ = ‖z‖ := by rw [hrepr,hn]; simp
  · have hnabs : (1:ℝ) ≤ |(n:ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one,Int.cast_le]
      exact Int.one_le_abs hn
    have him : z.im = b*(n:ℝ) := by
      rw [hrepr]
      simp [Complex.add_im,Complex.mul_im,
        Complex.I_re,Complex.I_im]
      ring
    calc
      originalEllipticPeriodGap b ≤ b := min_le_right _ _
      _ = b*1 := by ring
      _ ≤ b*|(n:ℝ)| :=
        mul_le_mul_of_nonneg_left hnabs hb.le
      _ = |b*(n:ℝ)| := by rw [abs_mul,abs_of_pos hb]
      _ = |z.im| := congrArg abs him |>.symm
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z

/-- Every original-base complex disk with one quarter of the
literal lattice separation is smaller than half the shortest
possible nontrivial original period. -/
def originalEllipticChartRadius (b : ℝ) : ℝ :=
  originalEllipticPeriodGap b / 4

theorem originalEllipticChartRadius_pos (b : ℝ) (hb : 0 < b) :
    0 < originalEllipticChartRadius b := by
  exact div_pos (originalEllipticPeriodGap_pos b hb) (by norm_num)

theorem originalEllipticChartRadius_twice_lt_gap
    (b : ℝ) (hb : 0 < b) :
    2*originalEllipticChartRadius b < originalEllipticPeriodGap b := by
  unfold originalEllipticChartRadius
  have h := originalEllipticPeriodGap_pos b hb
  linarith

/-- Two points of the same small ORIGINAL complex disk cannot
represent the same elliptic quotient point without being
literally equal in the original complex plane. -/
theorem originalEllipticQuotient_injective_on_disk
    (a b : ℝ) (hb : 0 < b) (center x y : ℂ)
    (hx : x ∈ Metric.ball center (originalEllipticChartRadius b))
    (hy : y ∈ Metric.ball center (originalEllipticChartRadius b))
    (hquot :
      (QuotientAddGroup.mk x : ℂ ⧸ flatComplexPeriodLattice a b hb.ne') =
        QuotientAddGroup.mk y) :
    x=y := by
  have hperiod : x-y ∈ flatComplexPeriodLattice a b hb.ne' :=
    QuotientAddGroup.eq_iff_sub_mem.mp hquot
  by_contra hne
  have hgap :=
    originalEllipticPeriod_norm_lower_bound a b hb (x-y)
      hperiod (sub_ne_zero.mpr hne)
  have hxx :
      ‖x-center‖ < originalEllipticChartRadius b := by
    simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hyy :
      ‖y-center‖ < originalEllipticChartRadius b := by
    simpa [Metric.mem_ball,dist_eq_norm] using hy
  have hsmall : ‖x-y‖ < 2*originalEllipticChartRadius b := by
    calc
      ‖x-y‖ = ‖(x-center)-(y-center)‖ := by congr 1; abel
      _ ≤ ‖x-center‖ + ‖y-center‖ := norm_sub_le _ _
      _ < originalEllipticChartRadius b +
          originalEllipticChartRadius b :=
        add_lt_add hxx hyy
      _ = 2*originalEllipticChartRadius b := by ring
  exact not_lt_of_ge hgap
    (lt_trans hsmall (originalEllipticChartRadius_twice_lt_gap b hb))

/-- The actual ORIGINAL complex-period quotient map restricted
to the small Euclidean disk is an OPEN EMBEDDING into its
genuine quotient. Both topology and injectivity are proved
from the original lattice, not inserted as chart hypotheses. -/
theorem originalEllipticDisk_isOpenEmbedding
    (a b : ℝ) (hb : 0 < b) (center : ℂ) :
    IsOpenEmbedding
      (fun z : Metric.ball center (originalEllipticChartRadius b) =>
        (QuotientAddGroup.mk z.val :
          ℂ ⧸ flatComplexPeriodLattice a b hb.ne')) := by
  let q : ℂ → ℂ ⧸ flatComplexPeriodLattice a b hb.ne' :=
    QuotientAddGroup.mk
  have hcont : Continuous
      (fun z : Metric.ball center (originalEllipticChartRadius b) =>
        q z.val) :=
    QuotientAddGroup.continuous_mk.comp continuous_subtype_val
  have hinj : Function.Injective
      (fun z : Metric.ball center (originalEllipticChartRadius b) =>
        q z.val) := by
    intro x y h
    exact Subtype.ext
      (originalEllipticQuotient_injective_on_disk a b hb
        center x.val y.val x.property y.property h)
  have hopen : IsOpenMap
      (fun z : Metric.ball center (originalEllipticChartRadius b) =>
        q z.val) :=
    (QuotientAddGroup.isOpenMap_coe :
      IsOpenMap q).restrict Metric.isOpen_ball
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    hcont hinj hopen

/-- Each original elliptic quotient point has a GENUINE
local complex disk coordinate homeomorphism, with
the quotient image an OPEN subset and its inverse given
by the unique original complex representative in that disk. -/
noncomputable def originalEllipticDiskHomeomorph
    (a b : ℝ) (hb : 0 < b) (center : ℂ) :
    Metric.ball center (originalEllipticChartRadius b) ≃ₜ
      Set.range (fun z : Metric.ball center (originalEllipticChartRadius b) =>
        (QuotientAddGroup.mk z.val :
          ℂ ⧸ flatComplexPeriodLattice a b hb.ne')) :=
  (originalEllipticDisk_isOpenEmbedding a b hb center).
    isEmbedding.toHomeomorph

/-- The SAME true original complex disk yields a partial
complex coordinate chart FROM the original elliptic quotient
TO ℂ. This is an original-object chart, not a freely imposed
homeomorphism of the abstract circle torus. -/
noncomputable def originalEllipticComplexDiskChart
    (a b : ℝ) (hb : 0 < b) (center : ℂ) :
    OpenPartialHomeomorph
      (ℂ ⧸ flatComplexPeriodLattice a b hb.ne') ℂ := by
  letI : Nonempty
      (Metric.ball center (originalEllipticChartRadius b)) :=
    ⟨⟨center,Metric.mem_ball_self (originalEllipticChartRadius_pos b hb)⟩⟩
  let q : OpenPartialHomeomorph
      (Metric.ball center (originalEllipticChartRadius b))
      (ℂ ⧸ flatComplexPeriodLattice a b hb.ne') :=
    (originalEllipticDisk_isOpenEmbedding a b hb center).
      toOpenPartialHomeomorph _
  let include : OpenPartialHomeomorph
      (Metric.ball center (originalEllipticChartRadius b)) ℂ :=
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).
      toOpenPartialHomeomorph Subtype.val
  exact q.symm.trans include

end ArithCoh.Jorgenson.ForwardFlatTorus
