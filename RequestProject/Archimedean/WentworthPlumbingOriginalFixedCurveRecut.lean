module

public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-!
# RE-CUT THE SAME original compact curve fibres at every smaller radius

A major remaining gap in Wentworth's global separating family is
that the earlier two-cap plumbing data specified a new pair of
caps at EACH shrinking parameter t. That did not yet prove
there was ONE fixed pair of compact original curves whose
punctures were being opened and sewn throughout the deformation.

This source removes that mathematical ambiguity on the
geometric cut-surface level. From ONE actual original
OriginalCompactExteriorCap at logarithmic cut radius a0,
for EVERY a<=a0 it produces the ACTUAL cap at radius a
using EXACTLY the same:
  - original algebraic/projective arithmetic curve,
  - original smooth complex fibre,
  - marked original holomorphic coordinate chart,
  - original local frame partition and area density,
  - original larger auxiliary chart cutoff b.

Only the inner disk radius changes. The smaller disk's
original chart-target inclusion is proved from the original
larger disk inclusion, and a<b is inherited from a<=a0<b.

This is a real uniformity producer necessary for a family
X_t, not a replacement of the global plumbing theorem by
an abstract t-indexed collection of unrelated surfaces.

A later file specializes a to log(sqrt(||t||)) for one fixed
pair of caps, constructing all small noncentral fibres.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

/-- Recut ONE ACTUAL original compact complex-fibre curve at
ANY smaller coordinate disk, WITHOUT changing its algebraic
curve, smooth structure, chart, area density, frame data or
auxiliary outer boundary. These are definitionally reused. -/
def OriginalCompactExteriorCap.recut
    {a0 : ℝ} (cap : OriginalCompactExteriorCap σ a0)
    (a : ℝ) (ha : a ≤ a0) : OriginalCompactExteriorCap σ a where
  C := cap.C
  hSmooth := cap.hSmooth
  P := cap.P
  A := cap.A
  j := cap.j
  b := cap.b
  hab := lt_of_le_of_lt ha cap.hab
  hA := (Metric.closedBall_subset_closedBall
    (Real.exp_le_exp.mpr ha)).trans cap.hA
  hB := cap.hB

/-- A re-cut retains EXACTLY the original algebraic curve,
not a pair of isomorphic but arbitrarily supplied carriers. -/
@[simp] theorem OriginalCompactExteriorCap.recut_curve
    {a0 : ℝ} (cap : OriginalCompactExteriorCap σ a0)
    (a : ℝ) (ha : a ≤ a0) :
    (cap.recut a ha).C = cap.C := rfl

/-- The auxiliary chart-cutoff b is genuinely FIXED as
the neck radius changes. Thus shrinking t does not
silently change the harmonic outer continuation's geometry. -/
@[simp] theorem OriginalCompactExteriorCap.recut_outerRadius
    {a0 : ℝ} (cap : OriginalCompactExteriorCap σ a0)
    (a : ℝ) (ha : a ≤ a0) :
    (cap.recut a ha).b = cap.b := rfl

/-- The ORIGINAL marked holomorphic frame-subordinate chart
index is also unchanged. This is the geometric consistency
needed to form a single separating family from fixed curves. -/
@[simp] theorem OriginalCompactExteriorCap.recut_chartIndex
    {a0 : ℝ} (cap : OriginalCompactExteriorCap σ a0)
    (a : ℝ) (ha : a ≤ a0) :
    (cap.recut a ha).j = cap.j := rfl

/-- Re-cutting twice produces exactly the same original
compact cap data as cutting DIRECTLY at the smallest disk:
the radius choices have no extra geometric gauge freedom. -/
theorem OriginalCompactExteriorCap.recut_trans
    {a0 : ℝ} (cap : OriginalCompactExteriorCap σ a0)
    (a1 a2 : ℝ) (h1 : a1 ≤ a0) (h2 : a2 ≤ a1) :
    (cap.recut a1 h1).recut a2 h2 =
      cap.recut a2 (h2.trans h1) := by
  cases cap
  rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
