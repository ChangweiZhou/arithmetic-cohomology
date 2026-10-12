module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCutCaps
public import RequestProject.Archimedean.WentworthPlumbingParameterPolarSeam
public import Mathlib.Topology.Defs.Induced

set_option autoImplicit false

/-!
# THE underlying cut-and-sewn space from TWO ACTUAL original complex fibres

The previous module cut the genuine ORIGINAL compact complex-fibre
point spaces, not a disk model. This module constructs the first
global object of the separating plumbing family at ONE actual
nonzero parameter t: take the DISJOINT SUM of the two original
cut curves and impose only the genuine balanced-seam
identifications z_plus*z_minus=t.

Both cuts are made in their independently constructed original
holomorphic charts at the physical radius exp(a)=sqrt(||t||).
The plumbing seam's positive-side point is the actual inverse
chart image of r*exp(i theta); its negative-side point is the
inverse image of r*exp(i(arg(t)-theta)).

The space is represented by Lean's PRIMITIVE `Quot`, meaning
the equivalence relation is generated from these SPECIFIC
original geometric seam pairs, not postulated via a surrogate
gluing axiomatization. No other cross-component pairs are
declared equivalent. The quotient automatically includes their
reflexive/symmetric/transitive consequences.

The original complex-fibre topologies induce a concrete final
quotient topology from the sum of the TWO original cut subspaces,
and the canonical inclusion maps are continuous by construction.

IMPORTANT: This is the underlying topological boundary-sewn
candidate X_t^cut. The complex-analytic collar atlas across
the seam, local injectivity/Hausdorff separation of the
quotient, its compactness and a holomorphic family over the
punctured t-disk are NOT claimed; proving them is the active
global G1C frontier. The global metric and physical BFK jump
are further open gates.

SOURCE ONLY: no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

/-- Genuine original compact complex-fibre pair to be sewn at
one actual NONZERO plumbing parameter t, cut at the physical
balanced radius exp(a)=sqrt(||t||). No abstract replacement for
either original compact curve is allowed in this carrier. -/
structure OriginalBalancedCutPlumbing (a : ℝ) where
  plus : OriginalCompactExteriorCap σ a
  minus : OriginalCompactExteriorCap σ a
  t : ℂ
  ht : t ≠ 0
  hBalanced : Real.exp a = balancedRadius t

variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

/-- Actual two-component PRE-QUOTIENT space. Each component is
the original compact fibre cut outside its own original chart
open disk; both physical seam circles are RETAINED. -/
abbrev OriginalBalancedCutPlumbing.Preglued :
    Type _ :=
  Sum pl.plus.CutPoint pl.minus.CutPoint

/-- Generator of the physical sewing equivalence relation,
with all endpoints coming from the ORIGINAL cut compact-fibre
points.  It only matches positive to negative cap points (or
the symmetric pair), using the unique ACTUAL t phase and the
same physical balanced radius.

No points belonging to the same cut component are directly
identified by the generating relation. -/
def OriginalBalancedCutPlumbing.seamRelation :
    pl.Preglued → pl.Preglued → Prop
  | .inl p, .inr q =>
      ∃ theta : ℝ,
        p = pl.plus.seamPoint theta ∧
        q = pl.minus.seamPoint (pl.t.arg-theta)
  | .inr q, .inl p =>
      ∃ theta : ℝ,
        p = pl.plus.seamPoint theta ∧
        q = pl.minus.seamPoint (pl.t.arg-theta)
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- The actual point carrier of the topologically PLUMBED
two original compact complex fibres at the parameter t,
with precisely the circle identifications specified above.

We intentionally use `Quot`: its quotient equality is generated
by the ACTUAL chart seam relation, not an independently assumed
setoid or a freely chosen homeomorphism of abstract circles. -/
abbrev OriginalBalancedCutPlumbing.CutGlued :
    Type _ :=
  Quot pl.seamRelation

/-- Canonical inclusion of a cut ORIGINAL positive-cap point
into the constructed cut-and-sewn geometric quotient. -/
def OriginalBalancedCutPlumbing.inclPlus
    (p : pl.plus.CutPoint) : pl.CutGlued :=
  Quot.mk pl.seamRelation (.inl p)

/-- Canonical inclusion of a cut ORIGINAL negative-cap point
into the SAME quotient. -/
def OriginalBalancedCutPlumbing.inclMinus
    (q : pl.minus.CutPoint) : pl.CutGlued :=
  Quot.mk pl.seamRelation (.inr q)

/-- The original chart seam, at the original ACTUAL plumbing
parameter t, is identified by the genuine quotient's soundness
rule. No equality of underlying points on two distinct original
curves is claimed. -/
theorem OriginalBalancedCutPlumbing.inclPlus_seam_eq_inclMinus
    (theta : ℝ) :
    pl.inclPlus (pl.plus.seamPoint theta) =
      pl.inclMinus
        (pl.minus.seamPoint (pl.t.arg-theta)) := by
  exact Quot.sound ⟨theta, rfl, rfl⟩

/-- In BOTH original complex-fibre chart coordinates, the points
that were ACTUALLY identified by the new quotient satisfy
precisely z_plus*z_minus=t, not an abstract gluing equation
with a formal parameter chosen afterwards. -/
theorem OriginalBalancedCutPlumbing.seam_coordinates_product
    (theta : ℝ) :
    pl.plus.originalChart (pl.plus.seamPoint theta).val *
      pl.minus.originalChart
        (pl.minus.seamPoint (pl.t.arg-theta)).val = pl.t := by
  rw [pl.plus.seamPoint_chart, pl.minus.seamPoint_chart,
      pl.hBalanced]
  exact balanced_circlePoint_product_eq pl.t theta

/-- The two ORIGINAL chart coordinates on an identified seam
are nonzero for every noncentral t: this is the actual punctured
neck where the holomorphic coordinate transition t/z is legal. -/
theorem OriginalBalancedCutPlumbing.seam_plus_coordinate_ne_zero
    (theta : ℝ) :
    pl.plus.originalChart (pl.plus.seamPoint theta).val ≠ 0 := by
  rw [pl.plus.seamPoint_chart, pl.hBalanced]
  exact balanced_circlePoint_ne_zero pl.t pl.ht theta

/-- This is the genuine reciprocal coordinate transition
ON THE IMAGES OF THE TWO ORIGINAL CHARTS, derived directly
from the geometric quotient's seam generators. -/
theorem OriginalBalancedCutPlumbing.seam_minus_coordinate_eq_div
    (theta : ℝ) :
    pl.minus.originalChart
      (pl.minus.seamPoint (pl.t.arg-theta)).val =
      pl.t / pl.plus.originalChart
        (pl.plus.seamPoint theta).val := by
  have h := pl.seam_coordinates_product theta
  have hNonzero := pl.seam_plus_coordinate_ne_zero theta
  apply (eq_div_iff hNonzero).mpr
  simpa only [mul_comm] using h

/-- The ORIGINAL complex-fibre point sets carry their existing
topologies; the preglued space carries the sum of their TWO
actual cut-subspace topologies. The PLUMBED quotient receives
the canonical FINAL topology from the concrete quotient map.

This does not assert Hausdorffness or a complex-manifold atlas;
those depend on a noncollapse theorem and holomorphic collars. -/
noncomputable def OriginalBalancedCutPlumbing.gluedTopology :
    TopologicalSpace pl.CutGlued := by
  letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  exact TopologicalSpace.coinduced
    (fun p : pl.Preglued => Quot.mk pl.seamRelation p)
    (inferInstance : TopologicalSpace pl.Preglued)

/-- By DEFINITION of the final topology, the actual original
cut-to-glued quotient projection is continuous. The quotient
map is built from the genuine original complex-fibre cut points. -/
theorem OriginalBalancedCutPlumbing.continuous_quotient_projection :
    letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
      complexRationalPointTopology pl.plus.C σ
    letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
      complexRationalPointTopology pl.minus.C σ
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    Continuous (fun p : pl.Preglued => Quot.mk pl.seamRelation p) := by
  intro
  intro
  intro
  exact continuous_coinduced_rng

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
