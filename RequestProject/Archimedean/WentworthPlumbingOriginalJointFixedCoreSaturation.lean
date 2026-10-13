module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreOpenSlices
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointSeamSaturation

set_option autoImplicit false

/-!
# NO MOVING SEAM COLLAPSE OF ANY ORIGINAL FIXED EXTERIOR POINT

The genuine ORIGINAL relative neck is already an open
embedding. We must embed BOTH fixed original curve exterior
cores into the SAME total sewn quotient without assuming
an abstract family of analytic surfaces.

The prior source proves a crucial GEOMETRIC boundary:
a fixed original exterior point, outside the INITIAL
closed coordinate disk radius R0, can NEVER lie on a
moving physical seam of radius r(t)<R0.

It follows that such a point's class under the ACTUAL
parameter-dependent sewing quotient has a SINGLE
pre-sewing representative. This is stronger than the
old fixed-t no-collapse of points on one component:
it also excludes any cross-component seam matching.

For every t and every fixed original plus-core point
(t,p), if another total-prequotient point has the SAME
genuine sewn image, then the complex parameter is
literally the same and the entire prequotient point is
exactly the original (t,plus p). Likewise for the fixed
original minus-core point.

These explicit uniqueness theorems prove saturation of
EVERY arbitrary original fixed-core OPEN subset, not just
the entire fixed core. Therefore the source of an open
family-core chart can be proved open in the genuine
original quotient total topology, and its map is an
open embedding rather than an assumed analytic gluing
section.

All sources are original complex projective curve points;
no model annulus or artificial quotient is substituted.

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

local instance originalFixedCoreSeamPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance originalFixedCoreSeamMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Exact uniqueness of the TRUE original positive fixed
exterior's representative in the full TOTAL sewn family.

The proof uses equality of the ORIGINAL complex parameter,
same-component original quotient injectivity, and actual
physical cross-component seam EXCLUSION because the old
fixed core is outside every moving balanced circle. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreRaw_unique
    (v : P.FixedPlusCore) (y : P.TotalPreglued)
    (h : P.totalSewingProjection (P.fixedPlusCoreRaw v) =
      P.totalSewingProjection y) :
    P.fixedPlusCoreRaw v = y := by
  obtain ⟨s,u⟩ := y
  have ht : v.1 = s := congrArg Sigma.fst h
  subst s
  let pl := P.fibreData v.1.val v.1.property
  let p : pl.plus.CutPoint :=
    ⟨v.2.val,P.fixedPlusExterior_mem_recut v.1 v.2.val v.2.property⟩
  have hQ : pl.inclPlus p =
      (Quot.mk pl.seamRelation u : pl.CutGlued) :=
    sigma_mk_injective h
  cases u with
  | inl q =>
    have hp : p = q := pl.inclPlus_injective hQ
    cases hp
    rfl
  | inr q =>
    have hNoSeam :
        ¬ ∃ theta : ℝ, p = pl.plus.seamPoint theta :=
      P.fixedPlus_not_movingSeam v.1 p v.2.property
    exact False.elim
      ((pl.no_cross_collapse_off_seam p hNoSeam q) hQ)

/-- Same ORIGINAL singleton-class property for the
independently fixed negative compact-curve exterior. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreRaw_unique
    (v : P.FixedMinusCore) (y : P.TotalPreglued)
    (h : P.totalSewingProjection (P.fixedMinusCoreRaw v) =
      P.totalSewingProjection y) :
    P.fixedMinusCoreRaw v = y := by
  obtain ⟨s,u⟩ := y
  have ht : v.1 = s := congrArg Sigma.fst h
  subst s
  let pl := P.fibreData v.1.val v.1.property
  let q : pl.minus.CutPoint :=
    ⟨v.2.val,P.fixedMinusExterior_mem_recut v.1 v.2.val v.2.property⟩
  have hQ : pl.inclMinus q =
      (Quot.mk pl.seamRelation u : pl.CutGlued) :=
    sigma_mk_injective h
  cases u with
  | inl p =>
    obtain ⟨theta,hp,hq⟩ :=
      (pl.inclPlus_eq_inclMinus_iff p q).mp hQ.symm
    have hNoSeam :
        ¬ ∃ phi : ℝ, q = pl.minus.seamPoint phi :=
      P.fixedMinus_not_movingSeam v.1 q v.2.property
    exact False.elim (hNoSeam ⟨pl.t.arg-theta,hq⟩)
  | inr p =>
    have hqp : q = p := pl.inclMinus_injective hQ
    cases hqp
    rfl

/-- Membership in an ORIGINAL fixed positive ambient OPEN
slice yields a UNIQUE point of the parameter×original-
exterior domain mapping to the identical raw cut point. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRawSlice_has_source
    (U : Set P.FixedPlusCore) (y : P.TotalPreglued)
    (hy : y ∈ P.fixedPlusRawSlice U) :
    ∃ v : P.FixedPlusCore,
      v ∈ U ∧ P.fixedPlusCoreRaw v = y := by
  obtain ⟨v,hv,hAmbient⟩ := hy
  refine ⟨v,hv,?_⟩
  apply P.totalRawFixedCoordinates_injective
  exact (P.fixedPlusRaw_fixedAmbient v).trans hAmbient

/-- Analogous unique original negative fixed exterior
source for an actual parameter-dependent pre-sewing point. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusRawSlice_has_source
    (U : Set P.FixedMinusCore) (y : P.TotalPreglued)
    (hy : y ∈ P.fixedMinusRawSlice U) :
    ∃ v : P.FixedMinusCore,
      v ∈ U ∧ P.fixedMinusCoreRaw v = y := by
  obtain ⟨v,hv,hAmbient⟩ := hy
  refine ⟨v,hv,?_⟩
  apply P.totalRawFixedCoordinates_injective
  exact (P.fixedMinusRaw_fixedAmbient v).trans hAmbient

/-- Every positive original core slice is SATURATED
under the ACTUAL whole family quotient for ANY subset U
of the fixed original exterior, not just U=univ.

The unique-class theorem above makes this a direct
consequence of the true original geometric no-seam law. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRawSlice_saturated
    (U : Set P.FixedPlusCore) (x y : P.TotalPreglued)
    (hEq : P.totalSewingProjection x =
      P.totalSewingProjection y) :
    x ∈ P.fixedPlusRawSlice U ↔
      y ∈ P.fixedPlusRawSlice U := by
  constructor
  · intro hx
    obtain ⟨v,hv,hxv⟩ :=
      P.fixedPlusRawSlice_has_source U x hx
    have hVy : P.fixedPlusCoreRaw v = y :=
      P.fixedPlusCoreRaw_unique v y (hxv.trans hEq)
    rw [← hVy]
    exact ⟨v,hv,(P.fixedPlusRaw_fixedAmbient v).symm⟩
  · intro hy
    obtain ⟨v,hv,hyv⟩ :=
      P.fixedPlusRawSlice_has_source U y hy
    have hVx : P.fixedPlusCoreRaw v = x :=
      P.fixedPlusCoreRaw_unique v x (hyv.trans hEq.symm)
    rw [← hVx]
    exact ⟨v,hv,(P.fixedPlusRaw_fixedAmbient v).symm⟩

/-- The negative original core slice also remains
SATURATED under ALL varying t-seam quotient chains.
No unproved global quotient openness is assumed. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusRawSlice_saturated
    (U : Set P.FixedMinusCore) (x y : P.TotalPreglued)
    (hEq : P.totalSewingProjection x =
      P.totalSewingProjection y) :
    x ∈ P.fixedMinusRawSlice U ↔
      y ∈ P.fixedMinusRawSlice U := by
  constructor
  · intro hx
    obtain ⟨v,hv,hxv⟩ :=
      P.fixedMinusRawSlice_has_source U x hx
    have hVy : P.fixedMinusCoreRaw v = y :=
      P.fixedMinusCoreRaw_unique v y (hxv.trans hEq)
    rw [← hVy]
    exact ⟨v,hv,(P.fixedMinusRaw_fixedAmbient v).symm⟩
  · intro hy
    obtain ⟨v,hv,hyv⟩ :=
      P.fixedMinusRawSlice_has_source U y hy
    have hVx : P.fixedMinusCoreRaw v = x :=
      P.fixedMinusCoreRaw_unique v x (hyv.trans hEq.symm)
    rw [← hVx]
    exact ⟨v,hv,(P.fixedMinusRaw_fixedAmbient v).symm⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
