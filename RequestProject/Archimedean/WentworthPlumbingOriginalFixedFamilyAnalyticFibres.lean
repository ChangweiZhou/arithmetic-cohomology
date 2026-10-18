module

public import RequestProject.Archimedean.WentworthPlumbingOriginalTotalFamilyTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalIsManifold
public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedFamilyCompactness

set_option autoImplicit false

/-!
# Genuine complex-analytic ORIGINAL fibres INSIDE the joint sewn t-family

The fixed pair of original smooth projective complex curves now
supplies a whole punctured-disk family of genuine compact
Hausdorff complex-analytic sewn fibres (source-only IsManifold
theorems), and the previous source constructed ONE joint
topology on the dependent total family from the original
fixed ambient curve points and the actual t-dependent seam.

This file supplies three necessary interfaces:

1. FOR EVERY actual nonzero admissible t, the previously
   constructed fibre X_t^cut carries the ORIGINAL sewn
   complex-analytic C^ω IsManifold structure, with actual
   chosen curve charts and genuine reciprocal neck.

2. That same original fibre is compact and Hausdorff for
   the SAME original quotient topology, not an independently
   chosen model surface topology.

3. The actual fibre inclusion into the newly joint-topologized
   family is CONTINUOUS. Proof: the cut fibre's original
   prequotient has its own true original complex-curve
   subspace topology. Its map to the new total prequotient
   is continuous because the fixed original pair of curve
   point maps and constant original t are continuous in
   the fixed ambient product. The genuine original final
   quotient topology then descends that continuity to
   the actual glued complex fibre.

The resulting parameter projection on each embedded fibre
is the CONSTANT true complex parameter t, as expected for
a genuine family over the punctured disk.

These claims are mathematically stronger than a mere
t-indexed set of compact curves. They still do NOT show
that each fibre inclusion is a TOPOLOGICAL EMBEDDING into
the joint total-space topology (rather than just continuous),
nor that the total family is a proper holomorphic/smooth
map; the latter require local relative complex-analytic
charts, an original neck map varying jointly with t, and
a stable nodal central t=0 fibre.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology Manifold

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance familyAnalyticPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance familyAnalyticMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Every nonzero original sewn compact fibre of the SAME
original marked pair has the already SOURCE-CONSTRUCTED
complex-analytic C^ω IsManifold structure. No family-level
holomorphic assumption is used to infer this. -/
theorem OriginalFixedTwoCurvePlumbing.fibre_isManifold
    (t : P.Parameter) :
    let pl := P.fibreData t.val t.property
    letI : TopologicalSpace (P.Fibre t) :=
      pl.gluedTopology
    letI : ChartedSpace ℂ (P.Fibre t) :=
      pl.originalSewnChartedSpace
    IsManifold (modelWithCornersSelf ℂ ℂ) ω
      (P.Fibre t) := by
  let pl := P.fibreData t.val t.property
  letI : TopologicalSpace (P.Fibre t) :=
    pl.gluedTopology
  letI : ChartedSpace ℂ (P.Fibre t) :=
    pl.originalSewnChartedSpace
  exact pl.originalSewn_isManifold

/-- Original fixed pair: every constructed nonzero sewn
compact fibre is ACTUALLY compact and Hausdorff in the SAME
original quotient topology that carries its genuine
complex-analytic chosen/sewn-necks charts. -/
theorem OriginalFixedTwoCurvePlumbing.fibre_compact_t2
    (t : P.Parameter) :
    let pl := P.fibreData t.val t.property
    letI : TopologicalSpace (P.Fibre t) := pl.gluedTopology
    CompactSpace (P.Fibre t) ∧ T2Space (P.Fibre t) :=
  let pl := P.fibreData t.val t.property
  ⟨pl.glued_compactSpace, pl.glued_t2Space⟩

/-- The fibrewise ACTUAL original cut point is placed in
the new joint total pre-sewing family at the SAME parameter t.
It changes no original compact-curve point or sewing relation. -/
def OriginalFixedTwoCurvePlumbing.fibreRawIntoTotal
    (t : P.Parameter) :
    (P.fibreData t.val t.property).Preglued →
      P.TotalPreglued :=
  fun x => ⟨t,x⟩

/-- The fibrewise actual sewn quotient point is a point of
the full jointly topologized t-dependent family, with the
SAME original complex parameter. -/
def OriginalFixedTwoCurvePlumbing.fibreIntoTotal
    (t : P.Parameter) :
    P.Fibre t → P.TotalPoints :=
  fun x => ⟨t,x⟩

/-- The direct ORIGINAL point inclusion of one fixed-t raw
cut surface into the total moving-cut prequotient is
CONTINUOUS in the topology induced from ONE fixed pair
of actual complex-curve point spaces. No topology on a
detached abstract annulus is supplied. -/
theorem OriginalFixedTwoCurvePlumbing.fibreRawIntoTotal_continuous
    (t : P.Parameter) :
    letI : TopologicalSpace
      (ComplexRationalPoint (P.fibreData t.val t.property).plus.C σ) :=
        complexRationalPointTopology
          (P.fibreData t.val t.property).plus.C σ
    letI : TopologicalSpace
      (ComplexRationalPoint (P.fibreData t.val t.property).minus.C σ) :=
        complexRationalPointTopology
          (P.fibreData t.val t.property).minus.C σ
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    Continuous (P.fibreRawIntoTotal t) := by
  let pl := P.fibreData t.val t.property
  letI : TopologicalSpace
      (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace
      (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  have hPlus : Continuous
      (fun u : pl.plus.CutPoint =>
        (t, Sum.inl u.val : P.FixedAmbient)) := by
    exact continuous_const.prodMk
      (continuous_inl.comp continuous_subtype_val)
  have hMinus : Continuous
      (fun u : pl.minus.CutPoint =>
        (t, Sum.inr u.val : P.FixedAmbient)) := by
    exact continuous_const.prodMk
      (continuous_inr.comp continuous_subtype_val)
  have hFixed :
      Continuous
        (fun x : pl.Preglued =>
          P.totalRawFixedCoordinates
            (P.fibreRawIntoTotal t x)) := by
    exact hPlus.sum_elim hMinus
  exact (continuous_induced_rng).mpr hFixed

/-- Actual compatibility of the old fibrewise sewing map
with the newly constructed total-family original sewing
map; their parameter is unchanged and the old quotient
class is embedded literally in the global dependent Sigma. -/
theorem OriginalFixedTwoCurvePlumbing.fibreIntoTotal_sewing
    (t : P.Parameter)
    (x : (P.fibreData t.val t.property).Preglued) :
    P.fibreIntoTotal t
      (Quot.mk (P.fibreData t.val t.property).seamRelation x) =
    P.totalSewingProjection (P.fibreRawIntoTotal t x) := rfl

/-- The ACTUAL fixed-t original sewn compact analytic fibre
maps CONTINUOUSLY into the JOINT sewn t-family topology,
using the original curve inclusion before sewing and both
true quotient universal properties.

This is a substantive interface to the future holomorphic
proper family, not an assumed continuous family embedding.
Full topological-embedding compatibility and relative
holomorphic charts remain separate mathematical gates. -/
theorem OriginalFixedTwoCurvePlumbing.fibreIntoTotal_continuous
    (t : P.Parameter) :
    let pl := P.fibreData t.val t.property
    letI : TopologicalSpace (P.Fibre t) := pl.gluedTopology
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous (P.fibreIntoTotal t) := by
  let pl := P.fibreData t.val t.property
  letI : TopologicalSpace
      (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace
      (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  letI : TopologicalSpace (P.Fibre t) := pl.gluedTopology
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  have hPre : Continuous
      (fun x : pl.Preglued =>
        P.totalSewingProjection
          (P.fibreRawIntoTotal t x)) :=
    P.totalSewingProjection_continuous.comp
      (P.fibreRawIntoTotal_continuous t)
  apply (continuous_coinduced_dom).mpr
  simpa only [Function.comp_def,
    P.fibreIntoTotal_sewing] using hPre

/-- The ORIGINAL complex smoothing parameter of any point
in a fixed-t fibre of the joint family is literally t.
This fixes the referent of the future relative holomorphic
projection without asserting it is already holomorphic. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_fibreIntoTotal
    (t : P.Parameter) (x : P.Fibre t) :
    P.parameterProjection (P.fibreIntoTotal t x) = t.val := rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
