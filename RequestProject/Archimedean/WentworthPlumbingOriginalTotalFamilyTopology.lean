module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalIsManifold
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# ONE JOINT TOPOLOGY on the ORIGINAL parameter-varying cut-and-sewn family

The original separating-plumbing source now constructs for
every nonzero small t an ACTUAL compact Hausdorff complex
analytic sewn fibre (source-level C^ω IsManifold candidate)
from one fixed pair of original smooth projective complex
curve fibres and their unchanged marked coordinate charts.

Previously the family total carrier was only a dependent
Sigma of these separate fixed-t original quotient fibres,
without ANY compatible topology varying in t. This was the
first missing mathematical step at G1C-3.

We now construct a genuine TOPOLOGY on its full dependent
point carrier, using the ORIGINAL fixed complex curves
and ACTUAL varying radius, not a disjoint-union topology
of independent t-fibres.

Step 1: form the parameter-dependent PRE-QUOTIENT carrier
    Σ (t : punctured complex disk),
      (actual positive cut(t) ⊕ actual negative cut(t)).
This already records the nontrivial moving geometric
inequalities |original_chart(point)|>=sqrt(|t|).

Step 2: map that entire prequotient into the SAME fixed
ambient topological space
    (punctured complex parameter disk) ×
       (positive ORIGINAL complex fibre ⊕
        negative ORIGINAL complex fibre),
using the actual old complex rational points. Give it the
induced topology. Thus nearby parameters and points are
compared inside the fixed original compact complex curves,
not unrelated fibrewise topologies.

Step 3: send (t, original-cut-point) to the ACTUAL old
fibrewise quotient class [(t,point)] determined by the
previously proved ORIGINAL seam equation zw=t. Give the
dependent total sewn carrier the FINAL quotient topology.

Step 4: prove the original full quotient map is continuous
and surjective and, crucially, the original parameter map
    π : total sewn family -> complex t
is CONTINUOUS for this concrete jointly varying topology.

This removes the mathematical defect of equipping the
total family with a mere independent Sigma/discrete
fibre topology. It does NOT yet prove the resulting map
is proper, smooth, holomorphic, flat, or has an analytic
complex surface structure. Those require jointly open
original core and neck CHARTS in (t,z) and a stable central
nodal t=0 fibre. Do not infer those from continuity of π.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance totalOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance totalOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The moving ORIGINAL pre-sewing cut point carrier, with
one genuinely complex parameter and the exact original
positive or negative compact-fibre cut at the PHYSICAL
balanced radius a(t)=log(sqrt(||t||)). -/
abbrev OriginalFixedTwoCurvePlumbing.TotalPreglued : Type _ :=
  Σ t : P.Parameter,
    (P.fibreData t.val t.property).Preglued

/-- The FIXED original ambient product in which ALL parameter-
dependent moving cuts live. Its two complex-curve carriers
are literally the same original projective fibres at EVERY t,
not independently chosen isomorphic replacements. -/
abbrev OriginalFixedTwoCurvePlumbing.FixedAmbient : Type _ :=
  P.Parameter ×
    (ComplexRationalPoint P.plus.C σ ⊕
      ComplexRationalPoint P.minus.C σ)

/-- The actual ORIGINAL total-prequotient point is mapped
into the FIXED pair of original compact complex-curve carriers,
keeping its SAME true complex parameter t and forgetting
only the cut-membership proof. -/
def OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates
    (x : P.TotalPreglued) : P.FixedAmbient :=
  (x.1,
    match x.2 with
    | .inl p => .inl p.val
    | .inr q => .inr q.val)

/-- This is the correct JOINT prequotient topology varying
with both the ORIGINAL complex smoothing parameter and the
original complex curve point. It is INDUCED from one fixed
ambient parameter × original-curve point space, not a coproduct
of independently topologized geometric fibres. -/
noncomputable def OriginalFixedTwoCurvePlumbing.totalRawTopology :
    TopologicalSpace P.TotalPreglued :=
  TopologicalSpace.induced P.totalRawFixedCoordinates inferInstance

/-- The genuine ORIGINAL parameter-dependent quotient map:
the cut original-curve point at t is sent into the OLD
constructed actual fibre of the same t, with equivalence
defined by the real holomorphic plumbing seam z_+ z_-=t. -/
def OriginalFixedTwoCurvePlumbing.totalSewingProjection :
    P.TotalPreglued → P.TotalPoints
  | ⟨t,x⟩ =>
      ⟨t,Quot.mk (P.fibreData t.val t.property).seamRelation x⟩

/-- One NON-FIBREWISE topology on the previously constructed
dependent total point carrier of the sewn family, obtained
as the FINAL topology for the actual original varying-cut
sewing quotient, from the JOINT induced fixed ambient
topology above. -/
noncomputable def OriginalFixedTwoCurvePlumbing.totalSewnTopology :
    TopologicalSpace P.TotalPoints :=
  TopologicalSpace.coinduced P.totalSewingProjection
    P.totalRawTopology

/-- The original full parameter-dependent sewing projection
is continuous BY ITS FINAL TOPOLOGY CONSTRUCTION. There is no
postulated topology or abstract "continuous gluing" input. -/
theorem OriginalFixedTwoCurvePlumbing.totalSewingProjection_continuous :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous P.totalSewingProjection := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact continuous_coinduced_rng

/-- Every point of the ORIGINAL parameter-dependent sewn
total family has an actual original plus- or minus-curve
representative at the SAME true complex parameter. -/
theorem OriginalFixedTwoCurvePlumbing.totalSewingProjection_surjective :
    Function.Surjective P.totalSewingProjection := by
  rintro ⟨t,y⟩
  induction y using Quot.ind with
  | _ x => exact ⟨⟨t,x⟩,rfl⟩

/-- The parameter of an ORIGINAL varying-cut prequotient
point is the SAME complex parameter under the ORIGINAL
fixed ambient inclusion. -/
theorem OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates_parameter
    (x : P.TotalPreglued) :
    (P.totalRawFixedCoordinates x).1 = x.1 := rfl

/-- The ACTUAL complex smoothing parameter is continuous
on the moving ORIGINAL prequotient topology. This uses
the previously constructed fixed original ambient curves
to make sense of simultaneous variation of t and the
underlying old complex curve point. -/
theorem OriginalFixedTwoCurvePlumbing.totalRaw_parameter_continuous :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    Continuous (fun x : P.TotalPreglued => (x.1.val : ℂ)) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  have hAmbient :
      Continuous P.totalRawFixedCoordinates :=
    continuous_induced_dom
  have hT :
      Continuous (fun x : P.TotalPreglued => x.1) := by
    convert continuous_fst.comp hAmbient using 1
  exact continuous_subtype_val.comp hT

/-- The true plumbing parameter is unchanged by the TOTAL
original sewing quotient: π([(t,original-point)]) = t.
This is the algebraic compatibility needed to descend
continuous variation from the original fixed ambient
complex-curve product through sewing. -/
theorem OriginalFixedTwoCurvePlumbing.parameterProjection_sewing
    (x : P.TotalPreglued) :
    P.parameterProjection (P.totalSewingProjection x) =
      x.1.val := rfl

/-- MAIN new G1C-3 TOTAL-FAMILY TOPOLOGY ENDPOINT:
the projection of the ACTUAL jointly topologized original
two-curve cut-and-sewn total family to its genuine punctured
complex plumbing parameter disk is CONTINUOUS.

It is proved by the universal property of the ORIGINAL
parameter-dependent final quotient topology and the
continuous parameter coordinate in the FIXED original
ambient product. There is no abstract family topological
space or supplied continuous projection hypothesis.

Continuity alone does NOT imply holomorphicity, properness,
smoothness, flatness or the existence of a nodal t=0 fibre. -/
theorem OriginalFixedTwoCurvePlumbing.parameterProjection_continuous :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous P.parameterProjection := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  apply (continuous_coinduced_dom).mpr
  simpa only [Function.comp_def,
    P.parameterProjection_sewing] using
    P.totalRaw_parameter_continuous

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
