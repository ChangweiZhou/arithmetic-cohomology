module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawReciprocalContinuousOn
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewing
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawClosedCompact
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# EXACT REMAINING PROPERNESS THEOREM FOR THE ORIGINAL PHYSICAL SEWING MAP

The original unpunctured separating family now has source-level
constructions of:
  - ONE CLOSED full-disk moving-cut RAW source in a fixed product
    of the two ORIGINAL compact projective complex curves;
  - compact RAW parameter preimages over EVERY compact K⊂D,
    including K containing t=0;
  - the literal full RAW→SEWN physical quotient map to the
    CORRECTED five-source extended family;
  - exact parameter preservation, old nonzero physical sewing
    compatibility, original central two-curve marked Quot
    compatibility and SURJECTIVITY of that exact map;
  - continuous RAW sewing on the entire OPEN noncentral stratum;
  - continuous RAW sewing on the central closed stratum separately;
  - the physical reciprocal wedge estimate
        ||t/z||≤||z||, ||t/w||≤||w||
    and an ACTUAL filter-level continuity theorem for the
    extended reciprocal on the ENTIRE retained wedge.

The mathematical issue separating these source results from
PROPERNESS is ONE SPECIFIC nontrivial theorem:
  Continuous P.fullRawSewing
for the ACTUAL corrected full-disk raw and sewn topologies,
including the original shrinking physical seam at t=0.

This module identifies the global properness endpoint EXACTLY.
For arbitrary D⊂FullParameter, the REAL full sewn inverse image
of the parameter values in D equals the image under the actual
surjective physical fullRawSewing map of the REAL raw inverse
image over D. This is proved with the original parameter laws,
not provided as an abstract relative compactness assumption.

For compact D, the raw inverse image is already source-proved
COMPACT without any global sewing continuity hypothesis.
IF one supplies a proof of continuity of THIS EXACT
original `P.fullRawSewing`, its image is compact, giving
the entire genuine original sewn parameter preimage compact
over ANY compact base D, including subsets accumulating at zero.

The conditional source theorem below does NOT label global
properness solved: its single hypothesis is precisely the
currently missing original shrinking-seam continuity theorem.
This is a concrete target reduction, not a free properness
input on an unrelated family.

SOURCE ONLY. No Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance rawProperPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance rawProperMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance rawProperRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance rawProperSewnTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- A compact set of complex smoothing parameters contained
in the actual original FULL disk has a COMPACT pullback to
the original full parameter subtype, even if it contains zero. -/
theorem OriginalFixedTwoCurvePlumbing.fullParameterCompact_lift
    (D : Set ℂ)
    (hD : IsCompact D)
    (hSub : D ⊆ {t : ℂ | P.fullAdmissible t}) :
    IsCompact {t : P.FullParameter | t.val ∈ D} := by
  apply Subtype.isCompact_iff.mpr
  have hImage :
      (Subtype.val '' {t : P.FullParameter | t.val ∈ D} :
        Set ℂ) = D := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro ht
      exact ⟨⟨t,hSub ht⟩,ht,rfl⟩
  rw [hImage]
  exact hD

/-- The ACTUAL full extended sewn parameter inverse image
over ANY full-disk parameter set D is EXACTLY the physical
image of the corresponding original full raw cut family,
using the actual surjective sewing map and unchanged t. -/
theorem OriginalFixedTwoCurvePlumbing.fullSewn_parameterPreimage_eq_rawImage
    (D : Set P.FullParameter) :
    {y : P.ExtendedPoints |
      P.extendedParameter y ∈
        (Subtype.val '' D : Set ℂ)} =
      P.fullRawSewing ''
        {x : P.FullRawPoints | x.val.1 ∈ D} := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := P.fullRawSewing_surjective y
    obtain ⟨t,ht,htValue⟩ := hy
    have hVal : P.fullRawParameter x = t.val := by
      rw [← hx,P.fullRawSewing_parameter]
      exact htValue.symm
    have hBase : x.val.1 = t := Subtype.ext hVal
    refine ⟨x,?_,hx⟩
    rw [hBase]
    exact ht
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.val.1,hx,?_⟩
    exact P.fullRawSewing_parameter x

/-- EXACT physical global relative properness ENDPOINT with
ONE stated unproved premise: CONTINUITY of the specific
previously constructed original full-disk RAW sewing map
across the actual shrinking physical seam.

All other topological compactness steps are sourced from
the TWO FIXED original compact projective complex curves,
the CLOSED physical moving cuts, parameter preservation,
and proven raw sewing surjectivity. This should be used
ONLY once the missing continuity premise is discharged. -/
theorem OriginalFixedTwoCurvePlumbing.fullSewn_compactPreimage_of_continuousRaw
    (hSew : Continuous P.fullRawSewing)
    (D : Set P.FullParameter)
    (hD : IsCompact D) :
    IsCompact {y : P.ExtendedPoints |
      P.extendedParameter y ∈ (Subtype.val '' D : Set ℂ)} := by
  have hRaw : IsCompact
      {x : P.FullRawPoints | x.val.1 ∈ D} :=
    P.fullRaw_compact_over D hD
  have hImage := hRaw.image hSew
  rw [P.fullSewn_parameterPreimage_eq_rawImage]
  exact hImage

/-- Express the same mathematically precise conditional
compact-preimage result for compact parameter sets in the
ACTUAL COMPLEX PLANE whose support lies in the full disk,
including sets containing the ORIGINAL central node value. -/
theorem OriginalFixedTwoCurvePlumbing.fullProjection_compactPreimage_of_continuousRaw
    (hSew : Continuous P.fullRawSewing)
    (D : Set ℂ) (hD : IsCompact D)
    (hSub : D ⊆ {t : ℂ | P.fullAdmissible t}) :
    IsCompact {y : P.ExtendedPoints |
      P.extendedParameter y ∈ D} := by
  let DD : Set P.FullParameter := {t | t.val ∈ D}
  have hDD : IsCompact DD :=
    P.fullParameterCompact_lift D hD hSub
  have hCompact :=
    P.fullSewn_compactPreimage_of_continuousRaw hSew DD hDD
  have hImage :
      (Subtype.val '' DD : Set ℂ) = D := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro ht
      exact ⟨⟨t,hSub ht⟩,ht,rfl⟩
  simpa only [hImage] using hCompact

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
