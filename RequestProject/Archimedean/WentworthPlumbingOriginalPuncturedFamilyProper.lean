module

public import RequestProject.Archimedean.WentworthPlumbingOriginalMovingCutClosed
public import RequestProject.Archimedean.WentworthPlumbingOriginalTotalFamilyTopology
public import RequestProject.Archimedean.ComplexFibreCompact
public import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# TOPOLOGICAL PROPERNESS of the TRUE ORIGINAL noncentral plumbing family

Earlier original geometric source:
- TWO FIXED actual projective smooth complex-fibre curve carriers,
  each independently proved COMPACT in the arithmetic-cohomology
  project, not postulated as an abstract compact model;
- an ACTUAL parameter-dependent original cut carrier, with
  the SAME physical radius r(t)=sqrt(||t||), continuously
  varying in the true complex parameter t;
- an induced topology from the one fixed ambient product
  D* × (C_plus(ℂ) ⊔ C_minus(ℂ));
- a genuine final quotient topology on the sewn dependent
  total family, with surjective continuous original sewing
  map and parameter-preserving seam equation z_plus*z_minus=t;
- the original raw moving cut is CLOSED in that fixed ambient
  product, with a CLOSED EMBEDDING proved from the literal
  moving disk geometry.

A continuous family with individually compact fibres is
not necessarily PROPER. We now prove the stronger global
compact-preimage statement over the entire PUNCTURED
original parameter disk, without assuming a holomorphic
total surface or a fibrewise compactness upgrade:

For EVERY COMPACT subset K of the true original complex
parameter subtype D*, the total family subset
   {x : X^× | parameter(x)∈K}
is COMPACT in the ACTUAL jointly varying sewn topology.

Proof: K × (C_plus(ℂ) ⊔ C_minus(ℂ)) is compact because
the two original projective smooth complex-fibre point
spaces are compact. Intersect with the previously proved
CLOSED original moving-cut subspace. Its original raw
preimage is compact by the CLOSED EMBEDDING theorem.
Finally map it continuously through the REAL parameter-
preserving sewn quotient. Surjectivity shows that image is
EXACTLY the total family subset over K.

The same statement is formulated for any compact K⊂ℂ
contained in the original allowed punctured disk.

This is a substantial genuine TOPLOGICAL properness
producer, NOT yet a proof of a proper HOLOMORPHIC map
or a stable nodal t=0 model. To obtain those one still
needs the original total holomorphic core chart atlas,
joint relative analytic transitions and central node.

SOURCE ONLY. No Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance properPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance properMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The FIXED ORIGINAL two-curve point SUM is COMPACT,
because both projective smooth complex-fibre rational-point
spaces are already proved compact independently.
This is NOT an external 'CompactSpace X_t' assumption. -/
theorem OriginalFixedTwoCurvePlumbing.originalFixedCurveSum_compact :
    CompactSpace
      (ComplexRationalPoint P.plus.C σ ⊕
       ComplexRationalPoint P.minus.C σ) := by
  letI : CompactSpace (ComplexRationalPoint P.plus.C σ) :=
    complexRationalPoint_compactSpace P.plus.C σ
  letI : CompactSpace (ComplexRationalPoint P.minus.C σ) :=
    complexRationalPoint_compactSpace P.minus.C σ
  infer_instance

/-- The product of ANY genuinely compact parameter subset
K⊂D* with the fixed two ORIGINAL compact curves is itself
compact inside the original family ambient space. -/
theorem OriginalFixedTwoCurvePlumbing.compact_parameter_fixedAmbient
    (D : Set P.Parameter) (hD : IsCompact D) :
    IsCompact {x : P.FixedAmbient | x.1 ∈ D} := by
  letI : CompactSpace
      (ComplexRationalPoint P.plus.C σ ⊕
       ComplexRationalPoint P.minus.C σ) :=
    P.originalFixedCurveSum_compact
  have hProduct :
      IsCompact (D ×ˢ
        (Set.univ :
          Set (ComplexRationalPoint P.plus.C σ ⊕
               ComplexRationalPoint P.minus.C σ))) :=
    hD.prod isCompact_univ
  simpa only [Set.prod, Set.mem_setOf_eq, Set.mem_univ,
    and_true] using hProduct

/-- The ACTUAL original raw moving-cut pre-sewing family
over any COMPACT parameter subset is COMPACT in the
JOINT original fixed-curve induced topology.
The proof uses the previously constructed CLOSED EMBEDDING
of the original moving-cut subset into the fixed product,
not isolated fibrewise compactness. -/
theorem OriginalFixedTwoCurvePlumbing.totalRaw_parameterCompact_preimage
    (D : Set P.Parameter) (hD : IsCompact D) :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    IsCompact {x : P.TotalPreglued | x.1 ∈ D} := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  have hCompactAmbient :
      IsCompact {x : P.FixedAmbient | x.1 ∈ D} :=
    P.compact_parameter_fixedAmbient D hD
  have hPre :
      IsCompact
        (P.totalRawFixedCoordinates ⁻¹'
          {x : P.FixedAmbient | x.1 ∈ D}) :=
    P.totalRawFixedCoordinates_isClosedEmbedding.isCompact_preimage
      hCompactAmbient
  convert hPre using 1
  ext x
  exact Iff.rfl

/-- The ACTUAL image of the compact raw moving-cut subset
over parameter set D is exactly the corresponding total
sewn family subset. Neither the true complex parameter
nor the original curve point is changed by sewing. -/
theorem OriginalFixedTwoCurvePlumbing.total_sewn_preimage_eq_raw_image
    (D : Set P.Parameter) :
    {y : P.TotalPoints | y.1 ∈ D} =
      P.totalSewingProjection ''
        {x : P.TotalPreglued | x.1 ∈ D} := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ :=
      P.totalSewingProjection_surjective y
    refine ⟨x,?_,hx⟩
    rw [← hx] at hy
    exact hy
  · rintro ⟨x,hx,rfl⟩
    exact hx

/-- MAIN G1C-3 ORIGINAL RELATIVE TOPOLOGICAL PROPERNESS:
for EVERY compact K in the PUNCTURED complex parameter
disk, its ENTIRE preimage in the newly jointly topologized
actual sewn total family is compact.

The proof is the continuous original physical sewing image
of the actual CLOSED subset of K×(TWO FIXED compact curves).
It is stronger than 'all fibres compact', but does NOT
declare the map holomorphic or include t=0. -/
theorem OriginalFixedTwoCurvePlumbing.totalSewn_parameterCompact_preimage
    (D : Set P.Parameter) (hD : IsCompact D) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsCompact {y : P.TotalPoints | y.1 ∈ D} := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  have hRaw : IsCompact
      {x : P.TotalPreglued | x.1 ∈ D} :=
    P.totalRaw_parameterCompact_preimage D hD
  have hImage :=
    hRaw.image P.totalSewingProjection_continuous
  rw [P.total_sewn_preimage_eq_raw_image]
  exact hImage

/-- A compact parameter set in the ACTUAL complex plane,
lying entirely in the allowed original punctured parameter
disk, has a compact lift to the original parameter subtype.
No closedness of the entire punctured disk is required. -/
theorem OriginalFixedTwoCurvePlumbing.admissibleCompact_paramSubtype
    (D : Set ℂ) (hD : IsCompact D)
    (hSub : D ⊆ {t : ℂ | P.admissible t}) :
    IsCompact {t : P.Parameter | t.val ∈ D} := by
  apply Subtype.isCompact_iff.mpr
  have hImage :
      (Subtype.val '' {t : P.Parameter | t.val ∈ D} : Set ℂ) = D := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro ht
      exact ⟨⟨t,hSub ht⟩,ht,rfl⟩
  rw [hImage]
  exact hD

/-- The actual family projection to the ORIGINAL COMPLEX
number t has COMPACT PREIMAGES for every compact complex
parameter subset contained in the allowed noncentral disk.
This is the precise point-set properness condition relevant
to the original separating plumbing family over D*. -/
theorem OriginalFixedTwoCurvePlumbing.parameterProjection_compactPreimage
    (D : Set ℂ) (hD : IsCompact D)
    (hSub : D ⊆ {t : ℂ | P.admissible t}) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsCompact {y : P.TotalPoints | P.parameterProjection y ∈ D} := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let DD : Set P.Parameter := {t | t.val ∈ D}
  have hDD : IsCompact DD :=
    P.admissibleCompact_paramSubtype D hD hSub
  have hPre : IsCompact {y : P.TotalPoints | y.1 ∈ DD} :=
    P.totalSewn_parameterCompact_preimage DD hDD
  exact hPre

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
