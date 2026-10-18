module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointRawNeckSlices
public import RequestProject.Archimedean.WentworthPlumbingOriginalTotalFamilyTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveFamily
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# The moving ORIGINAL two-curve cuts form a CLOSED set in one fixed ambient space

The original family total-prequotient was given the topology
INDUCED from a fixed ambient product
  D* × (C_plus(ℂ) ⊔ C_minus(ℂ)),
where D* is the noncentral complex smoothing parameter disk
and the two compact ORIGINAL curve point spaces are FIXED.

To prove genuine topological properness, it is NOT ENOUGH
that each fibre is compact: one must control how the cut
surfaces vary with t.

This module establishes that control directly from ORIGINAL
marked holomorphic charts. The only forbidden original
points at parameter t are the interiors of the two ORIGINAL
marked coordinate disks, with moving radius r(t)=sqrt(||t||).

Their subsets of the FIXED ambient compact-curve products
  (t,p) with p in old chart source AND
       ||old chart(p)|| < sqrt(||t||)
are OPEN, by joint continuity of the actual old chart
and the true real balanced radius. No new abstract family
of compact cut surfaces is postulated.

Hence the COMPLEMENTS (the actual varying original cut
surfaces) are CLOSED in one fixed original
D* × (C_plus ⊔ C_minus) ambient space.

The original total-prequotient's image under its concrete
fixed-ambient map is proved to be EXACTLY this closed
subset. This supplies a closed embedding of the ORIGINAL
moving-cut carrier, which is a substantive geometric
ingredient for properness over any compact parameter set.

This is only the point-set properness route; it does not
assert a holomorphic proper map or construct t=0.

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

local instance movingClosedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance movingClosedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Actual forbidden OPEN inner disk at t on the same
unchanged ORIGINAL positive compact complex curve. -/
def OriginalFixedTwoCurvePlumbing.movingPlusDeleted :
    Set (P.Parameter × ComplexRationalPoint P.plus.C σ) :=
  {x | x.2 ∈ P.plus.originalChart.source ∧
    ‖P.plus.originalChart x.2‖ < balancedRadius x.1.val}

/-- The other real original compact curve has the same
physical balanced radius and its OWN unchanged old chart. -/
def OriginalFixedTwoCurvePlumbing.movingMinusDeleted :
    Set (P.Parameter × ComplexRationalPoint P.minus.C σ) :=
  {x | x.2 ∈ P.minus.originalChart.source ∧
    ‖P.minus.originalChart x.2‖ < balancedRadius x.1.val}

/-- GENERAL mathematical producer: on a FIXED original
compact complex curve marked open partial chart, the
moving physical disk condition is OPEN in the full
complex parameter × original curve topology. -/
theorem movingDeleted_isOpen
    {X : Type*} [TopologicalSpace X]
    (chart : OpenPartialHomeomorph X ℂ)
    (P0 : Type*) [TopologicalSpace P0]
    (toT : P0 → ℂ) (hT : Continuous toT) :
    IsOpen {x : P0 × X |
      x.2 ∈ chart.source ∧
      ‖chart x.2‖ < balancedRadius (toT x.1)} := by
  let S : Set (P0 × X) :=
    {x | x.2 ∈ chart.source}
  have hS : IsOpen S :=
    chart.open_source.preimage continuous_snd
  have hCoordinate : ContinuousOn
      (fun x : P0 × X => chart x.2) S :=
    chart.continuousOn.comp
      continuous_snd.continuousOn (fun x hx => hx)
  have hNorm : ContinuousOn
      (fun x : P0 × X => ‖chart x.2‖) S :=
    continuous_norm.comp_continuousOn hCoordinate
  have hRadius : Continuous
      (fun x : P0 × X => balancedRadius (toT x.1)) :=
    balancedRadius_continuous.comp
      (hT.comp continuous_fst)
  have hPair : ContinuousOn
      (fun x : P0 × X =>
        (‖chart x.2‖, balancedRadius (toT x.1))) S :=
    hNorm.prodMk hRadius.continuousOn
  have hRel : IsOpen
      {v : ℝ × ℝ | v.1 < v.2} :=
    isOpen_lt continuous_fst continuous_snd
  exact hPair.isOpen_inter_preimage hS hRel

/-- The ORIGINAL moving positive deleted disk is open
in the fixed original parameter × compact curve product. -/
theorem OriginalFixedTwoCurvePlumbing.movingPlusDeleted_isOpen :
    IsOpen P.movingPlusDeleted := by
  exact movingDeleted_isOpen
    P.plus.originalChart P.Parameter
      Subtype.val continuous_subtype_val

/-- Ditto for the independently ORIGINAL negative curve,
using the SAME actual noncentral complex t. -/
theorem OriginalFixedTwoCurvePlumbing.movingMinusDeleted_isOpen :
    IsOpen P.movingMinusDeleted := by
  exact movingDeleted_isOpen
    P.minus.originalChart P.Parameter
      Subtype.val continuous_subtype_val

/-- ACTUAL moving cut point on the positive original
compact curve is exactly the negation of membership in
the open disk of real radius sqrt(||t||).
This is obtained directly from original recut's
UNCHANGED marked chart and log-radius identity. -/
theorem OriginalFixedTwoCurvePlumbing.plusCut_iff_not_movingDeleted
    (t : P.Parameter)
    (p : ComplexRationalPoint P.plus.C σ) :
    p ∈ (P.fibreData t.val t.property).plus.cutSet ↔
      (t,p) ∉ P.movingPlusDeleted := by
  have hr := P.exp_logRadius t.val t.property
  change
    (p ∈ P.plus.originalChart.source →
      Real.exp (P.logRadius t.val) ≤
        ‖P.plus.originalChart p‖) ↔
    ¬ (p ∈ P.plus.originalChart.source ∧
      ‖P.plus.originalChart p‖ < balancedRadius t.val)
  rw [hr]
  constructor
  · intro h ⟨hs,hlen⟩
    exact (not_lt_of_ge (h hs)) hlen
  · intro h hs
    exact le_of_not_gt (fun hlt => h ⟨hs,hlt⟩)

/-- The same exact criterion on the second unchanged
ORIGINAL compact curve. No separate cut geometry is chosen. -/
theorem OriginalFixedTwoCurvePlumbing.minusCut_iff_not_movingDeleted
    (t : P.Parameter)
    (q : ComplexRationalPoint P.minus.C σ) :
    q ∈ (P.fibreData t.val t.property).minus.cutSet ↔
      (t,q) ∉ P.movingMinusDeleted := by
  have hr := P.exp_logRadius t.val t.property
  change
    (q ∈ P.minus.originalChart.source →
      Real.exp (P.logRadius t.val) ≤
        ‖P.minus.originalChart q‖) ↔
    ¬ (q ∈ P.minus.originalChart.source ∧
      ‖P.minus.originalChart q‖ < balancedRadius t.val)
  rw [hr]
  constructor
  · intro h ⟨hs,hlen⟩
    exact (not_lt_of_ge (h hs)) hlen
  · intro h hs
    exact le_of_not_gt (fun hlt => h ⟨hs,hlt⟩)

/-- The ACTUAL kept moving-cut set of original compact
curve points in the SAME fixed ambient original parameter
product. At each t this is precisely the two original
cut carriers appearing in the sewn fibre of X_t. -/
def OriginalFixedTwoCurvePlumbing.movingAllowedFixed :
    Set P.FixedAmbient :=
  {x | match x.2 with
    | .inl p => p ∈
        (P.fibreData x.1.val x.1.property).plus.cutSet
    | .inr q => q ∈
        (P.fibreData x.1.val x.1.property).minus.cutSet}

/-- The forbidden inner disks on the original fixed
ambient parameter×(plus ⊔ minus) union together to form
an OPEN set; their complement is exactly the original
moving cut configuration. -/
def OriginalFixedTwoCurvePlumbing.movingDeletedFixed :
    Set P.FixedAmbient :=
  (P.ambientPlusInclusion '' P.movingPlusDeleted) ∪
  (P.ambientMinusInclusion '' P.movingMinusDeleted)

/-- The two original moving inner disks are jointly OPEN
inside the SAME fixed ambient original complex-curve product,
because both actual original curve summand inclusions are
open maps. -/
theorem OriginalFixedTwoCurvePlumbing.movingDeletedFixed_isOpen :
    IsOpen P.movingDeletedFixed :=
  (P.ambientPlus_isOpenMap _
    P.movingPlusDeleted_isOpen).union
    (P.ambientMinus_isOpenMap _
      P.movingMinusDeleted_isOpen)

/-- The ACTUAL allowed original two-curve moving cuts are
EXACTLY the complement of the two genuine jointly open
moving marked disks, with no auxiliary compact model. -/
theorem OriginalFixedTwoCurvePlumbing.movingAllowed_eq_compl_deleted :
    P.movingAllowedFixed = P.movingDeletedFixedᶜ := by
  ext ⟨t,x⟩
  cases x with
  | inl p =>
    simpa [OriginalFixedTwoCurvePlumbing.movingAllowedFixed,
      OriginalFixedTwoCurvePlumbing.movingDeletedFixed,
      OriginalFixedTwoCurvePlumbing.ambientPlusInclusion,
      OriginalFixedTwoCurvePlumbing.ambientMinusInclusion] using
      P.plusCut_iff_not_movingDeleted t p
  | inr q =>
    simpa [OriginalFixedTwoCurvePlumbing.movingAllowedFixed,
      OriginalFixedTwoCurvePlumbing.movingDeletedFixed,
      OriginalFixedTwoCurvePlumbing.ambientPlusInclusion,
      OriginalFixedTwoCurvePlumbing.ambientMinusInclusion] using
      P.minusCut_iff_not_movingDeleted t q

/-- The moving ORIGINAL cut carrier is CLOSED inside the
fixed original complex-curve parameter ambient product.
This is the real topological source of relative compactness. -/
theorem OriginalFixedTwoCurvePlumbing.movingAllowedFixed_isClosed :
    IsClosed P.movingAllowedFixed := by
  rw [P.movingAllowed_eq_compl_deleted]
  exact P.movingDeletedFixed_isOpen.isClosed_compl

/-- The ACTUAL original total pre-sewing family is mapped
INJECTIVELY into the FIXED original curve pair ambient
point space. Same original parameter and same original
curve point determine the literal subtype cut witnesses. -/
theorem OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates_injective :
    Function.Injective P.totalRawFixedCoordinates := by
  rintro ⟨t,u⟩ ⟨s,v⟩ h
  have ht : t = s := congrArg Prod.fst h
  subst s
  have hSide : (match u with
      | .inl p => (Sum.inl p.val :
          ComplexRationalPoint P.plus.C σ ⊕
            ComplexRationalPoint P.minus.C σ)
      | .inr q => Sum.inr q.val) =
    (match v with
      | .inl p => (Sum.inl p.val :
          ComplexRationalPoint P.plus.C σ ⊕
            ComplexRationalPoint P.minus.C σ)
      | .inr q => Sum.inr q.val) :=
    congrArg Prod.snd h
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      have hp : p = q :=
        Subtype.ext (Sum.inl.inj hSide)
      subst q
      rfl
    | inr q => exact False.elim (Sum.inl_ne_inr hSide)
  | inr p =>
    cases v with
    | inl q => exact False.elim (Sum.inr_ne_inl hSide)
    | inr q =>
      have hp : p = q :=
        Subtype.ext (Sum.inr.inj hSide)
      subst q
      rfl

/-- The old literal parameter-dependent original cut
prequotient has EXACTLY the allowed closed fixed-ambient
original-curve point set as its image. -/
theorem OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates_range :
    Set.range P.totalRawFixedCoordinates =
      P.movingAllowedFixed := by
  ext ⟨t,x⟩
  cases x with
  | inl p =>
    constructor
    · rintro ⟨⟨s,u⟩,h⟩
      have hs : s = t := congrArg Prod.fst h
      subst s
      cases u with
      | inl q =>
        have hp : q.val = p := Sum.inl.inj
          (congrArg Prod.snd h)
        subst p
        exact q.property
      | inr q => exact False.elim
          (Sum.inr_ne_inl (congrArg Prod.snd h))
    · intro hp
      exact ⟨⟨t,Sum.inl ⟨p,hp⟩⟩,rfl⟩
  | inr q =>
    constructor
    · rintro ⟨⟨s,u⟩,h⟩
      have hs : s = t := congrArg Prod.fst h
      subst s
      cases u with
      | inl p => exact False.elim
          (Sum.inl_ne_inr (congrArg Prod.snd h))
      | inr p =>
        have hq : p.val = q := Sum.inr.inj
          (congrArg Prod.snd h)
        subst q
        exact p.property
    · intro hq
      exact ⟨⟨t,Sum.inr ⟨q,hq⟩⟩,rfl⟩

/-- MAIN moving-cut closed-embedding theorem.
The actual TOTAL raw original family, with its induced
topology from the FIXED ambient complex-curve pair, is
a CLOSED TOPOLOGICAL EMBEDDING into that ambient product:
the map is injective, inducing, and its genuine original
moving-cut image was proved closed above.

This does not assert the quotient sewn family is itself
Hausdorff/holomorphic, but supplies the compact-preimage
input for topological properness over the punctured disk. -/
theorem OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates_isClosedEmbedding :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    IsClosedEmbedding P.totalRawFixedCoordinates := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  have hInd : Topology.IsInducing P.totalRawFixedCoordinates :=
    Topology.IsInducing.induced _
  have hEmb : IsEmbedding P.totalRawFixedCoordinates :=
    ⟨hInd,P.totalRawFixedCoordinates_injective⟩
  exact ⟨hEmb,by
    rw [P.totalRawFixedCoordinates_range]
    exact P.movingAllowedFixed_isClosed⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
