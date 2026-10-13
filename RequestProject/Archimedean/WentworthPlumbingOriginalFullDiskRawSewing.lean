module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawFibreComparison
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCarrier
public import RequestProject.Archimedean.WentworthPlumbingOriginalTotalFamilyTopology

set_option autoImplicit false

/-!
# ONE PHYSICAL RAW-TO-SEWN MAP FOR THE ORIGINAL FULL t-DISK FAMILY

The preceding modules built ONE CLOSED original moving-cut raw
point carrier over the FULL complex disk, with compact inverse
images over EVERY compact base set including t=0. Its noncentral
fibres equal the TRUE old physical cutSet carriers, and at t=0
its two original compact projective curves are entirely uncut.

We now define the physically intended sewing map on EVERY
original full raw curve point, with NO choice of abstract model
fibre or chart:
  t≠0: use the EXACT old original CutGlued quotient class
        of this same original curve point at this same t;
  t=0: use the ACTUAL primitive original two-full-curve
        marked-node Quot of this same original curve point.

The full raw carrier contains both old marked centers at zero;
they map to precisely one common central nodal quotient class.
At nonzero t only the OLD original physical seam pairing
is collapsed by the previously constructed sewn quotient.

The map preserves the LITERAL complex smoothing parameter.
Furthermore, the full original noncentral raw family embeds
set-theoretically in this new full raw carrier with its
previous cut witnesses; the full sewing map on its image is
EXACTLY `oldIntoExtended ∘ totalSewingProjection`.

Every original central point is also in the image of the FULL
raw sewing map (because BOTH complete original curves survive
at t=0). Combined with the previous old noncentral total
sewing surjectivity, this constructs a SURJECTIVE map onto
the actual corrected extended original sewn point carrier.

**Certification boundary:** no continuity is claimed yet.
The next genuine global geometric gap is proving this raw
map jointly CONTINUOUS across t=0 for the REPAIRED five-source
total topology, especially as the real balanced seam shrinks.
Only then can the previously proved compact FULL raw preimages
descend to compact sewn preimages and properness.

SOURCE ONLY; no Lean/lake compilation, GitHub CI/Actions,
assumption-provenance audit, or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullSewPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullSewMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- REAL physical sewing of the original full raw moving
cut family into the actual original extended point carrier,
with the old reciprocal seam at nonzero t and the old
marked-node two-full-curve Quot at zero. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullRawSewing
    (x : P.FullRawPoints) : P.ExtendedPoints := by
  obtain ⟨⟨t,v⟩,hAllowed⟩ := x
  by_cases ht : t.val = 0
  · cases v with
    | inl p => exact Sum.inr (P.centralPlus p)
    | inr q => exact Sum.inr (P.centralMinus q)
  · let u : P.Parameter := ⟨t.val,⟨ht,t.property⟩⟩
    have hSame : P.noncentralToFull u = t := Subtype.ext rfl
    cases v with
    | inl p =>
      have hOld :
          p ∈ (P.fibreData u.val u.property).plus.cutSet :=
        (P.fullAllowed_plus_iff_oldCut u p).mp
          (by simpa only [hSame] using hAllowed)
      exact Sum.inl
        ⟨u,(P.fibreData u.val u.property).inclPlus ⟨p,hOld⟩⟩
    | inr q =>
      have hOld :
          q ∈ (P.fibreData u.val u.property).minus.cutSet :=
        (P.fullAllowed_minus_iff_oldCut u q).mp
          (by simpa only [hSame] using hAllowed)
      exact Sum.inl
        ⟨u,(P.fibreData u.val u.property).inclMinus ⟨q,hOld⟩⟩

/-- Exact physical seam parameter conservation also holds on
the COMPLETE original raw family across t=0. Its sewing
collapses only legitimate nonzero seam equivalence classes or
the old two marked central points; it never changes complex t. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_parameter
    (x : P.FullRawPoints) :
    P.extendedParameter (P.fullRawSewing x) =
      P.fullRawParameter x := by
  obtain ⟨⟨t,v⟩,hAllowed⟩ := x
  by_cases ht : t.val = 0
  · cases v with
    | inl p =>
      simp only [OriginalFixedTwoCurvePlumbing.fullRawSewing,
        dif_pos ht, OriginalFixedTwoCurvePlumbing.extendedParameter,
        OriginalFixedTwoCurvePlumbing.fullRawParameter]
      exact ht.symm
    | inr q =>
      simp only [OriginalFixedTwoCurvePlumbing.fullRawSewing,
        dif_pos ht, OriginalFixedTwoCurvePlumbing.extendedParameter,
        OriginalFixedTwoCurvePlumbing.fullRawParameter]
      exact ht.symm
  · cases v with
    | inl p => rfl
    | inr q => rfl

/-- Every TRUE original nonzero moving-cut raw sewn point
has a literal representative in the SAME full raw family;
no new old compact curve point or physical seam is chosen. -/
noncomputable def OriginalFixedTwoCurvePlumbing.oldRawIntoFullRaw
    (x : P.TotalPreglued) : P.FullRawPoints := by
  obtain ⟨t,v⟩ := x
  cases v with
  | inl p =>
    exact ⟨(P.noncentralToFull t,Sum.inl p.val),
      (P.fullAllowed_plus_iff_oldCut t p.val).mpr p.property⟩
  | inr q =>
    exact ⟨(P.noncentralToFull t,Sum.inr q.val),
      (P.fullAllowed_minus_iff_oldCut t q.val).mpr q.property⟩

/-- The old raw inclusion preserves both the ACTUAL complex
parameter and the ORIGINAL fixed compact-curve summand point. -/
theorem OriginalFixedTwoCurvePlumbing.oldRawIntoFullRaw_parameter
    (x : P.TotalPreglued) :
    P.fullRawParameter (P.oldRawIntoFullRaw x) = x.1.val := by
  cases x with
  | mk t v =>
    cases v <;> rfl

/-- On EVERY old nonzero original moving cut, the new FULL
physical raw sewing map is LITERALLY the previously built old
actual reciprocal CutGlued quotient included into the extended
t-family; this is not an arbitrary family isomorphism. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_old
    (x : P.TotalPreglued) :
    P.fullRawSewing (P.oldRawIntoFullRaw x) =
      Sum.inl (P.totalSewingProjection x) := by
  obtain ⟨t,v⟩ := x
  cases v with
  | inl p =>
    simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.oldRawIntoFullRaw,
      t.property.1]
  | inr q =>
    simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.oldRawIntoFullRaw,
      t.property.1]

/-- The raw family over central t=0 contains the ENTIRE
real ORIGINAL positive compact projective curve with its
already proved original node quotient inclusion. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralPlusIntoFullRaw
    (p : ComplexRationalPoint P.plus.C σ) : P.FullRawPoints :=
  ⟨(P.fullZero,Sum.inl p),P.fullAllowed_centralPlus p⟩

noncomputable def OriginalFixedTwoCurvePlumbing.centralMinusIntoFullRaw
    (q : ComplexRationalPoint P.minus.C σ) : P.FullRawPoints :=
  ⟨(P.fullZero,Sum.inr q),P.fullAllowed_centralMinus q⟩

theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_centralPlus
    (p : ComplexRationalPoint P.plus.C σ) :
    P.fullRawSewing (P.centralPlusIntoFullRaw p) =
      Sum.inr (P.centralPlus p) := by
  simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
    OriginalFixedTwoCurvePlumbing.centralPlusIntoFullRaw]

theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_centralMinus
    (q : ComplexRationalPoint P.minus.C σ) :
    P.fullRawSewing (P.centralMinusIntoFullRaw q) =
      Sum.inr (P.centralMinus q) := by
  simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
    OriginalFixedTwoCurvePlumbing.centralMinusIntoFullRaw]

/-- MAIN FULL ORIGINAL RAW SURJECTIVITY:
every sewn point of the ACTUAL corrected unpunctured family
is represented by an original raw point of ONE of the two
unchanged projective complex curves at the SAME parameter.
All nonzero classes use the old actual sewn quotient;
central classes use the old marked original two-curve Quot. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_surjective :
    Function.Surjective P.fullRawSewing := by
  intro y
  cases y with
  | inl old =>
    obtain ⟨v,hv⟩ := P.totalSewingProjection_surjective old
    refine ⟨P.oldRawIntoFullRaw v,?_⟩
    rw [P.fullRawSewing_old,hv]
  | inr central =>
    induction central using Quot.ind with
    | _ v =>
      cases v with
      | inl p =>
        refine ⟨P.centralPlusIntoFullRaw p,?_⟩
        exact P.fullRawSewing_centralPlus p
      | inr q =>
        refine ⟨P.centralMinusIntoFullRaw q,?_⟩
        exact P.fullRawSewing_centralMinus q

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
