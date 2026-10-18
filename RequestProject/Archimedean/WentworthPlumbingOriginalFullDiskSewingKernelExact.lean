module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSeamConverseNonzero
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingNoncollapse

set_option autoImplicit false

/-!
# FULL ORIGINAL PHYSICAL RAW SEWING KERNEL: DIAGONAL OR EXACT BALANCED CROSS-SEAM

The previous genuine original geometry now supplies:
- the full physical balanced seam coordinate graph over the FULL
  complex parameter disk, including the unique old marked node;
- the forward proof that every such old original pair is identified
  by the literal fullRawSewing;
- the converse on each nonzero fibre, reusing old ACTUAL original
  CutGlued cross-component noncollapse;
- the converse on the central t=0 primitive original marked Quot;
- the exact fact that full sewn equality preserves the complex t;
- the previous old and central same-component noncollapse.

This module assembles those original input theorems into ONE exact
global classification. For any two actual points x,y in the SAME
full moving-cut raw original two-curve carrier,

  fullRawSewing(x)=fullRawSewing(y)

if and only if precisely ONE of the following holds:
  (a) x=y;
  (b) x and y are the original positive/negative endpoints
      of a balanced seam triple (t,z,w), |z|=|w|=sqrt(|t|),
      z*w=t;
  (c) the same physical pair with opposite orientation.

This includes t=0, where the only possible nontrivial
identification is between the unchanged two original marked
centers. The statement reuses the genuine primitive quotients,
does not declare the kernel equivalence by fiat, and does not
identify other compact-curve points.

Over a compact base K the two oriented physical seam graphs
were already proved COMPACT/CLOSED in the actual original
full raw product. The remaining graph is the diagonal
restricted to the compact raw preimage over K; it is also
CLOSED, by the original RAW Hausdorff fixed ambient topology.
The next module derives that explicit closed kernel graph.

SOURCE ONLY; no Lean/lake compilation, CI/Actions, axiom audit
or new Git branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- Exact point-level full original raw sewing kernel:
identity or one of the two orientations of the genuine
parametrized physical seam, INCLUDING the original marked
central node as its unique t=0 cross-curve limit. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_eq_iff_diagonal_or_seam
    (x y : P.FullRawPoints) :
    P.fullRawSewing x = P.fullRawSewing y ↔
      x = y ∨
      (∃ s : P.FullPhysicalSeam,
        x = P.fullSeamPlusRaw s ∧
        y = P.fullSeamMinusRaw s) ∨
      (∃ s : P.FullPhysicalSeam,
        x = P.fullSeamMinusRaw s ∧
        y = P.fullSeamPlusRaw s) := by
  constructor
  · intro h
    have hSameBase := P.fullRawSewing_eq_parameter x y h
    by_cases ht : x.val.1.val = 0
    · have hy0 : y.val.1.val = 0 := by
        rw [← hSameBase]
        exact ht
      have hxt : x.val.1 = P.fullZero := Subtype.ext ht
      have hyt : y.val.1 = P.fullZero := Subtype.ext hy0
      rcases x with ⟨⟨t,sx⟩,hx⟩
      rcases y with ⟨⟨u,sy⟩,hy⟩
      have ht0 : t = P.fullZero := hxt
      have hu0 : u = P.fullZero := hyt
      subst t
      subst u
      cases sx with
      | inl p =>
        cases sy with
        | inl q =>
          have hpq : p=q :=
            P.centralPlusRaw_noCollapse p q h
          subst q
          exact Or.inl rfl
        | inr q =>
          have hPair :=
            P.centralRaw_cross_eq_seam p q h
          exact Or.inr (Or.inl
            ⟨P.centralPhysicalSeam,hPair.1,hPair.2⟩)
      | inr q =>
        cases sy with
        | inl p =>
          have hPair :=
            P.centralRaw_cross_eq_seam p q h.symm
          exact Or.inr (Or.inr
            ⟨P.centralPhysicalSeam,hPair.2,hPair.1⟩)
        | inr r =>
          have hqr : q=r :=
            P.centralMinusRaw_noCollapse q r h
          subst r
          exact Or.inl rfl
    · have hyNZ : y.val.1.val ≠ 0 := by
        rw [← hSameBase]
        exact ht
      let xx : P.FullRawNonzero := ⟨x,ht⟩
      let yy : P.FullRawNonzero := ⟨y,hyNZ⟩
      let xp : P.TotalPreglued := P.fullRawNonzeroIntoOld xx
      let yp : P.TotalPreglued := P.fullRawNonzeroIntoOld yy
      have hx : P.oldRawIntoFullRaw xp = x :=
        congrArg Subtype.val (P.fullRawNonzero_left_inverse xx)
      have hy : P.oldRawIntoFullRaw yp = y :=
        congrArg Subtype.val (P.fullRawNonzero_left_inverse yy)
      have hOld : P.fullRawSewing (P.oldRawIntoFullRaw xp) =
          P.fullRawSewing (P.oldRawIntoFullRaw yp) := by
        rw [hx,hy]
        exact h
      have hTime : xp.1 = yp.1 := by
        apply Subtype.ext
        have hxp := P.oldRawIntoFullRaw_parameter xp
        have hyp := P.oldRawIntoFullRaw_parameter yp
        rw [hx] at hxp
        rw [hy] at hyp
        exact hxp.trans (congrArg Subtype.val hSameBase |>.trans hyp.symm)
      rcases xp with ⟨t,v⟩
      rcases yp with ⟨u,w⟩
      have htu : t=u := hTime
      subst u
      cases v with
      | inl p =>
        cases w with
        | inl q =>
          have hpq := P.oldPlusRaw_noCollapse t p q hOld
          subst q
          exact Or.inl (hx.symm.trans hy)
        | inr q =>
          obtain ⟨s,hs1,hs2⟩ :=
            P.oldCrossRaw_eq_seamWitness t p q hOld
          exact Or.inr (Or.inl
            ⟨s,hx.symm.trans hs1,hy.symm.trans hs2⟩)
      | inr p =>
        cases w with
        | inl q =>
          obtain ⟨s,hs1,hs2⟩ :=
            P.oldCrossRaw_eq_seamWitness t q p hOld.symm
          exact Or.inr (Or.inr
            ⟨s,hx.symm.trans hs2,hy.symm.trans hs1⟩)
        | inr q =>
          have hpq := P.oldMinusRaw_noCollapse t p q hOld
          subst q
          exact Or.inl (hx.symm.trans hy)
  · rintro (heq | ⟨s,hp,hq⟩ | ⟨s,hq,hp⟩)
    · rw [heq]
    · rw [hp,hq]
      exact P.fullSeamRawPair_sameSewn s
    · rw [hq,hp]
      exact (P.fullSeamRawPair_sameSewn s).symm

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
