module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreHolomorphicInputs
public import RequestProject.Archimedean.WentworthPlumbingOriginalLiftedCoreCharts
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false

/-!
# Exact holomorphic transition DESCENT through an original open core

This is the direct mathematical gluing junction for the Wentworth
fixed-t separating smoothing. The project ALREADY constructs
the original complex-fibre charts and proves chosen-to-chosen
analytic transitions on every original overlap.

Let e : Y ⇀ X be the ACTUAL open inclusion of a surviving
compact-curve exterior (with a genuinely original topology).
Let p,q : X ⇀ ℂ be two ORIGINAL complex-fibre chosen charts.
The restricted charts e.trans p and e.trans q have the SAME
coordinate transition as the original p.symm.trans q, on
their TRUE common restricted source. This is proved directly
from the partial-homeomorphism source, target and inverse laws:

 ((e.trans p).symm.trans (e.trans q)) z
             = (p.symm.trans q) z.

The source of the restricted transition is contained in the
original transition's source. Consequently the ORIGINAL
holomorphic transition theorem restricts without any new
analytic regularity assumption.

Mathlib's exact lift_openEmbedding_trans theorem then identifies
the transitions of the actual ORIGINAL lifted core charts
on the sewn quotient with these very restricted transitions.
Thus the two-positive-core and two-negative-core analytic
compatibility requirements are reduced to the EXISTING
original holomorphic theorem rather than reproved from scratch.

Neither the negative-to-neck nor positive-to-neck mixed
transition is handled in this file; those use the true marked
coordinate and t/z separately and are the next precise leaf.
No new abstract analytic-compatibility hypothesis, fake
Riemann surface, or 'IsManifold by declaration' is introduced.

SOURCE ONLY: no Lean/lake compilation or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- SOURCE-LEVEL GENERAL LEMMA FOR THE ACTUAL OPEN ORIGINAL CORE:
an original holomorphic transition remains holomorphic when
both genuine old charts are restricted through the SAME
pre-existing open partial homeomorphism of the original curve.

The input 'hAnalytic' is NOT an arbitrary assumption of sewn
analytic compatibility: downstream it is instantiated only
with the repository's already proved original full-curve
analytic transition theorem. -/
theorem analyticTransition_restrictOriginalOpen
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y X)
    (p q : OpenPartialHomeomorph X ℂ)
    (hAnalytic :
      AnalyticOnNhd ℂ (p.symm.trans q)
        (p.symm.trans q).source) :
    AnalyticOnNhd ℂ
      ((e.trans p).symm.trans (e.trans q))
      ((e.trans p).symm.trans (e.trans q)).source := by
  let P : OpenPartialHomeomorph Y ℂ := e.trans p
  let Q : OpenPartialHomeomorph Y ℂ := e.trans q
  let T : OpenPartialHomeomorph ℂ ℂ := P.symm.trans Q
  let R : OpenPartialHomeomorph ℂ ℂ := p.symm.trans q
  have hSource : T.source ⊆ R.source := by
    intro z hz
    have hzP : z ∈ P.target := hz.1
    have hzQ : P.symm z ∈ Q.source := hz.2
    have hpTarget : z ∈ p.target := by
      have h := hzP
      rw [OpenPartialHomeomorph.trans_target] at h
      exact h.1
    have heTarget : p.symm z ∈ e.target := by
      have h := hzP
      rw [OpenPartialHomeomorph.trans_target] at h
      exact h.2
    have hqSource : e (P.symm z) ∈ q.source := by
      have h := hzQ
      rw [OpenPartialHomeomorph.trans_source] at h
      exact h.2
    have hBack : e (P.symm z) = p.symm z := by
      change e (e.symm (p.symm z)) = p.symm z
      exact e.right_inv heTarget
    exact ⟨hpTarget, hBack ▸ hqSource⟩
  have hSame : Set.EqOn T R T.source := by
    intro z hz
    have heTarget : p.symm z ∈ e.target := by
      have h := hz.1
      rw [OpenPartialHomeomorph.trans_target] at h
      exact h.2
    change q (e (e.symm (p.symm z))) = q (p.symm z)
    rw [e.right_inv heTarget]
  exact AnalyticOnNhd.congr T.open_source
    (hAnalytic.mono hSource) hSame

variable {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance analyticCorePlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance analyticCoreMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance analyticCoreSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- ALL pairs of original positive complex-curve chosen
holomorphic core charts have analytic transitions AFTER
the actual lift to the true sewn quotient. This is deduced
by a direct mathematical restriction and Mathlib's exact
open-embedding lifting equation, not assumed. -/
theorem OriginalBalancedCutPlumbing.plusCoreCharts_analytic_transition
    (u v : {x : ComplexRationalPoint pl.plus.C σ //
        x ∈ pl.plus.originalExteriorOpen}) :
    let T := (pl.plusOriginalCoreChartAt u).symm.trans
      (pl.plusOriginalCoreChartAt v)
    AnalyticOnNhd ℂ T T.source := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.plus.C σ) :=
    ⟨pl.plus.originalExteriorOpen,
      pl.plus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨u⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let P := complexFibreGlobalChartAt pl.plus.C σ
    pl.plus.hSmooth u.val
  let Q := complexFibreGlobalChartAt pl.plus.C σ
    pl.plus.hSmooth v.val
  have hOriginal :=
    complexFibreGlobalChartAt_transition_analyticOnNhd
      pl.plus.C σ pl.plus.hSmooth u.val v.val
  have hRestr : AnalyticOnNhd ℂ
      ((e.trans P).symm.trans (e.trans Q))
      ((e.trans P).symm.trans (e.trans Q)).source :=
    analyticTransition_restrictOriginalOpen e P Q hOriginal
  change AnalyticOnNhd ℂ
      (((e.trans P).lift_openEmbedding
        pl.plusExterior_isOpenEmbedding).symm.trans
       ((e.trans Q).lift_openEmbedding
        pl.plusExterior_isOpenEmbedding))
      (((e.trans P).lift_openEmbedding
        pl.plusExterior_isOpenEmbedding).symm.trans
       ((e.trans Q).lift_openEmbedding
        pl.plusExterior_isOpenEmbedding)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
  exact hRestr

/-- ALL pairs of original negative compact-curve holomorphic
chosen charts retain their ACTUAL original analytic transition
after lifting into the same sewn quotient. The two original
curves are unrelated globally; this proof correctly reuses
only the negative original fibre's OWN transition theorem. -/
theorem OriginalBalancedCutPlumbing.minusCoreCharts_analytic_transition
    (u v : {x : ComplexRationalPoint pl.minus.C σ //
        x ∈ pl.minus.originalExteriorOpen}) :
    let T := (pl.minusOriginalCoreChartAt u).symm.trans
      (pl.minusOriginalCoreChartAt v)
    AnalyticOnNhd ℂ T T.source := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨u⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let P := complexFibreGlobalChartAt pl.minus.C σ
    pl.minus.hSmooth u.val
  let Q := complexFibreGlobalChartAt pl.minus.C σ
    pl.minus.hSmooth v.val
  have hOriginal :=
    complexFibreGlobalChartAt_transition_analyticOnNhd
      pl.minus.C σ pl.minus.hSmooth u.val v.val
  have hRestr : AnalyticOnNhd ℂ
      ((e.trans P).symm.trans (e.trans Q))
      ((e.trans P).symm.trans (e.trans Q)).source :=
    analyticTransition_restrictOriginalOpen e P Q hOriginal
  change AnalyticOnNhd ℂ
      (((e.trans P).lift_openEmbedding
        pl.minusExterior_isOpenEmbedding).symm.trans
       ((e.trans Q).lift_openEmbedding
        pl.minusExterior_isOpenEmbedding))
      (((e.trans P).lift_openEmbedding
        pl.minusExterior_isOpenEmbedding).symm.trans
       ((e.trans Q).lift_openEmbedding
        pl.minusExterior_isOpenEmbedding)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
  exact hRestr

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
