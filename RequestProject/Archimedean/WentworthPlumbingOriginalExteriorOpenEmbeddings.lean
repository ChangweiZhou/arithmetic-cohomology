module

public import RequestProject.Archimedean.WentworthPlumbingOriginalExteriorCoreSeamCharacterization
public import RequestProject.Archimedean.WentworthPlumbingOriginalOpenCoreNeckCover
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# ORIGINAL UNCHANGED compact-curve exterior cores embed OPENLY into sewn X_t

The global sewn quotient was constructed from TWO ACTUAL original
compact complex-curve closed cuts, with original chart seam
points identified ONLY by z_plus*z_minus=t.

Their entire closed cuts embed as CLOSED subspaces of the
compact Hausdorff quotient. That does NOT make the full
boundary-containing cut inclusions open maps.

The previous source proved exactly:
  original open exterior = original cut minus original seam.

Here the SAME fixed original uncut complex-curve open exterior
is mapped to the global quotient, using first the ACTUAL
original cut inclusion and then its genuine quotient map.

The image of the positive original open exterior is EXACTLY
the previously constructed OPEN plusCore of the global quotient
(complement of the entire minus cut image). Likewise for the
negative original exterior.

Both maps are therefore OPEN EMBEDDINGS:
 - their underlying topological embeddings derive from the
   original subtype inclusion and the already proved
   closed-embedding original cut quotient map;
 - their global images are the PROVED OPEN original cores,
   with no arbitrary gluing atlas or boundary embedding axiom.

Thus every genuine old holomorphic chart on the original
compact plus or minus curve can be transported, without
changing its coordinate function, onto the correct open
region of the ACTUAL sewn Riemann-surface point quotient.

An atlas still requires carrying out that transport for the
whole original chart cover and proving overlap compatibility.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ}

local notation "HC" => WentworthCircle.H

/-- The TRUE original open exterior is a subtype of the
already constructed original CLOSED compact-curve cut. This
is just original point inclusion, not a new analytic map. -/
def OriginalCompactExteriorCap.openExteriorToCut
    (cap : OriginalCompactExteriorCap σ a) :
    {p : ComplexRationalPoint cap.C σ //
      p ∈ cap.originalExteriorOpen} → cap.CutPoint :=
  Set.inclusion cap.originalExteriorOpen_subset_cut

/-- The unchanged original open exterior point inclusion
into the original closed cut is a TOPOLOGICAL EMBEDDING
for the genuinely original curve topology. -/
theorem OriginalCompactExteriorCap.openExteriorToCut_isEmbedding
    (cap : OriginalCompactExteriorCap σ a) :
    letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
      complexRationalPointTopology cap.C σ
    IsEmbedding cap.openExteriorToCut := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact Topology.IsEmbedding.inclusion
    cap.originalExteriorOpen_subset_cut

variable (pl : OriginalBalancedCutPlumbing σ a)

local instance originalExteriorEmbeddingPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalExteriorEmbeddingMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance originalExteriorEmbeddingSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- Actual ORIGINAL positive uncut complex-curve open
exterior mapped to the sewn quotient, by its true original
cut point and the previously proved noncollapsing quotient. -/
def OriginalBalancedCutPlumbing.plusExteriorToSewn :
    {p : ComplexRationalPoint pl.plus.C σ //
      p ∈ pl.plus.originalExteriorOpen} →
      pl.CutGlued :=
  pl.inclPlus ∘ pl.plus.openExteriorToCut

/-- Exactly the same construction from the ORIGINAL
negative compact curve. No model annulus is substituted. -/
def OriginalBalancedCutPlumbing.minusExteriorToSewn :
    {q : ComplexRationalPoint pl.minus.C σ //
      q ∈ pl.minus.originalExteriorOpen} →
      pl.CutGlued :=
  pl.inclMinus ∘ pl.minus.openExteriorToCut

/-- The ORIGINAL positive open exterior is disjoint from
the WHOLE negative cut image in the sewn quotient. If
there were a cross-curve identification, the source point
would be an actual balanced original seam point, which
is excluded by the original exterior-open definition. -/
theorem OriginalBalancedCutPlumbing.plusExterior_image_mem_plusCore
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    pl.plusExteriorToSewn p ∈ pl.plusCore := by
  intro hBad
  obtain ⟨q,hEq⟩ := hBad
  have hMatch :
      pl.inclPlus (pl.plus.openExteriorToCut p) =
        pl.inclMinus q := hEq.symm
  obtain ⟨theta,hp,_⟩ :=
    (pl.inclPlus_eq_inclMinus_iff
      (pl.plus.openExteriorToCut p) q).mp hMatch
  have hNotSeam :=
    (pl.plus.cut_openExterior_iff_not_seam
      (pl.plus.openExteriorToCut p)).mp p.property
  exact hNotSeam ⟨theta,hp⟩

/-- The SOURCE of the positive original exterior embedding
is not artificially smaller than the open global plusCore:
EVERY plusCore point has an original uncut exterior source. -/
theorem OriginalBalancedCutPlumbing.plusCore_mem_image
    (y : pl.CutGlued) (hy : y ∈ pl.plusCore) :
    y ∈ Set.range pl.plusExteriorToSewn := by
  have hCut : y ∈ Set.range pl.inclPlus ∪
      Set.range pl.inclMinus := by
    rw [pl.originalCuts_cover]
    trivial
  obtain ⟨p,hp⟩ : y ∈ Set.range pl.inclPlus := by
    rcases hCut with hp | hm
    · exact hp
    · exact False.elim (hy hm)
  have hNotSeam :
      ¬ ∃ theta : ℝ, p = pl.plus.seamPoint theta := by
    rintro ⟨theta,hTheta⟩
    apply hy
    refine ⟨pl.minus.seamPoint
      (pl.t.arg-theta),?_⟩
    rw [hp,hTheta]
    exact pl.inclPlus_seam_eq_inclMinus theta
  have hExt :
      p.val ∈ pl.plus.originalExteriorOpen :=
    (pl.plus.cut_openExterior_iff_not_seam p).mpr hNotSeam
  refine ⟨⟨p.val,hExt⟩,?_⟩
  change pl.inclPlus p = y
  exact hp.symm

/-- The genuine ORIGINAL positive exterior embedding has
image EXACTLY the open plusCore of the sewn quotient. -/
theorem OriginalBalancedCutPlumbing.plusExterior_range_eq_plusCore :
    Set.range pl.plusExteriorToSewn = pl.plusCore := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact pl.plusExterior_image_mem_plusCore p
  · exact pl.plusCore_mem_image y

/-- The ORIGINAL negative exterior embedding likewise
has image equal to the genuine open minusCore. Its proof
uses the same actual reciprocal seam relation, not a
separately postulated inverse angular gluing. -/
theorem OriginalBalancedCutPlumbing.minusExterior_range_eq_minusCore :
    Set.range pl.minusExteriorToSewn = pl.minusCore := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩ hBad
    obtain ⟨p,hEq⟩ := hBad
    have hMatch :
        pl.inclPlus p =
          pl.inclMinus (pl.minus.openExteriorToCut q) :=
      hEq
    obtain ⟨theta,_,hq⟩ :=
      (pl.inclPlus_eq_inclMinus_iff
        p (pl.minus.openExteriorToCut q)).mp hMatch
    have hNotSeam :=
      (pl.minus.cut_openExterior_iff_not_seam
        (pl.minus.openExteriorToCut q)).mp q.property
    exact hNotSeam ⟨pl.t.arg-theta, by
      simpa only [sub_sub_cancel_left] using hq⟩
  · intro hy
    have hCut : y ∈ Set.range pl.inclPlus ∪
        Set.range pl.inclMinus := by
      rw [pl.originalCuts_cover]
      trivial
    obtain ⟨q,hq⟩ : y ∈ Set.range pl.inclMinus := by
      rcases hCut with hp | hm
      · exact False.elim (hy hp)
      · exact hm
    have hNotSeam :
        ¬ ∃ theta : ℝ, q = pl.minus.seamPoint theta := by
      rintro ⟨theta,hTheta⟩
      apply hy
      refine ⟨pl.plus.seamPoint
        (pl.t.arg-theta),?_⟩
      have hPair := pl.inclPlus_seam_eq_inclMinus
        (pl.t.arg-theta)
      have hArg : pl.t.arg-(pl.t.arg-theta) = theta := by
        ring
      rw [hArg] at hPair
      rw [hq,hTheta]
      exact hPair.symm
    have hExt :
        q.val ∈ pl.minus.originalExteriorOpen :=
      (pl.minus.cut_openExterior_iff_not_seam q).mpr hNotSeam
    refine ⟨⟨q.val,hExt⟩,?_⟩
    change pl.inclMinus q = y
    exact hq.symm

/-- MAIN ORIGINAL POSITIVE CORE ATLAS BRIDGE:
the existing, unchanged original compact-curve exterior
is an OPEN EMBEDDED SUBSPACE of the actual sewn quotient.

Continuity/injectivity derive from the actual original
cut inclusions, while openness is the prior PROVED
identity of the global image with the genuine plusCore. -/
theorem OriginalBalancedCutPlumbing.plusExterior_isOpenEmbedding :
    IsOpenEmbedding pl.plusExteriorToSewn := by
  have hEmbed :
      IsEmbedding pl.plusExteriorToSewn :=
    pl.inclPlus_isClosedEmbedding.isEmbedding.comp
      pl.plus.openExteriorToCut_isEmbedding
  exact ⟨hEmbed, by
    rw [pl.plusExterior_range_eq_plusCore]
    exact pl.plusCore_isOpen⟩

/-- The unchanged ORIGINAL negative exterior is an OPEN
EMBEDDED SUBSPACE of the SAME sewn quotient. In particular
both original algebraic-analytic curves provide real
holomorphic core-chart domains for the complete sewn surface. -/
theorem OriginalBalancedCutPlumbing.minusExterior_isOpenEmbedding :
    IsOpenEmbedding pl.minusExteriorToSewn := by
  have hEmbed :
      IsEmbedding pl.minusExteriorToSewn :=
    pl.inclMinus_isClosedEmbedding.isEmbedding.comp
      pl.minus.openExteriorToCut_isEmbedding
  exact ⟨hEmbed, by
    rw [pl.minusExterior_range_eq_minusCore]
    exact pl.minusCore_isOpen⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
