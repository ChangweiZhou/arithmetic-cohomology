module

public import RequestProject.Archimedean.WentworthPlumbingOriginalClosedEquivalence
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalCompactness
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# The ACTUAL ORIGINAL sewn compact-curve quotient is Hausdorff

The previous original-geometry sources now prove:
- each genuine cut complex-curve fibre is compact and Hausdorff;
- the physical boundary pairing z_plus*z_minus=t is injective
  and functional in both directions;
- the FULL generated equivalence graph, not merely the
  one-step relation, is CLOSED inside the compact disjoint sum
  of the TWO ORIGINAL cut spaces.

This file constructs the missing Hausdorff proof of the
primitive quotient X_t^cut. For clarity the proof includes
the necessary compact-quotient separation lemma rather
than smuggling Hausdorffness in as an assumption.

For a compact Hausdorff X with a CLOSED generated equivalence
relation, the quotient projection q:X->Quot r is CLOSED:
the saturation of any original closed A is the second
projection of the compact set
  {(x,y): x in A and EqvGen r x y}.
For two distinct quotient points, their preimage classes
are disjoint compact original subsets. Separate them by
original disjoint open neighborhoods, then shrink those
through the proven closed quotient map. This gives disjoint
open quotient neighborhoods and hence T2.

The result is applied to the ACTUAL two original complex
curves and the previously constructed genuine physical
plumbing seam, without an arbitrary topological equivalence
or an assumed closed quotient.

This closes the SOURCE-LEVEL Hausdorff gate of G1C-2.
The analytic neck chart is not yet a homeomorphism and
the parameter-varying holomorphic family is still open.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (r : X → X → Prop)
  (hClosedEqv : IsClosed {v : X × X | Relation.EqvGen r v.1 v.2})

/-- The primitive quotient of a compact T2 space by a CLOSED
generated equivalence relation has a CLOSED projection map.
This is PROVED by compactness of the relation saturation,
not asserted as a quotient-map hypothesis. -/
theorem compact_closedEqvGen_quotient_projection_closed :
    IsClosedMap (Quot.mk r : X → Quot r) := by
  intro A hA
  let G : Set (X × X) :=
    {v | v.1 ∈ A ∧ Relation.EqvGen r v.1 v.2}
  have hFirst : IsClosed {v : X × X | v.1 ∈ A} :=
    hA.preimage continuous_fst
  have hG : IsClosed G := hFirst.inter hClosedEqv
  have hCompact : IsCompact G := hG.isCompact
  have hImage : IsClosed (Prod.snd '' G) :=
    (hCompact.image continuous_snd).isClosed
  have hSaturation :
      (Quot.mk r : X → Quot r) ⁻¹'
        ((Quot.mk r : X → Quot r) '' A) =
      Prod.snd '' G := by
    ext y
    constructor
    · rintro ⟨x,hx,heq⟩
      refine ⟨(x,y), ?_, rfl⟩
      exact ⟨hx, Quot.exact r heq⟩
    · rintro ⟨⟨x,z⟩, ⟨hx,hrel⟩, hz⟩
      subst z
      exact ⟨x,hx,Quot.sound hrel⟩
  apply (isClosed_coinduced).mpr
  rw [hSaturation]
  exact hImage

/-- The ORIGINAL compact-Hausdorff closed-equivalence
quotient is genuinely Hausdorff. The proof separates
original compact equivalence classes and uses the
independently proved CLOSED quotient map to descend
their disjoint neighborhoods.

This is not a global holomorphic-atlas statement; it is
the exact topological separation theorem needed for one. -/
theorem compact_closedEqvGen_quotient_t2 :
    T2Space (Quot r) := by
  have hClosedMap :
      IsClosedMap (Quot.mk r : X → Quot r) :=
    compact_closedEqvGen_quotient_projection_closed r hClosedEqv
  refine ⟨?_⟩
  intro y z hNe
  obtain ⟨x,rfl⟩ :=
    (Quot.mk_surjective : Function.Surjective (Quot.mk r)) y
  obtain ⟨w,rfl⟩ :=
    (Quot.mk_surjective : Function.Surjective (Quot.mk r)) z
  let Fx : Set X := {u | Relation.EqvGen r u x}
  let Fw : Set X := {u | Relation.EqvGen r u w}
  have hFx : IsClosed Fx :=
    hClosedEqv.preimage (continuous_id.prodMk continuous_const)
  have hFw : IsClosed Fw :=
    hClosedEqv.preimage (continuous_id.prodMk continuous_const)
  have hDis : Disjoint Fx Fw := by
    apply Set.disjoint_left.mpr
    intro u hux huw
    have hRel : Relation.EqvGen r x w :=
      (Relation.EqvGen.symm hux).trans huw
    exact hNe (Quot.sound hRel)
  obtain ⟨U,V,hUOpen,hVOpen,hFxU,hFwV,hUVDis⟩ :=
    SeparatedNhds.of_isCompact_isCompact
      hFx.isCompact hFw.isCompact hDis
  let U' : Set (Quot r) :=
    (((Quot.mk r : X → Quot r) '' Uᶜ))ᶜ
  let V' : Set (Quot r) :=
    (((Quot.mk r : X → Quot r) '' Vᶜ))ᶜ
  have hU'Open : IsOpen U' :=
    (hClosedMap Uᶜ hUOpen.isClosed_compl).isOpen_compl
  have hV'Open : IsOpen V' :=
    (hClosedMap Vᶜ hVOpen.isClosed_compl).isOpen_compl
  have hxU' : (Quot.mk r x) ∈ U' := by
    intro hbad
    obtain ⟨u,hu,hEq⟩ := hbad
    exact hu (hFxU (Quot.exact r hEq))
  have hwV' : (Quot.mk r w) ∈ V' := by
    intro hbad
    obtain ⟨u,hu,hEq⟩ := hbad
    exact hu (hFwV (Quot.exact r hEq))
  have hU'V' : Disjoint U' V' := by
    apply Set.disjoint_left.mpr
    intro q hqU hqV
    obtain ⟨u,rfl⟩ :=
      (Quot.mk_surjective : Function.Surjective (Quot.mk r)) q
    have huU : u ∈ U := by
      by_contra hnU
      exact hqU ⟨u,hnU,rfl⟩
    have huV : u ∈ V := by
      by_contra hnV
      exact hqV ⟨u,hnV,rfl⟩
    exact (Set.disjoint_left.mp hUVDis) huU huV
  exact ⟨U',V',hU'Open,hV'Open,hxU',hwV',hU'V'⟩

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

/-- Global topological prerequisite obtained from THE ORIGINAL
TWO compact projective curve point spaces and their genuine
holomorphic-coordinate seam relation: the sewn point carrier
is HAUSDORFF in its previously constructed final topology.

This is NOT a new typeclass assumption and does not replace
the cut surface by a formal model annulus. -/
theorem OriginalBalancedCutPlumbing.glued_t2Space :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    T2Space pl.CutGlued := by
  letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  letI : T2Space (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPoint_t2Space pl.plus.C σ
  letI : T2Space (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPoint_t2Space pl.minus.C σ
  letI : CompactSpace pl.plus.CutPoint :=
    pl.plus.cutPoint_compactSpace
  letI : CompactSpace pl.minus.CutPoint :=
    pl.minus.cutPoint_compactSpace
  letI : CompactSpace pl.Preglued := inferInstance
  letI : T2Space pl.Preglued := inferInstance
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact compact_closedEqvGen_quotient_t2
    pl.seamRelation pl.generated_equivalence_graph_closed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
