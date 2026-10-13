module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointProjectionHolomorphic
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalHausdorff
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# THE ACTUAL ORIGINAL t=0 CENTRAL POINT CARRIER: glue ONLY the TWO MARKED POINTS

The preceding work now has a SOURCE-LEVEL complex-analytic
noncentral separating-plumbing total family over the true
punctured complex parameter disk, built from ONE FIXED pair
of original smooth projective complex curves. Its original
projection is locally holomorphic in every genuine core/neck
chart, and compact-preimage topological properness over D*
has a separate genuine moving-cut source proof.

The very next global geometric obstruction is the CENTRAL
t=0 fibre. It is mathematically invalid to call the
noncentral family a proper nodal degeneration before the
singular central fibre has actually been attached.

This file begins that task from the SAME two ORIGINAL full
uncut projective complex curve point spaces (not annulus
models), using the SAME original MARKED complex rational
points that supplied the real holomorphic local coordinates:

  p_plus = P.plus.j.center,  p_minus = P.minus.j.center.

Define the CENTRAL node relation on their actual disjoint
sum to identify ONLY
  (inl p_plus) ~ (inr p_minus)
and its symmetric counterpart. Its generated equivalence
relation identifies no other two points: equality of a
central plus and central minus point means LITERALLY that
both are their real original marked points. Prove this
using a complete transitivity analysis of the single
matched pair, not an abstract gluing axiom.

The central point space is the primitive `Quot` of
this original point relation, with its genuine FINAL
topology from the sum of the two original compact
Hausdorff complex-fibre point spaces. Its full generated
equivalence graph is the original diagonal plus TWO
closed singleton pairs; hence it is closed. The already
proved compact-Hausdorff-closed-equivalence quotient
theorem then yields a compact Hausdorff CENTRAL topological
point carrier, with both original curves noncollapsing.

**VERY IMPORTANT:** This is the UNDERLYING POINT-SET
AND TOPOLOGY of the central nodal curve candidate. It
does NOT yet construct the analytic local node ring
ℂ{z,w}/(zw), its singular complex-space structure,
one TOTAL analytic family including t=0 with local
equation zw=t, flatness/semistability or dualizing
sheaf. Such an analytic central extension is the new
first remaining mathematical frontier. No nodal
singularity is smuggled in by merely naming this quotient.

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

local instance centralOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance centralOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The central t=0 carrier before node identification is
the true disjoint union of the TWO FULL ORIGINAL
projective complex curves, without any positive-radius cut. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralPreglued :=
  ComplexRationalPoint P.plus.C σ ⊕
    ComplexRationalPoint P.minus.C σ

/-- The only allowed central cross-component identification
is between the SAME two ORIGINAL marked complex rational
points that were used as the local coordinate centers.
No new marked points are selected to simplify gluing. -/
def OriginalFixedTwoCurvePlumbing.centralNodeRelation :
    P.CentralPreglued → P.CentralPreglued → Prop
  | .inl p, .inr q =>
      p = P.plus.j.center ∧ q = P.minus.j.center
  | .inr q, .inl p =>
      p = P.plus.j.center ∧ q = P.minus.j.center
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- The actual central point quotient identifying ONLY
the two original marked complex-fibre curve points. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralPoints :=
  Quot P.centralNodeRelation

/-- Canonical ORIGINAL full plus curve inclusion into
the central primitive point quotient. -/
def OriginalFixedTwoCurvePlumbing.centralPlus
    (p : ComplexRationalPoint P.plus.C σ) : P.CentralPoints :=
  Quot.mk P.centralNodeRelation (Sum.inl p)

/-- Canonical ORIGINAL full minus curve inclusion into
the SAME central point quotient. -/
def OriginalFixedTwoCurvePlumbing.centralMinus
    (q : ComplexRationalPoint P.minus.C σ) : P.CentralPoints :=
  Quot.mk P.centralNodeRelation (Sum.inr q)

/-- The physical single central marked-pair node point,
represented by the ACTUAL original marked positive point. -/
def OriginalFixedTwoCurvePlumbing.centralNode : P.CentralPoints :=
  P.centralPlus P.plus.j.center

/-- The two ORIGINAL marked center points are identified
in the true primitive central quotient, no others. -/
theorem OriginalFixedTwoCurvePlumbing.central_marked_equal :
    P.centralPlus P.plus.j.center =
      P.centralMinus P.minus.j.center := by
  exact Quot.sound ⟨rfl,rfl⟩

/-- The central matched-pair relation is symmetric because
it is the SAME original marked pair in both orientations. -/
theorem OriginalFixedTwoCurvePlumbing.centralRelation_symm
    {x y : P.CentralPreglued}
    (h : P.centralNodeRelation x y) :
    P.centralNodeRelation y x := by
  cases x with
  | inl p =>
    cases y with
    | inl q => exact False.elim h
    | inr q => exact h
  | inr q =>
    cases y with
    | inl p => exact h
    | inr q' => exact False.elim h

/-- Following TWO central node pairings returns to
the SAME ORIGINAL point: no nontrivial cross-chain
can collapse any other original curve point. -/
theorem OriginalFixedTwoCurvePlumbing.centralRelation_two_step
    {x y z : P.CentralPreglued}
    (hxy : P.centralNodeRelation x y)
    (hyz : P.centralNodeRelation y z) :
    x = z := by
  cases x with
  | inl p =>
    cases y with
    | inl q => exact False.elim hxy
    | inr q =>
      cases z with
      | inl r =>
        obtain ⟨hp,hq⟩ := hxy
        obtain ⟨hr,hq'⟩ := hyz
        exact congrArg Sum.inl (hp.trans hr.symm)
      | inr r => exact False.elim hyz
  | inr q =>
    cases y with
    | inl p =>
      cases z with
      | inl r => exact False.elim hyz
      | inr s =>
        obtain ⟨hp,hq⟩ := hxy
        obtain ⟨hp',hs⟩ := hyz
        exact congrArg Sum.inr (hq.trans hs.symm)
    | inr s => exact False.elim hxy

/-- The exact ORIGINAL central-node generated
equivalence identifies ONLY equality or ONE of the
two physical marked-point pairings, just as the real
noncentral seam did on each shrinking circle. -/
theorem OriginalFixedTwoCurvePlumbing.central_generated_iff
    (x y : P.CentralPreglued) :
    Relation.EqvGen P.centralNodeRelation x y ↔
      x = y ∨ P.centralNodeRelation x y := by
  have hSymm :
      ∀ {x y : P.CentralPreglued},
        (x = y ∨ P.centralNodeRelation x y) →
        (y = x ∨ P.centralNodeRelation y x) := by
    intro x y h
    rcases h with heq | hrel
    · exact Or.inl heq.symm
    · exact Or.inr (P.centralRelation_symm hrel)
  have hTrans :
      ∀ {x y z : P.CentralPreglued},
        (x = y ∨ P.centralNodeRelation x y) →
        (y = z ∨ P.centralNodeRelation y z) →
        (x = z ∨ P.centralNodeRelation x z) := by
    intro x y z hxy hyz
    rcases hxy with heq | hrel
    · subst y
      exact hyz
    · rcases hyz with heq | hrel'
      · subst z
        exact Or.inr hrel
      · exact Or.inl (P.centralRelation_two_step hrel hrel')
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact Or.inr hxy
    | refl x => exact Or.inl rfl
    | symm x y hxy ih => exact hSymm ih
    | trans x y z hxy hyz ihxy ihyz =>
        exact hTrans ihxy ihyz
  · rintro (heq | hrel)
    · subst y
      exact Relation.EqvGen.refl x
    · exact Relation.EqvGen.rel x y hrel

/-- NO distinct original positive compact curve points
are collapsed by the central one-node quotient. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlus_injective :
    Function.Injective P.centralPlus := by
  intro p q h
  have hEqv : Relation.EqvGen P.centralNodeRelation
      (Sum.inl p) (Sum.inl q) :=
    Quot.exact P.centralNodeRelation h
  rcases (P.central_generated_iff _ _).mp hEqv with heq | hrel
  · exact Sum.inl.inj heq
  · exact False.elim hrel

/-- The independently original negative full compact
curve also embeds injectively in the central quotient. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinus_injective :
    Function.Injective P.centralMinus := by
  intro p q h
  have hEqv : Relation.EqvGen P.centralNodeRelation
      (Sum.inr p) (Sum.inr q) :=
    Quot.exact P.centralNodeRelation h
  rcases (P.central_generated_iff _ _).mp hEqv with heq | hrel
  · exact Sum.inr.inj heq
  · exact False.elim hrel

/-- EXACT CENTRAL CROSS IDENTIFICATION:
two original points from opposite curves become equal
iff BOTH are the fixed real marked centers. There is
precisely ONE candidate node, not a collapsed disk. -/
theorem OriginalFixedTwoCurvePlumbing.central_cross_iff
    (p : ComplexRationalPoint P.plus.C σ)
    (q : ComplexRationalPoint P.minus.C σ) :
    P.centralPlus p = P.centralMinus q ↔
      p = P.plus.j.center ∧ q = P.minus.j.center := by
  constructor
  · intro h
    have hEqv : Relation.EqvGen P.centralNodeRelation
        (Sum.inl p) (Sum.inr q) :=
      Quot.exact P.centralNodeRelation h
    rcases (P.central_generated_iff _ _).mp hEqv with heq | hrel
    · exact False.elim (Sum.inl_ne_inr heq)
    · exact hrel
  · intro h
    exact Quot.sound h

/-- The TRUE CENTRAL quotient topology comes from the
SUM of the TWO original projective compact complex-fibre
point topologies and the primitive physical marked-node
sewing map, not a separate abstract nodal topological space. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralTopology :
    TopologicalSpace P.CentralPoints :=
  TopologicalSpace.coinduced
    (Quot.mk P.centralNodeRelation) inferInstance

/-- Its whole generated equivalence graph is EXACTLY
the diagonal and TWO point-pairs of original marked
centers. No other curve points are topologically or
set-theoretically identified at the central node. -/
theorem OriginalFixedTwoCurvePlumbing.central_generated_graph_eq :
    {v : P.CentralPreglued × P.CentralPreglued |
      Relation.EqvGen P.centralNodeRelation v.1 v.2} =
    (diagonal P.CentralPreglued ∪
      {((Sum.inl P.plus.j.center : P.CentralPreglued),
         (Sum.inr P.minus.j.center : P.CentralPreglued))}) ∪
      {((Sum.inr P.minus.j.center : P.CentralPreglued),
         (Sum.inl P.plus.j.center : P.CentralPreglued))} := by
  ext ⟨x,y⟩
  rw [P.central_generated_iff]
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      simp [OriginalFixedTwoCurvePlumbing.centralNodeRelation]
    | inr q =>
      simp [OriginalFixedTwoCurvePlumbing.centralNodeRelation]
  | inr q =>
    cases y with
    | inl p =>
      simp [OriginalFixedTwoCurvePlumbing.centralNodeRelation]
    | inr s =>
      simp [OriginalFixedTwoCurvePlumbing.centralNodeRelation]

/-- The exact central generated equivalence graph is
CLOSED in the product of the TWO genuine compact
Hausdorff original projective complex-fibre point spaces.
Only the original diagonal and singleton marked pairs
are used; there are no extra geometric closedness assumptions. -/
theorem OriginalFixedTwoCurvePlumbing.central_generated_graph_closed :
    IsClosed {v : P.CentralPreglued × P.CentralPreglued |
      Relation.EqvGen P.centralNodeRelation v.1 v.2} := by
  letI : T2Space (ComplexRationalPoint P.plus.C σ) :=
    complexRationalPoint_t2Space P.plus.C σ
  letI : T2Space (ComplexRationalPoint P.minus.C σ) :=
    complexRationalPoint_t2Space P.minus.C σ
  letI : T2Space P.CentralPreglued := inferInstance
  rw [P.central_generated_graph_eq]
  exact (isClosed_diagonal.union isClosed_singleton).union
    isClosed_singleton

/-- The CENTRAL t=0 point carrier is COMPACT, because
it is the actual continuous physical quotient of two
original compact projective complex curve point spaces.
No abstract compact central model is assumed. -/
theorem OriginalFixedTwoCurvePlumbing.central_compactSpace :
    letI : TopologicalSpace P.CentralPoints := P.centralTopology
    CompactSpace P.CentralPoints := by
  letI : CompactSpace (ComplexRationalPoint P.plus.C σ) :=
    complexRationalPoint_compactSpace P.plus.C σ
  letI : CompactSpace (ComplexRationalPoint P.minus.C σ) :=
    complexRationalPoint_compactSpace P.minus.C σ
  letI : CompactSpace P.CentralPreglued := inferInstance
  letI : TopologicalSpace P.CentralPoints := P.centralTopology
  infer_instance

/-- The exact central original marked-point identification
has a HAUSDORFF compact quotient topology: use the
previously proved generic closed-equivalence theorem
with the explicit original marked-pair graph. -/
theorem OriginalFixedTwoCurvePlumbing.central_t2Space :
    letI : TopologicalSpace P.CentralPoints := P.centralTopology
    T2Space P.CentralPoints := by
  letI : CompactSpace (ComplexRationalPoint P.plus.C σ) :=
    complexRationalPoint_compactSpace P.plus.C σ
  letI : CompactSpace (ComplexRationalPoint P.minus.C σ) :=
    complexRationalPoint_compactSpace P.minus.C σ
  letI : T2Space (ComplexRationalPoint P.plus.C σ) :=
    complexRationalPoint_t2Space P.plus.C σ
  letI : T2Space (ComplexRationalPoint P.minus.C σ) :=
    complexRationalPoint_t2Space P.minus.C σ
  letI : CompactSpace P.CentralPreglued := inferInstance
  letI : T2Space P.CentralPreglued := inferInstance
  letI : TopologicalSpace P.CentralPoints := P.centralTopology
  exact compact_closedEqvGen_quotient_t2
    P.centralNodeRelation P.central_generated_graph_closed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
