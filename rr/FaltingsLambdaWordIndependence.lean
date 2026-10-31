import FaltingsLambdaWordMoves

/-! # Per-place word independence of the λ-norm (Λ lane, M5f, roadmap row T1-W)

For a d3 metric `S : FaltingsLambdaMetric …` at the place w (rr/FaltingsIfaceLambdaMetric.lean)
and the moves of rr/FaltingsLambdaWordMoves.lean:

## Proved here
* `faltingsLambdaWord_drop_isometry`: vertical drops are isometries for the words of S
  (the d3 field `insertV`);
* `FaltingsLambdaMetric.move_isometry`: every move is an isometry, under the two isolated
  inputs below;
* `FaltingsLambdaMetric.word_independent` (**T1-W, as norms**): for two duplicate-free words
  l, m covering the support of d (every horizontal letter with nonzero coefficient) there
  are moves e : Tail[d, l]_w → Tail[d, n]_w and f : Tail[d, m]_w → Tail[d, n]_w with
  `word d m (f⁻¹ (e x)) = word d l x`;
* `FaltingsLambdaMetric.N_word_independent`: the same against the norm `N (d, 0)` of
  λ(O(D)) (whose fixed word is `d.support.toList`).

## Isolated inputs (Props; the research-scale step is the first one)
* `FaltingsLambdaHorizontalSwap` (two-step coherence and reciprocity): for two distinct
  horizontal primes a ≠ b, inserting b after a equals inserting a after b, transported
  along the head swap. This is Faltings' "G(P, Q) = G(Q, P)" (p. 396). The point-level
  two-order statement for two distinct complex points is built
  (`ActualAnalyticGreenNormInterchange.pointDownNorm_two_order`, from
  `complexFibreMultiplicativeGreen_reciprocity`); what is open is its lift to signed powers
  of horizontal primes with several complex points each, through the positive
  cancellation, the ordered point-insertion isomorphisms and the tail Green cores (roadmap
  estimate 5–20k lines).
* `FaltingsLambdaHorizontalLiftNatural` (naturality of the horizontal head insertion in the
  tail): for a horizontal prime a and a move E : Tail[d, l]_w ≅ Tail[d, m]_w,
  `ins_a (E^* η) = (lift a E)^* (ins_a η)`. It needs that moves are isometries of the
  point-fibre Green cores at the points of a, and the naturality of the twist-down /
  positive-cancellation isomorphisms and of `originalTensorPullbackIso` in the tail.

## Scope
* Horizontal letters with coefficient 0 are excluded from the words (they would be
  dropped by the left unitor, the 0-th power insertion; that bookkeeping lemma is not
  included: unfolding the 0-th power insertion costs ≈ 50 s of kernel time per use).
  Vertical letters (any coefficient) are allowed. The fixed word `d.support.toList`
  qualifies.
* Neither input involves A = μ_Ar: the Green function is symmetric for every smooth
  positive area density. Isometry invariance (T1-i, M8c) is where A = μ_Ar is needed.
* The moves are canonical (associators, commutators, unitors, the vertical unit
  isomorphisms and the tensor–pullback comparison); their coherence (independence of the
  chosen chain of moves) is not proved here.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.LambdaWord

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsLambdaWordPointTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local notation "Prime" => (faltingsLambdaPrime%) C
local notation "Tail[" d "," ps "]" => (faltingsLambdaTail%) C hregular hdim d ps

section OnePlace
variable (w : InfinitePlace K)
  (Pw : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (Aw : ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hCw : PreconnectedSpace (ComplexRationalPoint C w.embedding))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C w.embedding)
local notation "CL" => complexLine C w.embedding
local notation "PK" => FiniteSignedNormCore.actualRRNormPacket C w.embedding

/-- Determinant transport along isomorphic sheaves (generic; by equality induction). -/
theorem faltingsLambdaWordDet_heq {A A' B B' : (complexFibre C w.embedding).Modules}
    (hA : A = A') (hB : B = B') (E : A ≅ B) (E' : A' ≅ B') (hE : HEq E E')
    (x : pointLambda C w.embedding A) :
    HEq (ActualSwapCohomology.determinantEquiv (baseHom (complexFibreMap C w.embedding)) E x)
      (ActualSwapCohomology.determinantEquiv (baseHom (complexFibreMap C w.embedding)) E'
        (cast (congrArg (fun M => pointLambda C w.embedding M) hA) x)) := by
  subst hA hB
  cases hE
  rfl

omit [IsIntegral C.X] in
theorem faltingsLambdaWord_complexLine_eq (L : C.X.Modules) : CL L = (PB).obj L := rfl

/-- The transport of the drop move is the d3 vertical transport. -/
theorem faltingsLambdaWordDrop_det (d : (faltingsLambdaPrime%) C →₀ ℤ) (a : Prime)
    (t : List Prime) (h : faltingsLambdaWordDroppable C a)
    (x : pointLambda C w.embedding (CL (Tail[d, a :: t]))) :
    faltingsLambdaWordDet C w (faltingsLambdaWordDrop C hregular hdim w d a t h) x =
      faltingsLambdaVerticalTransport C hregular hdim w d a h t x := by
  rw [faltingsLambdaWordDet_apply]
  exact eq_of_heq (faltingsLambdaWordDet_heq C w
    (faltingsLambdaWord_complexLine_eq C w _) (faltingsLambdaWord_complexLine_eq C w _)
    (faltingsLambdaWordDrop C hregular hdim w d a t h)
    ((faltingsLambdaVerticalConsIso%) C hregular hdim w.embedding d a h t) HEq.rfl x)

/-- **Vertical drops are isometries** for the words of any d3 metric (field `insertV`). -/
theorem faltingsLambdaWord_drop_isometry
    {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) (a : Prime) (t : List Prime)
    (h : faltingsLambdaWordDroppable C a)
    (x : pointLambda C w.embedding (CL (Tail[d, a :: t]))) :
    (S.word d t).val (faltingsLambdaWordDet C w
        (faltingsLambdaWordDrop C hregular hdim w d a t h) x) = (S.word d (a :: t)).val x := by
  rw [faltingsLambdaWordDrop_det]
  exact (S.insertV d a t h x).symm

local notation "Sys" => faltingsLambdaWordSystem C hregular hdim w

/-- The drop hypothesis of the generic theorem (proved). -/
theorem faltingsLambdaWord_drop_isometry'
    {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) (a : Prime) (t : List Prime)
    (h : (Sys d).droppable a) (x : pointLambda C w.embedding (CL (Tail[d, a :: t]))) :
    (S.word d t).val ((Sys d).ev ((Sys d).drop a t h) x) = (S.word d (a :: t)).val x :=
  faltingsLambdaWord_drop_isometry C hregular hdim hSmooth w Pw Aw hCw S d a t h x

/-- **Head swaps of horizontal primes are isometries (research-scale input of T1-W).**
For two distinct horizontal primes a ≠ b, the norm of the word b :: a :: t, transported
along the actual head swap, is the norm of a :: b :: t. By the d3 field `insertH` this is the
two-step coherence `ins_b ∘ ins_a = swap^* ∘ ins_a ∘ ins_b` of the signed power insertions,
Faltings' "G(P, Q) = G(Q, P)" (p. 396). -/
def FaltingsLambdaWordSwapIsometry {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0) : Prop :=
  ∀ (d : (faltingsLambdaPrime%) C →₀ ℤ) (a b : Prime) (t : List Prime),
    ¬ (Sys d).droppable a → ¬ (Sys d).droppable b → a ≠ b →
    ∀ x, (S.word d (b :: a :: t)).val ((Sys d).ev ((Sys d).swap a b t) x) =
      (S.word d (a :: b :: t)).val x

/-- **Naturality of the horizontal head insertion (input of T1-W).** For a horizontal prime
a and a move E : Tail[d, l]_w ≅ Tail[d, m]_w that is an isometry for the words, its lift
below a is an isometry for the words a :: l, a :: m. By `insertH` this is
`ins_a (E^* η) = (lift a E)^* (ins_a η)` at η = word d m. -/
def FaltingsLambdaWordLiftNatural {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0) : Prop :=
  ∀ (d : (faltingsLambdaPrime%) C →₀ ℤ) (a : Prime) {l m : List Prime}
    (E : (Sys d).Mor l m), ¬ (Sys d).droppable a → (Sys d).IsMove E →
    (∀ x, (S.word d m).val ((Sys d).ev E x) = (S.word d l).val x) →
    ∀ y, (S.word d (a :: m)).val ((Sys d).ev ((Sys d).lift a E) y) =
      (S.word d (a :: l)).val y

namespace FaltingsLambdaMetric
variable {C hregular hdim hSmooth w Pw Aw hCw}

/-- Under the two isolated inputs, every move is an isometry for the words of a d3
metric. -/
theorem move_isometry {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaWordSwapIsometry C hregular hdim hSmooth w Pw Aw hCw S)
    (hNAT : FaltingsLambdaWordLiftNatural C hregular hdim hSmooth w Pw Aw hCw S)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) {l m : List Prime} {E : (Sys d).Mor l m}
    (hE : (Sys d).IsMove E) (x : pointLambda C w.embedding (CL (Tail[d, l]))) :
    (S.word d m).val ((Sys d).ev E x) = (S.word d l).val x :=
  WordMoveSystem.IsMove.preserves (Sys d) (fun l => (S.word d l).val) (hSW d)
    (faltingsLambdaWord_drop_isometry' C hregular hdim hSmooth w Pw Aw hCw S d)
    (fun a _ _ e ha he ih => hNAT d a e ha he ih) hE x

/-- **Word independence of the per-place norms (T1-W), under the two isolated inputs.**
For two duplicate-free words l, m covering the support of d, whose horizontal letters have
nonzero coefficients, there are moves e : Tail[d, l]_w → Tail[d, n]_w and
f : Tail[d, m]_w → Tail[d, n]_w with `word d m (f⁻¹ (e x)) = word d l x`. -/
theorem word_independent {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaWordSwapIsometry C hregular hdim hSmooth w Pw Aw hCw S)
    (hNAT : FaltingsLambdaWordLiftNatural C hregular hdim hSmooth w Pw Aw hCw S)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) {l m : List Prime} (hl : l.Nodup) (hm : m.Nodup)
    (hcl : ∀ p, d p ≠ 0 → p ∈ l) (hcm : ∀ p, d p ≠ 0 → p ∈ m)
    (hhl : ∀ p ∈ l, (C.f p.1).asIdeal = ⊥ → d p ≠ 0)
    (hhm : ∀ p ∈ m, (C.f p.1).asIdeal = ⊥ → d p ≠ 0) :
    ∃ (n : List Prime) (e : (Sys d).Mor l n) (f : (Sys d).Mor m n),
      (Sys d).IsMove e ∧ (Sys d).IsMove f ∧
      ∀ x, (S.word d m).val (((Sys d).ev f).symm ((Sys d).ev e x)) = (S.word d l).val x := by
  have hlm : ∀ a, ¬ (Sys d).droppable a → (a ∈ l ↔ a ∈ m) := fun a ha =>
    ⟨fun h => hcm a (hhl a h (not_not.mp ha)), fun h => hcl a (hhm a h (not_not.mp ha))⟩
  obtain ⟨n, e, f, he, hf, -, -, h⟩ := (Sys d).word_independent (fun l => (S.word d l).val)
    (hSW d) (faltingsLambdaWord_drop_isometry' C hregular hdim hSmooth w Pw Aw hCw S d)
    (fun a _ _ e ha he ih => hNAT d a e ha he ih) hl hm hlm
  exact ⟨n, e, f, he, hf, h⟩

/-- **Word independence against λ(O(D)) (T1-W).** The norm `N (d, 0)` on λ(O(D)) (fixed
word `d.support.toList`) is the norm of any duplicate-free word l covering the support with
nonzero horizontal coefficients, transported by moves. -/
theorem N_word_independent {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaWordSwapIsometry C hregular hdim hSmooth w Pw Aw hCw S)
    (hNAT : FaltingsLambdaWordLiftNatural C hregular hdim hSmooth w Pw Aw hCw S)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) {l : List Prime} (hl : l.Nodup)
    (hcl : ∀ p, d p ≠ 0 → p ∈ l) (hhl : ∀ p ∈ l, (C.f p.1).asIdeal = ⊥ → d p ≠ 0) :
    ∃ (n : List Prime) (e : (Sys d).Mor l n) (f : (Sys d).Mor d.support.toList n),
      (Sys d).IsMove e ∧ (Sys d).IsMove f ∧
      ∀ x, S.N (d, 0) (((Sys d).ev f).symm ((Sys d).ev e x)) = (S.word d l).val x := by
  obtain ⟨n, e, f, he, hf, h⟩ := S.word_independent hSW hNAT d hl d.support.nodup_toList hcl
    (fun p hp => Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hp)) hhl
    (fun p hp _ => Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hp))
  exact ⟨n, e, f, he, hf, fun x => (S.fixedWord d _).trans (h x)⟩

end FaltingsLambdaMetric
end OnePlace
end ArithCoh.Faltings.RiemannRochConstruction
