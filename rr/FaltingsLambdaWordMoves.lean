import FaltingsIfaceLambdaMetric
import FaltingsRRPublicNamesUnfold
import FaltingsLambdaWordCore
import FaltingsLambdaDetFunctor

/-! # Per-place word independence of the λ-norm: moves and reduction (Λ lane, M5f, T1-W)

The d3 interface `FaltingsLambdaMetric` (rr/FaltingsIfaceLambdaMetric.lean) carries, at one
infinite place w, a norm `word d ps` on λ(Tail[d, ps]) for every word ps (insertion in the
order of ps). This file compares the norms of two words, place by place, AS NORMS: through
determinant transports of actual sheaf isomorphisms between the complex lines
Tail[d, ps]_w, built from three kinds of elementary moves
(`faltingsLambdaWordSystem`, an instance of the generic `WordMoveSystem` of
rr/FaltingsLambdaWordCore.lean):

* `swap a b t`: (O(d_a a) ⊗ (O(d_b b) ⊗ T))_w ≅ (O(d_b b) ⊗ (O(d_a a) ⊗ T))_w, the pullback of
  the actual associator / commutator `tensorAssocLineIso`, `tensorCommLineIso`;
* `drop a t`: for a *droppable* prime (vertical, or with d_a = 0), (O(d_a a) ⊗ T)_w ≅ T_w:
  the actual vertical cons isomorphism `RR.verticalConsPullbackIso` (the one under the d3
  field `insertV`), resp. the pullback of the left unitor;
* `lift a E`: E below the head a, through the actual tensor–pullback comparison
  `originalTensorPullbackIso`.

## Proved here
* `faltingsLambdaWord_drop_isometry`: every drop is an isometry for the d3 words (vertical:
  the field `insertV`; horizontal with d_a = 0: the 0-th power insertion is the left unitor);
* `faltingsLambdaWordSystem_det_trans` etc.: determinant transport is functorial
  (rr/FaltingsLambdaDetFunctor.lean);
* `FaltingsLambdaMetric.word_independent`: for ANY two duplicate-free words l, m covering
  the support of d there are moves e : l → n, f : m → n with
  `word d m (f⁻¹ (e x)) = word d l x`, and `FaltingsLambdaMetric.N_word_independent`, the
  same against the norm `N (d, 0)` on λ(O(D)) (fixed word `d.support.toList`) —
  under the two Props below.

## Isolated (research-scale) inputs, as Props
* `FaltingsLambdaHorizontalSwap` (two-step coherence + reciprocity): for two distinct
  horizontal primes a ≠ b with nonzero coefficients, inserting b after a equals inserting a
  after b, transported along `swap`. Mathematically this is Faltings' "G(P,Q) = G(Q,P)"
  (p. 396); the point-level two-order statement is built
  (`ActualAnalyticGreenNormInterchange.pointDownNorm_two_order`), its lift to signed prime
  powers with several complex points is the open part (roadmap T1-W, 5–20k).
* `FaltingsLambdaHorizontalLiftNatural` (naturality of the horizontal head insertion):
  for a horizontal prime a with d_a ≠ 0 and a move E : Tail[d, l]_w ≅ Tail[d, m]_w, the
  insertion of a commutes with E, i.e. `ins_a (E^* η) = (lift a E)^* (ins_a η)`. This needs
  that the moves are isometries of the point-fibre Green metrics at the points of a, and
  the naturality of the twist-down / positive-cancellation isomorphisms in the tail.
Neither Prop mentions A = μ_Ar: word independence holds for any smooth positive area
density A (the Green function is symmetric for every A, `complexFibreMultiplicativeGreen_
reciprocity`). Only isometry invariance (T1-i, M8c) needs A = μ_Ar.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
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
local notation "Prime" => RR.Prime C
local notation "Tail[" d "," ps "]" => RR.finiteSheafList C hregular hdim d ps
local notation "IPS" => RR.integerPrimeSheaf C hregular hdim

section OnePlace
variable (w : InfinitePlace K) (d : RR.Prime C →₀ ℤ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C w.embedding)
local notation "φw" => baseHom (complexFibreMap C w.embedding)
local notation "CL" => complexLine C w.embedding
local notation "PK" => FiniteSignedNormCore.actualRRNormPacket C w.embedding

/-! ### The moves -/

/-- The head swap on the surface: O(d_a a) ⊗ (O(d_b b) ⊗ T) ≅ O(d_b b) ⊗ (O(d_a a) ⊗ T),
by the actual associator and commutator of line sheaves. -/
def faltingsLambdaWordSwapX (a b : RR.Prime C) (t : List (RR.Prime C)) :
    Tail[d, a :: b :: t] ≅ Tail[d, b :: a :: t] :=
  (tensorAssocLineIso (IPS a (d a)) (IPS b (d b)) (Tail[d, t])
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim b (d b))
      (RR.finiteSheafList_locallyRankOne C hregular hdim d t)).symm ≪≫
    sheafTensorIso (tensorCommLineIso (IPS a (d a)) (IPS b (d b))
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim b (d b))) (Iso.refl _) ≪≫
    tensorAssocLineIso (IPS b (d b)) (IPS a (d a)) (Tail[d, t])
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim b (d b))
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
      (RR.finiteSheafList_locallyRankOne C hregular hdim d t)

/-- Dropping a zero-coefficient head on the surface: O(0·a) ⊗ T = O ⊗ T ≅ T. -/
def faltingsLambdaWordZeroDropX (a : RR.Prime C) (t : List (RR.Prime C)) (z : ℤ)
    (hz : z = 0) :
    sheafTensor (IPS a z) (Tail[d, t]) ≅ Tail[d, t] :=
  sheafTensorIso (eqToIso (congrArg (IPS a) hz)) (Iso.refl _) ≪≫
    sheafTensorLeftUnitIso (Tail[d, t])

/-- Droppable primes: vertical, or with coefficient 0. -/
def faltingsLambdaWordDroppable (p : RR.Prime C) : Prop :=
  (C.f p.1).asIdeal ≠ ⊥ ∨ d p = 0

open scoped Classical in
/-- The drop move on the complex fibre. -/
def faltingsLambdaWordDrop (a : RR.Prime C) (t : List (RR.Prime C))
    (h : faltingsLambdaWordDroppable C d a) :
    CL (Tail[d, a :: t]) ≅ CL (Tail[d, t]) :=
  if hv : (C.f a.1).asIdeal ≠ ⊥ then
    RR.verticalConsPullbackIso C hregular hdim w.embedding d a hv t
  else (PB).mapIso (faltingsLambdaWordZeroDropX C hregular hdim d a t (d a) (h.resolve_left hv))

/-- The lift of a complex-fibre isomorphism below the head a, through the actual
tensor–pullback comparison. -/
def faltingsLambdaWordLift (a : RR.Prime C) {l m : List (RR.Prime C)}
    (E : CL (Tail[d, l]) ≅ CL (Tail[d, m])) :
    CL (Tail[d, a :: l]) ≅ CL (Tail[d, a :: m]) :=
  originalTensorPullbackIso (complexFibreι C w.embedding)
      (commonFrames (IPS a (d a)) (Tail[d, l])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d l)).U
      (commonFrames (IPS a (d a)) (Tail[d, l])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d l)).A
      (commonFrames (IPS a (d a)) (Tail[d, l])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d l)).B
      (commonFrames (IPS a (d a)) (Tail[d, l])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d l)).iSup_eq_top ≪≫
    sheafTensorIso (Iso.refl _) E ≪≫
    (originalTensorPullbackIso (complexFibreι C w.embedding)
      (commonFrames (IPS a (d a)) (Tail[d, m])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d m)).U
      (commonFrames (IPS a (d a)) (Tail[d, m])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d m)).A
      (commonFrames (IPS a (d a)) (Tail[d, m])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d m)).B
      (commonFrames (IPS a (d a)) (Tail[d, m])
        (RR.integerPrimeSheaf_locallyRankOne C hregular hdim a (d a))
        (RR.finiteSheafList_locallyRankOne C hregular hdim d m)).iSup_eq_top).symm

/-! ### Determinant transport on `pointLambda`

`faltingsLambdaWordDet E` is the actual determinant transport `determinantEquiv` of a
sheaf isomorphism, typed on `pointLambda` (the carrier of the d3 norms). Its function is
literally `x ↦ determinantEquiv φ E x`, so it unfolds to the same terms as the d3 transport
`faltingsLambdaVerticalTransport`. All type-changing facts about it are proved here for
variable sheaves (cheap), and only instantiated afterwards. -/

/-- Determinant transport, typed on `pointLambda`. -/
def faltingsLambdaWordDet {A B : (complexFibre C w.embedding).Modules} (E : A ≅ B) :
    pointLambda C w.embedding A ≃ₗ[ℂ] pointLambda C w.embedding B where
  toFun x := determinantEquiv (φw) E x
  invFun y := (determinantEquiv (φw) E).symm y
  map_add' x y := map_add (determinantEquiv (φw) E) x y
  map_smul' c x := map_smul (determinantEquiv (φw) E) c x
  left_inv x := (determinantEquiv (φw) E).symm_apply_apply x
  right_inv y := (determinantEquiv (φw) E).apply_symm_apply y

theorem faltingsLambdaWordDet_apply {A B : (complexFibre C w.embedding).Modules} (E : A ≅ B)
    (x : pointLambda C w.embedding A) :
    faltingsLambdaWordDet C w E x = determinantEquiv (φw) E x := rfl

theorem faltingsLambdaWordDet_trans_apply {A B D : (complexFibre C w.embedding).Modules}
    (s : A ≅ B) (t : B ≅ D) (x : pointLambda C w.embedding A) :
    faltingsLambdaWordDet C w (s ≪≫ t) x =
      faltingsLambdaWordDet C w t (faltingsLambdaWordDet C w s x) :=
  faltingsLambdaDet_trans_apply (φw) s t x

theorem faltingsLambdaWordDet_refl_apply (A : (complexFibre C w.embedding).Modules)
    (x : pointLambda C w.embedding A) :
    faltingsLambdaWordDet C w (Iso.refl A) x = x :=
  faltingsLambdaDet_refl_apply (φw) A x

/-- The pull-back packet along a determinant transport. -/
theorem faltingsLambdaWordDet_pull {A B : (complexFibre C w.embedding).Modules} (E : A ≅ B)
    (η : PK B) (x : pointLambda C w.embedding A) :
    (FiniteSignedNormCore.actualRRPullNorm C w.embedding (determinantEquiv (φw) E) η).val x =
      η.val (faltingsLambdaWordDet C w E x) := rfl

/-- **The word move system at the place w**: carriers λ(Tail[d, l]_w), morphisms the
isomorphisms of the complex lines, evaluated by the actual determinant transport. -/
def faltingsLambdaWordSystem :
    WordMoveSystem (RR.Prime C) ℂ
      (fun l => pointLambda C w.embedding (CL (Tail[d, l]))) where
  Mor l m := CL (Tail[d, l]) ≅ CL (Tail[d, m])
  idm _ := Iso.refl _
  comp e f := e ≪≫ f
  ev E := faltingsLambdaWordDet C w E
  ev_idm _ x := faltingsLambdaWordDet_refl_apply C w _ x
  ev_comp e f x := faltingsLambdaWordDet_trans_apply C w e f x
  droppable := faltingsLambdaWordDroppable C d
  lift a _ _ E := faltingsLambdaWordLift C hregular hdim w d a E
  swap a b t := (PB).mapIso (faltingsLambdaWordSwapX C hregular hdim d a b t)
  drop a t h := faltingsLambdaWordDrop C hregular hdim w d a t h

/-- A move of `faltingsLambdaWordSystem`. -/
abbrev FaltingsLambdaWordIsMove {l m : List (RR.Prime C)}
    (E : CL (Tail[d, l]) ≅ CL (Tail[d, m])) : Prop :=
  (faltingsLambdaWordSystem C hregular hdim w d).IsMove E

theorem faltingsLambdaWord_not_droppable {a : RR.Prime C}
    (h : ¬ faltingsLambdaWordDroppable C d a) :
    (C.f a.1).asIdeal = ⊥ ∧ d a ≠ 0 := by
  unfold faltingsLambdaWordDroppable at h
  push_neg at h
  exact h

/-! ### The norms -/

variable (Pw : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (Aw : ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hCw : PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- The zero-coefficient drop on the surface at the literal coefficient 0 is the left
unitor (an equation of isomorphisms of module sheaves; cheap). -/
theorem faltingsLambdaWordZeroDropX_zero (a : RR.Prime C) (t : List (RR.Prime C)) :
    faltingsLambdaWordZeroDropX C hregular hdim d a t 0 rfl =
      (sheafTensorLeftUnitIso (Tail[d, t]) : sheafTensor (IPS a 0) (Tail[d, t]) ≅ Tail[d, t]) := by
  apply Iso.ext
  simp only [faltingsLambdaWordZeroDropX, eqToIso_refl, Iso.trans_hom, sheafTensorIso,
    Iso.refl_hom, sheafTensorMap_id, Category.id_comp]

/-- The 0-th power insertion is the transport along the left unitor. -/
theorem faltingsLambdaPowerTailNorm_zero (a : RR.Prime C) (ha : (C.f a.1).asIdeal = ⊥)
    (t : List (RR.Prime C)) (η : PK (CL (Tail[d, t]))) (z : ℤ) (hz : z = 0)
    (x : pointLambda C w.embedding (CL (sheafTensor (IPS a z) (Tail[d, t])))) :
    (faltingsLambdaPowerTailNorm C hregular hdim hSmooth w Pw Aw hCw a ha d t η z).val x =
      η.val (faltingsLambdaWordDet C w
        ((PB).mapIso (faltingsLambdaWordZeroDropX C hregular hdim d a t z hz)) x) := by
  subst hz
  have h1 : faltingsLambdaPowerTailNorm C hregular hdim hSmooth w Pw Aw hCw a ha d t η 0 =
      FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding
        hSmooth Pw Aw hCw hregular hdim a ha true d t η 0 :=
    eq_of_heq (faltingsLambdaPowerTailNorm_ofNat_heq C hregular hdim hSmooth w Pw Aw hCw
      a ha d t η 0)
  rw [h1, faltingsLambdaWordZeroDropX_zero]
  exact faltingsLambdaWordDet_pull C w
    (A := CL (sheafTensor (IPS a 0) (Tail[d, t]))) (B := CL (Tail[d, t]))
    ((PB).mapIso (sheafTensorLeftUnitIso (Tail[d, t]))) η x

/-- Vertical drops: the d3 field `insertV`. -/
theorem faltingsLambdaWord_vertical_drop_isometry
    {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (a : RR.Prime C) (t : List (RR.Prime C)) (hv : (C.f a.1).asIdeal ≠ ⊥)
    (x : pointLambda C w.embedding (CL (Tail[d, a :: t]))) :
    (S.word d t).val (faltingsLambdaWordDet C w
        (RR.verticalConsPullbackIso C hregular hdim w.embedding d a hv t) x) =
      (S.word d (a :: t)).val x := by
  rw [S.insertV d a t hv x, faltingsLambdaWordDet_apply]
  rfl

/-- Horizontal zero-coefficient drops: the 0-th power insertion. -/
theorem faltingsLambdaWord_zero_drop_isometry
    {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (a : RR.Prime C) (t : List (RR.Prime C)) (ha : (C.f a.1).asIdeal = ⊥) (hz : d a = 0)
    (x : pointLambda C w.embedding (CL (Tail[d, a :: t]))) :
    (S.word d t).val (faltingsLambdaWordDet C w
        ((PB).mapIso (faltingsLambdaWordZeroDropX C hregular hdim d a t (d a) hz)) x) =
      (S.word d (a :: t)).val x := by
  rw [S.insertH d a t ha, eq_of_heq (faltingsLambdaSignedPowerNorm_heq C hregular hdim hSmooth
    w Pw Aw hCw a ha d t (S.word d t))]
  exact (faltingsLambdaPowerTailNorm_zero C hregular hdim hSmooth w d Pw Aw hCw a ha t
    (S.word d t) (d a) hz x).symm

/-- **Drops are isometries** for the words of any d3 metric. -/
theorem faltingsLambdaWord_drop_isometry
    {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (a : RR.Prime C) (t : List (RR.Prime C)) (h : faltingsLambdaWordDroppable C d a)
    (x : pointLambda C w.embedding (CL (Tail[d, a :: t]))) :
    (S.word d t).val (faltingsLambdaWordDet C w
        (faltingsLambdaWordDrop C hregular hdim w d a t h) x) = (S.word d (a :: t)).val x := by
  unfold faltingsLambdaWordDrop
  by_cases hv : (C.f a.1).asIdeal ≠ ⊥
  · rw [dif_pos hv]
    exact faltingsLambdaWord_vertical_drop_isometry C hregular hdim hSmooth w d Pw Aw hCw
      S a t hv x
  · rw [dif_neg hv]
    exact faltingsLambdaWord_zero_drop_isometry C hregular hdim hSmooth w d Pw Aw hCw
      S a t (not_not.mp hv) (h.resolve_left hv) x

/-! ### The isolated inputs -/

/-- **Two-step coherence for horizontal primes (research-scale input of T1-W).** For two
distinct horizontal primes a ≠ b with nonzero coefficients, inserting b after a equals
inserting a after b, transported along the actual head swap. -/
def FaltingsLambdaHorizontalSwap : Prop :=
  ∀ (d : RR.Prime C →₀ ℤ) (a b : RR.Prime C) (ha : (C.f a.1).asIdeal = ⊥)
    (hb : (C.f b.1).asIdeal = ⊥), d a ≠ 0 → d b ≠ 0 → a ≠ b →
    ∀ (t : List (RR.Prime C)) (η : PK (CL (Tail[d, t])))
      (x : pointLambda C w.embedding (CL (Tail[d, a :: b :: t]))),
      (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw b hb d (a :: t)
          (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw a ha d t η)).val
          (faltingsLambdaWordDet C w
            ((PB).mapIso (faltingsLambdaWordSwapX C hregular hdim d a b t)) x) =
        (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw a ha d (b :: t)
          (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw b hb d t η)).val x

/-- **Naturality of the horizontal head insertion (input of T1-W).** For a horizontal
prime a with d_a ≠ 0 and a move E : Tail[d, l]_w ≅ Tail[d, m]_w, inserting a commutes with
E: `ins_a (E^* η) = (lift a E)^* (ins_a η)`. -/
def FaltingsLambdaHorizontalLiftNatural : Prop :=
  ∀ (d : RR.Prime C →₀ ℤ) (a : RR.Prime C) (ha : (C.f a.1).asIdeal = ⊥), d a ≠ 0 →
    ∀ {l m : List (RR.Prime C)} (E : CL (Tail[d, l]) ≅ CL (Tail[d, m])),
      FaltingsLambdaWordIsMove C hregular hdim w d E →
      ∀ (η : PK (CL (Tail[d, m]))) (y : pointLambda C w.embedding (CL (Tail[d, a :: l]))),
        (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw a ha d l
            (FiniteSignedNormCore.actualRRPullNorm C w.embedding
              (faltingsLambdaWordDet C w E) η)).val y =
          (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw a ha d m η).val
            (faltingsLambdaWordDet C w (faltingsLambdaWordLift C hregular hdim w d a E) y)

/-! ### Word independence -/

namespace FaltingsLambdaMetric
variable {C hregular hdim hSmooth w Pw Aw hCw}

/-- Under the two isolated inputs, every move is an isometry for the words of a d3
metric. -/
theorem move_isometry {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaHorizontalSwap C hregular hdim hSmooth w Pw Aw hCw)
    (hNAT : FaltingsLambdaHorizontalLiftNatural C hregular hdim hSmooth w Pw Aw hCw)
    (d : RR.Prime C →₀ ℤ) {l m : List (RR.Prime C)}
    {E : CL (Tail[d, l]) ≅ CL (Tail[d, m])} (hE : FaltingsLambdaWordIsMove C hregular hdim w d E)
    (x : pointLambda C w.embedding (CL (Tail[d, l]))) :
    (S.word d m).val (faltingsLambdaWordDet C w E x) = (S.word d l).val x := by
  refine WordMoveSystem.IsMove.preserves (faltingsLambdaWordSystem C hregular hdim w d)
    (fun l => (S.word d l).val) ?_ ?_ ?_ hE x
  · intro a b t ha hb hab y
    obtain ⟨ha1, ha2⟩ := faltingsLambdaWord_not_droppable C d ha
    obtain ⟨hb1, hb2⟩ := faltingsLambdaWord_not_droppable C d hb
    change (S.word d (b :: a :: t)).val (faltingsLambdaWordDet C w
      ((PB).mapIso (faltingsLambdaWordSwapX C hregular hdim d a b t)) y) =
        (S.word d (a :: b :: t)).val y
    rw [S.insertH d b (a :: t) hb1, S.insertH d a t ha1, S.insertH d a (b :: t) ha1,
      S.insertH d b t hb1]
    exact hSW d a b ha1 hb1 ha2 hb2 hab t (S.word d t) y
  · intro a t h y
    exact faltingsLambdaWord_drop_isometry C hregular hdim hSmooth w d Pw Aw hCw S a t h y
  · intro a l m e ha he ih y
    obtain ⟨ha1, ha2⟩ := faltingsLambdaWord_not_droppable C d ha
    change (S.word d (a :: m)).val (faltingsLambdaWordDet C w
      (faltingsLambdaWordLift C hregular hdim w d a e) y) = (S.word d (a :: l)).val y
    have hl : S.word d l = FiniteSignedNormCore.actualRRPullNorm C w.embedding
        (faltingsLambdaWordDet C w e) (S.word d m) :=
      Subtype.ext (funext fun x => (ih x).symm)
    rw [S.insertH d a m ha1, S.insertH d a l ha1, hl]
    exact (hNAT d a ha1 ha2 e he (S.word d m) y).symm

/-- **Word independence of the per-place norms (T1-W), under the two isolated inputs.**
For two duplicate-free words l, m covering the support of d there are moves
e : Tail[d, l]_w → Tail[d, n]_w and f : Tail[d, m]_w → Tail[d, n]_w with
`word d m (f⁻¹ (e x)) = word d l x`. -/
theorem word_independent {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaHorizontalSwap C hregular hdim hSmooth w Pw Aw hCw)
    (hNAT : FaltingsLambdaHorizontalLiftNatural C hregular hdim hSmooth w Pw Aw hCw)
    (d : RR.Prime C →₀ ℤ) {l m : List (RR.Prime C)} (hl : l.Nodup) (hm : m.Nodup)
    (hcl : ∀ p, d p ≠ 0 → p ∈ l) (hcm : ∀ p, d p ≠ 0 → p ∈ m) :
    ∃ (n : List (RR.Prime C)) (e : CL (Tail[d, l]) ≅ CL (Tail[d, n]))
      (f : CL (Tail[d, m]) ≅ CL (Tail[d, n])),
      FaltingsLambdaWordIsMove C hregular hdim w d e ∧
      FaltingsLambdaWordIsMove C hregular hdim w d f ∧
      ∀ x, (S.word d m).val ((faltingsLambdaWordDet C w f).symm (faltingsLambdaWordDet C w e x)) =
        (S.word d l).val x := by
  have hlm : ∀ a, ¬ (faltingsLambdaWordSystem C hregular hdim w d).droppable a →
      (a ∈ l ↔ a ∈ m) := fun a ha =>
    ⟨fun _ => hcm a (faltingsLambdaWord_not_droppable C d ha).2,
      fun _ => hcl a (faltingsLambdaWord_not_droppable C d ha).2⟩
  obtain ⟨n, e, f, he, hf⟩ :=
    (faltingsLambdaWordSystem C hregular hdim w d).exists_zigzag hl hm hlm
  refine ⟨n, e, f, he, hf, fun x => ?_⟩
  rw [← S.move_isometry hSW hNAT d hf, LinearEquiv.apply_symm_apply,
    S.move_isometry hSW hNAT d he]

/-- **Word independence against λ(O(D)) (T1-W).** The norm `N (d, 0)` on λ(O(D)) (fixed
word `d.support.toList`) is the norm of ANY duplicate-free word l covering the support,
transported by moves. -/
theorem N_word_independent {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaHorizontalSwap C hregular hdim hSmooth w Pw Aw hCw)
    (hNAT : FaltingsLambdaHorizontalLiftNatural C hregular hdim hSmooth w Pw Aw hCw)
    (d : RR.Prime C →₀ ℤ) {l : List (RR.Prime C)} (hl : l.Nodup)
    (hcl : ∀ p, d p ≠ 0 → p ∈ l) :
    ∃ (n : List (RR.Prime C)) (e : CL (Tail[d, l]) ≅ CL (Tail[d, n]))
      (f : CL (Tail[d, d.support.toList]) ≅ CL (Tail[d, n])),
      FaltingsLambdaWordIsMove C hregular hdim w d e ∧
      FaltingsLambdaWordIsMove C hregular hdim w d f ∧
      ∀ x, S.N (d, 0) ((faltingsLambdaWordDet C w f).symm (faltingsLambdaWordDet C w e x)) =
        (S.word d l).val x := by
  obtain ⟨n, e, f, he, hf, h⟩ := S.word_independent hSW hNAT d hl d.support.nodup_toList hcl
    (fun p hp => Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hp))
  exact ⟨n, e, f, he, hf, fun x => (S.fixedWord d _).trans (h x)⟩

end FaltingsLambdaMetric
end OnePlace
end ArithCoh.Faltings.RiemannRochConstruction
