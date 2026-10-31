import FaltingsIfaceLambdaMetric
import FaltingsRRPublicNamesUnfold
import FaltingsLambdaWordCore
import FaltingsLambdaDetFunctor

/-! # Per-place word independence of the λ-norm: the moves (Λ lane, M5f, T1-W)

The d3 interface `FaltingsLambdaMetric` (rr/FaltingsIfaceLambdaMetric.lean) carries, at one
infinite place w, a norm `word d ps` on λ(Tail[d, ps]_w) for every word ps (insertion in the
order of ps). To compare the norms of two words AS NORMS, this file builds the moves between
the complex lines Tail[d, ps]_w, as an instance `faltingsLambdaWordSystem` of the generic
`WordMoveSystem` (rr/FaltingsLambdaWordCore.lean). Every move is an actual isomorphism of
sheaves, evaluated by the actual determinant transport `determinantEquiv`:

* `swap a b t`: (O(d_a a) ⊗ (O(d_b b) ⊗ T))_w ≅ (O(d_b b) ⊗ (O(d_a a) ⊗ T))_w, the pullback of
  the actual associator and commutator of line sheaves (`tensorAssocLineIso`,
  `tensorCommLineIso`);
* `drop a t`: for a vertical prime a, (O(d_a a) ⊗ T)_w ≅ T_w, the actual vertical cons
  isomorphism (the one under the d3 field `insertV`);
* `lift a E`: E below the head a, through the actual tensor–pullback comparison
  `originalTensorPullbackIso`.

The carriers are written with the literal private constants (macros `faltingsLambdaTail%`
etc. of rr/FaltingsRRPublicNamesUnfold.lean), so that every term is syntactically the d3 term.

`faltingsLambdaWordDet E` is the determinant transport typed on `pointLambda` (the carrier
of the d3 norms); its function is literally `x ↦ determinantEquiv φ E x`. It is functorial
(`faltingsLambdaWordDet_trans_apply`, `faltingsLambdaWordDet_refl_apply`, from
rr/FaltingsLambdaDetFunctor.lean).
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
local notation "Prime" => (faltingsLambdaPrime%) C
local notation "Tail[" d "," ps "]" => (faltingsLambdaTail%) C hregular hdim d ps
local notation "IPS" => (faltingsLambdaIntegerPrimeSheaf%) C hregular hdim

section OnePlace
variable (w : InfinitePlace K)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C w.embedding)
local notation "φw" => baseHom (complexFibreMap C w.embedding)
local notation "CL" => complexLine C w.embedding

/-! ### Determinant transport on `pointLambda` -/

/-- Determinant transport, typed on `pointLambda`. -/
def faltingsLambdaWordDet {A B : (complexFibre C w.embedding).Modules} (E : A ≅ B) :
    pointLambda C w.embedding A ≃ₗ[ℂ] pointLambda C w.embedding B where
  toFun x := determinantEquiv (φw) E x
  invFun y := (determinantEquiv (φw) E).symm y
  map_add' x y := map_add (determinantEquiv (φw) E) x y
  map_smul' c x := map_smul (determinantEquiv (φw) E) c x
  left_inv x := (determinantEquiv (φw) E).symm_apply_apply x
  right_inv y := (determinantEquiv (φw) E).apply_symm_apply y

omit [IsIntegral C.X] in
theorem faltingsLambdaWordDet_apply {A B : (complexFibre C w.embedding).Modules} (E : A ≅ B)
    (x : pointLambda C w.embedding A) :
    faltingsLambdaWordDet C w E x = determinantEquiv (φw) E x := rfl

omit [IsIntegral C.X] in
theorem faltingsLambdaWordDet_trans_apply {A B D : (complexFibre C w.embedding).Modules}
    (s : A ≅ B) (t : B ≅ D) (x : pointLambda C w.embedding A) :
    faltingsLambdaWordDet C w (s ≪≫ t) x =
      faltingsLambdaWordDet C w t (faltingsLambdaWordDet C w s x) :=
  faltingsLambdaDet_trans_apply (φw) s t x

omit [IsIntegral C.X] in
theorem faltingsLambdaWordDet_refl_apply (A : (complexFibre C w.embedding).Modules)
    (x : pointLambda C w.embedding A) :
    faltingsLambdaWordDet C w (Iso.refl A) x = x :=
  faltingsLambdaDet_refl_apply (φw) A x

/-! ### The moves -/

variable (d : (faltingsLambdaPrime%) C →₀ ℤ)

/-- The head swap on the surface: O(d_a a) ⊗ (O(d_b b) ⊗ T) ≅ O(d_b b) ⊗ (O(d_a a) ⊗ T),
by the actual associator and commutator of line sheaves. -/
def faltingsLambdaWordSwapX (a b : Prime) (t : List Prime) :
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

/-- Droppable primes: the vertical ones. -/
def faltingsLambdaWordDroppable (p : Prime) : Prop :=
  (C.f p.1).asIdeal ≠ ⊥

/-- The drop move: the actual vertical cons isomorphism. -/
def faltingsLambdaWordDrop (a : Prime) (t : List Prime) (h : faltingsLambdaWordDroppable C a) :
    CL (Tail[d, a :: t]) ≅ CL (Tail[d, t]) :=
  (faltingsLambdaVerticalConsIso%) C hregular hdim w.embedding d a h t

/-- The tensor-pullback comparison at the head a. -/
def faltingsLambdaWordHeadIso (a : Prime) (l : List Prime) :
    CL (Tail[d, a :: l]) ≅ sheafTensor ((PB).obj (IPS a (d a))) (CL (Tail[d, l])) :=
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
      (RR.finiteSheafList_locallyRankOne C hregular hdim d l)).iSup_eq_top

/-- The lift of a complex-fibre isomorphism below the head a. -/
def faltingsLambdaWordLift (a : Prime) {l m : List Prime}
    (E : CL (Tail[d, l]) ≅ CL (Tail[d, m])) :
    CL (Tail[d, a :: l]) ≅ CL (Tail[d, a :: m]) :=
  faltingsLambdaWordHeadIso C hregular hdim w d a l ≪≫ sheafTensorIso (Iso.refl _) E ≪≫
    (faltingsLambdaWordHeadIso C hregular hdim w d a m).symm

/-- **The word move system at the place w**: carriers λ(Tail[d, l]_w), morphisms the
isomorphisms of the complex lines, evaluated by the actual determinant transport. -/
def faltingsLambdaWordSystem :
    WordMoveSystem Prime (fun l => pointLambda C w.embedding (CL (Tail[d, l]))) where
  Mor l m := CL (Tail[d, l]) ≅ CL (Tail[d, m])
  idm _ := Iso.refl _
  comp e f := e ≪≫ f
  ev E := (faltingsLambdaWordDet C w E).toEquiv
  ev_idm _ x := faltingsLambdaWordDet_refl_apply C w _ x
  ev_comp e f x := faltingsLambdaWordDet_trans_apply C w e f x
  droppable := faltingsLambdaWordDroppable C
  lift a _ _ E := faltingsLambdaWordLift C hregular hdim w d a E
  swap a b t := (PB).mapIso (faltingsLambdaWordSwapX C hregular hdim d a b t)
  drop a t h := faltingsLambdaWordDrop C hregular hdim w d a t h

/-- A move of `faltingsLambdaWordSystem`. -/
abbrev FaltingsLambdaWordIsMove {l m : List Prime} (E : CL (Tail[d, l]) ≅ CL (Tail[d, m])) :
    Prop :=
  (faltingsLambdaWordSystem C hregular hdim w d).IsMove E

end OnePlace
end ArithCoh.Faltings.RiemannRochConstruction
