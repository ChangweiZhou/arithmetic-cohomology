import LocalSourceAssemblyPostField
import LocalAllLogArchPostLink

/-!
# One source-arrow family produces the joint arithmetic interpretation

Finite input: the FIELD component of the chosen TF/MLF pair arrow, with its
actual finite-ground pair and continuity on the original Qp stage. Arch
input: the chosen actual Aut-holomorphic arrow. Qp linearity, full norm
continuity, full continuous Galois map, Galois square and arch field map
are outputs, not independently supplied interpretations.

All labels and original places belong to the SAME predecessor capsule. The
result feeds the already proved literal whole-field image and native global
Frobenioid constructions. This does not assert existence of these source
arrows, provide the full horizontal Lambda, or identify the all-log output
family. In particular a bare GFrob equivalence is not accepted as a field map.
UNVERIFIED draft; no compiler process has run for this module.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyInterpretation

open NumberField Iut.LocalConstruct Iut.AutHol
open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualLocalFieldRealization
open ActualSourceDeterminantWeights ActualInitialThetaWeightedArch
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j)

local instance successorPrime (p : Nat.Primes) (w : BaseFiber (F := Field h27 S) p) :
    Fact (residueChar (S.initial.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (S.initial.V.sectFin_liesOver w.val)).trans w.property⟩

local instance predecessorPrime (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p) :
    Fact (residueChar (predecessorPlace h27 S j C a w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver
      ((C.predecessor a).initial.V.sectFin_liesOver (C.finitePlace a w.val))).trans
    ((C.finite_prime a w.val).trans w.property)⟩

variable
  (finitePost : ∀ (p : Nat.Primes) (a : Labels S.initial j)
    (_w : BaseFiber (F := Field h27 S) p),
      FiniteLogFactor h27 S j C p a ≃+* PadicAlgCl p)
  (finitePost_baseContinuous : ∀ (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p),
      Continuous (fun q : ℚ_[p] => finitePost p a w
        (algebraMap ℚ_[p] (FiniteLogFactor h27 S j C p a) q)))
  (finiteGround : ∀ (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p) (x : PadicAlgCl p),
      x ∈ PredecessorGround h27 S j C p a w ↔
        LocalSourceAssemblyPostField.closureRingMap p ((C.predecessor a).nativeLog p)
          (finitePost p a w) x ∈
            SuccessorGround h27 S p w)
  (archPost : ∀ (a : Labels S.initial j) (w : InfinitePlace (Field h27 S)),
    ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion ≃ₜ
      (S.initial.V.sectInf w).Completion)
  (archPost_isIso : ∀ (a : Labels S.initial j) (w : InfinitePlace (Field h27 S)),
    IsIso
      (cafStr (LocalAllLogArchPostLink.nativeCAF (C.predecessor a).initial
        ((C.predecessor a).initial.V.sectInf (C.archPlace a w))))
      (cafStr (LocalAllLogArchPostLink.nativeCAF S.initial (S.initial.V.sectInf w)))
      (archPost a w))

/-- The joint finite/arch arithmetic output of the SAME source-arrow family.
There is no independent finite Galois choice or equivariance premise. -/
def interpretation : FieldInterpretation h27 S j C where
  finiteInterpretation p a w :=
    (LocalSourceAssemblyPostField.postAlgMapOfBaseContinuous p ((C.predecessor a).nativeLog p)
      (finitePost p a w) (finitePost_baseContinuous p a w)).symm
  finiteGalois p a w := by
    letI := completionImage_finite p (predecessorPlace h27 S j C a w.val)
    letI := completionImage_finite p (S.initial.V.sectFin w.val)
    exact LocalSourceAssemblyPostField.inverseGalois p ((C.predecessor a).nativeLog p)
      (finitePost p a w) (LocalSourceAssemblyPostField.post_continuous_of_base_continuous p
            ((C.predecessor a).nativeLog p) (finitePost p a w)
            (finitePost_baseContinuous p a w))
      (PredecessorGround h27 S j C p a w) (SuccessorGround h27 S p w)
      (finiteGround p a w)
  finite_equivariant p a w sigma x := by
    letI := completionImage_finite p (predecessorPlace h27 S j C a w.val)
    letI := completionImage_finite p (S.initial.V.sectFin w.val)
    exact LocalSourceAssemblyPostField.inverse_equivariant p ((C.predecessor a).nativeLog p)
      (finitePost p a w) (LocalSourceAssemblyPostField.post_continuous_of_base_continuous p
            ((C.predecessor a).nativeLog p) (finitePost p a w)
            (finitePost_baseContinuous p a w))
      (PredecessorGround h27 S j C p a w) (SuccessorGround h27 S p w)
      (finiteGround p a w) sigma x
  archInterpretation a w :=
    LocalAllLogArchPostLink.archInterpretation h27 S j C a w
      (archPost a w) (archPost_isIso a w)

/-- Whole-field placement uses precisely the interpretation reconstructed
above; no separately chosen global image field occurs. -/
def wholeSourceImage (a : Labels S.initial j) :
    Field h27 S →+* PredecessorTensorRing h27 S j C :=
  wholeImage h27 S j C
    (interpretation h27 S j C finitePost finitePost_baseContinuous finiteGround
      archPost archPost_isIso) a

/-- The original entire number field, before any mu quotient, embeds in the
literal predecessor tensor packet constructed from the chosen arrow family. -/
theorem wholeSourceImage_injective (a : Labels S.initial j) :
    Function.Injective (wholeSourceImage h27 S j C finitePost finitePost_baseContinuous
      finiteGround archPost archPost_isIso a) :=
  wholeImage_injective h27 S j C
    (interpretation h27 S j C finitePost finitePost_baseContinuous finiteGround
      archPost archPost_isIso) a

/-- The actual finite raw-unit test is forced by the reconstructed arrow;
it is not an extra source-domain or comparison premise. -/
theorem finite_whole_unit_iff (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p) (x : Field h27 S) :
    ‖finiteWholeValue h27 S j C
      (interpretation h27 S j C finitePost finitePost_baseContinuous finiteGround
        archPost archPost_isIso) p a w x‖ = 1 ↔
      ‖completionEmbedding p (S.initial.V.sectFin w.val)
        (ActualOriginalAllLogDiagramVerticesFields.finiteValue S.initial w.val x)‖ = 1 :=
  LocalAllLogNormedInterpretation.finiteWholeValue_unit_iff h27 S j C
    (interpretation h27 S j C finitePost finitePost_baseContinuous finiteGround
      archPost archPost_isIso) p a w x

end Iut.SourceFaithful.LocalSourceAssemblyInterpretation

#print axioms Iut.SourceFaithful.LocalSourceAssemblyInterpretation.interpretation
#print axioms Iut.SourceFaithful.LocalSourceAssemblyInterpretation.wholeSourceImage_injective
#print axioms Iut.SourceFaithful.LocalSourceAssemblyInterpretation.finite_whole_unit_iff
