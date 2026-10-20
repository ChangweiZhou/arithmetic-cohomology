import ActualOriginalAllLogDiagramVerticesLogImages
import ActualOriginalAllLogDiagramVerticesLocalizationConstants

/-!
# SAME-core Kummer constants in the predecessor logarithmic field image

IUT II4.7/4.8 and III3.3/3.7/3.10(i). This is the direct joint arithmetic
consumer: the actual global core's algebraic constants localize through the
SAME native arithmetic constant embedding, then through the SAME chosen
predecessor field interpretation used to construct the literal MOD image.
The whole-field square, ALL root equations and actual global/local Galois
square are DERIVED. A separate independently chosen constant placement is
not an input. This is WHOLE-field interpretation, not a partial logarithm
applied pointwise to an arbitrary nonunit (in particular not to raw q).
Full source prime-strip/orbispace/ind-topology provenance remains separate.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLogImageKummer
open NumberField Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesNative ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers ActualOriginalAllLogDiagramVerticesCoric
open ActualOriginalAllLogDiagramVerticesGlobalKummer
open ActualOriginalAllLogDiagramVerticesLocalizationFields
open ActualOriginalAllLogDiagramVerticesLocalizationGroups
open ActualOriginalAllLogDiagramVerticesLogImages

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (I : FieldInterpretation h27 S j C)
  (T : TorsionCoreDescent h27 S.initial S.coreDescent)
  (J : ∀ w : Index h27 S.initial, LocalCoreBaseChange h27 S.initial w)

abbrev nativePrime (w : Index h27 S.initial) := ActualNonarchPrimeStrip.prime S.initial w

def nativeFiber (w : Index h27 S.initial) :
    ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) (nativePrime h27 S w) :=
  ⟨w,(ActualNonarchPrimeStrip.prime_eq_base S.initial w).symm⟩

/-- Forced actual global constants placement into the chosen predecessor log field. -/
def constantPlacement (a : Labels S.initial j) (w : Index h27 S.initial) :
    AlgebraicConstants h27 S.initial S.coreDescent →+*
      FiniteLogFactor h27 S j C (nativePrime h27 S w) a := by
  letI : Algebra (Field h27 S) (PadicAlgCl (nativePrime h27 S w)) :=
    ActualOriginalAllLogDiagramVerticesLocalizationConstants.nativeModAlgebra h27 S.initial w
  exact (I.finiteInterpretation (nativePrime h27 S w) a (nativeFiber h27 S w)).toRingHom.comp
    (ActualOriginalAllLogDiagramVerticesLocalizationConstants.constantLocalization
      h27 S.initial S.coreDescent T J w (S.arithmetic w)).toRingHom

/-- SAME whole source field as the actual finite factor of the new MOD image. -/
@[simp] theorem constantPlacement_whole (a : Labels S.initial j)
    (w : Index h27 S.initial) (x : Field h27 S) :
    constantPlacement h27 S j C I T J a w
      (wholeFieldEmbedding h27 S.initial S.coreDescent x) =
    finiteWholeValue h27 S j C I (nativePrime h27 S w) a (nativeFiber h27 S w) x := by
  change I.finiteInterpretation _ a _
      (ActualOriginalAllLogDiagramVerticesLocalizationConstants.constantLocalization
        h27 S.initial S.coreDescent T J w (S.arithmetic w)
        (algebraMap (Field h27 S) (AlgebraicConstants h27 S.initial S.coreDescent) x)) = _
  rw [ActualOriginalAllLogDiagramVerticesLocalizationConstants.constantLocalization_whole]
  rfl

/-- ALL Kummer roots of this native whole-field element keep their true equation. -/
theorem constantPlacement_root (a : Labels S.initial j) (w : Index h27 S.initial)
    (n : ℕ) (r : AlgebraicConstants h27 S.initial S.coreDescent) (x : Field h27 S)
    (hr : r ^ n = wholeFieldEmbedding h27 S.initial S.coreDescent x) :
    constantPlacement h27 S j C I T J a w r ^ n =
      finiteWholeValue h27 S j C I (nativePrime h27 S w) a (nativeFiber h27 S w) x := by
  rw [←map_pow,hr,constantPlacement_whole]

/-- The joint global-core/local-predecessor arithmetic square, on EVERY actual
local etale element. This uses the genuine rational restriction square already
proved in LocalizationConstants and the SAME selected source field output. -/
theorem constantPlacement_arithmetic (a : Labels S.initial j) (w : Index h27 S.initial)
    (G : GlobalArithmeticProjection h27 S.initial S.coreDescent)
    (Q : SourceCoreLocalization h27 S.initial S.coreDescent T J w)
    (g : PiEtale h27 S.initial w) (r : AlgebraicConstants h27 S.initial S.coreDescent) :
    constantPlacement h27 S j C I T J a w (G.val (Q.val g) r) =
      logarithmicGalois ((C.predecessor a).nativeLog (nativePrime h27 S w))
        (I.finiteGalois (nativePrime h27 S w) a (nativeFiber h27 S w)
          ((S.arithmetic w).etaleProjection h27 S.initial w g))
        (constantPlacement h27 S j C I T J a w r) := by
  change I.finiteInterpretation _ a _
      (ActualOriginalAllLogDiagramVerticesLocalizationConstants.constantLocalization
        h27 S.initial S.coreDescent T J w (S.arithmetic w) (G.val (Q.val g) r)) = _
  rw [ActualOriginalAllLogDiagramVerticesLocalizationConstants.arithmetic_square
    h27 S.initial S.coreDescent T J w (S.arithmetic w) G Q g r]
  exact I.finite_equivariant (nativePrime h27 S w) a (nativeFiber h27 S w)
    ((S.arithmetic w).etaleProjection h27 S.initial w g)
    (ActualOriginalAllLogDiagramVerticesLocalizationConstants.constantLocalization
      h27 S.initial S.coreDescent T J w (S.arithmetic w) r)

end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLogImageKummer
