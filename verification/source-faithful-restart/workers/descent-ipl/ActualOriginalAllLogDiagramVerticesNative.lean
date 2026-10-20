import SourceThetaDataCarrier
import ActualOriginalAllLogDiagramVerticesPackets
import ActualOriginalAllLogDiagramVerticesBundles
import ActualOriginalAllLogDiagramPartial
import ActualOriginalAllLogDiagramVerticesCore

/-!
# Actual WHOLE arithmetic vertex endpoints and genuine source structural inputs

III3.11(i)(a)-(c),(ii)(a)-(c). Local fields/categories, all capsules/places,
both WHOLE-field roles, both actual global presentations and ALL localization
functors are DERIVED, rather than arbitrary fields of this record. Native
unit action and partial-log data are retained BEFORE torsion quotienting.

A source construction must provide the original geometric/eta identity jointly
with these actual endpoints; arbitrary structural eta data is not declared
canonical. Nothing here declares an integer-copy family a log-theta lattice.
Links and exact source existence are separate. No comparison/region/bound field.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesNative
open CategoryTheory NumberField Iut.Frobenioid Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesFields

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27

/-- Actual native source choices. It contains no arbitrary regions or gluing claim. -/
structure Vertex where
  initial : Iut.InitialThetaData.{u}
  coreDescent : ActualOriginalAllLogDiagramVerticesCore.CoreDescent h27 initial
  nativeLog : ∀ p : Nat.Primes, NativeLogarithm p
  arithmetic : ∀ w : Index h27 initial, ArithmeticProjection h27 initial w

variable (V : Vertex h27)

abbrev Field := WholeField V.initial
abbrev Stages := ActualOriginalAllLogDiagramVerticesPackets.Stage V.initial
abbrev Packet (j : Stages h27 V) :=
  ActualOriginalAllLogDiagramVerticesPackets.GlobalPacket V.initial j

/-- The MOD and mod WHOLE fields have BOTH explicit source roles and embeddings.
At this fixed holomorphic vertex their ring comparison is the native identity;
no vertical identification is inferred from that fact. -/
abbrev MODField (_j : Stages h27 V) := Field h27 V
abbrev modField (_j : Stages h27 V) := Field h27 V

def MOD_embedding (j : Stages h27 V) : MODField h27 V j →+* Packet h27 V j :=
  ActualOriginalAllLogDiagramVerticesPackets.wholeEmbedding V.initial j

def mod_embedding (j : Stages h27 V) : modField h27 V j →+* Packet h27 V j :=
  ActualOriginalAllLogDiagramVerticesPackets.wholeEmbedding V.initial j

def fieldComparison (j : Stages h27 V) : modField h27 V j ≃+* MODField h27 V j :=
  RingEquiv.refl _

theorem wholeField_square (j : Stages h27 V) :
    (MOD_embedding h27 V j).comp (fieldComparison h27 V j).toRingHom = mod_embedding h27 V j := rfl

/-- Multiplicative source presentation retains the WHOLE native rational functions. -/
abbrev MODGlobal := ActualOriginalAllLogDiagramVerticesArithmetic.Arithmetic (Field h27 V)
/-- Additive source presentation retains ACTUAL local sections and arch metrics. -/
abbrev modGlobal := ActualOriginalAllLogDiagramVerticesBundles.BundlePresentation (Field h27 V)
abbrev realGlobal := GlobalRealified (Field h27 V)

abbrev globalComparison : modGlobal h27 V ⥤ MODGlobal h27 V :=
  ActualOriginalAllLogDiagramVerticesBundles.comparison (Field h27 V)
abbrev MOD_realification : MODGlobal h27 V ⥤ realGlobal h27 V :=
  ActualOriginalAllLogDiagramVerticesArithmetic.realify (Field h27 V)
abbrev mod_realification : modGlobal h27 V ⥤ realGlobal h27 V :=
  ActualOriginalAllLogDiagramVerticesBundles.realify (Field h27 V)

def selectedPlace : FinitePlace (Field h27 V) → FinitePlace V.initial.Kt := V.initial.V.sectFin
instance selectedPlace_over (w : FinitePlace (Field h27 V)) :
    Fact (FinitePlace.LiesOver (selectedPlace h27 V w) w) := ⟨V.initial.V.sectFin_liesOver w⟩

abbrev AllPlaces := ActualArchGlobalLocalization.AllPlaces (F := Field h27 V)
abbrev LocalRealified (w : AllPlaces h27 V) :=
  ActualArchGlobalLocalization.localRealified (selectedPlace h27 V) w
abbrev LocalMu (w : AllPlaces h27 V) := ActualArchGlobalLocalization.localMu (selectedPlace h27 V) w
abbrev LocalBase (w : AllPlaces h27 V) :=
  ActualArchGlobalLocalization.localBase (selectedPlace h27 V) w

/-- ALL prescribed source localizations, with the actual native relative degrees. -/
def MOD_localization (w : AllPlaces h27 V) : MODGlobal h27 V ⥤ LocalRealified h27 V w :=
  ActualOriginalAllLogDiagramVerticesArithmetic.localize (selectedPlace h27 V) w

def mod_localization (w : AllPlaces h27 V) : modGlobal h27 V ⥤ LocalRealified h27 V w :=
  ActualOriginalAllLogDiagramVerticesBundles.localize (selectedPlace h27 V) w

theorem localization_square (w : AllPlaces h27 V) :
    globalComparison h27 V ⋙ MOD_localization h27 V w = mod_localization h27 V w := rfl

/-- The actual original units BEFORE own torsion quotient at every tempered cover. -/
abbrev RawUnits (w : Index h27 V.initial)
    (B : ActualOriginalAllLogDiagramUnits.Base h27 V.initial w) :=
  ActualOriginalAllLogDiagramUnits.rawUnits h27 V.initial w (V.arithmetic w) B

/-- Actual vertex log graph, on its TRUE cover-specific unit domain. -/
def partialLog (w : Index h27 V.initial)
    (B : ActualOriginalAllLogDiagramUnits.Base h27 V.initial w)
    (x : PadicAlgCl (ActualNonarchPrimeStrip.prime V.initial w))
    (y : LogField (V.nativeLog (ActualNonarchPrimeStrip.prime V.initial w))) : Prop :=
  ActualOriginalAllLogDiagramPartial.graph h27 V.initial w (V.arithmetic w)
    (V.nativeLog (ActualNonarchPrimeStrip.prime V.initial w)) B x y

/- The SAME canonical eta/cover/rigidification data is the exact external
   ActualEtThJointSourceInterface.JointRootStructuralInput. Repackaging it does
   not supply its canonical inhabitant or its global coric/localization binding.
   See VerticesSourceSignature for the full unassembled earlier-source boundary. -/
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesNative
