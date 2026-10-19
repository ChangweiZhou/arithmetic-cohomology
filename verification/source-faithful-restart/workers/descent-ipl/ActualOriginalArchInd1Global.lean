import ActualOriginalArchInd1Tensor
import ActualInitialThetaWeightedInd1Global

/-!
# ORIGINAL all-place full-Ind1 family and actual weighted global application

This closes the previously explicit arch-Ind1 exclusion of the bounded
original Gaussian/root/Ind2/full-nonarch-Ind1 application. The NEW full
all-place procession has one shared capsule permutation. Every actual arch
TM class/lift is retained. Its actual completion pi-ball component family
is proved unchanged, so its TRUE least holomorphic hull and exterior lines
are exactly those used here; no additive Ind1 map is asserted multiplicative
or complex-linear for an independently selected label0 chart.

The constructor below uses the original finite hull determinants and literal
common-power tensors of the original arch exterior lines. No zero arch data,
new support/gluing/bound premise, or q comparison occurs. Earlier native
reconstruction is an explicitly named input. Still absent: original all-log/
Ind3 full output-family identification and its original horizontal q marking.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalArchInd1Global
open NumberField Module CategoryTheory Iut.Frobenioid
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualTautologicalLogFrobenioid ActualOriginalArchInd1Tensor
open ActualInitialThetaWeightedInd1Common
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
variable (RA : ActualOriginalArchInd1.NativeReconstruction)
variable (QI : Iut.QPilotInputs D)

/-- Finite projection of the SAME full all-place procession family. -/
def finiteRegion (p : Nat.Primes) : Set (ActualInitialThetaSourcePacket.Packet D p i) :=
  ⋃ E : ProcessionChoice D logs,
    ActualInitialThetaInd1Binding.action D logs E.finite p i ''
      ActualInitialThetaWeightedCorrelated.region D p (logs p) htwo i

/-- Adding the actual arch components removes no finite class/lift/permutation.
This equality retains full shared processions, not independent per-tuple choices. -/
theorem finiteRegion_eq (p : Nat.Primes) :
    finiteRegion D logs htwo i p = ActualInitialThetaWeightedInd1.region D logs p htwo i := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨E,hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨E.finite,hx⟩
  · intro x hx
    obtain ⟨E,hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr
      ⟨⟨E,fun _ _ w => ActualOriginalArchInd1Native.identity D (D.V.sectInf w)⟩,hx⟩

include RA in
/-- Source exact arch reconstruction guarantees coverage of EVERY full actual TM
class together with EVERY already fixed finite procession choice. -/
theorem every_arch_class (E : ActualInitialThetaWeightedInd1.Choices D logs)
    (a : ∀ k : Fin (((D.ℓ - 1) / 2) + 1), ∀ _j : Fin (k.val+1),
      ∀ w : InfinitePlace (ModField D),
        ActualOriginalArchInd1Native.Automorphism D (D.V.sectInf w)) :
    ∃ A : ProcessionChoice D logs,
      A.finite = E ∧ ∀ k j w, (A.arch k j w).1 = a k j w :=
  all_classes_present D logs RA E a

include R in
/-- FULL original arch family has precisely the old actual source component;
the actual least hull and all its determinant constructions therefore apply. -/
theorem arch_component_eq (t : ActualInitialThetaWeightedArch.ArchTuple D i) :
    componentRegion D logs i t = ActualInitialThetaWeightedArch.elementaryRegion D i t :=
  componentRegion_eq D logs i R t

include R in
/-- No new hull premise: actual leastness after the full all-place procession. -/
theorem arch_hull_least (t : ActualInitialThetaWeightedArch.ArchTuple D i)
    (b : (ActualInitialThetaWeightedArch.Packet D i t)ˣ)
    (hb : componentRegion D logs i t ⊆
      (b : ActualInitialThetaWeightedArch.Packet D i t) •
        ActualInitialThetaWeightedArch.structurePolydisc D i t) :
    ActualInitialThetaWeightedArch.holomorphicHull D i t ⊆
      (b : ActualInitialThetaWeightedArch.Packet D i t) •
        ActualInitialThetaWeightedArch.structurePolydisc D i t :=
  component_hull_least D logs i R t b hb

section Exterior
open ActualInitialThetaWeightedArch ActualInitialThetaWeightedArchLines
local instance (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v
local instance (t : ArchTuple D i) : Algebra ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  complexAlgebra D i t
local instance (t : ArchTuple D i) :
    Module.Finite ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  packet_finite D i t

local instance (t : ArchTuple D i) :
    NormedAddCommGroup (ActualInitialThetaWeightedArch.Packet D i t) :=
  packet_normedGroup D i t
local instance (t : ArchTuple D i) :
    NormedSpace ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  packet_normedSpace D i t

/-- The TRUE top-exterior map of the full-family's PROVED least hull, rather
than a putative complex-linear exterior action of an additive Ind1 choice. -/
theorem arch_exterior_map (t : ArchTuple D i) (x : Line D i t) :
    lineAction D i t x =
      ActualArchDeterminantMetric.determinantLineMap (hullLinearEquiv D i t) x :=
  lineAction_eq_exterior D i t x
end Exterior

local instance (w : InfinitePlace (ModField D)) : Module.Finite ℂ (ArchLine D i w) :=
  arch_finite D i w
local instance (w : InfinitePlace (ModField D)) : NormedAddCommGroup (ArchLine D i w) :=
  arch_normedGroup D i w
local instance (w : InfinitePlace (ModField D)) : NormedSpace ℂ (ArchLine D i w) :=
  arch_normedSpace D i w

/-- ACTUAL constructor application to the original all-place full-Ind1 family.
RA is exactly the earlier arch reconstruction, used by every_arch_class; it
contains no hull, comparison, numerical or prescribed global-object assertion. -/
def collection (_RA : ActualOriginalArchInd1.NativeReconstruction) :=
  ActualArchGlobalLocalization.determinantCollection D.V.sectFin
    (allFiniteObject D logs htwo i R) (allFiniteObject_base D logs htwo i R)
    (ArchLine D i) (archAction D i)
    (ActualInitialThetaWeightedInd1Global.finite_support D logs htwo i R QI)

def globalObject : GlobalRealified (ModField D) := (collection D logs htwo i R QI RA).globalObj

/-- The source-prescribed NONZERO arch metrics survive the full actual Ind1 family. -/
theorem global_arch_pos (w : InfinitePlace (ModField D)) :
    0 < (globalObject D logs htwo i R RA QI).α.2 w :=
  ActualInitialThetaWeightedInd1Global.global_arch_pos D logs htwo i R QI w

/-- Every arch component uses the actual source weighted EXTERIOR determinant,
with the actual complex/real completion normalization retained. -/
theorem global_arch_coordinate (w : InfinitePlace (ModField D)) :
    (globalObject D logs htwo i R RA QI).α.2 w =
      Real.log ‖(ActualSourceCommonRootNormalization.archProcessionCoefficient D i w : ℂ)‖ /
        ActualArchGlobalLocalization.archScale w :=
  ActualInitialThetaWeightedInd1Global.global_arch_coordinate D logs htwo i R QI w

end Iut.SourceFaithful.ActualOriginalArchInd1Global
