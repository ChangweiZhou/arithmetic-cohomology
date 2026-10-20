import SourceThetaDataCarrier
import ActualThetaCoverEta

/-!
# Joint original EtTh root-class structural interface

This types the STRUCTURAL portion of the accepted earlier EtTh results
on actual original groups. The arithmetic equivariance of rigidification
is tested against ACTUAL core conjugation and the SAME native GK quotient;
no free action on an anonymous cyclotome is provided.

The fields below are earlier-source INPUT DATA, not existence proofs.
Precisely identifying H and eta with the canonical reconstructed source
cover/class, and binding its normalized mu-minus geometric evaluation,
remain separate requirements. No SHE, xi-f or simultaneous marked-bound
condition is present. Printed III3.11 is separate from those remarks.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualEtThJointSourceInterface
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaSectionExtension
open ActualThetaGeometricQuotient ActualThetaCyclotomicScale ActualThetaCoverEta
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C)) (B : CoreArithmeticData h27 D w A)
variable (hc : ThetaKernelCentral h27 D w A B)

/-- Genuine arithmetic core conjugation on its actual geometric kernel.
There is no independently selected replacement group action. -/
def nativeCoreConjugation : CorePiEtale h27 D w →* MulAut (GeometricEtale h27 D w A B) :=
  MulAut.conjNormal

/-- The actual ell-scaled finite class of a true once-punctured geometric representative. -/
def ellClassOfGeometric (N : ℕ) (x : GeometricEtale h27 D w A B)
    (hx : thetaProjection h27 D w A B x ∈ DeltaTheta h27 D w A B) :
    CyclotomicReduction h27 D w A B hc N :=
  cyclotomicReduction h27 D w A B hc N
    ⟨ellPower h27 D w A B hc ⟨thetaProjection h27 D w A B x,hx⟩,
      ellPower_mem h27 D w A B hc _⟩

/-- Exact arithmetic cyclotomic equivariance required of the source rigidification.
Actual representatives cover all DeltaTheta; actual core conjugation and B's genuine
constant-field restriction determine the action. The existential is a membership
PROOF, not a freely chosen transported arithmetic object or an approximation bound. -/
def RootRigidificationGaloisEquivariant (N : ℕ)
    (chi : CyclotomicRigidification h27 D w A B hc N) : Prop :=
  ∀ (g : CorePiEtale h27 D w) (x : GeometricEtale h27 D w A B)
    (hx : thetaProjection h27 D w A B x ∈ DeltaTheta h27 D w A B),
    ∃ hy : thetaProjection h27 D w A B
        (nativeCoreConjugation h27 D w A B g x) ∈ DeltaTheta h27 D w A B,
      chi (ellClassOfGeometric h27 D w A B hc N
        (nativeCoreConjugation h27 D w A B g x) hy) =
      galoisMu h27 D w N (B.1 g) (chi (ellClassOfGeometric h27 D w A B hc N x hx))

/-- The source doubled-cover stabilizer in the ACTUAL original PiX, retaining its embedding. -/
def doubleCoverBase : Subgroup (PiX h27 D w) := H.map C.character.ker.subtype

/-- Structural joint earlier-source witness on SAME actual H/C/B/ell-cyclotome.
EtTh Lemma1.2/Prop1.3 provide base compatibility; pp37–38/Cor2.18 provide
root classes and rigidification. ALL identities are retained jointly here.
This record alone DOES NOT identify arbitrary H/eta as the canonical source.
The genuine source geometric identification/evaluation is still required upstream. -/
def JointRootStructuralInput
    (hi : ellTheta h27 D w A B hc ≤ coverThetaImage h27 D w A C H B) :=
  Σ root : CompatibleCoverEtaSystem h27 D w A C H,
  Σ base : (∀ N : ℕ+, ContinuousMuCocycle h27 D w A C (2*N)),
  {chi : (∀ N : ℕ+, CyclotomicRigidification h27 D w A B hc N) //
    IsCanonicalGraph h27 D w C ∧
    IsOpen (doubleCoverBase h27 D w C H : Set (PiX h27 D w)) ∧
    Countable ((PiX h27 D w) ⧸ doubleCoverBase h27 D w C H) ∧
    (doubleCoverBase h27 D w C H).Normal ∧
    (∀ (N k : ℕ+) (g : PiY h27 D w C),
      ((base (N*k)).value g).1 ^ (k : ℕ) = ((base N).value g).1) ∧
    (∀ (N k : ℕ+) (z : ellTheta h27 D w A B hc),
      ((chi (N*k)) (cyclotomicReduction h27 D w A B hc (N*k) z)).1 ^ (k : ℕ) =
        ((chi N) (cyclotomicReduction h27 D w A B hc N z)).1) ∧
    (∀ N : ℕ+, RootRigidificationGaloisEquivariant h27 D w A B hc N (chi N)) ∧
    (∀ N : ℕ+, HasSourceRootGeometricRestriction h27 D w A C H B hc N hi
      (chi N) (root.eta N)) ∧
    (∀ N : ℕ+, HasSourceEllRootRelation h27 D w A C H N (root.eta N) (base N))}

/-- The actual cover-level coherent eta witness is retained without changing its domain. -/
def JointRootStructuralInput.root
    (hi : ellTheta h27 D w A B hc ≤ coverThetaImage h27 D w A C H B)
    (T : JointRootStructuralInput h27 D w A C H B hc hi) := T.1

/-- The SAME unrooted half-denominator witness, not a relabeled root class. -/
def JointRootStructuralInput.base
    (hi : ellTheta h27 D w A B hc ≤ coverThetaImage h27 D w A C H B)
    (T : JointRootStructuralInput h27 D w A C H B hc hi) := T.2.1

/-- The retained arithmetic/allN-compatible originalell rigidification family. -/
def JointRootStructuralInput.cyclotomic
    (hi : ellTheta h27 D w A B hc ≤ coverThetaImage h27 D w A C H B)
    (T : JointRootStructuralInput h27 D w A C H B hc hi) := T.2.2.1

variable (hi : ellTheta h27 D w A B hc ≤ coverThetaImage h27 D w A C H B)
variable (T : JointRootStructuralInput h27 D w A C H B hc hi)

/-- The true source cover object in the FULL original connected-cover category.
Its canonical source identification is required of the earlier witness, not inferred
from a generic index-two label. No arrows or arithmetic base automorphisms are discarded. -/
def doubleCover : Iut.Frobenioid.OrbitObj (PiX h27 D w) :=
  ⟨doubleCoverBase h27 D w C H,T.2.2.2.2.1⟩

/-- The SAME true cover with the accepted original countability proof. -/
def doubleCountableCover : CountableCovers (PiX h27 D w) :=
  ⟨doubleCover h27 D w A C H B hc hi T,T.2.2.2.2.2.1⟩

/-- An actual accepted source witness yields its genuine signed section at EVERY N.
This is a conditional construction, not a declaration that the witness exists/canonical. -/
def sectionAt (N : ℕ+) : H →* PiYMu h27 D w A C N :=
  thetaSectionOnCover h27 D w A C H N ((T.root h27 D w A C H B hc hi).eta N)

/-- Its root transitions are checked on the SAME source cover; no copy-field lattice is substituted. -/
theorem sectionAt_compatible (N k : ℕ+) :
    (extensionRootReduction h27 D w A C N k).comp
      (sectionAt h27 D w A C H B hc hi T (N*k)) =
        sectionAt h27 D w A C H B hc hi T N :=
  sourceSections_compatible h27 D w A C H (T.root h27 D w A C H B hc hi) N k

/-- The exact original H marking remains the quotient at every level. -/
theorem sectionAt_projects (N : ℕ+) :
    (extensionProjection h27 D w A C N).comp
      (sectionAt h27 D w A C H B hc hi T N) = H.subtype := rfl

end Iut.SourceFaithful.ActualEtThJointSourceInterface

-- Exhaustive scoped named declaration audit.
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.nativeCoreConjugation
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.ellClassOfGeometric
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.RootRigidificationGaloisEquivariant
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.doubleCoverBase
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.JointRootStructuralInput
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.JointRootStructuralInput.root
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.JointRootStructuralInput.base
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.JointRootStructuralInput.cyclotomic
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.doubleCover
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.doubleCountableCover
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.sectionAt
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.sectionAt_compatible
#print axioms Iut.SourceFaithful.ActualEtThJointSourceInterface.sectionAt_projects
