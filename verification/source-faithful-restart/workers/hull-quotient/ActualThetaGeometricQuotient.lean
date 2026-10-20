import SourceThetaDataCarrier
import ActualThetaKummerSourceTypes
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization

/-!
# The original once-punctured geometric theta quotient

EtTh§1p11; §2. IMPORTANT: the class-two theta quotient is formed on the
ONCE-PUNCTURED elliptic curve X, and then restricted along the ORIGINAL
X-underlined→X cover. Taking the third commutator of X-underlined instead
would produce a different quotient and is deliberately not done here.

The arithmetic projection on the actual once-punctured group is pinned
by genuine constant-field restriction and by its commutative square with
the existing original underlined arithmetic projection. Its existence is
standard exact-sequence INPUT DATA; no axiom or source comparison is added.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaGeometricQuotient
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualLocalFieldRealization
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- The ORIGINAL once-punctured E, localized at the SAME selected completion. -/
def coreCurve : Orbicurve (Iut.localCompletion (D.V.sectFin w)) :=
  Iut.localize (D.V.sectFin w)
    (Iut.OrbicurveDataSection.XK D.F D.E D.Fbar D.VBad D.prime)

/-- The genuine original localized cover, with its actual field/level/subgroup maps. -/
def coreCover : Orbicurve.Cover (localCurve h27 D w) (coreCurve h27 D w) :=
  Orbicurve.Cover.baseChange (FinitePlace.embedding (D.V.sectFin w).maximalIdeal)
    D.orb.XKu_to_XK

/-- Actual once-punctured arithmetic etale fundamental group. -/
def CorePiEtale : Type u := (coreCurve h27 D w).genuinePi1
instance corePiGroup : Group (CorePiEtale h27 D w) :=
  inferInstanceAs (Group (coreCurve h27 D w).genuinePi1)
instance corePiTopology : TopologicalSpace (CorePiEtale h27 D w) :=
  inferInstanceAs (TopologicalSpace (coreCurve h27 D w).genuinePi1)
instance corePiTopologicalGroup : IsTopologicalGroup (CorePiEtale h27 D w) :=
  inferInstanceAs (IsTopologicalGroup (coreCurve h27 D w).genuinePi1)

/-- The actual underlined-to-once-punctured homomorphism, not an independently chosen map. -/
def originalCoverMap : PiEtale h27 D w →* CorePiEtale h27 D w :=
  genuinePi1Cover (coreCover h27 D w)

theorem originalCoverMap_continuous : Continuous (originalCoverMap h27 D w) :=
  genuinePi1Cover_continuous (coreCover h27 D w)

/-- Actual prequotient automorphisms of the SAME once-punctured function field. -/
abbrev CoreGalois := Genuine.Hgp (coreCurve h27 D w).E (coreCurve h27 D w).level
  (coreCurve h27 D w).M (coreCurve h27 D w).pm

/-- The true prequotient-to-unramified quotient map for the base curve. -/
def coreQuotient : CoreGalois h27 D w →* CorePiEtale h27 D w := QuotientGroup.mk' _

/-- Genuine restriction-to-constants condition for the base curve's arithmetic quotient. -/
def IsCoreRestriction (r : CorePiEtale h27 D w →* GK h27 D w) : Prop :=
  ∃ c : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+* Genuine.Ω (coreCurve h27 D w).E,
    (∀ x : Iut.completionAt D.Kt (D.V.sectFin w),
      c (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) x) =
        algebraMap (Iut.localCompletion (D.V.sectFin w)) (Genuine.Ω (coreCurve h27 D w).E) x) ∧
    (∀ (σ : CoreGalois h27 D w) (a : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)),
      c (galoisAction h27 D w (r (coreQuotient h27 D w σ)) a) = σ.1 (c a))

/-- The exact base arithmetic projection input, with original covering compatibility retained. -/
def CoreArithmeticData (A : ArithmeticProjection h27 D w) :=
  {r : CorePiEtale h27 D w →* GK h27 D w //
    Continuous r ∧ Function.Surjective r ∧ IsCoreRestriction h27 D w r ∧
      r.comp (originalCoverMap h27 D w) = A.etaleProjection h27 D w}

variable (A : ArithmeticProjection h27 D w) (B : CoreArithmeticData h27 D w A)

/-- The ACTUAL geometric group of the ORIGINAL once-punctured E, before any theta quotient. -/
abbrev GeometricEtale := B.1.ker

/-- The actual second commutator subgroup of the ONCE-PUNCTURED geometric group. -/
def secondCommutator : Subgroup (GeometricEtale h27 D w A B) :=
  commutator (GeometricEtale h27 D w A B)

/-- The exact third lower central subgroup, before native topological closure. -/
def thirdCommutator : Subgroup (GeometricEtale h27 D w A B) :=
  ⁅(⊤ : Subgroup (GeometricEtale h27 D w A B)),secondCommutator h27 D w A B⁆

instance secondCommutator_normal : (secondCommutator h27 D w A B).Normal := by
  dsimp [secondCommutator]
  infer_instance

instance thirdCommutator_normal : (thirdCommutator h27 D w A B).Normal := by
  dsimp [thirdCommutator]
  infer_instance

/-- The native CLOSED relation used in the genuine profinite theta quotient. -/
def thetaRelation : Subgroup (GeometricEtale h27 D w A B) :=
  (thirdCommutator h27 D w A B).topologicalClosure

instance thetaRelation_normal : (thetaRelation h27 D w A B).Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- The actual source Delta_X^Theta of the ONCE-PUNCTURED curve. -/
abbrev ThetaGeometricGroup := GeometricEtale h27 D w A B ⧸ thetaRelation h27 D w A B

/-- The original geometric-to-theta quotient map. -/
def thetaProjection : GeometricEtale h27 D w A B →* ThetaGeometricGroup h27 D w A B :=
  QuotientGroup.mk' _

/-- Its native theta relation is contained in the CLOSED abelianization relation. -/
theorem thetaRelation_le_abelianRelation :
    thetaRelation h27 D w A B ≤ (secondCommutator h27 D w A B).topologicalClosure :=
  Subgroup.topologicalClosure_mono (Subgroup.commutator_le_right _ _)

/-- The actual theta-to-abelian quotient, retaining both original relations. -/
def thetaAbelianProjection : ThetaGeometricGroup h27 D w A B →*
    TopologicalAbelianization (GeometricEtale h27 D w A B) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (thetaRelation_le_abelianRelation h27 D w A B)

/-- The ACTUAL source Delta_Theta, before cyclotomic identification/rigidification. -/
abbrev DeltaTheta := (thetaAbelianProjection h27 D w A B).ker

/-- Every actual geometric element has the SAME image in the two quotient constructions. -/
theorem thetaAbelianProjection_mk (g : GeometricEtale h27 D w A B) :
    thetaAbelianProjection h27 D w A B (thetaProjection h27 D w A B g) =
      QuotientGroup.mk g := rfl

/-- The actual geometric subgroup of the SAME original underlined graph kernel. -/
abbrev UnderlinedGraphGeometric (C : GraphCharacter h27 D w) :=
  ((arithmetic h27 D w A).comp C.character.ker.subtype).ker

/-- The true localized cover carries original underlined geometric elements into base geometry.
The arithmetic covering square is used explicitly; no independent identification is chosen. -/
def geometricCoverMap (C : GraphCharacter h27 D w) :
    UnderlinedGraphGeometric h27 D w A C →* GeometricEtale h27 D w A B where
  toFun g := ⟨originalCoverMap h27 D w (tempToEtale h27 D w g.1.1),by
    have hh := congrArg (fun f : PiEtale h27 D w →* GK h27 D w =>
      f (tempToEtale h27 D w g.1.1)) B.2.2.2.2
    exact hh.trans g.2⟩
  map_one' := by apply Subtype.ext; simp only [Subgroup.coe_one,map_one]
  map_mul' g h := by apply Subtype.ext; simp only [Subgroup.coe_mul,map_mul]

/-- The actual image (Delta_Y)^Theta inside the ONCE-PUNCTURED theta quotient. -/
def underlinedThetaImage (C : GraphCharacter h27 D w) :
    Subgroup (ThetaGeometricGroup h27 D w A B) :=
  (geometricCoverMap h27 D w A B C).range.map (thetaProjection h27 D w A B)

/-- Its genuine geometric quotient map, retaining the original cover and arithmetic labels. -/
def thetaYProjection (C : GraphCharacter h27 D w) :
    UnderlinedGraphGeometric h27 D w A C →* underlinedThetaImage h27 D w A B C :=
  ((thetaProjection h27 D w A B).comp (geometricCoverMap h27 D w A B C)).codRestrict _
    (fun g => ⟨geometricCoverMap h27 D w A B C g,⟨g,rfl⟩,rfl⟩)

/-- The ACTUAL inclusion μ_N→μ_(2N), retaining the source half-denominator. -/
def muDoubleInclusion (m : ℕ) : Mu h27 D w m →* Mu h27 D w (2*m) where
  toFun a := ⟨a.1,by
    rw [mem_rootsOfUnity,Nat.mul_comm 2 m,pow_mul,a.2,one_pow]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The ACTUAL cyclotomic portion seen by the original underlined graph geometry.
Its source identification may involve ell*DeltaTheta (EtTh Cor2.18); we do NOT assume it
contains the entire once-punctured DeltaTheta or silently cancel that index. -/
def sourceThetaPart (C : GraphCharacter h27 D w) :
    Subgroup (ThetaGeometricGroup h27 D w A B) :=
  underlinedThetaImage h27 D w A B C ⊓ (thetaAbelianProjection h27 D w A B).ker

/-- Source-shaped EtTh geometric restriction on the genuine ORIGINAL subquotients.
This is an INPUT SIGNATURE, not an existence claim or canonical eta construction.
The exact accepted theorem must provide the correct chi on this ACTUAL subgroup,
including its ell-index/cyclotomic normalization and the source eta identification.
No final comparison, volume inclusion, or arbitrary substitute cyclotome is an input. -/
def HasSourceGeometricRestriction (C : GraphCharacter h27 D w) (m : ℕ)
    (chi : sourceThetaPart h27 D w A B C →* Mu h27 D w m)
    (eta : ContinuousMuCocycle h27 D w A C (2*m)) : Prop :=
  ∃ f : underlinedThetaImage h27 D w A B C →* Mu h27 D w (2*m),
    (∀ g : UnderlinedGraphGeometric h27 D w A C,
      f (thetaYProjection h27 D w A B C g) = eta.value g.1) ∧
    (∀ z : sourceThetaPart h27 D w A B C,
      f (⟨z.1,z.2.1⟩ : underlinedThetaImage h27 D w A B C) =
        muDoubleInclusion h27 D w m (chi z))

end Iut.SourceFaithful.ActualThetaGeometricQuotient

-- Declaration-local audit.
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.coreCurve
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.coreCover
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.CorePiEtale
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.corePiGroup
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.corePiTopology
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.corePiTopologicalGroup
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.originalCoverMap
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.originalCoverMap_continuous
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.CoreGalois
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.coreQuotient
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.IsCoreRestriction
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.CoreArithmeticData
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.GeometricEtale
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.secondCommutator
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thirdCommutator
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.secondCommutator_normal
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thirdCommutator_normal
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaRelation
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaRelation_normal
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.ThetaGeometricGroup
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaProjection
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaRelation_le_abelianRelation
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaAbelianProjection
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.DeltaTheta
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaAbelianProjection_mk
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.UnderlinedGraphGeometric
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.geometricCoverMap
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.underlinedThetaImage
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.thetaYProjection
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.muDoubleInclusion
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.sourceThetaPart
#print axioms Iut.SourceFaithful.ActualThetaGeometricQuotient.HasSourceGeometricRestriction
