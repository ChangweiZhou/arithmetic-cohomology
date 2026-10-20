import SourceThetaDataCarrier
import ActualThetaGeometricQuotient

/-!
# The retained ORIGINAL ell-cyclotomic scale

EtTh Corollary2.18(i) reconstructs ell*DeltaTheta, NOT an anonymously
identified cyclotome and not all DeltaTheta. DeltaTheta here is the
actual closed class-two quotient kernel of the once-punctured original
curve, reached by the SAME underlined cover.

Centrality of that kernel is proved on the actual closed class-two
quotient (the earlier property described in EtTh§1,p11). No numerical/marked comparison,
SHE or simultaneous intertwining is an input. The constructions below
do not assert existence of the original eta/rigidification/doubled cover.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaCyclotomicScale
open NumberField Iut.Anabelian
open scoped commutatorElement
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaGeometricQuotient
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (B : CoreArithmeticData h27 D w A)

/-- Exact earlier centrality property of the ACTUAL class-two quotient kernel. -/
def ThetaKernelCentral : Prop :=
  ∀ (z : DeltaTheta h27 D w A B) (g : ThetaGeometricGroup h27 D w A B), Commute z.1 g

/-- The actual third-commutator relation is CLOSED in the genuine geometric group. -/
instance thetaRelationClosed : IsClosed
    (thetaRelation h27 D w A B : Set (GeometricEtale h27 D w A B)) :=
  Subgroup.isClosed_topologicalClosure _

/-- Centrality is proved for the ACTUAL quotient, including native topological closure.
Thus it need not be added as an extra source theorem assumption. -/
theorem thetaKernelCentral : ThetaKernelCentral h27 D w A B := by
  let G := GeometricEtale h27 D w A B
  let Q := ThetaGeometricGroup h27 D w A B
  let f : G →* Q := thetaProjection h27 D w A B
  have hf : Continuous f := QuotientGroup.continuous_mk
  have hcenterClosed : IsClosed (Subgroup.center Q : Set Q) := by
    have heq : (Subgroup.center Q : Set Q) =
        ⋂ g : Q, {x : Q | g*x = x*g} := by
      ext x
      simp only [Set.mem_iInter,Set.mem_setOf_eq,SetLike.mem_coe,Subgroup.mem_center_iff]
    rw [heq]
    exact isClosed_iInter (fun g => isClosed_eq
      (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
  let P : Subgroup G := (Subgroup.center Q).comap f
  have hP : IsClosed (P : Set G) := hcenterClosed.preimage hf
  have hcomm : secondCommutator h27 D w A B ≤ P := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (thetaRelation h27 D w A B) y
    change (QuotientGroup.mk (t*x) : Q) = QuotientGroup.mk (x*t)
    apply QuotientGroup.eq.mpr
    have hcomm : ⁅x⁻¹,t⁻¹⁆ ∈ thetaRelation h27 D w A B := by
      apply Subgroup.le_topologicalClosure (thirdCommutator h27 D w A B)
      rw [thirdCommutator,Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator
        ((secondCommutator h27 D w A B).inv_mem hx) (Subgroup.mem_top t⁻¹)
    have heq : (t*x)⁻¹*(x*t) = ⁅x⁻¹,t⁻¹⁆ := by
      apply Subtype.ext
      change (t.1*x.1)⁻¹*(x.1*t.1) = x.1⁻¹*t.1⁻¹*(x.1⁻¹)⁻¹*(t.1⁻¹)⁻¹
      simp only [mul_inv_rev,inv_inv,mul_assoc]
    rw [heq]
    exact hcomm
  have hclosure := (secondCommutator h27 D w A B).topologicalClosure_minimal hcomm hP
  intro z y
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (thetaRelation h27 D w A B) z.1
  have hxcomm : x ∈ (secondCommutator h27 D w A B).topologicalClosure := by
    have hz := z.2
    rw [← hx] at hz
    change (QuotientGroup.mk x : G ⧸ (secondCommutator h27 D w A B).topologicalClosure) =
      QuotientGroup.mk (1 : G) at hz
    have hm : x⁻¹*1 ∈ (secondCommutator h27 D w A B).topologicalClosure :=
      QuotientGroup.eq.mp hz
    exact (Subgroup.inv_mem_iff (H := (secondCommutator h27 D w A B).topologicalClosure)).mp
      (by simpa only [mul_one] using hm)
  have hzcenter : z.1 ∈ Subgroup.center Q := by
    rw [← hx]
    exact hclosure hxcomm
  exact (Subgroup.mem_center_iff.mp hzcenter y).symm

variable (hc : ThetaKernelCentral h27 D w A B)

/-- The source ell-map uses the actual original admissible prime and actual DeltaTheta. -/
def ellPower : DeltaTheta h27 D w A B →* ThetaGeometricGroup h27 D w A B where
  toFun z := z.1 ^ D.prime.ℓ
  map_one' := one_pow _
  map_mul' z t := (hc z t.1).mul_pow _

/-- Literal ell*DeltaTheta as an image in the ACTUAL original theta quotient. -/
def ellTheta : Subgroup (ThetaGeometricGroup h27 D w A B) :=
  (ellPower h27 D w A B hc).range

/-- Each actual ell-multiple retains its exact source representative. -/
theorem ellPower_mem (z : DeltaTheta h27 D w A B) :
    ellPower h27 D w A B hc z ∈ ellTheta h27 D w A B hc := ⟨z,rfl⟩

/-- The full source index is retained; only containment in the genuine kernel follows here. -/
theorem ellTheta_le_deltaTheta :
    ellTheta h27 D w A B hc ≤ DeltaTheta h27 D w A B := by
  rintro z ⟨t,rfl⟩
  exact (DeltaTheta h27 D w A B).pow_mem t.2 _

/-- The source ell-cyclotome really is commutative because it lies in the actual central kernel. -/
instance ellThetaIsMulCommutative : IsMulCommutative (ellTheta h27 D w A B hc) :=
  ⟨⟨fun z t => Subtype.ext
      (hc ⟨z.1,ellTheta_le_deltaTheta h27 D w A B hc z.2⟩ t.1).eq⟩⟩

/-- Exact reduction by N on the retained source ell-cyclotome. -/
def cyclotomicPower (N : ℕ) : ellTheta h27 D w A B hc →* ellTheta h27 D w A B hc where
  toFun z := z^N
  map_one' := one_pow _
  map_mul' z t := by
    apply Subtype.ext
    exact (hc ⟨z.1,ellTheta_le_deltaTheta h27 D w A B hc z.2⟩ t.1).mul_pow N

/-- The TRUE source finite cyclotomic quotient, before identifying it with field roots of unity. -/
abbrev CyclotomicReduction (N : ℕ) :=
  ellTheta h27 D w A B hc ⧸ (cyclotomicPower h27 D w A B hc N).range

/-- Actual reduction from the retained original integral cyclotome. -/
def cyclotomicReduction (N : ℕ) :
    ellTheta h27 D w A B hc →* CyclotomicReduction h27 D w A B hc N :=
  QuotientGroup.mk' _

/-- A cyclotomic rigidification is an isomorphism from THIS quotient to ACTUAL mu_N.
Its precise source orientation/normalization is additional accepted upstream content;
selecting an arbitrary isomorphism is not called the canonical source rigidification. -/
abbrev CyclotomicRigidification (N : ℕ) :=
  CyclotomicReduction h27 D w A B hc N ≃* Mu h27 D w N

/-- Exact inclusion of the retained source cyclotome into the genuine underlined image.
EtTh Cor2.18 supplies the canonical source interpretation; it is not canceled with ell. -/
def SourceCoverContainsCyclotome (C : GraphCharacter h27 D w) : Prop :=
  ellTheta h27 D w A B hc ≤ underlinedThetaImage h27 D w A B C

/-- The precise source half-denominator geometric restriction on the SAME original groups.
This is a scoped upstream theorem SIGNATURE only, not an eta existence theorem.
No final q-comparison/approximation/volume assertion appears in it. -/
def HasEtThGeometricRestriction (C : GraphCharacter h27 D w) (N : ℕ)
    (hi : SourceCoverContainsCyclotome h27 D w A B hc C)
    (chi : CyclotomicRigidification h27 D w A B hc N)
    (eta : ContinuousMuCocycle h27 D w A C (2*N)) : Prop :=
  ∃ f : underlinedThetaImage h27 D w A B C →* Mu h27 D w (2*N),
    (∀ g : UnderlinedGraphGeometric h27 D w A C,
      f (thetaYProjection h27 D w A B C g) = eta.value g.1) ∧
    (∀ z : ellTheta h27 D w A B hc,
      f ⟨z.1,hi z.2⟩ = muDoubleInclusion h27 D w N
        (chi (cyclotomicReduction h27 D w A B hc N z)))

end Iut.SourceFaithful.ActualThetaCyclotomicScale

-- Exhaustive scoped named declaration audit.
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.ThetaKernelCentral
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.thetaRelationClosed
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.thetaKernelCentral
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.ellPower
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.ellTheta
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.ellPower_mem
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.ellTheta_le_deltaTheta
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.ellThetaIsMulCommutative
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.cyclotomicPower
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.CyclotomicReduction
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.cyclotomicReduction
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.CyclotomicRigidification
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.SourceCoverContainsCyclotome
#print axioms Iut.SourceFaithful.ActualThetaCyclotomicScale.HasEtThGeometricRestriction
