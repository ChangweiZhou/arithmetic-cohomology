import GateALevelNodeMap
import GateACanonicalActionIntegers

/-! SOURCE-ONLY DRAFT. Actual completed semilinear node map with explicit
scalars. For the original GK coefficient action the intended scalars are
the PROVED forced phase powers zeta^i, zeta^(1-i), not free characters.
This file constructs the missing completed-ring map itself. Identifying
the original source line action and assembling its global group action
are not assumptions or conclusions here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionNode
open GateALevelNodeMap GateANodeCuspTheta
variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)
  (qR : R) (qS a b : S) (hq : φ qR = (a * b) * qS)

local instance nodeComplete : IsAdicComplete (annulusIdealOfDefinition S J qS)
    (annulusAlgebra S J qS) :=
  (annulus_isAdicRing S J qS J.fg_of_isNoetherianRing).toIsAdicComplete

/-- Evaluate the actual restricted polydisc through the given coefficient
map and the literal scalar-times-original-coordinate images. -/
def polynomialMap : annulusRing R I →+* annulusAlgebra S J qS :=
  letI := nodeAlgR J φ qS
  RestrictedPowerSeries.evalHom R I 2 (annulusIdealOfDefinition S J qS)
    (node_ideal_le I J φ hφ qS)
    ![algebraMap S (annulusAlgebra S J qS) a * overlapX S J qS,
      algebraMap S (annulusAlgebra S J qS) b * overlapY S J qS]

theorem polynomialMap_x : polynomialMap I J φ hφ qS a b (annulusX R I) =
    algebraMap S (annulusAlgebra S J qS) a * overlapX S J qS := by
  letI := nodeAlgR J φ qS
  rw [polynomialMap, annulusX, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem polynomialMap_y : polynomialMap I J φ hφ qS a b (annulusY R I) =
    algebraMap S (annulusAlgebra S J qS) b * overlapY S J qS := by
  letI := nodeAlgR J φ qS
  rw [polynomialMap, annulusY, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem polynomialMap_constant (c : R) :
    polynomialMap I J φ hφ qS a b (algebraMap R (annulusRing R I) c) =
      algebraMap S (annulusAlgebra S J qS) (φ c) := by
  letI := nodeAlgR J φ qS
  rw [← RestrictedPowerSeries.of_C_eq_algebraMap, polynomialMap,
    RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_C]
  rfl

include hq in
theorem polynomialMap_relation :
    polynomialMap I J φ hφ qS a b (annulusRel R I qR) = 0 := by
  rw [annulusRel, map_sub, map_mul, polynomialMap_x, polynomialMap_y,
    polynomialMap_constant, mul_mul_mul_comm, overlapX_mul_overlapY,
    ← map_mul, ← map_mul, hq, sub_self]

/-- The constructed map of the ORIGINAL completed node rings. -/
def nodeMap : annulusAlgebra R I qR →+* annulusAlgebra S J qS :=
  Ideal.Quotient.lift (annulusIdeal R I qR) (polynomialMap I J φ hφ qS a b) <| by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, polynomialMap_relation I J φ hφ qR qS a b hq, zero_mul]

theorem nodeMap_mk (z : annulusRing R I) :
    nodeMap I J φ hφ qR qS a b hq (annulusMk R I qR z) =
      polynomialMap I J φ hφ qS a b z := Ideal.Quotient.lift_mk _ _ _

theorem nodeMap_x : nodeMap I J φ hφ qR qS a b hq (overlapX R I qR) =
    algebraMap S (annulusAlgebra S J qS) a * overlapX S J qS := by
  rw [overlapX, nodeMap_mk, polynomialMap_x]

theorem nodeMap_y : nodeMap I J φ hφ qR qS a b hq (overlapY R I qR) =
    algebraMap S (annulusAlgebra S J qS) b * overlapY S J qS := by
  rw [overlapY, nodeMap_mk, polynomialMap_y]

theorem nodeMap_constant (c : R) :
    nodeMap I J φ hφ qR qS a b hq (algebraMap R (annulusAlgebra R I qR) c) =
      algebraMap S (annulusAlgebra S J qS) (φ c) := by
  rw [← AlgHom.commutes (annulusMk R I qR) c, nodeMap_mk, polynomialMap_constant]

theorem nodeMap_ideal :
    (annulusIdealOfDefinition R I qR).map (nodeMap I J φ hφ qR qS a b hq) ≤
      annulusIdealOfDefinition S J qS := by
  rw [annulusIdealOfDefinition_eq, annulusIdealOfDefinition_eq]
  exact map_extension_le I J φ hφ _ (nodeMap_constant I J φ hφ qR qS a b hq)

variable [IsNoetherianRing R] in
/-- Actual contravariant formal-node morphism, before any global action. -/
def formalNodeMap : locallyRingedSpaceObj (annulusIdealOfDefinition S J qS) ⟶
    locallyRingedSpaceObj (annulusIdealOfDefinition R I qR) :=
  locallyRingedSpaceMap _ _ (nodeMap I J φ hφ qR qS a b hq)
    (Ideal.map_le_iff_le_comap.mp (nodeMap_ideal I J φ hφ qR qS a b hq))

section Original
open ActualGaloisUnits GateASourceConstants GateACanonicalActionConstants GateACanonicalActionIntegers
variable (p : ℕ) [Fact p.Prime]
  (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)
  (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = ((q : K) : PadicAlgCl p))
  {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]
  (q0 : A) (hbase : algebraMap A (PadicAlgCl p) q0 = ((q : K) : PadicAlgCl p))

/-- The EXISTING r_N in its actual integral closure, using its original
    power equation over A; this chooses no new root. -/
def integralPeriod : integralClosure A (Kfield K r N) :=
  mkO (A := A) (Kfield K r N) (r N) (root_mem_Kfield r N) hN q0 (hr.trans hbase.symm)

theorem integralPeriod_val :
    (integralPeriod p K q r N hN hr q0 hbase : Kfield K r N) = period p K r N :=
  Subtype.ext rfl

theorem integralPeriod_pow :
    integralPeriod p K q r N hN hr q0 hbase ^ N =
      algebraMap A (integralClosure A (Kfield K r N)) q0 := by
  apply GateASourceConstants.val_injective
  rw [val_pow, val_algebraMap]
  change r N ^ N = algebraMap A (PadicAlgCl p) q0
  exact hr.trans hbase.symm

theorem integralPeriod_mem (I0 : Ideal A) (hq0 : q0 ∈ I0) :
    integralPeriod p K q r N hN hr q0 hbase ∈ radIdeal I0 (Kfield K r N) :=
  ⟨N, by rw [integralPeriod_pow]; exact Ideal.mem_map_of_mem _ hq0⟩

/-- Exact original coefficient-action relation needed by the completed node
    map, with BOTH factors forced by the original period phase. -/
theorem original_relation (σ : GK p K) (i : ℤ) :
    integerAction p K q r N hN hr σ (integralPeriod p K q r N hN hr q0 hbase) =
      ((nodeXFactor (A := A) p K q r N hN hr σ i : integralClosure A (Kfield K r N)) *
       (nodeYFactor (A := A) p K q r N hN hr σ i : integralClosure A (Kfield K r N))) *
        integralPeriod p K q r N hN hr q0 hbase := by
  change integerAction p K q r N hN hr σ (integralPeriod p K q r N hN hr q0 hbase) =
    ((nodeXFactor (A := A) p K q r N hN hr σ i *
      nodeYFactor (A := A) p K q r N hN hr σ i : (integralClosure A (Kfield K r N))ˣ) :
        integralClosure A (Kfield K r N)) * integralPeriod p K q r N hN hr q0 hbase
  rw [node_factors]
  exact integerAction_period p K q r N hN hr σ _ (integralPeriod_val p K q r N hN hr q0 hbase)

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- The actual original GK completed-node map at integer label i. The
    Noetherian instance is the existing PROVED finite O_KN theorem, never
    an assumed O_J finiteness/Noetherian statement. -/
def originalNodeMap (I0 : Ideal A) (σ : GK p K) (i : ℤ) :=
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  nodeMap (radIdeal I0 (Kfield K r N)) (radIdeal I0 (Kfield K r N))
    (integerAction p K q r N hN hr σ).toRingHom (integerAction_ideal p K q r N hN hr I0 σ)
    (integralPeriod p K q r N hN hr q0 hbase) (integralPeriod p K q r N hN hr q0 hbase)
    (nodeXFactor (A := A) p K q r N hN hr σ i : integralClosure A (Kfield K r N))
    (nodeYFactor (A := A) p K q r N hN hr σ i : integralClosure A (Kfield K r N))
    (original_relation p K q r N hN hr q0 hbase σ i)

end Original

end Iut.SourceFaithful.GateACanonicalActionNode
#print axioms Iut.SourceFaithful.GateACanonicalActionNode.nodeMap_x
#print axioms Iut.SourceFaithful.GateACanonicalActionNode.nodeMap_y
#print axioms Iut.SourceFaithful.GateACanonicalActionNode.formalNodeMap

#print axioms Iut.SourceFaithful.GateACanonicalActionNode.originalNodeMap
