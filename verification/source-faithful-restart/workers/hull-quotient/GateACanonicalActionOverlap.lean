import GateACanonicalActionNode

/-! SOURCE-ONLY DRAFT. Actual semilinear overlap substitutions, before their
restriction/gluing squares are checked. All units below are forced by the
original period phase; no overlap action or canonical E is assumed. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOverlap
open GateALevelNodeMap GateANodeCuspTheta
variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)

local instance overlapComplete : IsAdicComplete (RestrictedLaurentSeries.idealOfDefinition S J)
    (RestrictedLaurentSeries S J) :=
  (RestrictedLaurentSeries.isAdicRing S J J.fg_of_isNoetherianRing).toIsAdicComplete

/-- The actual scaled Laurent coordinate, including its explicit inverse. -/
def scaledT (a : Sˣ) : (RestrictedLaurentSeries S J)ˣ :=
  Units.map (algebraMap S (RestrictedLaurentSeries S J)) a * overlapUnitT S J

/-- Construct the overlap map by the existing complete Laurent universal map. -/
def overlapMap (a : Sˣ) : RestrictedLaurentSeries R I →+* RestrictedLaurentSeries S J :=
  letI := overlapAlgR J φ
  unitEval R I (RestrictedLaurentSeries.idealOfDefinition S J)
    (overlap_ideal_le I J φ hφ) (scaledT J a)

theorem overlapMap_T (a : Sˣ) : overlapMap I J φ hφ a (X R I 1) =
    algebraMap S (RestrictedLaurentSeries S J) (a : S) * X S J 1 := by
  letI := overlapAlgR J φ
  rw [overlapMap, unitEval_X, zpow_one]
  rfl

theorem overlapMap_constant (a : Sˣ) (c : R) :
    overlapMap I J φ hφ a (algebraMap R (RestrictedLaurentSeries R I) c) =
      algebraMap S (RestrictedLaurentSeries S J) (φ c) := by
  letI := overlapAlgR J φ
  exact (unitEvalAlgHom R I (RestrictedLaurentSeries.idealOfDefinition S J)
    (overlap_ideal_le I J φ hφ) (scaledT J a)).commutes c

theorem overlapMap_Tinv (a : Sˣ) : overlapMap I J φ hφ a (X R I (-1)) =
    algebraMap S (RestrictedLaurentSeries S J) ((a⁻¹ : Sˣ) : S) * X S J (-1) := by
  letI := overlapAlgR J φ
  rw [overlapMap, unitEval_X, zpow_neg_one]
  rw [scaledT, mul_inv_rev, Units.val_mul]
  change X S J (-1) * algebraMap S (RestrictedLaurentSeries S J) ((a⁻¹ : Sˣ) : S) = _
  exact mul_comm _ _

variable [IsNoetherianRing R]
open GateANodeCuspTheta GateANodePolynomialBackward GateANodeCuspRoot GateACuspThetaLimit
  GateACanonicalActionNode

/-- Actual forward restriction square. Both node factors are retained through
    the original xy relation, rather than assigning an overlap action. -/
theorem forward_square (qR : R) (qS : S) (a b : Sˣ)
    (hq : φ qR = ((a : S)*(b : S))*qS) :
    (overlapMap I J φ hφ a).comp (overlapQuotHom R I qR I.fg_of_isNoetherianRing) =
      (overlapQuotHom S J qS J.fg_of_isNoetherianRing).comp
        (nodeMap I J φ hφ qR qS (a : S) (b : S) hq) := by
  apply node_hom_ext I J φ hφ qR
  · intro c
    rw [RingHom.comp_apply, overlapQuotHom_algebraMap, overlapMap_constant]
  · intro c
    rw [RingHom.comp_apply, nodeMap_constant, overlapQuotHom_algebraMap]
  · rw [RingHom.comp_apply, RingHom.comp_apply, overlapQuotHom_overlapX,
      overlapMap_T, nodeMap_x, map_mul, overlapQuotHom_algebraMap,
      overlapQuotHom_overlapX]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeMap_y, map_mul,
      overlapQuotHom_algebraMap]
    rw [forward_y R I qR I.fg_of_isNoetherianRing,
      forward_y S J qS J.fg_of_isNoetherianRing, map_mul,
      overlapQuotHom_algebraMap, overlapQuotHom_algebraMap]
    change (overlapMap I J φ hφ a) (algebraMap R (RestrictedLaurentSeries R I) qR) *
      (overlapMap I J φ hφ a) (X R I (-1)) =
      algebraMap S (RestrictedLaurentSeries S J) (b : S) *
        (algebraMap S (RestrictedLaurentSeries S J) qS * X S J (-1))
    rw [overlapMap_constant, overlapMap_Tinv, hq, map_mul, map_mul]
    have ha : algebraMap S (RestrictedLaurentSeries S J) (a : S) *
        algebraMap S (RestrictedLaurentSeries S J) ((a⁻¹ : Sˣ) : S) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    calc
      _ = (algebraMap S (RestrictedLaurentSeries S J) (a : S) *
          algebraMap S (RestrictedLaurentSeries S J) ((a⁻¹ : Sˣ) : S)) *
          (algebraMap S (RestrictedLaurentSeries S J) (b : S) *
          (algebraMap S (RestrictedLaurentSeries S J) qS * X S J (-1))) := by ring
      _ = _ := by rw [ha, one_mul]

/-- Actual backward restriction square, through the ORIGINAL inversion chart.
The overlap multiplier is forced to b⁻¹ by y=T⁻¹. -/
theorem backward_square (qR : R) (qS : S) (a b : Sˣ)
    (hq : φ qR = ((a : S)*(b : S))*qS) :
    (overlapMap I J φ hφ b⁻¹).comp (backwardMap R I qR I.fg_of_isNoetherianRing) =
      (backwardMap S J qS J.fg_of_isNoetherianRing).comp
        (nodeMap I J φ hφ qR qS (a : S) (b : S) hq) := by
  apply node_hom_ext I J φ hφ qR
  · intro c
    rw [RingHom.comp_apply, backwardMap_algebraMap, overlapMap_constant]
  · intro c
    rw [RingHom.comp_apply, nodeMap_constant, backwardMap_algebraMap]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeMap_x, map_mul,
      backwardMap_algebraMap, backwardMap_x, backwardMap_x, map_mul,
      overlapMap_constant, overlapMap_T, hq, map_mul, map_mul]
    have hb : algebraMap S (RestrictedLaurentSeries S J) (b : S) *
        algebraMap S (RestrictedLaurentSeries S J) ((b⁻¹ : Sˣ) : S) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    calc
      _ = (algebraMap S (RestrictedLaurentSeries S J) (b : S) *
          algebraMap S (RestrictedLaurentSeries S J) ((b⁻¹ : Sˣ) : S)) *
          (algebraMap S (RestrictedLaurentSeries S J) (a : S) *
          (algebraMap S (RestrictedLaurentSeries S J) qS * X S J 1)) := by ring
      _ = _ := by rw [hb, one_mul]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeMap_y, map_mul,
      backwardMap_algebraMap, backwardMap_y, backwardMap_y, overlapMap_Tinv,
      inv_inv]

section Original
open ActualGaloisUnits GateASourceConstants GateACanonicalActionConstants GateACanonicalActionIntegers
variable (p : ℕ) [Fact p.Prime]
  (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)
  (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = ((q : K) : PadicAlgCl p))
  {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]

/-- The adjacent-node inverse multiplier is derived from the prescribed phase,
not introduced as gluing data. -/
theorem original_adjacent_inverse (σ : GK p K) (i : ℤ) :
    nodeXFactor (A := A) p K q r N hN hr σ i =
      (nodeYFactor (A := A) p K q r N hN hr σ (i+1))⁻¹ := by
  rw [nodeXFactor, nodeYFactor, ← zpow_neg]
  congr 1
  omega

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- On the SAME original O_KN overlap, T scales by the already forced node-i
factor. This is not an independent deck or monodromy choice. -/
def originalOverlapMap (I0 : Ideal A) (σ : GK p K) (i : ℤ) :=
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  overlapMap (radIdeal I0 (Kfield K r N)) (radIdeal I0 (Kfield K r N))
    (integerAction p K q r N hN hr σ).toRingHom
    (integerAction_ideal p K q r N hN hr I0 σ)
    (nodeXFactor (A := A) p K q r N hN hr σ i)
variable (q0 : A) (hbase : algebraMap A (PadicAlgCl p) q0 = ((q : K) : PadicAlgCl p))

/-- The forward square instantiated on the SAME literal original O_KN node.
The existing integral period and actual GK action are not replaced. -/
theorem original_forward_square (I0 : Ideal A) (σ : GK p K) (i : ℤ) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
      GateASourceConstants.Oring.noetherian r N
    (originalOverlapMap p K q r N hN hr I0 σ i).comp
      (overlapQuotHom (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
        (integralPeriod p K q r N hN hr q0 hbase) (Ideal.fg_of_isNoetherianRing _)) =
      (overlapQuotHom (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
        (integralPeriod p K q r N hN hr q0 hbase) (Ideal.fg_of_isNoetherianRing _)).comp
        (originalNodeMap p K q r N hN hr q0 hbase I0 σ i) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  exact forward_square _ _ _ _ _ _ _ _
    (original_relation p K q r N hN hr q0 hbase σ i)

end Original
end Iut.SourceFaithful.GateACanonicalActionOverlap
#print axioms Iut.SourceFaithful.GateACanonicalActionOverlap.overlapMap_T
#print axioms Iut.SourceFaithful.GateACanonicalActionOverlap.originalOverlapMap

#print axioms Iut.SourceFaithful.GateACanonicalActionOverlap.forward_square
#print axioms Iut.SourceFaithful.GateACanonicalActionOverlap.backward_square
#print axioms Iut.SourceFaithful.GateACanonicalActionOverlap.original_adjacent_inverse

#print axioms Iut.SourceFaithful.GateACanonicalActionOverlap.original_forward_square
