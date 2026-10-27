import GateAThetaObjectGlobalCover

/-!
UNVERIFIED necessary finite-period geometry. Translation by 2N preserves the
ACTUAL doubled coefficients; induced chart equivalences preserve the literal
root and every finite sheet and commute with original overlap maps. This is
not yet a glued shift action, a quotient, or identification with the ORIGINAL
source lattice generator/model. No primary-package shift APIs are imported.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateAThetaObjectPeriodCharts
open GateACuspRootAlgebra GateANativeThetaSheetDoubleRoot GateANodeCuspRoot
open GateANodePolynomialBackward
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- Actual candidate period, keeping all integer labels rather than quotienting them. -/
def shiftIndex (N : ℕ) (i k : ℤ) : ℤ := i + (2 : ℤ) * N * k

lemma shiftIndex_add (i k l : ℤ) :
    shiftIndex N (shiftIndex N i k) l = shiftIndex N i (k+l) := by
  unfold shiftIndex
  ring

lemma doubledCoeff_period (i k : ℤ) :
    doubledCoeff R I q hq hN (shiftIndex N i k) = doubledCoeff R I q hq hN i := by
  have hp : Even ((2 : ℤ)*N*k) := ⟨(N : ℤ)*k, by ring⟩
  have hi : Even (shiftIndex N i k) ↔ Even i := by
    unfold shiftIndex
    rw [Int.even_add]
    simp only [hp, iff_true]
  simp only [doubledCoeff, nodeCoeff, sgn, hi]

/-- Canonical root-chart equivalence; root exponent remains N, not 2N. -/
def periodRootEquiv (i k : ℤ) :
    DoubledRootAlg R I q hq hN (shiftIndex N i k) ≃ₐ[annulusAlgebra R I q]
      DoubledRootAlg R I q hq hN i :=
  AdjoinRoot.algEquivOfEq (annulusAlgebra R I q) _ _
    (by rw [doubledCoeff_period R I q hq hN])

lemma periodRootEquiv_root (i k : ℤ) :
    periodRootEquiv R I q hq hN i k (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.algEquivOfEq_root _ _ _

lemma periodRootEquiv_of (i k : ℤ) (a : annulusAlgebra R I q) :
    periodRootEquiv R I q hq hN i k (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  (periodRootEquiv R I q hq hN i k).commutes a

/-- Canonical endpoint transport for two successive actual period shifts. -/
def periodTwoStepEquiv (i k l : ℤ) :
    DoubledRootAlg R I q hq hN (shiftIndex N (shiftIndex N i k) l) ≃ₐ[annulusAlgebra R I q]
      DoubledRootAlg R I q hq hN i :=
  AdjoinRoot.algEquivOfEq (annulusAlgebra R I q) _ _
    (by rw [doubledCoeff_period R I q hq hN, doubledCoeff_period R I q hq hN])

/-- The chart transport has no hidden root-of-unity cocycle: composition is
exactly the canonical endpoint transport. shiftIndex_add identifies the label. -/
lemma periodRootEquiv_cocycle (i k l : ℤ) :
    (periodRootEquiv R I q hq hN (shiftIndex N i k) l).trans
      (periodRootEquiv R I q hq hN i k) = periodTwoStepEquiv R I q hq hN i k l := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  change periodRootEquiv R I q hq hN i k
      (periodRootEquiv R I q hq hN (shiftIndex N i k) l (AdjoinRoot.root _)) =
    periodTwoStepEquiv R I q hq hN i k l (AdjoinRoot.root _)
  rw [periodRootEquiv_root, periodRootEquiv_root]
  exact (AdjoinRoot.algEquivOfEq_root _ _ _).symm

/-- Same transport on the actual completed Laurent ROOT overlap. -/
def overlapPeriodEquiv (i k : ℤ) :
    RootAlg (overlapQuotHom R I q (IsNoetherian.noetherian I)
      (doubledCoeff R I q hq hN (shiftIndex N i k))) N ≃ₐ[RestrictedLaurentSeries R I]
    RootAlg (overlapQuotHom R I q (IsNoetherian.noetherian I)
      (doubledCoeff R I q hq hN i)) N :=
  AdjoinRoot.algEquivOfEq (RestrictedLaurentSeries R I) _ _
    (by rw [doubledCoeff_period R I q hq hN])

lemma overlapPeriodEquiv_root (i k : ℤ) :
    overlapPeriodEquiv R I q hq hN i k (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.algEquivOfEq_root _ _ _

lemma overlapPeriodEquiv_of (i k : ℤ) (a : RestrictedLaurentSeries R I) :
    overlapPeriodEquiv R I q hq hN i k (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  (overlapPeriodEquiv R I q hq hN i k).commutes a

/-- Exact ORIGINAL forward overlap square, not a supplied equivariance premise. -/
lemma period_forward_square (i k : ℤ) :
    (overlapPeriodEquiv R I q hq hN i k).toRingHom.comp
      (doubledForward R I q hq hN (shiftIndex N i k)) =
    (doubledForward R I q hq hN i).comp
      (periodRootEquiv R I q hq hN i k).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change overlapPeriodEquiv R I q hq hN i k
        (doubledForward R I q hq hN (shiftIndex N i k) (AdjoinRoot.of _ a)) =
      doubledForward R I q hq hN i
        (periodRootEquiv R I q hq hN i k (AdjoinRoot.of _ a))
    rw [periodRootEquiv_of]
    unfold doubledForward
    rw [forwardRoot_of, forwardRoot_of, overlapPeriodEquiv_of]
  · change overlapPeriodEquiv R I q hq hN i k
        (doubledForward R I q hq hN (shiftIndex N i k) (AdjoinRoot.root _)) =
      doubledForward R I q hq hN i
        (periodRootEquiv R I q hq hN i k (AdjoinRoot.root _))
    rw [periodRootEquiv_root]
    unfold doubledForward
    rw [forwardRoot_root, forwardRoot_root, overlapPeriodEquiv_root]

/-- The successor's actual coefficient, with the same shifted source index. -/
lemma doubledCoeff_period_next (i k : ℤ) :
    doubledCoeff R I q hq hN (shiftIndex N i k + 1) =
      doubledCoeff R I q hq hN (i+1) := by
  have hi : shiftIndex N i k + 1 = shiftIndex N (i+1) k := by unfold shiftIndex; ring
  rw [hi, doubledCoeff_period R I q hq hN]

/-- Canonical neighbor transport without suppressing its dependent source index. -/
def neighborPeriodEquiv (i k : ℤ) :
    DoubledRootAlg R I q hq hN (shiftIndex N i k + 1) ≃ₐ[annulusAlgebra R I q]
      DoubledRootAlg R I q hq hN (i+1) :=
  AdjoinRoot.algEquivOfEq (annulusAlgebra R I q) _ _
    (by rw [doubledCoeff_period_next R I q hq hN])

lemma neighborPeriodEquiv_root (i k : ℤ) :
    neighborPeriodEquiv R I q hq hN i k (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.algEquivOfEq_root _ _ _

lemma neighborPeriodEquiv_of (i k : ℤ) (a : annulusAlgebra R I q) :
    neighborPeriodEquiv R I q hq hN i k (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  (neighborPeriodEquiv R I q hq hN i k).commutes a

/-- Exact ORIGINAL backward overlap square; the original T² factor is retained. -/
lemma period_backward_square (i k : ℤ) :
    (overlapPeriodEquiv R I q hq hN i k).toRingHom.comp
      (doubledBackward R I q hq hN (shiftIndex N i k)) =
    (doubledBackward R I q hq hN i).comp
      (neighborPeriodEquiv R I q hq hN i k).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change overlapPeriodEquiv R I q hq hN i k
        (doubledBackward R I q hq hN (shiftIndex N i k) (AdjoinRoot.of _ a)) =
      doubledBackward R I q hq hN i
        (neighborPeriodEquiv R I q hq hN i k (AdjoinRoot.of _ a))
    rw [neighborPeriodEquiv_of]
    unfold doubledBackward
    rw [backwardRoot_of, backwardRoot_of, overlapPeriodEquiv_of]
  · change overlapPeriodEquiv R I q hq hN i k
        (doubledBackward R I q hq hN (shiftIndex N i k) (AdjoinRoot.root _)) =
      doubledBackward R I q hq hN i
        (neighborPeriodEquiv R I q hq hN i k (AdjoinRoot.root _))
    rw [neighborPeriodEquiv_root]
    unfold doubledBackward
    rw [backwardRoot_root, backwardRoot_root, map_mul,
      overlapPeriodEquiv_of, overlapPeriodEquiv_root]

end Iut.SourceFaithful.GateAThetaObjectPeriodCharts
#print axioms Iut.SourceFaithful.GateAThetaObjectPeriodCharts.doubledCoeff_period
#print axioms Iut.SourceFaithful.GateAThetaObjectPeriodCharts.periodRootEquiv_cocycle
#print axioms Iut.SourceFaithful.GateAThetaObjectPeriodCharts.period_forward_square
#print axioms Iut.SourceFaithful.GateAThetaObjectPeriodCharts.period_backward_square
