import GateACuspThetaLimit
import GateANodePolynomialBackward
/-!
# Gate A3: the cusp theta section on the ACTUAL completed Tate node

Specializes `GateACuspThetaLimit` to the genuine completed node ring
`A = annulusAlgebra R I q = R{x,y}/(xy - q)` (with its own ideal of definition, a complete adic
ring by `annulus_isAdicRing`) and the genuine completed overlap ring
`B = RestrictedLaurentSeries R I` (complete adic by `RestrictedLaurentSeries.isAdicRing`).
The two restriction maps are the actual ones already used for the quadratic divisor:
* forward: `overlapQuotHom` (`x ↦ T`, `y ↦ q T⁻¹`);
* backward: `GateANodePolynomialBackward.backwardMap`, through the ORIGINAL inversion gluing
  (`x ↦ q T`, `y ↦ T⁻¹`).

Main results, for `0 < M`:
* `nodeCuspTheta` — the cusp theta element
  `(x^M - 1)(y^M - 1) ∏_{k≥1}(1 - q^{kM}x^M)(1 - q^{kM}y^M)` of the actual node ring, whose
  correction factor is the unique adic limit of the partial products and a unit
  (`nodeThetaCorrection_isUnit`);
* `nodePolynomial_truncatedCusp` — the partial products are the images, under the actual
  `nodePolynomialMap`, of the literal truncated polynomials;
* `nodeCuspTheta_transition` — the EXACT gluing law
  `overlapQuotHom (nodeCuspTheta) = -(T^M) * backwardMap (nodeCuspTheta)`.

No identification with EtTh's `s1` or `L_N` is asserted here.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANodeCuspTheta
open GateACuspThetaLimit GateANodePolynomialForward GateANodePolynomialBackward

variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

/-- The node ideal of definition is the extension of `I`. -/
theorem annulusIdealOfDefinition_eq :
    annulusIdealOfDefinition R I q = I.map (algebraMap R (annulusAlgebra R I q)) := by
  rw [annulusIdealOfDefinition, RestrictedPowerSeries.idealOfDefinition_eq_map, Ideal.map_map]
  congr 1

/-- The overlap coordinate `T` as a unit of the completed overlap ring. -/
def overlapUnitT : (RestrictedLaurentSeries R I)ˣ where
  val := X R I 1
  inv := X R I (-1)
  val_inv := X_one_mul_X_neg_one R I
  inv_val := by rw [mul_comm]; exact X_one_mul_X_neg_one R I

theorem forward_map_le :
    (annulusIdealOfDefinition R I q).map (overlapQuotHom R I q hI) ≤
      RestrictedLaurentSeries.idealOfDefinition R I := by
  rw [annulusIdealOfDefinition_eq, Ideal.map_map, idealOfDefinition_eq_map]
  apply le_of_eq
  congr 1
  exact RingHom.ext fun r => overlapQuotHom_algebraMap R I q hI r

theorem backward_map_le :
    (annulusIdealOfDefinition R I q).map (backwardMap R I q hI) ≤
      RestrictedLaurentSeries.idealOfDefinition R I := by
  rw [annulusIdealOfDefinition_eq, Ideal.map_map, idealOfDefinition_eq_map]
  apply le_of_eq
  congr 1
  exact RingHom.ext fun r => backwardMap_algebraMap R I q hI r

theorem parameter_mem_node (hq : q ∈ I) :
    algebraMap R (annulusAlgebra R I q) q ∈ annulusIdealOfDefinition R I q := by
  rw [annulusIdealOfDefinition_eq]
  exact Ideal.mem_map_of_mem _ hq

/-- Literal polynomial cusp equation `(X₀^M - 1)(X₁^M - 1)`. -/
def cuspPolynomial (M : ℕ) : MvPolynomial (Fin 2) R :=
  (MvPolynomial.X 0 ^ M - 1) * (MvPolynomial.X 1 ^ M - 1)

/-- Literal polynomial theta factor `(1 - q^{kM} X₀^M)(1 - q^{kM} X₁^M)`. -/
def thetaFactorPolynomial (M k : ℕ) : MvPolynomial (Fin 2) R :=
  (1 - MvPolynomial.C (q ^ (k * M)) * MvPolynomial.X 0 ^ M) *
    (1 - MvPolynomial.C (q ^ (k * M)) * MvPolynomial.X 1 ^ M)

/-- Literal truncated cusp product. -/
def truncatedCuspPolynomial (M n : ℕ) : MvPolynomial (Fin 2) R :=
  cuspPolynomial R M * ∏ k ∈ Finset.range n, thetaFactorPolynomial R q M (k + 1)

theorem nodePolynomialMap_X0 :
    nodePolynomialMap R I q (MvPolynomial.X 0) = overlapX R I q := by
  rw [nodePolynomialMap, MvPolynomial.eval₂Hom_X']; rfl

theorem nodePolynomialMap_X1 :
    nodePolynomialMap R I q (MvPolynomial.X 1) = overlapY R I q := by
  rw [nodePolynomialMap, MvPolynomial.eval₂Hom_X']; rfl

/-- The partial products are the actual images of the literal truncated polynomials. -/
theorem nodePolynomial_truncatedCusp (M n : ℕ) :
    nodePolynomialMap R I q (truncatedCuspPolynomial R q M n) =
      cuspPoly (overlapX R I q) (overlapY R I q) M *
        partialCorrection (overlapX R I q) (overlapY R I q)
          (algebraMap R (annulusAlgebra R I q) q) M n := by
  simp only [truncatedCuspPolynomial, cuspPolynomial, thetaFactorPolynomial, cuspPoly,
    partialCorrection, thetaFactor, map_mul, map_prod, map_sub, map_one, map_pow,
    nodePolynomialMap_X0, nodePolynomialMap_X1]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [nodePolynomialMap]

theorem forward_x : overlapQuotHom R I q hI (overlapX R I q) = (overlapUnitT R I : _) :=
  overlapQuotHom_overlapX R I q hI

theorem forward_y : overlapQuotHom R I q hI (overlapY R I q) =
    overlapQuotHom R I q hI (algebraMap R (annulusAlgebra R I q) q) *
      ((overlapUnitT R I)⁻¹ : (RestrictedLaurentSeries R I)ˣ) := by
  rw [overlapQuotHom_algebraMap, overlapY, overlapQuotHom_mk, overlapPolyHom_annulusY]
  rfl

theorem backward_x : backwardMap R I q hI (overlapX R I q) =
    backwardMap R I q hI (algebraMap R (annulusAlgebra R I q) q) * (overlapUnitT R I : _) := by
  rw [backwardMap_x, backwardMap_algebraMap]
  rfl

theorem backward_y : backwardMap R I q hI (overlapY R I q) =
    ((overlapUnitT R I)⁻¹ : (RestrictedLaurentSeries R I)ˣ) :=
  backwardMap_y R I q hI

variable [IsNoetherianRing R]

local instance nodeComplete : IsAdicComplete (annulusIdealOfDefinition R I q)
    (annulusAlgebra R I q) :=
  (annulus_isAdicRing R I q I.fg_of_isNoetherianRing).toIsAdicComplete

local instance overlapComplete : IsAdicComplete (RestrictedLaurentSeries.idealOfDefinition R I)
    (RestrictedLaurentSeries R I) :=
  (RestrictedLaurentSeries.isAdicRing R I I.fg_of_isNoetherianRing).toIsAdicComplete

variable {M : ℕ}

/-- The infinite theta correction on the actual node. -/
def nodeThetaCorrection (hq : q ∈ I) (hM : 0 < M) : annulusAlgebra R I q :=
  thetaCorrection (annulusIdealOfDefinition R I q) (overlapX R I q) (overlapY R I q)
    (algebraMap R (annulusAlgebra R I q) q) (parameter_mem_node R I q hq) hM

theorem nodeThetaCorrection_isUnit (hq : q ∈ I) (hM : 0 < M) :
    IsUnit (nodeThetaCorrection R I q hq hM) :=
  thetaCorrection_isUnit _ _ _ _ _ hM

/-- The actual cusp theta element of the completed node. -/
def nodeCuspTheta (hq : q ∈ I) (hM : 0 < M) : annulusAlgebra R I q :=
  cuspTheta (annulusIdealOfDefinition R I q) (overlapX R I q) (overlapY R I q)
    (algebraMap R (annulusAlgebra R I q) q) (parameter_mem_node R I q hq) hM

/-- The actual cusp theta element is the adic limit of the literal truncated polynomials. -/
theorem nodePolynomial_truncatedCusp_tendsto (hq : q ∈ I) (hM : 0 < M) (n : ℕ) :
    nodePolynomialMap R I q (truncatedCuspPolynomial R q M n) - nodeCuspTheta R I q hq hM ∈
      annulusIdealOfDefinition R I q ^ n := by
  rw [nodePolynomial_truncatedCusp, nodeCuspTheta, cuspTheta, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (thetaCorrection_spec _ _ _ _ _ hM n)

/-- **Exact gluing law of the actual cusp theta element across the node**:
`overlapQuotHom (θ) = -(T^M) · backwardMap (θ)` in the completed overlap ring. -/
theorem nodeCuspTheta_transition (hq : q ∈ I) (hM : 0 < M) :
    overlapQuotHom R I q hI (nodeCuspTheta R I q hq hM) =
      -(X R I 1) ^ M * backwardMap R I q hI (nodeCuspTheta R I q hq hM) :=
  cuspTheta_transition (annulusIdealOfDefinition R I q)
    (RestrictedLaurentSeries.idealOfDefinition R I) (overlapQuotHom R I q hI)
    (backwardMap R I q hI) (overlapX R I q) (overlapY R I q)
    (algebraMap R (annulusAlgebra R I q) q) (overlapUnitT R I) (parameter_mem_node R I q hq) hM
    (forward_map_le R I q hI) (backward_map_le R I q hI)
    (by rw [overlapQuotHom_algebraMap, backwardMap_algebraMap])
    (forward_x R I q hI) (forward_y R I q hI) (backward_x R I q hI) (backward_y R I q hI)

end Iut.SourceFaithful.GateANodeCuspTheta
#print axioms Iut.SourceFaithful.GateANodeCuspTheta.nodeThetaCorrection_isUnit
#print axioms Iut.SourceFaithful.GateANodeCuspTheta.nodePolynomial_truncatedCusp_tendsto
#print axioms Iut.SourceFaithful.GateANodeCuspTheta.nodeCuspTheta_transition
