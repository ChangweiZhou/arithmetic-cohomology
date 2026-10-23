import GateALevelNodeMap

/-!
# Gate A, obligation 2 (component): the deck action `x ↦ ζ x` on the actual nodes

EtTh Prop. 1.1 proof: `Δ_Y/Δ_{Y_N} ≅ Z/NZ(1)` acts on `Y_N` as the deck group of the
`N`-th power map on each component; on a node `x y = q_N` of `Y_N` the element `ζ ∈ μ_N` acts by
`x ↦ ζ x`, `y ↦ ζ⁻¹ y`, and on the completed overlap `R{T,T⁻¹}` by `T ↦ ζ T`.

This module constructs these maps on the ACTUAL completed node/overlap rings and proves:
* `nodeDeckMap_x/_y/_algebraMap`: the defining values;
* `overlapDeck_comp_forward`, `overlapDeck_comp_backward`: the deck maps commute with BOTH
  actual restriction maps (forward `overlapQuotHom`, backward through the ORIGINAL inversion
  gluing `backwardMap`), with the SAME overlap map `T ↦ ζ T` — so the deck acts on the chain
  preserving each component;
* `cuspTheta_deck`, `nodeDeckMap_nodeCuspTheta`: the level-`N` cusp theta element (pull-back of
  `s1`) is EXACTLY invariant under the deck action of `ζ ∈ μ_N` (it is a function of `x^N`,
  `y^N`), and so are the signed node coefficients (`nodeDeckMap_nodeCoeff`).

SCOPE: node/overlap ring level. The lift to the glued root cover (`t_i ↦ ζ^{-i} t_i`) and the
assembly with the glued shift into the full `Π_X`-action are not done here.
-/

noncomputable section

open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateANodeDeck

open GateANodeCuspTheta GateANodePolynomialBackward GateANodeCuspRoot GateACuspThetaLimit
  GateALevelNodeMap

/-! ### Deck invariance of the cusp theta element (pure adic algebra) -/

section Generic

variable {A A' : Type*} [CommRing A] [CommRing A'] (J : Ideal A) (J' : Ideal A')
  (f : A →+* A') (x y ρ : A) (x' y' ρ' : A') (N : ℕ)

theorem thetaFactor_deck (hx : f x ^ N = x' ^ N) (hy : f y ^ N = y' ^ N) (hρ : f ρ = ρ') (j : ℕ) :
    f (thetaFactor x y ρ N j) = thetaFactor x' y' ρ' N j := by
  simp only [thetaFactor, map_mul, map_sub, map_one, map_pow, hx, hy, hρ]

theorem partialCorrection_deck (hx : f x ^ N = x' ^ N) (hy : f y ^ N = y' ^ N) (hρ : f ρ = ρ')
    (n : ℕ) : f (partialCorrection x y ρ N n) = partialCorrection x' y' ρ' N n := by
  simp only [partialCorrection, map_prod]
  exact Finset.prod_congr rfl fun j _ => thetaFactor_deck f x y ρ x' y' ρ' N hx hy hρ (j + 1)

theorem cuspPoly_deck (hx : f x ^ N = x' ^ N) (hy : f y ^ N = y' ^ N) :
    f (cuspPoly x y N) = cuspPoly x' y' N := by
  simp only [cuspPoly, map_mul, map_sub, map_one, map_pow, hx, hy]

variable [IsAdicComplete J A] [IsAdicComplete J' A']

/-- **Deck invariance of the cusp theta element**: a continuous ring map with
`f(x)^N = x'^N`, `f(y)^N = y'^N`, `f ρ = ρ'` carries the level-`N` cusp theta element exactly to
the level-`N` cusp theta element. -/
theorem cuspTheta_deck (hf : J.map f ≤ J') (hx : f x ^ N = x' ^ N) (hy : f y ^ N = y' ^ N)
    (hρ : f ρ = ρ') (hρJ : ρ ∈ J) (hρJ' : ρ' ∈ J') (hN : 0 < N) :
    f (cuspTheta J x y ρ hρJ hN) = cuspTheta J' x' y' ρ' hρJ' hN := by
  rw [cuspTheta, cuspTheta, map_mul, cuspPoly_deck f x y x' y' N hx hy]
  congr 1
  apply thetaCorrection_unique J' x' y' ρ' hρJ' hN
  intro n
  rw [← partialCorrection_deck f x y ρ x' y' ρ' N hx hy hρ n, ← map_sub]
  exact map_pow_mem J J' f hf (thetaCorrection_spec J x y ρ hρJ hN n)

end Generic

/-! ### The deck maps on the actual node and overlap -/

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)

local instance nodeComplete' : IsAdicComplete (annulusIdealOfDefinition R I q)
    (annulusAlgebra R I q) :=
  (annulus_isAdicRing R I q I.fg_of_isNoetherianRing).toIsAdicComplete

local instance overlapComplete' : IsAdicComplete (RestrictedLaurentSeries.idealOfDefinition R I)
    (RestrictedLaurentSeries R I) :=
  (RestrictedLaurentSeries.isAdicRing R I I.fg_of_isNoetherianRing).toIsAdicComplete

/-- A root of unity `ζ` (with inverse `ζ'`) of the constants. -/
structure DeckRoot (R : Type u) [CommRing R] where
  ζ : R
  ζinv : R
  mul_inv : ζ * ζinv = 1

variable {R} (d : DeckRoot R)

omit [IsNoetherianRing R] in
theorem node_le : I.map (algebraMap R (annulusAlgebra R I q)) ≤ annulusIdealOfDefinition R I q :=
  (annulusIdealOfDefinition_eq R I q).ge

/-- The deck map on the polydisc `R{x,y} → A`, `x ↦ ζ x`, `y ↦ ζ⁻¹ y`. -/
def nodeDeckPoly : annulusRing R I →+* annulusAlgebra R I q :=
  RestrictedPowerSeries.evalHom R I 2 (annulusIdealOfDefinition R I q) (node_le I q)
    ![algebraMap R _ d.ζ * overlapX R I q, algebraMap R _ d.ζinv * overlapY R I q]

theorem nodeDeckPoly_X0 :
    nodeDeckPoly I q d (annulusX R I) = algebraMap R _ d.ζ * overlapX R I q := by
  rw [nodeDeckPoly, annulusX, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem nodeDeckPoly_X1 :
    nodeDeckPoly I q d (annulusY R I) = algebraMap R _ d.ζinv * overlapY R I q := by
  rw [nodeDeckPoly, annulusY, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem nodeDeckPoly_algebraMap (r : R) :
    nodeDeckPoly I q d (algebraMap R (annulusRing R I) r) = algebraMap R (annulusAlgebra R I q) r := by
  rw [← RestrictedPowerSeries.of_C_eq_algebraMap, nodeDeckPoly, RestrictedPowerSeries.evalHom_of,
    MvPolynomial.aeval_C]

theorem nodeDeckPoly_rel : nodeDeckPoly I q d (annulusRel R I q) = 0 := by
  rw [annulusRel, map_sub, map_mul, nodeDeckPoly_X0, nodeDeckPoly_X1, nodeDeckPoly_algebraMap]
  have h := overlapX_mul_overlapY R I q
  calc algebraMap R (annulusAlgebra R I q) d.ζ * overlapX R I q *
          (algebraMap R (annulusAlgebra R I q) d.ζinv * overlapY R I q) -
        algebraMap R (annulusAlgebra R I q) q
      = algebraMap R (annulusAlgebra R I q) (d.ζ * d.ζinv) * (overlapX R I q * overlapY R I q) -
          algebraMap R (annulusAlgebra R I q) q := by rw [map_mul]; ring
    _ = 0 := by rw [h, d.mul_inv, map_one, one_mul, sub_self]

/-- **The deck map on the actual node** `A = R{x,y}/(xy - q)`, `x ↦ ζ x`, `y ↦ ζ⁻¹ y`. -/
def nodeDeckMap : annulusAlgebra R I q →+* annulusAlgebra R I q :=
  Ideal.Quotient.lift (annulusIdeal R I q) (nodeDeckPoly I q d) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, nodeDeckPoly_rel, zero_mul]

theorem nodeDeckMap_mk (p : annulusRing R I) :
    nodeDeckMap I q d (annulusMk R I q p) = nodeDeckPoly I q d p :=
  Ideal.Quotient.lift_mk _ _ _

theorem nodeDeckMap_x : nodeDeckMap I q d (overlapX R I q) = algebraMap R _ d.ζ * overlapX R I q := by
  rw [overlapX, nodeDeckMap_mk, nodeDeckPoly_X0]

theorem nodeDeckMap_y :
    nodeDeckMap I q d (overlapY R I q) = algebraMap R _ d.ζinv * overlapY R I q := by
  rw [overlapY, nodeDeckMap_mk, nodeDeckPoly_X1]

theorem nodeDeckMap_algebraMap (r : R) :
    nodeDeckMap I q d (algebraMap R (annulusAlgebra R I q) r) = algebraMap R _ r := by
  have h : algebraMap R (annulusAlgebra R I q) r = annulusMk R I q (algebraMap R _ r) :=
    (AlgHom.commutes (annulusMk R I q) r).symm
  rw [h, nodeDeckMap_mk, nodeDeckPoly_algebraMap]
  exact h

theorem nodeDeckMap_ideal_le :
    (annulusIdealOfDefinition R I q).map (nodeDeckMap I q d) ≤ annulusIdealOfDefinition R I q := by
  rw [annulusIdealOfDefinition_eq]
  exact map_extension_le I I (RingHom.id R) (by rw [Ideal.map_id]) _
    (nodeDeckMap_algebraMap I q d)

/-- The overlap unit `ζ T`. -/
def deckUnit : (RestrictedLaurentSeries R I)ˣ where
  val := algebraMap R _ d.ζ * (overlapUnitT R I : RestrictedLaurentSeries R I)
  inv := algebraMap R _ d.ζinv * ((overlapUnitT R I)⁻¹ : (RestrictedLaurentSeries R I)ˣ)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, d.mul_inv, map_one, one_mul, Units.mul_inv]
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, mul_comm d.ζinv, d.mul_inv, map_one, one_mul, Units.inv_mul]

omit [IsNoetherianRing R] in
theorem overlap_le : I.map (algebraMap R (RestrictedLaurentSeries R I)) ≤
    RestrictedLaurentSeries.idealOfDefinition R I :=
  (RestrictedLaurentSeries.idealOfDefinition_eq_map R I).ge

/-- **The deck map on the actual overlap** `R{T,T⁻¹}`, `T ↦ ζ T`. -/
def overlapDeckMap : RestrictedLaurentSeries R I →+* RestrictedLaurentSeries R I :=
  unitEval R I (RestrictedLaurentSeries.idealOfDefinition R I) (overlap_le I) (deckUnit I d)

theorem overlapDeckMap_X_one :
    overlapDeckMap I d (X R I 1) = algebraMap R _ d.ζ * (overlapUnitT R I : _) := by
  rw [overlapDeckMap, unitEval_X, zpow_one]; rfl

theorem overlapDeckMap_X_neg_one :
    overlapDeckMap I d (X R I (-1)) =
      algebraMap R _ d.ζinv * ((overlapUnitT R I)⁻¹ : (RestrictedLaurentSeries R I)ˣ) := by
  rw [overlapDeckMap, unitEval_X, zpow_neg_one]; rfl

theorem overlapDeckMap_algebraMap (r : R) :
    overlapDeckMap I d (algebraMap R (RestrictedLaurentSeries R I) r) = algebraMap R _ r :=
  (unitEvalAlgHom R I (RestrictedLaurentSeries.idealOfDefinition R I) (overlap_le I)
    (deckUnit I d)).commutes r

omit [IsNoetherianRing R] in
theorem overlapUnitT_val : (overlapUnitT R I : RestrictedLaurentSeries R I) = X R I 1 := rfl

/-- **Forward square**: the overlap deck after `overlapQuotHom` is `overlapQuotHom` after the
node deck. -/
theorem overlapDeck_comp_forward :
    (overlapDeckMap I d).comp (overlapQuotHom R I q I.fg_of_isNoetherianRing) =
      (overlapQuotHom R I q I.fg_of_isNoetherianRing).comp (nodeDeckMap I q d) := by
  apply node_hom_ext I I (RingHom.id R) (by rw [Ideal.map_id]) q
  · intro r
    rw [RingHom.comp_apply, overlapQuotHom_algebraMap, overlapDeckMap_algebraMap]; rfl
  · intro r
    rw [RingHom.comp_apply, nodeDeckMap_algebraMap, overlapQuotHom_algebraMap]; rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, overlapQuotHom_overlapX,
      overlapDeckMap_X_one, nodeDeckMap_x, map_mul, overlapQuotHom_algebraMap,
      overlapQuotHom_overlapX]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeDeckMap_y, map_mul,
      overlapQuotHom_algebraMap]
    have h1 := forward_y R I q I.fg_of_isNoetherianRing
    rw [h1, map_mul, overlapQuotHom_algebraMap, overlapDeckMap_algebraMap]
    have h2 : (((overlapUnitT R I)⁻¹ : (RestrictedLaurentSeries R I)ˣ) :
        RestrictedLaurentSeries R I) = X R I (-1) := rfl
    rw [h2, overlapDeckMap_X_neg_one, h2]
    ring

/-- **Backward square** (through the ORIGINAL inversion gluing): the SAME overlap deck after
`backwardMap` is `backwardMap` after the node deck. -/
theorem overlapDeck_comp_backward :
    (overlapDeckMap I d).comp (backwardMap R I q I.fg_of_isNoetherianRing) =
      (backwardMap R I q I.fg_of_isNoetherianRing).comp (nodeDeckMap I q d) := by
  apply node_hom_ext I I (RingHom.id R) (by rw [Ideal.map_id]) q
  · intro r
    rw [RingHom.comp_apply, backwardMap_algebraMap, overlapDeckMap_algebraMap]; rfl
  · intro r
    rw [RingHom.comp_apply, nodeDeckMap_algebraMap, backwardMap_algebraMap]; rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeDeckMap_x, map_mul, backwardMap_algebraMap,
      backwardMap_x, map_mul, overlapDeckMap_algebraMap, overlapDeckMap_X_one,
      overlapUnitT_val]
    ring
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeDeckMap_y, map_mul, backwardMap_algebraMap,
      backwardMap_y, overlapDeckMap_X_neg_one]
    rfl

/-! ### Exact deck invariance of the actual cusp theta element and coefficients -/

variable {N : ℕ}

/-- **The level-`N` cusp theta element is invariant under the deck action of `ζ ∈ μ_N`.** -/
theorem nodeDeckMap_nodeCuspTheta (hζ : d.ζ ^ N = 1) (hq : q ∈ I) (hN : 0 < N) :
    nodeDeckMap I q d (nodeCuspTheta R I q hq hN) = nodeCuspTheta R I q hq hN := by
  have hζinv : d.ζinv ^ N = 1 := by
    have : (d.ζ * d.ζinv) ^ N = 1 := by rw [d.mul_inv, one_pow]
    rwa [mul_pow, hζ, one_mul] at this
  unfold nodeCuspTheta
  apply cuspTheta_deck _ _ _ _ _ _ _ _ _ _ (nodeDeckMap_ideal_le I q d)
  · rw [nodeDeckMap_x, mul_pow, ← map_pow, hζ, map_one, one_mul]
  · rw [nodeDeckMap_y, mul_pow, ← map_pow, hζinv, map_one, one_mul]
  · exact nodeDeckMap_algebraMap I q d q

/-- The signed node coefficients are deck invariant. -/
theorem nodeDeckMap_nodeCoeff (hζ : d.ζ ^ N = 1) (hq : q ∈ I) (hN : 0 < N) (i : ℤ) :
    nodeDeckMap I q d (nodeCoeff R I q hq hN i) = nodeCoeff R I q hq hN i := by
  rw [nodeCoeff, map_mul, map_intCast, nodeDeckMap_nodeCuspTheta I q d hζ hq hN]

end Iut.SourceFaithful.GateANodeDeck

#print axioms Iut.SourceFaithful.GateANodeDeck.overlapDeck_comp_forward
#print axioms Iut.SourceFaithful.GateANodeDeck.overlapDeck_comp_backward
#print axioms Iut.SourceFaithful.GateANodeDeck.nodeDeckMap_nodeCoeff
