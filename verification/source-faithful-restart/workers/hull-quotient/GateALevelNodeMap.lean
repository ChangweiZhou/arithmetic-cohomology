import GateANodeCuspCoeff
import GateALevelThetaPullback
import FormalSchemes.BaseChange

/-!
# Gate A (source binding): the level-change maps `Y_M → Y_N` on the actual nodes and overlaps

EtTh (definitions preceding Proposition 1.1): `Y_N` is defined over `O_{K_N}`,
`K_N = K(ζ_N, q^{1/N})`; its special fibre is a chain of projective lines, and each component of
`Y_M` maps to a component of `Y_N` (`N ∣ M`, `k = M/N`) by the `k`-th power map. Hence on the
actual completed node `A_N = R_N{x,y}/(xy - q_N)` (node parameter `q_N`, a root `q_N^N = q`),
the comparison map is

  `x ↦ x^k`, `y ↦ y^k`, constants through `R_N → R_M`, `q_N ↦ q_M^k`,

and on the completed overlap `R_N{T,T⁻¹}` it is `T ↦ T^k`.

This module constructs these maps for any constant map `φ : R → S` with `φ(I) ⊆ J` and
`φ(q_R) = q_S^k`, proves they commute with BOTH actual restriction maps (forward
`overlapQuotHom`, backward through the original inversion gluing `backwardMap`), and proves the
exact coefficient comparison

  `nodeLevelMap (nodeCoeff (level N) i) = nodeCoeff (level k N) i`

so the level-`N` signed cusp coefficient is the pull-back of the level-`1` one (the fixed cusp
section `s1`, expressed in the line trivialization whose transition is `T^N`, i.e. `L_N^{⊗N}`).
-/

noncomputable section

open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateALevelNodeMap

open GateANodeCuspTheta GateANodePolynomialBackward GateANodeCuspRoot GateACuspThetaLimit

section Continuity

variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] [Algebra S B]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)

include hφ in
/-- A ring map whose restriction to the constants is `algebraMap ∘ φ` carries the extension of
`I` into the extension of `J`. -/
theorem map_extension_le {A : Type u} [CommRing A] [Algebra R A] (F : A →+* B)
    (hF : ∀ r : R, F (algebraMap R A r) = algebraMap S B (φ r)) :
    (I.map (algebraMap R A)).map F ≤ J.map (algebraMap S B) := by
  have hc : F.comp (algebraMap R A) = (algebraMap S B).comp φ := RingHom.ext hF
  rw [Ideal.map_map, hc, ← Ideal.map_map]
  exact Ideal.map_mono hφ

end Continuity

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J) (qR : R) (qS : S) (k : ℕ)
  (hq : φ qR = qS ^ k)

local instance nodeCompleteS : IsAdicComplete (annulusIdealOfDefinition S J qS)
    (annulusAlgebra S J qS) :=
  (annulus_isAdicRing S J qS J.fg_of_isNoetherianRing).toIsAdicComplete

local instance overlapCompleteS : IsAdicComplete (RestrictedLaurentSeries.idealOfDefinition S J)
    (RestrictedLaurentSeries S J) :=
  (RestrictedLaurentSeries.isAdicRing S J J.fg_of_isNoetherianRing).toIsAdicComplete

/-! ### The node level map `x ↦ x^k`, `y ↦ y^k` -/

/-- `annulusAlgebra S J qS` as an `R`-algebra through `φ`. -/
abbrev nodeAlgR : Algebra R (annulusAlgebra S J qS) :=
  ((algebraMap S (annulusAlgebra S J qS)).comp φ).toAlgebra

omit [IsNoetherianRing S] in
include hφ in
theorem node_ideal_le :
    letI := nodeAlgR J φ qS
    I.map (algebraMap R (annulusAlgebra S J qS)) ≤ annulusIdealOfDefinition S J qS := by
  letI := nodeAlgR J φ qS
  rw [annulusIdealOfDefinition_eq, RingHom.algebraMap_toAlgebra, ← Ideal.map_map]
  exact Ideal.map_mono hφ

/-- The level map on the polydisc `R{x,y} → A_S`, `x ↦ x^k`, `y ↦ y^k`. -/
def nodeLevelPoly : annulusRing R I →+* annulusAlgebra S J qS :=
  letI := nodeAlgR J φ qS
  RestrictedPowerSeries.evalHom R I 2 (annulusIdealOfDefinition S J qS) (node_ideal_le I J φ hφ qS)
    ![overlapX S J qS ^ k, overlapY S J qS ^ k]

theorem nodeLevelPoly_X0 :
    nodeLevelPoly I J φ hφ qS k (annulusX R I) = overlapX S J qS ^ k := by
  letI := nodeAlgR J φ qS
  rw [nodeLevelPoly, annulusX, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem nodeLevelPoly_X1 :
    nodeLevelPoly I J φ hφ qS k (annulusY R I) = overlapY S J qS ^ k := by
  letI := nodeAlgR J φ qS
  rw [nodeLevelPoly, annulusY, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem nodeLevelPoly_algebraMap (r : R) :
    nodeLevelPoly I J φ hφ qS k (algebraMap R (annulusRing R I) r) =
      algebraMap S (annulusAlgebra S J qS) (φ r) := by
  letI := nodeAlgR J φ qS
  rw [← RestrictedPowerSeries.of_C_eq_algebraMap, nodeLevelPoly, RestrictedPowerSeries.evalHom_of,
    MvPolynomial.aeval_C]
  rfl

include hq in
theorem nodeLevelPoly_rel : nodeLevelPoly I J φ hφ qS k (annulusRel R I qR) = 0 := by
  rw [annulusRel, map_sub, map_mul, nodeLevelPoly_X0, nodeLevelPoly_X1, nodeLevelPoly_algebraMap,
    ← mul_pow]
  change (overlapX S J qS * overlapY S J qS) ^ k - _ = 0
  rw [overlapX_mul_overlapY, hq, map_pow, sub_self]

/-- **The node level map** `A_R = R{x,y}/(xy - q_R) → A_S = S{x,y}/(xy - q_S)`,
`x ↦ x^k`, `y ↦ y^k` (the `k`-th power map `Y_M → Y_N` on a node). -/
def nodeLevelMap : annulusAlgebra R I qR →+* annulusAlgebra S J qS :=
  Ideal.Quotient.lift (annulusIdeal R I qR) (nodeLevelPoly I J φ hφ qS k) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, nodeLevelPoly_rel I J φ hφ qR qS k hq, zero_mul]

theorem nodeLevelMap_mk (p : annulusRing R I) :
    nodeLevelMap I J φ hφ qR qS k hq (annulusMk R I qR p) = nodeLevelPoly I J φ hφ qS k p :=
  Ideal.Quotient.lift_mk _ _ _

theorem nodeLevelMap_x :
    nodeLevelMap I J φ hφ qR qS k hq (overlapX R I qR) = overlapX S J qS ^ k := by
  rw [overlapX, nodeLevelMap_mk, nodeLevelPoly_X0]

theorem nodeLevelMap_y :
    nodeLevelMap I J φ hφ qR qS k hq (overlapY R I qR) = overlapY S J qS ^ k := by
  rw [overlapY, nodeLevelMap_mk, nodeLevelPoly_X1]

theorem nodeLevelMap_algebraMap (r : R) :
    nodeLevelMap I J φ hφ qR qS k hq (algebraMap R (annulusAlgebra R I qR) r) =
      algebraMap S (annulusAlgebra S J qS) (φ r) := by
  rw [← AlgHom.commutes (annulusMk R I qR) r, nodeLevelMap_mk, nodeLevelPoly_algebraMap]

theorem nodeLevelMap_ideal_le :
    (annulusIdealOfDefinition R I qR).map (nodeLevelMap I J φ hφ qR qS k hq) ≤
      annulusIdealOfDefinition S J qS := by
  rw [annulusIdealOfDefinition_eq, annulusIdealOfDefinition_eq]
  exact map_extension_le I J φ hφ _ (nodeLevelMap_algebraMap I J φ hφ qR qS k hq)

/-! ### The overlap level map `T ↦ T^k` -/

/-- `S{T,T⁻¹}` as an `R`-algebra through `φ`. -/
abbrev overlapAlgR : Algebra R (RestrictedLaurentSeries S J) :=
  ((algebraMap S (RestrictedLaurentSeries S J)).comp φ).toAlgebra

omit [IsNoetherianRing S] in
include hφ in
theorem overlap_ideal_le :
    letI := overlapAlgR J φ
    I.map (algebraMap R (RestrictedLaurentSeries S J)) ≤ RestrictedLaurentSeries.idealOfDefinition S J := by
  letI := overlapAlgR J φ
  rw [RestrictedLaurentSeries.idealOfDefinition_eq_map, RingHom.algebraMap_toAlgebra,
    ← Ideal.map_map]
  exact Ideal.map_mono hφ

/-- **The overlap level map** `R{T,T⁻¹} → S{T,T⁻¹}`, `T ↦ T^k`. -/
def overlapLevelMap : RestrictedLaurentSeries R I →+* RestrictedLaurentSeries S J :=
  letI := overlapAlgR J φ
  unitEval R I (RestrictedLaurentSeries.idealOfDefinition S J) (overlap_ideal_le I J φ hφ)
    (overlapUnitT S J ^ k)

theorem overlapLevelMap_X_one : overlapLevelMap I J φ hφ k (X R I 1) = X S J 1 ^ k := by
  letI := overlapAlgR J φ
  rw [overlapLevelMap, unitEval_X, zpow_one, Units.val_pow_eq_pow_val]
  rfl

theorem overlapLevelMap_X_neg_one : overlapLevelMap I J φ hφ k (X R I (-1)) = X S J (-1) ^ k := by
  letI := overlapAlgR J φ
  rw [overlapLevelMap, unitEval_X, zpow_neg_one, ← inv_pow, Units.val_pow_eq_pow_val]
  rfl

theorem overlapLevelMap_algebraMap (r : R) :
    overlapLevelMap I J φ hφ k (algebraMap R (RestrictedLaurentSeries R I) r) =
      algebraMap S (RestrictedLaurentSeries S J) (φ r) := by
  letI := overlapAlgR J φ
  exact (unitEvalAlgHom R I (RestrictedLaurentSeries.idealOfDefinition S J)
    (overlap_ideal_le I J φ hφ) (overlapUnitT S J ^ k)).commutes r

/-- The line-trivialization transition units correspond: the level map sends the level-`N`
transition `T^N` of `L_N^{⊗N} ≅ L_1|_{Y_N}` to `T^{kN}`, and `T` (the transition of `L_N`) to
`T^k` (the transition of `L_M^{⊗k} ≅ L_N|_{Y_M}`). -/
theorem overlapLevelMap_T_pow (N : ℕ) :
    overlapLevelMap I J φ hφ k (X R I 1 ^ N) = X S J 1 ^ (k * N) := by
  rw [map_pow, overlapLevelMap_X_one, ← pow_mul]

/-! ### Uniqueness of maps out of the node -/

variable [IsNoetherianRing R]

local instance nodeCompleteR : IsAdicComplete (annulusIdealOfDefinition R I qR)
    (annulusAlgebra R I qR) :=
  (annulus_isAdicRing R I qR I.fg_of_isNoetherianRing).toIsAdicComplete


include hφ in
/-- Two ring maps from the node ring into the overlap ring over the same constant map `φ`, agreeing
on `x` and `y`, are equal. -/
theorem node_hom_ext {F G : annulusAlgebra R I qR →+* RestrictedLaurentSeries S J}
    (hF : ∀ r : R, F (algebraMap R _ r) = algebraMap S _ (φ r))
    (hG : ∀ r : R, G (algebraMap R _ r) = algebraMap S _ (φ r))
    (hx : F (overlapX R I qR) = G (overlapX R I qR))
    (hy : F (overlapY R I qR) = G (overlapY R I qR)) : F = G := by
  apply Ideal.Quotient.ringHom_ext
  have hF' : ∀ r : R, (F.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap S _ (φ r) := fun r => by
    rw [RingHom.comp_apply, ← hF r]; rfl
  have hG' : ∀ r : R, (G.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap S _ (φ r) := fun r => by
    rw [RingHom.comp_apply, ← hG r]; rfl
  have cont : ∀ (H : annulusRing R I →+* RestrictedLaurentSeries S J),
      (∀ r : R, H (algebraMap R (annulusRing R I) r) = algebraMap S _ (φ r)) →
      ∀ (m : ℕ) (a : annulusRing R I), a ∈ RestrictedPowerSeries.idealOfDefinition R I 2 ^ m →
        H a ∈ RestrictedLaurentSeries.idealOfDefinition S J ^ m := by
    intro H hH m a ha
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map] at ha
    rw [RestrictedLaurentSeries.idealOfDefinition_eq_map]
    exact map_pow_mem _ _ H (map_extension_le I J φ hφ H hH) ha
  refine RestrictedPowerSeries.hom_ext (RestrictedLaurentSeries.idealOfDefinition S J)
    I.fg_of_isNoetherianRing (cont _ hF') (cont _ hG') (fun r => by rw [hF' r, hG' r]) ?_
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-! ### Compatibility with the actual forward and backward restriction maps -/

/-- **Forward square**: `T ↦ T^k` after `overlapQuotHom` equals `overlapQuotHom` after the node
level map. -/
theorem overlapLevel_comp_forward :
    (overlapLevelMap I J φ hφ k).comp (overlapQuotHom R I qR I.fg_of_isNoetherianRing) =
      (overlapQuotHom S J qS J.fg_of_isNoetherianRing).comp (nodeLevelMap I J φ hφ qR qS k hq) := by
  apply node_hom_ext I J φ hφ qR
  · intro r
    rw [RingHom.comp_apply, overlapQuotHom_algebraMap, overlapLevelMap_algebraMap]
  · intro r
    rw [RingHom.comp_apply, nodeLevelMap_algebraMap, overlapQuotHom_algebraMap]
  · rw [RingHom.comp_apply, RingHom.comp_apply, overlapQuotHom_overlapX, overlapLevelMap_X_one,
      nodeLevelMap_x, map_pow, overlapQuotHom_overlapX]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeLevelMap_y, map_pow]
    have h1 := forward_y R I qR I.fg_of_isNoetherianRing
    have h2 := forward_y S J qS J.fg_of_isNoetherianRing
    rw [h1, h2, map_mul, overlapQuotHom_algebraMap, overlapQuotHom_algebraMap,
      overlapLevelMap_algebraMap, hq, map_pow, mul_pow]
    congr 1
    exact overlapLevelMap_X_neg_one I J φ hφ k

/-- **Backward square** (through the ORIGINAL inversion gluing): `T ↦ T^k` after `backwardMap`
equals `backwardMap` after the node level map. -/
theorem overlapLevel_comp_backward :
    (overlapLevelMap I J φ hφ k).comp (backwardMap R I qR I.fg_of_isNoetherianRing) =
      (backwardMap S J qS J.fg_of_isNoetherianRing).comp (nodeLevelMap I J φ hφ qR qS k hq) := by
  apply node_hom_ext I J φ hφ qR
  · intro r
    rw [RingHom.comp_apply, backwardMap_algebraMap, overlapLevelMap_algebraMap]
  · intro r
    rw [RingHom.comp_apply, nodeLevelMap_algebraMap, backwardMap_algebraMap]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeLevelMap_x, map_pow, backwardMap_x,
      backwardMap_x, map_mul, overlapLevelMap_algebraMap, overlapLevelMap_X_one, hq, map_pow,
      mul_pow]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeLevelMap_y, map_pow, backwardMap_y,
      backwardMap_y, overlapLevelMap_X_neg_one]

/-! ### Exact comparison of the cusp coefficients between levels -/

include hq in
/-- **The level-`N` cusp theta element pulls back exactly to the level-`k N` one.** -/
theorem nodeLevelMap_nodeCuspTheta (hqR : qR ∈ I) (hqS : qS ∈ J) {N : ℕ} (hN : 0 < N)
    (hkN : 0 < k * N) :
    nodeLevelMap I J φ hφ qR qS k hq (nodeCuspTheta R I qR hqR hN) =
      nodeCuspTheta S J qS hqS hkN := by
  unfold nodeCuspTheta
  apply GateALevelThetaPullback.cuspTheta_level _ _ _ _ _ _ _ _ _ k
    (nodeLevelMap_ideal_le I J φ hφ qR qS k hq) (nodeLevelMap_x I J φ hφ qR qS k hq)
    (nodeLevelMap_y I J φ hφ qR qS k hq)
  rw [nodeLevelMap_algebraMap, hq, map_pow]

/-- **The signed level-`N` node coefficients pull back exactly to the level-`k N` ones.** -/
theorem nodeLevelMap_nodeCoeff (hqR : qR ∈ I) (hqS : qS ∈ J) {N : ℕ} (hN : 0 < N)
    (hkN : 0 < k * N) (i : ℤ) :
    nodeLevelMap I J φ hφ qR qS k hq (nodeCoeff R I qR hqR hN i) =
      nodeCoeff S J qS hqS hkN i := by
  rw [nodeCoeff, nodeCoeff, map_mul, map_intCast,
    nodeLevelMap_nodeCuspTheta I J φ hφ qR qS k hq hqR hqS hN hkN]

end Iut.SourceFaithful.GateALevelNodeMap

#print axioms Iut.SourceFaithful.GateALevelNodeMap.overlapLevel_comp_forward
#print axioms Iut.SourceFaithful.GateALevelNodeMap.overlapLevel_comp_backward
#print axioms Iut.SourceFaithful.GateALevelNodeMap.nodeLevelMap_nodeCoeff
