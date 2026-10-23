import GateALevelCoherence

/-!
# Gate A (source binding): the coherent all-`N` system of cusp root covers

EtTh (definitions before Proposition 1.1): `Y_N` lives over `O_{K_N}`, `K_N = K(ζ_N, q^{1/N})`;
the constants and the node parameter `q_N` (a compatible `N`-th root of the Tate parameter)
vary with `N`, and for `N ∣ M` the base map `Y_M → Y_N` is the `M/N`-th power map on the
components.

* `ConstTower`: a coherent tower of constants indexed by positive levels: rings `R_n`, ideals of
  definition `I_n ∋ q_n`, maps `R_n → R_m` (`n ∣ m`) sending `q_n ↦ q_m^{m/n}`, functorial.
* `towerCover T n`: the level-`n` cusp root cover over `(R_n, I_n, q_n)` — the glued graded
  algebra `⊕_{j<n} L_n^{-j}` of the fixed cusp section, in the trivialization of
  `L_n^{⊗n} ≅ L_1|_{Y_n}` whose transition is `T^n`.
* `tower_coeff_pullback`: the level-`m` cusp coefficient is EXACTLY the pull-back of the level-`n`
  one (for `n = 1`: of the fixed section `s1`); no unit and no raw power identity is involved.
* `towerMap T h`: the transition morphism `towerCover m ⟶ towerCover n` for `n ∣ m`, and the
  coherence laws `towerMap_refl`, `towerMap_trans` — ONE coherent system.
* `univTower R I q`: the canonical tower over any `(R, I, q)`: `R_n = R[X]/(X^n - q)`,
  `q_n = X`, `I_n = (X) + I R_n`, `R_n → R_m : X ↦ X^{m/n}` (the universal choice of compatible
  roots: any compatible system of roots `q^{1/n}` in a ring, e.g. in `O_{K_n}`, is the image of
  this one).
* `univTower_level_one_iso`: its level-one cover is isomorphic to the cusp root cover over the
  ORIGINAL `(R, I, q)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum Polynomial

universe u

namespace Iut.SourceFaithful.GateALevelRootCover

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain
  GateARootChainCuspCoeff GateANodeCuspRoot GateANodeCuspTheta GateANodePolynomialBackward
  GateALevelNodeMap GateARootChainAction

/-! ### Congruence of the cusp level maps in the constant map and the exponent -/

section Congr

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  (I : Ideal R) (L : Ideal S) (qR : R) (qS : S) {N M : ℕ}
  (hqR : qR ∈ I) (hqS : qS ∈ L) (hN : 0 < N) (hM : 0 < M)

theorem cuspLevelMap_congr {φ φ' : R →+* S} {k k' : ℕ} (hφφ : φ = φ') (hk : k = k')
    (hφ : I.map φ ≤ L) (hφ' : I.map φ' ≤ L) (hq : φ qR = qS ^ k) (hq' : φ' qR = qS ^ k')
    (hkN : k * N = M) (hkN' : k' * N = M) :
    cuspLevelMap I L φ hφ qR qS k hq hkN hqR hqS hN hM =
      cuspLevelMap I L φ' hφ' qR qS k' hq' hkN' hqR hqS hN hM := by
  subst hφφ hk; rfl

variable {φ φ' : R →+* S} {k k' : ℕ}

theorem levelMap_congr (hφφ : φ = φ') (hk : k = k') {hφ : I.map φ ≤ L} {hφ' : I.map φ' ≤ L}
    {hq : φ qR = qS ^ k} {hq' : φ' qR = qS ^ k'} {hkN : k * N = M} {hkN' : k' * N = M}
    (ER : ActualRootChainData R I qR I.fg_of_isNoetherianRing N)
    (ES : ActualRootChainData S L qS L.fg_of_isNoetherianRing M)
    {hθ : ∀ i, nodeLevelMap I L φ hφ qR qS k hq (ER.θ i) = ES.θ i}
    {hθ' : ∀ i, nodeLevelMap I L φ' hφ' qR qS k' hq' (ER.θ i) = ES.θ i}
    {hv : ∀ i, axLevel I L φ hφ qR qS k (ER.v i : Ax R I qR) = (ES.v i : Ax S L qS) ^ k}
    {hv' : ∀ i, axLevel I L φ' hφ' qR qS k' (ER.v i : Ax R I qR) = (ES.v i : Ax S L qS) ^ k'} :
    levelMap φ hφ k hq hkN ER ES hθ hv hqR hqS hN hM =
      levelMap φ' hφ' k' hq' hkN' ER ES hθ' hv' hqR hqS hN hM := by
  subst hφφ hk; rfl

/-- **Two level maps whose constant maps compose to the identity (and exponents to `1`) compose
to the identity.** -/
theorem cuspLevelMap_comp_eq_id (φ : R →+* S) (ψ : S →+* R) (hψφ : ψ.comp φ = RingHom.id R)
    (hφ : I.map φ ≤ L) (hψ : L.map ψ ≤ I) (k₁ k₂ : ℕ) (hk : k₂ * k₁ = 1) (hq₁ : φ qR = qS ^ k₁)
    (hq₂ : ψ qS = qR ^ k₂) (hM₁ : k₁ * N = M) (hN₁ : k₂ * M = N) :
    cuspLevelMap L I ψ hψ qS qR k₂ hq₂ hN₁ hqS hqR hM hN ≫
        cuspLevelMap I L φ hφ qR qS k₁ hq₁ hM₁ hqR hqS hN hM = 𝟙 _ :=
  (levelMap_comp φ ψ hφ hψ k₁ k₂ hq₁ hq₂ hM₁ hN₁ _ _ _ _ _ hqR hqS hqR hN hM hN
      (cuspMult_level I L φ hφ qR qS k₁ hqR hqS hN hM)
      (cuspMult_level L I ψ hψ qS qR k₂ hqS hqR hM hN)
      (cuspMult_level _ _ _ _ _ _ _ hqR hqR hN hN)).trans
    ((levelMap_congr I I qR qR hqR hqR hN hN hψφ hk _ _
      (hθ' := cuspCoeff_level I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR 1
        (by rw [pow_one]; rfl) (one_mul N) hqR hqR hN hN)
      (hv' := cuspMult_level I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR 1 hqR hqR hN hN)).trans
      (levelMap_id _ _ _ _ _))

end Congr

/-! ### Coherent towers of constants -/

/-- A **coherent tower of constants** over the positive levels. -/
structure ConstTower where
  /-- the constant ring at level `n` (`O_{K_n}` in the source) -/
  R : ℕ+ → Type u
  ring : ∀ n, CommRing (R n)
  noeth : ∀ n, IsNoetherianRing (R n)
  /-- the ideal of definition at level `n` -/
  I : ∀ n, Ideal (R n)
  /-- the node parameter at level `n` (`q^{1/n}` in the source) -/
  q : ∀ n, R n
  q_mem : ∀ n, q n ∈ I n
  /-- the constant maps for `n ∣ m` -/
  φ : ∀ n m : ℕ+, (n : ℕ) ∣ m → R n →+* R m
  φ_le : ∀ n m h, (I n).map (φ n m h) ≤ I m
  /-- compatibility of the node parameters: `q_n ↦ q_m^{m/n}` -/
  φ_q : ∀ n m h, φ n m h (q n) = q m ^ ((m : ℕ) / n)
  φ_refl : ∀ n, φ n n (dvd_refl _) = RingHom.id _
  φ_trans : ∀ (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p),
    (φ m p h₂).comp (φ n m h₁) = φ n p (h₁.trans h₂)

attribute [instance] ConstTower.ring ConstTower.noeth

namespace ConstTower

variable (T : ConstTower.{u})

/-- **The level-`n` cusp root cover of the tower.** -/
abbrev towerCover (n : ℕ+) : FormalScheme.{u} :=
  cuspRootChainCover (T.R n) (T.I n) (T.q n) (T.I n).fg_of_isNoetherianRing (T.q_mem n) n.pos

theorem div_mul_cancel' {n m : ℕ+} (h : (n : ℕ) ∣ m) : (m : ℕ) / n * n = m :=
  Nat.div_mul_cancel h

/-- **The level-`m` cusp coefficients are the pull-backs of the level-`n` ones.** -/
theorem tower_coeff_pullback {n m : ℕ+} (h : (n : ℕ) ∣ m) (i : ℤ) :
    nodeLevelMap (T.I n) (T.I m) (T.φ n m h) (T.φ_le n m h) (T.q n) (T.q m) ((m : ℕ) / n)
        (T.φ_q n m h) (nodeCoeff (T.R n) (T.I n) (T.q n) (T.q_mem n) n.pos i) =
      nodeCoeff (T.R m) (T.I m) (T.q m) (T.q_mem m) m.pos i :=
  coeff_level _ _ _ _ _ _ _ _ (div_mul_cancel' h) _ _ n.pos m.pos i

/-- **The transition morphism** `towerCover m ⟶ towerCover n` for `n ∣ m`. -/
def towerMap {n m : ℕ+} (h : (n : ℕ) ∣ m) :
    (T.towerCover m).toLocallyRingedSpace ⟶ (T.towerCover n).toLocallyRingedSpace :=
  cuspLevelMap (T.I n) (T.I m) (T.φ n m h) (T.φ_le n m h) (T.q n) (T.q m) ((m : ℕ) / n)
    (T.φ_q n m h) (div_mul_cancel' h) (T.q_mem n) (T.q_mem m) n.pos m.pos

/-- **Coherence (identity)**: the transition for `n ∣ n` is the identity. -/
theorem towerMap_refl (n : ℕ+) : T.towerMap (dvd_refl (n : ℕ)) = 𝟙 _ := by
  rw [towerMap, cuspLevelMap_congr (T.I n) (T.I n) (T.q n) (T.q n) (T.q_mem n) (T.q_mem n)
    n.pos n.pos (T.φ_refl n) (Nat.div_self n.pos) _ (by rw [Ideal.map_id])
    _ (by rw [pow_one]; rfl) _ (one_mul _)]
  exact levelMap_id _ _ _ _ _

theorem div_mul_div {n m p : ℕ+} (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    (p : ℕ) / m * ((m : ℕ) / n) = (p : ℕ) / n := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hn := n.pos
  have hm := m.pos
  rw [hb, ha, Nat.mul_div_cancel_left _ (ha ▸ hm), Nat.mul_div_cancel_left _ hn, mul_assoc,
    Nat.mul_div_cancel_left _ hn, mul_comm]

/-- **Coherence (composition)**: `towerCover p ⟶ towerCover m ⟶ towerCover n` is the transition
`towerCover p ⟶ towerCover n`. -/
theorem towerMap_trans {n m p : ℕ+} (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    T.towerMap h₂ ≫ T.towerMap h₁ = T.towerMap (h₁.trans h₂) :=
  (levelMap_comp (T.φ n m h₁) (T.φ m p h₂) (T.φ_le n m h₁) (T.φ_le m p h₂) _ _
      (T.φ_q n m h₁) (T.φ_q m p h₂) (div_mul_cancel' h₁) (div_mul_cancel' h₂) _ _ _ _ _ _ _ _ _
      _ _
      (cuspMult_level (T.I n) (T.I m) (T.φ n m h₁) (T.φ_le n m h₁) (T.q n) (T.q m) _
        (T.q_mem n) (T.q_mem m) n.pos m.pos)
      (cuspMult_level (T.I m) (T.I p) (T.φ m p h₂) (T.φ_le m p h₂) (T.q m) (T.q p) _
        (T.q_mem m) (T.q_mem p) m.pos p.pos)
      (cuspMult_level _ _ _ _ _ _ _ _ _ _ _)).trans
    (levelMap_congr _ _ _ _ _ _ _ _ (T.φ_trans n m p h₁ h₂) (div_mul_div h₁ h₂) _ _
      (hv' := cuspMult_level (T.I n) (T.I p) (T.φ n p (h₁.trans h₂)) (T.φ_le n p (h₁.trans h₂))
        (T.q n) (T.q p) _ (T.q_mem n) (T.q_mem p) n.pos p.pos))

end ConstTower

/-! ### The canonical (universal) tower of compatible roots of `q` -/

section Univ

variable (R : Type u) [CommRing R] (I : Ideal R) (q : R)

/-- The level-`n` constants `R[X]/(X^n - q)`. -/
abbrev univRing (n : ℕ+) := AdjoinRoot (X ^ (n : ℕ) - C q : R[X])

/-- The level-`n` node parameter `X = q^{1/n}`. -/
abbrev univQ (n : ℕ+) : univRing R q n := AdjoinRoot.root _

/-- The level-`n` ideal of definition `(X) + I`. -/
abbrev univI (n : ℕ+) : Ideal (univRing R q n) :=
  Ideal.span {univQ R q n} ⊔ I.map (AdjoinRoot.of _)

theorem univQ_pow (n : ℕ+) : univQ R q n ^ (n : ℕ) = AdjoinRoot.of _ q :=
  root_pow_eq q n

/-- The constant map `R[X]/(X^n - q) → R[X]/(X^m - q)`, `X ↦ X^{m/n}`. -/
def univφ (n m : ℕ+) (h : (n : ℕ) ∣ m) : univRing R q n →+* univRing R q m :=
  AdjoinRoot.lift (AdjoinRoot.of _) (univQ R q m ^ ((m : ℕ) / n)) (by
    rw [eval₂_root_sub, ← pow_mul, Nat.div_mul_cancel h, univQ_pow, sub_self])

theorem univφ_of (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : R) :
    univφ R q n m h (AdjoinRoot.of _ r) = AdjoinRoot.of _ r := AdjoinRoot.lift_of _

theorem univφ_root (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    univφ R q n m h (univQ R q n) = univQ R q m ^ ((m : ℕ) / n) := AdjoinRoot.lift_root _

theorem univφ_le (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    (univI R I q n).map (univφ R q n m h) ≤ univI R I q m := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, univφ_root, Ideal.map_map]
  have hc : (univφ R q n m h).comp (AdjoinRoot.of _) = AdjoinRoot.of _ :=
    RingHom.ext (univφ_of R q n m h)
  rw [hc]
  refine sup_le_sup_right ?_ _
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have hpos : 0 < (m : ℕ) / n := Nat.div_pos (Nat.le_of_dvd m.pos h) n.pos
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hpos
  rw [hj, pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem univφ_refl (n : ℕ+) : univφ R q n n (dvd_refl _) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext fun r => univφ_of R q n n (dvd_refl _) r
  · rw [univφ_root, Nat.div_self n.pos, pow_one]; rfl

theorem univφ_trans (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    (univφ R q m p h₂).comp (univφ R q n m h₁) = univφ R q n p (h₁.trans h₂) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, univφ_of]
  · rw [RingHom.comp_apply, univφ_root, map_pow, univφ_root, ← pow_mul, univφ_root,
      ConstTower.div_mul_div h₁ h₂]

/-- **The canonical tower of compatible roots of the original `q`.** -/
def univTower [IsNoetherianRing R] : ConstTower.{u} where
  R := univRing R q
  ring := fun _ => inferInstance
  noeth := fun _ => inferInstance
  I := univI R I q
  q := univQ R q
  q_mem := fun _ => Ideal.mem_sup_left (Ideal.subset_span rfl)
  φ := univφ R q
  φ_le := univφ_le R I q
  φ_q := univφ_root R q
  φ_refl := univφ_refl R q
  φ_trans := univφ_trans R q

/-! ### Level one of the canonical tower is the ORIGINAL cover -/

/-- `R → R[X]/(X - q)`. -/
abbrev toUnivOne : R →+* univRing R q 1 := AdjoinRoot.of _

/-- `R[X]/(X - q) → R`, `X ↦ q`. -/
def fromUnivOne : univRing R q 1 →+* R :=
  AdjoinRoot.lift (RingHom.id R) q (by
    rw [eval₂_root_sub, PNat.one_coe, pow_one, RingHom.id_apply, sub_self])

theorem fromUnivOne_of (r : R) : fromUnivOne R q (AdjoinRoot.of _ r) = r := AdjoinRoot.lift_of _

theorem fromUnivOne_root : fromUnivOne R q (univQ R q 1) = q := AdjoinRoot.lift_root _

theorem toUnivOne_q : toUnivOne R q q = univQ R q 1 ^ 1 :=
  (univQ_pow R q 1).symm

theorem fromUnivOne_q : fromUnivOne R q (univQ R q 1) = q ^ 1 := by
  rw [fromUnivOne_root, pow_one]

theorem toUnivOne_le : I.map (toUnivOne R q) ≤ univI R I q 1 := le_sup_right

theorem fromUnivOne_le (hq : q ∈ I) : (univI R I q 1).map (fromUnivOne R q) ≤ I := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, fromUnivOne_root, Ideal.map_map]
  have hc : (fromUnivOne R q).comp (AdjoinRoot.of _) = RingHom.id R :=
    RingHom.ext (fromUnivOne_of R q)
  rw [hc, Ideal.map_id, sup_le_iff, Ideal.span_le, Set.singleton_subset_iff]
  exact ⟨hq, le_rfl⟩

theorem fromUnivOne_comp_toUnivOne : (fromUnivOne R q).comp (toUnivOne R q) = RingHom.id R :=
  RingHom.ext (fromUnivOne_of R q)

theorem toUnivOne_comp_fromUnivOne :
    (toUnivOne R q).comp (fromUnivOne R q) = RingHom.id (univRing R q 1) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, fromUnivOne_of, RingHom.id_apply]
  · rw [RingHom.comp_apply, fromUnivOne_root, toUnivOne_q, pow_one]; rfl

variable [IsNoetherianRing R] (hq : q ∈ I)

/-- The cover comparison `towerCover 1 ⟶ original cover`. -/
def univOneToOrig :
    ((univTower R I q).towerCover 1).toLocallyRingedSpace ⟶
      (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq (1 : ℕ+).pos).toLocallyRingedSpace :=
  cuspLevelMap I (univI R I q 1) (toUnivOne R q) (toUnivOne_le R I q) q (univQ R q 1) 1
    (toUnivOne_q R q) (one_mul _) hq ((univTower R I q).q_mem 1) (1 : ℕ+).pos (1 : ℕ+).pos

/-- The cover comparison `original cover ⟶ towerCover 1`. -/
def origToUnivOne :
    (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq (1 : ℕ+).pos).toLocallyRingedSpace ⟶
      ((univTower R I q).towerCover 1).toLocallyRingedSpace :=
  cuspLevelMap (univI R I q 1) I (fromUnivOne R q) (fromUnivOne_le R I q hq) (univQ R q 1) q 1
    (fromUnivOne_q R q) (one_mul _) ((univTower R I q).q_mem 1) hq (1 : ℕ+).pos (1 : ℕ+).pos

theorem origToUnivOne_univOneToOrig :
    origToUnivOne R I q hq ≫ univOneToOrig R I q hq = 𝟙 _ :=
  cuspLevelMap_comp_eq_id I (univI R I q 1) q (univQ R q 1) hq ((univTower R I q).q_mem 1)
    (1 : ℕ+).pos (1 : ℕ+).pos (toUnivOne R q) (fromUnivOne R q) (fromUnivOne_comp_toUnivOne R q)
    (toUnivOne_le R I q) (fromUnivOne_le R I q hq) 1 1 (one_mul 1) (toUnivOne_q R q)
    (fromUnivOne_q R q) (one_mul _) (one_mul _)

theorem univOneToOrig_origToUnivOne :
    univOneToOrig R I q hq ≫ origToUnivOne R I q hq = 𝟙 _ :=
  cuspLevelMap_comp_eq_id (univI R I q 1) I (univQ R q 1) q ((univTower R I q).q_mem 1) hq
    (1 : ℕ+).pos (1 : ℕ+).pos (fromUnivOne R q) (toUnivOne R q) (toUnivOne_comp_fromUnivOne R q)
    (fromUnivOne_le R I q hq) (toUnivOne_le R I q) 1 1 (one_mul 1) (fromUnivOne_q R q)
    (toUnivOne_q R q) (one_mul _) (one_mul _)

/-- **Level one of the canonical tower is the cusp root cover over the ORIGINAL `(R, I, q)`.** -/
def univTowerLevelOneIso :
    ((univTower R I q).towerCover 1).toLocallyRingedSpace ≅
      (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq (1 : ℕ+).pos).toLocallyRingedSpace where
  hom := univOneToOrig R I q hq
  inv := origToUnivOne R I q hq
  hom_inv_id := univOneToOrig_origToUnivOne R I q hq
  inv_hom_id := origToUnivOne_univOneToOrig R I q hq

end Univ

end Iut.SourceFaithful.GateALevelRootCover

#print axioms Iut.SourceFaithful.GateALevelRootCover.ConstTower.towerMap_refl
#print axioms Iut.SourceFaithful.GateALevelRootCover.ConstTower.towerMap_trans
#print axioms Iut.SourceFaithful.GateALevelRootCover.ConstTower.tower_coeff_pullback
#print axioms Iut.SourceFaithful.GateALevelRootCover.univTower
#print axioms Iut.SourceFaithful.GateALevelRootCover.univTowerLevelOneIso
