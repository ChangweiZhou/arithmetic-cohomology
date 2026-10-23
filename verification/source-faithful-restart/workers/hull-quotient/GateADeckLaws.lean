import GateAFullAction
import GateALevelActionCompat
import GateALevelCoherence

/-!
# Gate A, obligation 2: group laws and level compatibility of the glued deck action

`GateARootDeck` glues the deck lift `deckMap` (`x ↦ ζ x`, `y ↦ ζ⁻¹ y`, `t_i ↦ c_i t_i`) on the
actual formal root cover, and `GateAFullAction` proves its laws with the `μ_N` action and the
chain shift. This module finishes the geometric action laws of the deck lift itself:

* `nodeDeckMap_comp`, `nodeDeckMap_one`: the node deck maps compose multiplicatively
  (uniqueness of continuous maps out of the actual node ring, `node_hom_ext_node`);
* `deckMap_comp`: `deck(d₁, c₁) ≫ deck(d₂, c₂) = deck(d₁ d₂, c₁ c₂)` on the glued cover
  (gluing uniqueness `hom_ext`);
* `deckMap_one`: the trivial deck datum acts as the identity;
* `cuspDeckMap_comp`, `cuspDeckMap_one`, `cuspDeckMap_inv`, `cuspDeckIso`: the same for the ACTUAL
  cusp root cover with `c_i = ζ^{-i}`; in particular each `cuspDeckMap` is an automorphism;
* `levelMap_deck`, `cuspLevelMap_deck`: the deck lifts are compatible with the level morphisms
  `R_M ⟶ R_N` (`t_N ↦ t_M^k` over `x ↦ x^k`) whenever `ζ'^k = φ ζ` — the source compatibility
  `μ_M → μ_N`, `ζ' ↦ ζ'^k`.

SCOPE: these are the geometric action laws on the formal root covers. They do NOT construct the
action of the original `H ≤ Π_Y`, the comparison with the original tempered group, or
`CompatibleCoverEtaSystem`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateADeckLaws

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart GateARootChainGlue
  GateARootChainActual GateARootChainAction GateARootChainAction.ActualRootChainData
  GateANodeDeck GateARootDeck GateALevelNodeMap GateALevelRootCover GateALevelActionCompat
  GateARootChainCuspCoeff GateANodeCuspRoot

/-! ### Deck roots: product, unit, inverse -/

section Roots

variable {R : Type u} [CommRing R]

/-- Product of deck roots. -/
def deckMul (d₁ d₂ : DeckRoot R) : DeckRoot R :=
  ⟨d₁.ζ * d₂.ζ, d₁.ζinv * d₂.ζinv, by rw [mul_mul_mul_comm, d₁.mul_inv, d₂.mul_inv, one_mul]⟩

/-- The trivial deck root. -/
def deckOne (R : Type u) [CommRing R] : DeckRoot R := ⟨1, 1, one_mul 1⟩

/-- The inverse deck root. -/
def deckInv (d : DeckRoot R) : DeckRoot R := ⟨d.ζinv, d.ζ, by rw [mul_comm]; exact d.mul_inv⟩

theorem rootUnit_deckMul (d₁ d₂ : DeckRoot R) :
    rootUnit (deckMul d₁ d₂) = rootUnit d₁ * rootUnit d₂ := Units.ext rfl

theorem rootUnit_deckOne : rootUnit (deckOne R) = 1 := Units.ext rfl

theorem rootUnit_deckInv (d : DeckRoot R) : rootUnit (deckInv d) = (rootUnit d)⁻¹ := Units.ext rfl

theorem cuspDeckC_deckMul (d₁ d₂ : DeckRoot R) (i : ℤ) :
    cuspDeckC (deckMul d₁ d₂) i = cuspDeckC d₁ i * cuspDeckC d₂ i := by
  rw [cuspDeckC, cuspDeckC, cuspDeckC, rootUnit_deckMul, mul_inv, mul_zpow, Units.val_mul]

theorem cuspDeckC_deckOne (i : ℤ) : cuspDeckC (deckOne R) i = 1 := by
  rw [cuspDeckC, rootUnit_deckOne, inv_one, one_zpow, Units.val_one]

theorem cuspDeckC_mul_inv (d : DeckRoot R) (i : ℤ) :
    cuspDeckC (deckMul d (deckInv d)) i = 1 := by
  rw [cuspDeckC, rootUnit_deckMul, rootUnit_deckInv, mul_inv_cancel, inv_one, one_zpow,
    Units.val_one]

end Roots

/-! ### The node deck maps compose multiplicatively -/

section Node

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)

theorem nodeDeckMap_comp_of {d₁ d₂ d₃ : DeckRoot R} (h : d₃.ζ = d₁.ζ * d₂.ζ)
    (h' : d₃.ζinv = d₁.ζinv * d₂.ζinv) :
    (nodeDeckMap I q d₁).comp (nodeDeckMap I q d₂) = nodeDeckMap I q d₃ := by
  apply node_hom_ext_node I I (RingHom.id R) (by rw [Ideal.map_id]) q q
  · intro r
    rw [RingHom.comp_apply, nodeDeckMap_algebraMap, nodeDeckMap_algebraMap]; rfl
  · intro r
    rw [nodeDeckMap_algebraMap]; rfl
  · rw [RingHom.comp_apply, nodeDeckMap_x, map_mul, nodeDeckMap_algebraMap, nodeDeckMap_x,
      nodeDeckMap_x, h, map_mul]
    ring
  · rw [RingHom.comp_apply, nodeDeckMap_y, map_mul, nodeDeckMap_algebraMap, nodeDeckMap_y,
      nodeDeckMap_y, h', map_mul]
    ring

/-- **Composition of node deck maps**: `deck_{d₁} ∘ deck_{d₂} = deck_{d₁ d₂}`. -/
theorem nodeDeckMap_comp (d₁ d₂ : DeckRoot R) :
    (nodeDeckMap I q d₁).comp (nodeDeckMap I q d₂) = nodeDeckMap I q (deckMul d₁ d₂) :=
  nodeDeckMap_comp_of I q rfl rfl

theorem nodeDeckMap_one_of {d : DeckRoot R} (h : d.ζ = 1) (h' : d.ζinv = 1) :
    nodeDeckMap I q d = RingHom.id _ := by
  apply node_hom_ext_node I I (RingHom.id R) (by rw [Ideal.map_id]) q q
  · intro r
    rw [nodeDeckMap_algebraMap]; rfl
  · intro r; rfl
  · rw [nodeDeckMap_x, h, map_one, one_mul]; rfl
  · rw [nodeDeckMap_y, h', map_one, one_mul]; rfl

/-- The trivial deck root acts trivially on the node. -/
theorem nodeDeckMap_one : nodeDeckMap I q (deckOne R) = RingHom.id _ :=
  nodeDeckMap_one_of I q rfl rfl

end Node

/-! ### Glued laws for generic deck data -/

section Generic

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {q : R} {N : ℕ}
  {E : ActualRootChainData R I q I.fg_of_isNoetherianRing N}

theorem ring_deck_comp {d₁ d₂ d₃ : DeckRoot R} {c₁ c₂ c₃ : ℤ → R} (hd₁ : DeckData d₁ E c₁)
    (hd₂ : DeckData d₂ E c₂) (hd₃ : DeckData d₃ E c₃) (h : d₃.ζ = d₁.ζ * d₂.ζ)
    (h' : d₃.ζinv = d₁.ζinv * d₂.ζinv) (hc : ∀ i, c₃ i = c₁ i * c₂ i) (i : ℤ) :
    (baseLift (nodeDeckMap I q d₁) (ζA (c₁ i)) (hd₁.coeff i)).comp
        (baseLift (nodeDeckMap I q d₂) (ζA (c₂ i)) (hd₂.coeff i)) =
      baseLift (nodeDeckMap I q d₃) (ζA (c₃ i)) (hd₃.coeff i) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of]
    rw [← nodeDeckMap_comp_of I q h h', RingHom.comp_apply]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of]
    rw [ζA, nodeDeckMap_algebraMap, ζA, ζA, hc, map_mul, map_mul]
    ring

theorem patchDeck_comp {d₁ d₂ d₃ : DeckRoot R} {c₁ c₂ c₃ : ℤ → R} (hd₁ : DeckData d₁ E c₁)
    (hd₂ : DeckData d₂ E c₂) (hd₃ : DeckData d₃ E c₃) (h : d₃.ζ = d₁.ζ * d₂.ζ)
    (h' : d₃.ζinv = d₁.ζinv * d₂.ζinv) (hc : ∀ i, c₃ i = c₁ i * c₂ i) (i : ℤ) :
    patchDeck hd₁ i ≫ patchDeck hd₂ i = patchDeck hd₃ i :=
  (spf_comp_eq _ _ _ _ _ _ _).trans
    (locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_deck_comp hd₁ hd₂ hd₃ h h' hc i))

theorem patchDeck_one {d : DeckRoot R} {c : ℤ → R} (hd : DeckData d E c) (h : d.ζ = 1)
    (h' : d.ζinv = 1) (hc : ∀ i, c i = 1) (i : ℤ) : patchDeck hd i = 𝟙 _ := by
  rw [patchDeck, ← locallyRingedSpaceMap_id]
  apply locallyRingedSpaceMap_congr
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, baseLift_of, nodeDeckMap_one_of I q h h']
    rfl
  · rw [baseLift_root, hc, ζA, map_one, map_one, one_mul]; rfl

variable (hq : q ∈ I) (hN : 0 < N)

/-- **Composition law of the glued deck lift**: `deck(d₁,c₁) ≫ deck(d₂,c₂) = deck(d₁d₂, c₁c₂)`. -/
theorem deckMap_comp {d₁ d₂ d₃ : DeckRoot R} {c₁ c₂ c₃ : ℤ → R} (hd₁ : DeckData d₁ E c₁)
    (hd₂ : DeckData d₂ E c₂) (hd₃ : DeckData d₃ E c₃) (h : d₃.ζ = d₁.ζ * d₂.ζ)
    (h' : d₃.ζinv = d₁.ζinv * d₂.ζinv) (hc : ∀ i, c₃ i = c₁ i * c₂ i) :
    deckMap hd₁ hq hN ≫ deckMap hd₂ hq hN = deckMap hd₃ hq hN :=
  (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).hom_ext fun i => by
    have e1 := ι_deckMap hd₁ hq hN i
    have e2 := ι_deckMap hd₂ hq hN i
    have e3 := ι_deckMap hd₃ hq hN i
    have ep := patchDeck_comp hd₁ hd₂ hd₃ h h' hc i.down
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ deckMap hd₂ hq hN) e1).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchDeck hd₁ i.down ≫ ·) e2).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ιE hq hN E i) ep).trans e3.symm)))))

/-- **Unit law of the glued deck lift.** -/
theorem deckMap_one {d : DeckRoot R} {c : ℤ → R} (hd : DeckData d E c) (h : d.ζ = 1)
    (h' : d.ζinv = 1) (hc : ∀ i, c i = 1) : deckMap hd hq hN = 𝟙 _ :=
  (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).hom_ext fun i => by
    have e1 := ι_deckMap hd hq hN i
    have e3 := patchDeck_one hd h h' hc i.down
    exact e1.trans ((congrArg (· ≫ ιE hq hN E i) e3).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

end Generic

/-! ### Level compatibility of the glued deck lift -/

section Level

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  {I : Ideal R} {L : Ideal S} (φ : R →+* S) (hφ : I.map φ ≤ L) {qR : R} {qS : S} (k : ℕ)
  (hq : φ qR = qS ^ k) {N M : ℕ} (hkN : k * N = M)
  {dR : DeckRoot R} {dS : DeckRoot S}

include hφ in
/-- The node level map intertwines the node deck maps when `ζ_S^k = φ ζ_R`. -/
theorem nodeLevel_deck (hζ : dS.ζ ^ k = φ dR.ζ) (hζ' : dS.ζinv ^ k = φ dR.ζinv) :
    (nodeLevelMap I L φ hφ qR qS k hq).comp (nodeDeckMap I qR dR) =
      (nodeDeckMap L qS dS).comp (nodeLevelMap I L φ hφ qR qS k hq) := by
  apply node_hom_ext_node I L φ hφ qR qS
  · intro r
    rw [RingHom.comp_apply, nodeDeckMap_algebraMap, nodeLevelMap_algebraMap]
  · intro r
    rw [RingHom.comp_apply, nodeLevelMap_algebraMap, nodeDeckMap_algebraMap]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeDeckMap_x, map_mul, nodeLevelMap_algebraMap,
      nodeLevelMap_x, map_pow, nodeDeckMap_x, mul_pow, ← map_pow (algebraMap S _), hζ]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nodeDeckMap_y, map_mul, nodeLevelMap_algebraMap,
      nodeLevelMap_y, map_pow, nodeDeckMap_y, mul_pow, ← map_pow (algebraMap S _), hζ']

variable {ER : ActualRootChainData R I qR I.fg_of_isNoetherianRing N}
  {ES : ActualRootChainData S L qS L.fg_of_isNoetherianRing M}
  (hθ : ∀ i, nodeLevelMap I L φ hφ qR qS k hq (ER.θ i) = ES.θ i)
  (hv : ∀ i, axLevel I L φ hφ qR qS k (ER.v i : Ax R I qR) = (ES.v i : Ax S L qS) ^ k)
  {cR : ℤ → R} {cS : ℤ → S} (hdR : DeckData dR ER cR) (hdS : DeckData dS ES cS)

theorem patchLevel_deck (hζ : dS.ζ ^ k = φ dR.ζ) (hζ' : dS.ζinv ^ k = φ dR.ζinv)
    (hc : ∀ i, cS i ^ k = φ (cR i)) (i : ℤ) :
    patchLevel φ hφ k hq hkN ER ES hθ i ≫ patchDeck hdR i =
      patchDeck hdS i ≫ patchLevel φ hφ k hq hkN ER ES hθ i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  refine locallyRingedSpaceMap_congr _ _ _ _ _ _ ?_
  refine powLift_baseLift k _ _ (hθ i) (hθ i) hkN _ _ (nodeLevel_deck φ hφ k hq hζ hζ') _
    (hdR.coeff i) _ (hdS.coeff i) ?_
  rw [ζA, ζA, ← map_pow, hc i, nodeLevelMap_algebraMap]

variable (hqR : qR ∈ I) (hqS : qS ∈ L) (hN : 0 < N) (hM : 0 < M)

/-- **The glued deck lifts are compatible with the level morphisms** `R_M ⟶ R_N`. -/
theorem levelMap_deck (hζ : dS.ζ ^ k = φ dR.ζ) (hζ' : dS.ζinv ^ k = φ dR.ζinv)
    (hc : ∀ i, cS i ^ k = φ (cR i)) :
    levelMap φ hφ k hq hkN ER ES hθ hv hqR hqS hN hM ≫ deckMap hdR hqR hN =
      deckMap hdS hqS hM ≫ levelMap φ hφ k hq hkN ER ES hθ hv hqR hqS hN hM :=
  (ES.toRootChainData.formalGlueData hqS L.fg_of_isNoetherianRing hM).hom_ext fun i => by
    have el := ι_levelMap φ hφ k hq hkN ER ES hθ hv hqR hqS hN hM i
    have edR := ι_deckMap hdR hqR hN i
    have edS := ι_deckMap hdS hqS hM i
    have ep := patchLevel_deck φ hφ k hq hkN hθ hdR hdS hζ hζ' hc i.down
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ deckMap hdR hqR hN) el).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchLevel φ hφ k hq hkN ER ES hθ i.down ≫ ·) edR).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ιR ER hqR hN i) ep).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchDeck hdS i.down ≫ ·) el.symm).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ levelMap φ hφ k hq hkN ER ES hθ hv hqR hqS hN hM) edS.symm).trans
      (Category.assoc _ _ _))))))))))

end Level

/-! ### The actual cusp root cover -/

section Cusp

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R) {N : ℕ}
  (hq : q ∈ I) (hN : 0 < N)

/-- **Composition law on the actual cusp root cover**: `deck_{d₁} ≫ deck_{d₂} = deck_{d₁ d₂}`. -/
theorem cuspDeckMap_comp (d₁ d₂ : DeckRoot R) (h₁ : d₁.ζ ^ N = 1) (h₂ : d₂.ζ ^ N = 1) :
    cuspDeckMap I q d₁ hq hN h₁ ≫ cuspDeckMap I q d₂ hq hN h₂ =
      cuspDeckMap I q (deckMul d₁ d₂) hq hN (by
        change (d₁.ζ * d₂.ζ) ^ N = 1
        rw [mul_pow, h₁, h₂, one_mul]) :=
  deckMap_comp hq hN _ _ _ rfl rfl (cuspDeckC_deckMul d₁ d₂)

/-- **Unit law on the actual cusp root cover.** -/
theorem cuspDeckMap_one :
    cuspDeckMap I q (deckOne R) hq hN (one_pow N) = 𝟙 _ :=
  deckMap_one hq hN _ rfl rfl cuspDeckC_deckOne

/-- **Inverse law on the actual cusp root cover**: `deck_d ≫ deck_{d⁻¹} = 𝟙`. -/
theorem cuspDeckMap_inv (d : DeckRoot R) (hζ : d.ζ ^ N = 1) (hζ' : (deckInv d).ζ ^ N = 1) :
    cuspDeckMap I q d hq hN hζ ≫ cuspDeckMap I q (deckInv d) hq hN hζ' = 𝟙 _ := by
  rw [cuspDeckMap_comp]
  exact deckMap_one hq hN _ d.mul_inv
    (by change d.ζinv * d.ζ = 1; rw [mul_comm]; exact d.mul_inv) (cuspDeckC_mul_inv d)

omit [IsNoetherianRing R] in
theorem deckInv_pow (d : DeckRoot R) (hζ : d.ζ ^ N = 1) : (deckInv d).ζ ^ N = 1 := by
  change d.ζinv ^ N = 1
  have : (d.ζ * d.ζinv) ^ N = 1 := by rw [d.mul_inv, one_pow]
  rwa [mul_pow, hζ, one_mul] at this

omit [IsNoetherianRing R] in
theorem deckInv_deckInv (d : DeckRoot R) : deckInv (deckInv d) = d := rfl

/-- **Each actual cusp deck lift is an automorphism of the glued formal root cover.** -/
def cuspDeckIso (d : DeckRoot R) (hζ : d.ζ ^ N = 1) :
    (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq hN).toLocallyRingedSpace ≅
      (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq hN).toLocallyRingedSpace where
  hom := cuspDeckMap I q d hq hN hζ
  inv := cuspDeckMap I q (deckInv d) hq hN (deckInv_pow d hζ)
  hom_inv_id := cuspDeckMap_inv I q hq hN d hζ _
  inv_hom_id := cuspDeckMap_inv I q hq hN (deckInv d) _ hζ

omit [IsNoetherianRing R] in
theorem cuspDeckC_level {S : Type u} [CommRing S] (φ : R →+* S) (k : ℕ) (dR : DeckRoot R)
    (dS : DeckRoot S) (hζ : dS.ζ ^ k = φ dR.ζ) (i : ℤ) :
    cuspDeckC dS i ^ k = φ (cuspDeckC dR i) := by
  have hu : rootUnit dS ^ k = Units.map φ.toMonoidHom (rootUnit dR) := Units.ext (by
    rw [Units.val_pow_eq_pow_val]; exact hζ)
  rw [cuspDeckC, cuspDeckC, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, inv_pow, hu, ← map_inv, ← map_zpow]
  rfl

variable {S : Type u} [CommRing S] [IsNoetherianRing S] (L : Ideal S) (φ : R →+* S)
  (hφ : I.map φ ≤ L) (qS : S) (k : ℕ) (hkq : φ q = qS ^ k) {M : ℕ} (hkN : k * N = M)
  (hqS : qS ∈ L) (hM : 0 < M)

/-- **Level compatibility on the actual cusp root covers**: for `ζ_S^k = φ ζ_R` the level
morphism `R_M ⟶ R_N` intertwines `deck_{ζ_S}` with `deck_{ζ_R}`. -/
theorem cuspLevelMap_deck (dR : DeckRoot R) (dS : DeckRoot S) (hR : dR.ζ ^ N = 1)
    (hS : dS.ζ ^ M = 1) (hζ : dS.ζ ^ k = φ dR.ζ) (hζ' : dS.ζinv ^ k = φ dR.ζinv) :
    cuspLevelMap I L φ hφ q qS k hkq hkN hq hqS hN hM ≫ cuspDeckMap I q dR hq hN hR =
      cuspDeckMap L qS dS hqS hM hS ≫ cuspLevelMap I L φ hφ q qS k hkq hkN hq hqS hN hM :=
  levelMap_deck φ hφ k hkq hkN _ _ (cuspDeckData I q dR hq hN hR) (cuspDeckData L qS dS hqS hM hS)
    hq hqS hN hM hζ hζ' (cuspDeckC_level φ k dR dS hζ)

end Cusp

end Iut.SourceFaithful.GateADeckLaws

#print axioms Iut.SourceFaithful.GateADeckLaws.deckMap_comp
#print axioms Iut.SourceFaithful.GateADeckLaws.deckMap_one
#print axioms Iut.SourceFaithful.GateADeckLaws.cuspDeckIso
#print axioms Iut.SourceFaithful.GateADeckLaws.levelMap_deck
#print axioms Iut.SourceFaithful.GateADeckLaws.cuspLevelMap_deck
