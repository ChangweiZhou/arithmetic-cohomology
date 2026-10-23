import GateANodeDeck
import GateALevelRootChainMap

/-!
# Gate A, obligation 2 (component): the deck action GLUED on the formal root cover

EtTh Prop. 1.1 proof: the deck element `ζ ∈ μ_N` of `Y_N → Y` (`x ↦ ζ x`, `y ↦ ζ⁻¹ y` on each
node) lifts to the root cover `R_N → Y_N` by `t_i ↦ c_i t_i`, where the root multipliers must be
compatible with the transition `t_i = T · t_{i+1}`, `T ↦ ζ T`, i.e. `c_{i+1} = ζ⁻¹ c_i`; for the
actual cusp data `c_i = ζ^{-i}`.

This module
* transports the node deck map to the two completed overlap rings (`axDeck`, `ayDeck`) and proves
  the three squares (restriction to `x`-overlap, to `y`-overlap, and the ACTUAL chain transition);
* proves `axDeck_cuspMult`: the actual root multiplier `Φ⁻¹(T⁻¹)` is sent to `ζ⁻¹ Φ⁻¹(T⁻¹)`;
* for generic actual root-chain data with deck-compatible coefficients and multipliers, glues the
  patch maps `t_i ↦ c_i t_i` to ONE endomorphism `deckMap` of the glued formal root cover;
* specializes to the actual cusp root cover with `c_i = ζ^{-i}` (`cuspDeckMap`), all hypotheses
  PROVED from the exact deck invariance of the cusp coefficients (`GateANodeDeck`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateARootDeck

open Polynomial GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain
  GateARootChainCuspCoeff GateANodeCuspRoot GateANodeCuspTheta GateANodePolynomialBackward
  GateALevelNodeMap GateARootChainAction GateARootChainAction.ActualRootChainData GateANodeDeck
  GateALevelRootCover

/-! ### The lift `t ↦ v t` with only a `comap` continuity hypothesis -/

theorem baseLift_le_comap {A A' : Type u} [CommRing A] [CommRing A'] {θ : A} {θ' : A'} {N : ℕ}
    (I : Ideal A) (I' : Ideal A') (σ : A →+* A') (hσ : I ≤ I'.comap σ) (v : A')
    (h : σ θ = v ^ N * θ') :
    rootIdeal I θ N ≤ (rootIdeal I' θ' N).comap (baseLift σ v h) := by
  have hcomp : (baseLift σ v h).comp (algebraMap A (RootAlg θ N)) =
      (algebraMap A' (RootAlg θ' N)).comp σ := by
    ext a; exact baseLift_of σ v h a
  rw [← Ideal.map_le_iff_le_comap, rootIdeal, rootIdeal, Ideal.map_map, hcomp, ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hσ)

theorem map_mul_mul_eq {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a b a' b' : S)
    (r : T) (h : a * b = a' * b') : f a * (f b * r) = f a' * (f b' * r) := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, h]

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R) (d : DeckRoot R)

/-! ### The deck maps on the overlap rings -/

/-- The deck map on the `x`-overlap ring `A{1/x}`: `Φ⁻¹ ∘ (T ↦ ζ T) ∘ Φ`. -/
def axDeck : Ax R I q →+* Ax R I q :=
  (Φ R I q I.fg_of_isNoetherianRing).symm.toRingHom.comp
    ((overlapDeckMap I d).comp (Φ R I q I.fg_of_isNoetherianRing).toRingHom)

/-- The deck map on the `y`-overlap ring `A{1/y}`, through the actual chain transition. -/
def ayDeck : Ay R I q →+* Ay R I q :=
  (chainτinv R I q I.fg_of_isNoetherianRing).comp
    ((axDeck I q d).comp (chainτ R I q I.fg_of_isNoetherianRing))

theorem axDeck_jx (a : annulusAlgebra R I q) :
    axDeck I q d (jx R I q a) = jx R I q (nodeDeckMap I q d a) := by
  apply (Φ R I q I.fg_of_isNoetherianRing).injective
  simp only [axDeck, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  rw [chartEquiv_jx, chartEquiv_jx]
  exact RingHom.congr_fun (overlapDeck_comp_forward I q d) a

theorem axDeck_chainτ (b : Ay R I q) :
    axDeck I q d (chainτ R I q I.fg_of_isNoetherianRing b) =
      chainτ R I q I.fg_of_isNoetherianRing (ayDeck I q d b) := by
  rw [ayDeck, RingHom.comp_apply, ← RingHom.comp_apply (chainτ R I q I.fg_of_isNoetherianRing),
    chainτ_comp_chainτinv, RingHom.id_apply, RingHom.comp_apply]

theorem ayDeck_jy (a : annulusAlgebra R I q) :
    ayDeck I q d (jy R I q a) = jy R I q (nodeDeckMap I q d a) := by
  apply (chainTransitionEquiv R I q I.fg_of_isNoetherianRing).injective
  change chainτ R I q I.fg_of_isNoetherianRing _ = chainτ R I q I.fg_of_isNoetherianRing _
  rw [← axDeck_chainτ]
  apply (Φ R I q I.fg_of_isNoetherianRing).injective
  simp only [axDeck, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  have e1 : (Φ R I q I.fg_of_isNoetherianRing) ((chainTransitionEquiv R I q
      I.fg_of_isNoetherianRing) ((jy R I q) a)) = backwardMap R I q I.fg_of_isNoetherianRing a :=
    chartEquiv_chainτ_jy R I q _ a
  have e2 : (Φ R I q I.fg_of_isNoetherianRing) ((chainTransitionEquiv R I q
      I.fg_of_isNoetherianRing) ((jy R I q) (nodeDeckMap I q d a))) =
      backwardMap R I q I.fg_of_isNoetherianRing (nodeDeckMap I q d a) :=
    chartEquiv_chainτ_jy R I q _ _
  rw [e1, e2]
  exact RingHom.congr_fun (overlapDeck_comp_backward I q d) a

/-- **The actual root multiplier under the deck**: `axDeck (Φ⁻¹ T⁻¹) = ζ⁻¹ · Φ⁻¹ T⁻¹`. -/
theorem axDeck_cuspMult :
    axDeck I q d (cuspMult R I q I.fg_of_isNoetherianRing : Ax R I q) =
      jx R I q (ζA (I := I) (q := q) d.ζinv) * (cuspMult R I q I.fg_of_isNoetherianRing : Ax R I q) := by
  apply (Φ R I q I.fg_of_isNoetherianRing).injective
  simp only [axDeck, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  rw [map_mul, chartEquiv_cuspMult, chartEquiv_jx, overlapQuotHom_algebraMap]
  exact overlapDeckMap_X_neg_one I d

theorem nodeDeckMap_le_comap : J R I q ≤ (J R I q).comap (nodeDeckMap I q d) :=
  Ideal.map_le_iff_le_comap.mp (nodeDeckMap_ideal_le I q d)

theorem axDeck_le_comap : Jx R I q ≤ (Jx R I q).comap (axDeck I q d) := by
  have h1 : Jx R I q = (J R I q).map (jx R I q) :=
    (map_awayCompletionHom (J R I q) (overlapX R I q)).symm
  have hc : (axDeck I q d).comp (jx R I q) = (jx R I q).comp (nodeDeckMap I q d) :=
    RingHom.ext (axDeck_jx I q d)
  rw [← Ideal.map_le_iff_le_comap]
  conv_lhs => rw [h1]
  rw [Ideal.map_map (f := jx R I q) (g := axDeck I q d),
    hc, ← Ideal.map_map (f := nodeDeckMap I q d) (g := jx R I q)]
  exact (Ideal.map_mono (nodeDeckMap_ideal_le I q d)).trans
    (map_awayCompletionHom (J R I q) (overlapX R I q)).le

theorem ayDeck_le_comap : Jy R I q ≤ (Jy R I q).comap (ayDeck I q d) := by
  have h1 : Jy R I q = (J R I q).map (jy R I q) :=
    (map_awayCompletionHom (J R I q) (overlapY R I q)).symm
  have hc : (ayDeck I q d).comp (jy R I q) = (jy R I q).comp (nodeDeckMap I q d) :=
    RingHom.ext (ayDeck_jy I q d)
  rw [← Ideal.map_le_iff_le_comap]
  conv_lhs => rw [h1]
  rw [Ideal.map_map (f := jy R I q) (g := ayDeck I q d),
    hc, ← Ideal.map_map (f := nodeDeckMap I q d) (g := jy R I q)]
  exact (Ideal.map_mono (nodeDeckMap_ideal_le I q d)).trans
    (map_awayCompletionHom (J R I q) (overlapY R I q)).le

/-! ### Gluing the deck lift on generic actual root-chain data -/

section Generic

variable {I q} {N : ℕ} (E : ActualRootChainData R I q I.fg_of_isNoetherianRing N)

/-- Deck-compatibility of root-chain data for root multipliers `c i ∈ R`:
the coefficients transform as `σ θ_i = c_i^N θ_i` and the transition multipliers as
`axDeck v_i · c_i = c_{i+1} · v_i`. -/
structure DeckData (c : ℤ → R) : Prop where
  coeff : ∀ i, nodeDeckMap I q d (E.θ i) = (ζA (I := I) (q := q) (c i)) ^ N * E.θ i
  mult : ∀ i, axDeck I q d (E.v i : Ax R I q) * jx R I q (ζA (c i)) =
    jx R I q (ζA (c (i + 1))) * (E.v i : Ax R I q)

variable {d E} {c : ℤ → R} (hd : DeckData d E c)

include hd in
theorem deck_x (i : ℤ) :
    axDeck I q d (jx R I q (E.θ i)) = (jx R I q (ζA (I := I) (q := q) (c i))) ^ N * jx R I q (E.θ i) := by
  rw [axDeck_jx, hd.coeff i, map_mul, map_pow]

include hd in
theorem deck_y (i : ℤ) :
    ayDeck I q d (jy R I q (E.θ i)) = (jy R I q (ζA (I := I) (q := q) (c i))) ^ N * jy R I q (E.θ i) := by
  rw [ayDeck_jy, hd.coeff i, map_mul, map_pow]

/-- The deck patch map `t_i ↦ c_i t_i` over the node deck. -/
abbrev patchDeck (i : ℤ) : E.toRootChainData.U i ⟶ E.toRootChainData.U i :=
  locallyRingedSpaceMap (rootIdeal (J R I q) (E.θ i) N) (rootIdeal (J R I q) (E.θ i) N)
    (baseLift (nodeDeckMap I q d) (ζA (c i)) (hd.coeff i))
    (baseLift_le_comap _ _ _ (nodeDeckMap_le_comap I q d) _ _)

/-- The deck map of the `x`-overlap root charts. -/
abbrev vxDeck (i : ℤ) : E.toRootChainData.Vx i ⟶ E.toRootChainData.Vx i :=
  locallyRingedSpaceMap (rootIdeal (Jx R I q) (jx R I q (E.θ i)) N)
    (rootIdeal (Jx R I q) (jx R I q (E.θ i)) N)
    (baseLift (axDeck I q d) (jx R I q (ζA (c i))) (deck_x hd i))
    (baseLift_le_comap _ _ _ (axDeck_le_comap I q d) _ _)

/-- The deck map of the `y`-overlap root charts. -/
abbrev vyDeck (i : ℤ) : E.toRootChainData.Vy i ⟶ E.toRootChainData.Vy i :=
  locallyRingedSpaceMap (rootIdeal (Jy R I q) (jy R I q (E.θ i)) N)
    (rootIdeal (Jy R I q) (jy R I q (E.θ i)) N)
    (baseLift (ayDeck I q d) (jy R I q (ζA (c i))) (deck_y hd i))
    (baseLift_le_comap _ _ _ (ayDeck_le_comap I q d) _ _)

theorem ring_fX_deck (i : ℤ) :
    (baseLift (jx R I q) 1 (one_pow_mul_self (jx R I q (E.θ i)) N)).comp
        (baseLift (nodeDeckMap I q d) (ζA (c i)) (hd.coeff i)) =
      (baseLift (axDeck I q d) (jx R I q (ζA (c i))) (deck_x hd i)).comp
        (baseLift (jx R I q) 1 (one_pow_mul_self (jx R I q (E.θ i)) N)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of]
    rw [axDeck_jx]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of, map_one, one_mul]

theorem ring_fY_deck (i : ℤ) :
    (baseLift (jy R I q) 1 (one_pow_mul_self (jy R I q (E.θ i)) N)).comp
        (baseLift (nodeDeckMap I q d) (ζA (c i)) (hd.coeff i)) =
      (baseLift (ayDeck I q d) (jy R I q (ζA (c i))) (deck_y hd i)).comp
        (baseLift (jy R I q) 1 (one_pow_mul_self (jy R I q (E.θ i)) N)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of]
    rw [ayDeck_jy]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of, map_one, one_mul]

theorem ring_tFwd_deck (i : ℤ) :
    (baseLift (chainτ R I q I.fg_of_isNoetherianRing) (E.v i : Ax R I q) (E.coeff i)).comp
        (baseLift (ayDeck I q d) (jy R I q (ζA (c (i + 1)))) (deck_y hd (i + 1))) =
      (baseLift (axDeck I q d) (jx R I q (ζA (c i))) (deck_x hd i)).comp
        (baseLift (chainτ R I q I.fg_of_isNoetherianRing) (E.v i : Ax R I q) (E.coeff i)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of]
    rw [axDeck_chainτ]
  · have hτ : chainτ R I q I.fg_of_isNoetherianRing (jy R I q (ζA (I := I) (q := q) (c (i + 1)))) =
        jx R I q (ζA (c (i + 1))) := chainτ_algebraMap R I q I.fg_of_isNoetherianRing (c (i + 1))
    simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of]
    exact map_mul_mul_eq _ _ _ _ _ _ (by rw [hτ, hd.mult i])

theorem fX_deck (i : ℤ) :
    E.toRootChainData.fX i ≫ patchDeck hd i = vxDeck hd i ≫ E.toRootChainData.fX i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_fX_deck hd i)

theorem fY_deck (i : ℤ) :
    E.toRootChainData.fY i ≫ patchDeck hd i = vyDeck hd i ≫ E.toRootChainData.fY i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_fY_deck hd i)

theorem tFwd_deck (i : ℤ) :
    (E.toRootChainData.tFwd i).hom ≫ vyDeck hd (i + 1) =
      vxDeck hd i ≫ (E.toRootChainData.tFwd i).hom := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_tFwd_deck hd i)

variable (hq : q ∈ I) (hN : 0 < N)

/-- The patch inclusion of the glued cover. -/
abbrev ιE (E : ActualRootChainData R I q I.fg_of_isNoetherianRing N) (i : ULift.{u} ℤ) :=
  (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).ι i

/-- **The deck patch maps agree on the overlaps.** -/
theorem patchDeck_forward (i : ℤ) :
    E.toRootChainData.fX i ≫ patchDeck hd i ≫ ιE hq hN E ⟨i⟩ =
      (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) ≫
        patchDeck hd (i + 1) ≫ ιE hq hN E ⟨i + 1⟩ := by
  rw [← Category.assoc, fX_deck, Category.assoc,
    RootChainDataGlueRel.rootChain_glue_rel E.toRootChainData hq I.fg_of_isNoetherianRing hN i,
    ← Category.assoc (E.toRootChainData.fY (i + 1)), fY_deck, ← Category.assoc,
    ← Category.assoc, ← tFwd_deck hd]
  simp only [Category.assoc]

/-- **The deck lift glued on the whole formal root cover.** -/
def deckMap :
    (E.actualRootChainCover R I q I.fg_of_isNoetherianRing hq hN).toLocallyRingedSpace ⟶
      (E.actualRootChainCover R I q I.fg_of_isNoetherianRing hq hN).toLocallyRingedSpace :=
  RootChainDataGlue.glue E.toRootChainData hq I.fg_of_isNoetherianRing hN
    (fun i => patchDeck hd i.down ≫ ιE hq hN E i)
    (patchDeck_forward hd hq hN)

theorem ι_deckMap (i : ULift.{u} ℤ) :
    ιE hq hN E i ≫ deckMap hd hq hN = patchDeck hd i.down ≫ ιE hq hN E i :=
  RootChainDataGlue.ι_glue _ _ _ _ _ _ i

end Generic

/-! ### The actual cusp root cover, `c_i = ζ^{-i}` -/

section Cusp

variable {N : ℕ} (hq : q ∈ I) (hN : 0 < N)

/-- `ζ` as a unit. -/
def rootUnit (d : DeckRoot R) : Rˣ :=
  ⟨d.ζ, d.ζinv, d.mul_inv, by rw [mul_comm]; exact d.mul_inv⟩

/-- The cusp deck root multipliers `c_i = ζ^{-i}`. -/
def cuspDeckC (i : ℤ) : R := (((rootUnit d)⁻¹ ^ i : Rˣ) : R)

omit [IsNoetherianRing R] in
theorem cuspDeckC_succ (i : ℤ) : cuspDeckC d (i + 1) = cuspDeckC d i * d.ζinv := by
  rw [cuspDeckC, cuspDeckC, zpow_add_one, Units.val_mul]
  rfl

omit [IsNoetherianRing R] in
theorem cuspDeckC_pow (hζ : d.ζ ^ N = 1) (i : ℤ) : cuspDeckC d i ^ N = 1 := by
  have hu : rootUnit d ^ N = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hζ)
  rw [cuspDeckC, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, inv_pow, hu, inv_one, one_zpow, Units.val_one]

/-- **Deck data of the actual cusp root chain**, PROVED from the exact deck invariance of the
cusp coefficients and the deck transformation of the actual root multiplier. -/
theorem cuspDeckData (hζ : d.ζ ^ N = 1) :
    DeckData d (cuspRootChainData R I q I.fg_of_isNoetherianRing hq hN) (cuspDeckC d) where
  coeff i := by
    rw [cusp_θ_eq, nodeDeckMap_nodeCoeff I q d hζ hq hN, ζA, ← map_pow, cuspDeckC_pow d hζ,
      map_one, one_mul]
  mult i := by
    rw [cusp_v_eq, axDeck_cuspMult, cuspDeckC_succ, mul_comm (cuspDeckC d i), ζA, ζA, ζA,
      map_mul (algebraMap R _), map_mul (jx R I q)]
    ring

/-- **The deck lift `t_i ↦ ζ^{-i} t_i` glued on the actual cusp root cover**, over the node deck
`x ↦ ζ x`, `y ↦ ζ⁻¹ y` (`ζ^N = 1`). -/
def cuspDeckMap (hζ : d.ζ ^ N = 1) :
    (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq hN).toLocallyRingedSpace ⟶
      (cuspRootChainCover R I q I.fg_of_isNoetherianRing hq hN).toLocallyRingedSpace :=
  deckMap (cuspDeckData I q d hq hN hζ) hq hN

end Cusp

end Iut.SourceFaithful.GateARootDeck

#print axioms Iut.SourceFaithful.GateARootDeck.deckMap
#print axioms Iut.SourceFaithful.GateARootDeck.ι_deckMap
#print axioms Iut.SourceFaithful.GateARootDeck.cuspDeckMap
