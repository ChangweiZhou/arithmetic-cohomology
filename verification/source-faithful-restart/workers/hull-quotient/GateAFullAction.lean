import GateARootDeck
import GateAGluedShift

/-!
# Gate A, obligation 2 (component): laws of the full glued action on the formal root cover

The three glued endomorphisms of the actual formal root cover are
* the geometric `μ_N` action `globalAction ζ'` (`t ↦ ζ' t`, `GateARootChainAction`),
* the deck lift `deckMap` (`x ↦ ζ x`, `y ↦ ζ⁻¹ y`, `t_i ↦ c_i t_i`, `GateARootDeck`),
* the chain-shift lift `globalShift` (`t_{i+1} ↦ u t_i`, `GateAGluedShift`).

This module proves their mutual laws on the glued cover:
* `deckMap_action`: the deck lift commutes with the `μ_N` action;
* `deckMap_shift`: **the commutator law** `deck ≫ shift = shift ≫ deck ≫ action(ζ)`, i.e. the
  deck lift and the shift lift commute only up to the `μ_N`-action of `ζ`, where `ζ` is exactly the
  deck root of unity. This is the theta-group (Heisenberg) relation of EtTh Prop. 1.1: the
  `μ_N`-valued discrepancy between the two lifts is FORCED by the transition `t_i = T t_{i+1}` of
  the actual root chain, not chosen;
* `cuspDeckMap_action`, `cuspDeckMap_shift`: the same for the actual cusp root cover, with all
  hypotheses proved (`c_i = ζ^{-i}`, `u^N = -1`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateAFullAction

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart GateARootChainGlue
  GateARootChainActual GateARootChainAction GateARootChainAction.ActualRootChainData
  GateANodeDeck GateARootDeck GateAGluedShift GateARootChainCuspCoeff

theorem map_mul_mul_eq3 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a b x y z : S)
    (r : T) (h : a * b = x * (y * z)) : f a * (f b * r) = f x * (f y * (f z * r)) := by
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, h, mul_assoc x]

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {q : R} {N : ℕ}
  {d : DeckRoot R} {E : ActualRootChainData R I q I.fg_of_isNoetherianRing N} {c : ℤ → R}
  (hd : DeckData d E c)

/-! ### Patch-level laws (ring maps) -/

theorem ring_deck_action (ζ' : R) (hζ' : ζ' ^ N = 1) (i : ℤ) :
    (baseLift (RingHom.id _) (ζA (I := I) (q := q) ζ')
        (by rw [RingHom.id_apply, ζA_pow ζ' hζ', one_mul] :
          (RingHom.id _) (E.θ i) = (ζA (I := I) (q := q) ζ') ^ N * E.θ i)).comp
        (baseLift (nodeDeckMap I q d) (ζA (c i)) (hd.coeff i)) =
      (baseLift (nodeDeckMap I q d) (ζA (c i)) (hd.coeff i)).comp
        (baseLift (RingHom.id _) (ζA (I := I) (q := q) ζ')
          (by rw [RingHom.id_apply, ζA_pow ζ' hζ', one_mul] :
            (RingHom.id _) (E.θ i) = (ζA (I := I) (q := q) ζ') ^ N * E.θ i)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of, RingHom.id_apply]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of, RingHom.id_apply]
    rw [ζA, nodeDeckMap_algebraMap]
    exact map_mul_mul_eq _ _ _ _ _ _ (mul_comm _ _)

theorem patch_deck_action (ζ' : R) (hζ' : ζ' ^ N = 1) (i : ℤ) :
    patchAction E ζ' hζ' i ≫ patchDeck hd i = patchDeck hd i ≫ patchAction E ζ' hζ' i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_deck_action hd ζ' hζ' i)

variable {u : R} (hs : ShiftData E u)

theorem ring_deck_shift (ζ' : R) (hζ' : ζ' ^ N = 1) (hc : ∀ i, c (i + 1) * ζ' = c i) (i : ℤ) :
    (baseLift (nodeDeckMap I q d) (ζA (c i)) (hd.coeff i)).comp
        (baseLift (RingHom.id _) (ζA u) (hs.coeff i)) =
      (baseLift (RingHom.id _) (ζA u) (hs.coeff i)).comp
        ((baseLift (nodeDeckMap I q d) (ζA (c (i + 1))) (hd.coeff (i + 1))).comp
        (baseLift (RingHom.id _) (ζA (I := I) (q := q) ζ')
          (by rw [RingHom.id_apply, ζA_pow ζ' hζ', one_mul] :
            (RingHom.id _) (E.θ (i + 1)) = (ζA (I := I) (q := q) ζ') ^ N * E.θ (i + 1)))) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of, RingHom.id_apply]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of, RingHom.id_apply]
    refine map_mul_mul_eq3 _ _ _ _ _ _ _ ?_
    simp only [ζA, nodeDeckMap_algebraMap, ← map_mul]
    rw [← hc i]
    congr 1
    ring

theorem patch_deck_shift (ζ' : R) (hζ' : ζ' ^ N = 1) (hc : ∀ i, c (i + 1) * ζ' = c i) (i : ℤ) :
    patchDeck hd i ≫ shiftPatch E hs i =
      shiftPatch E hs i ≫ patchDeck hd (i + 1) ≫ patchAction E ζ' hζ' (i + 1) := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_
    ((congrArg (shiftPatch E hs i ≫ ·) (spf_comp_eq _ _ _ _ _ _ _)).trans
      (spf_comp_eq _ _ _ _ _ _ _)).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_deck_shift hd hs ζ' hζ' hc i)

/-! ### Glued laws -/

variable (hq : q ∈ I) (hN : 0 < N)

/-- **The deck lift commutes with the geometric `μ_N` action on the glued cover.** -/
theorem deckMap_action (ζ' : R) (hζ' : ζ' ^ N = 1) :
    globalAction E hq hN ζ' hζ' ≫ deckMap hd hq hN = deckMap hd hq hN ≫ globalAction E hq hN ζ' hζ' :=
  (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).hom_ext fun i => by
    have ea := ι_globalAction E hq hN ζ' hζ' i
    have ed := ι_deckMap hd hq hN i
    have e3 := patch_deck_action hd ζ' hζ' i.down
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ deckMap hd hq hN) ea).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchAction E ζ' hζ' i.down ≫ ·) ed).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).ι i) e3).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchDeck hd i.down ≫ ·) ea.symm).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalAction E hq hN ζ' hζ') ed.symm).trans
      (Category.assoc _ _ _))))))))))

/-- **Commutator law of the deck and shift lifts**: `deck ≫ shift = shift ≫ deck ≫ action(ζ')`
whenever the deck root multipliers satisfy `c_{i+1} ζ' = c_i`. -/
theorem deckMap_shift (ζ' : R) (hζ' : ζ' ^ N = 1) (hc : ∀ i, c (i + 1) * ζ' = c i) :
    deckMap hd hq hN ≫ globalShift E hq hN hs =
      globalShift E hq hN hs ≫ deckMap hd hq hN ≫ globalAction E hq hN ζ' hζ' :=
  (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).hom_ext fun i => by
    have ed := ι_deckMap hd hq hN i
    have es := ι_globalShift E hq hN hs i
    have ed' := ι_deckMap hd hq hN ⟨i.down + 1⟩
    have ea' := ι_globalAction E hq hN ζ' hζ' ⟨i.down + 1⟩
    have e3 := patch_deck_shift hd hs ζ' hζ' hc i.down
    have inner := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalAction E hq hN ζ' hζ') ed').trans
      ((Category.assoc _ _ _).trans (congrArg (patchDeck hd (i.down + 1) ≫ ·) ea')))
    have lhs := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalShift E hq hN hs) ed).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchDeck hd i.down ≫ ·) es).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (E.toRootChainData.formalGlueData hq I.fg_of_isNoetherianRing hN).ι
          ⟨i.down + 1⟩) e3).trans
      ((Category.assoc _ _ _).trans
        (congrArg (shiftPatch E hs i.down ≫ ·) (Category.assoc _ _ _))))))))
    have rhs := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (deckMap hd hq hN ≫ globalAction E hq hN ζ' hζ')) es).trans
      ((Category.assoc _ _ _).trans (congrArg (shiftPatch E hs i.down ≫ ·) inner)))
    exact lhs.trans rhs.symm

/-! ### The actual cusp root cover -/

section Cusp

variable (I q) (d)

omit [IsNoetherianRing R] in
theorem cuspDeckC_succ_mul (i : ℤ) : cuspDeckC d (i + 1) * d.ζ = cuspDeckC d i := by
  rw [cuspDeckC_succ, mul_assoc, mul_comm d.ζinv, d.mul_inv, mul_one]

variable (hζ : d.ζ ^ N = 1)

/-- On the actual cusp root cover the deck lift commutes with the geometric `μ_N` action. -/
theorem cuspDeckMap_action (ζ' : R) (hζ' : ζ' ^ N = 1) :
    cuspGlobalAction R I q I.fg_of_isNoetherianRing hq hN ζ' hζ' ≫
        cuspDeckMap I q d hq hN hζ =
      cuspDeckMap I q d hq hN hζ ≫ cuspGlobalAction R I q I.fg_of_isNoetherianRing hq hN ζ' hζ' :=
  deckMap_action (cuspDeckData I q d hq hN hζ) hq hN ζ' hζ'

/-- **The theta-group commutator on the actual cusp root cover**: for `u^N = -1`,
`deck_ζ ≫ shift_u = shift_u ≫ deck_ζ ≫ action(ζ)`. -/
theorem cuspDeckMap_shift {u : R} (hu : u ^ N = -1) :
    cuspDeckMap I q d hq hN hζ ≫ cuspGlobalShift R I q I.fg_of_isNoetherianRing hq hN hu =
      cuspGlobalShift R I q I.fg_of_isNoetherianRing hq hN hu ≫ cuspDeckMap I q d hq hN hζ ≫
        cuspGlobalAction R I q I.fg_of_isNoetherianRing hq hN d.ζ hζ :=
  deckMap_shift (cuspDeckData I q d hq hN hζ)
    (cuspShiftData R I q I.fg_of_isNoetherianRing hq hN hu) hq hN d.ζ hζ (cuspDeckC_succ_mul d)

end Cusp

end Iut.SourceFaithful.GateAFullAction

#print axioms Iut.SourceFaithful.GateAFullAction.deckMap_action
#print axioms Iut.SourceFaithful.GateAFullAction.deckMap_shift
#print axioms Iut.SourceFaithful.GateAFullAction.cuspDeckMap_action
#print axioms Iut.SourceFaithful.GateAFullAction.cuspDeckMap_shift
