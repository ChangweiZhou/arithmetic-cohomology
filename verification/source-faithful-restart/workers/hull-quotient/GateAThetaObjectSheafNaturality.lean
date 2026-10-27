import FormalSchemes.BasicOpenImmersionSheaf
import FormalSchemes.BasicOpenImmersionAssembly

/-!
UNVERIFIED actual formal-spectrum restriction groundwork, implementing M1/M2 of
Aristotle's derivation using the PINNED formal sheaf maps. No commuting square
or overlap agreement is assumed. The returned generic completion kernel is not
reproved here; the completed theorem awaits its checked local adapter.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite TopologicalSpace
universe u
namespace Iut.SourceFaithful.GateAThetaObjectSheafNaturality
variable {R S : Type u} [CommRing R] [CommRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I ≤ J.comap φ) (g : R)

/-- Actual finite-level formal sheaf comap, with open equality transported explicitly. -/
def levelOpenComap (n : ℕ) :
    ((thickeningSheaf I n).presheaf.obj (op (basicOpen I g)) : Type u) →+*
      ((thickeningSheaf J n).presheaf.obj (op (basicOpen J (φ g))) : Type u) :=
  (((thickeningSheaf J n).presheaf.map
    (eqToHom (congrArg op (map_preimage_basicOpen I J φ hφ g)))).hom).comp
      (((levelSheafHom I J φ hφ n).hom.app (op (basicOpen I g))).hom)

/-- M2 for the ACTUAL level comap, including its actual equality-of-open restriction. -/
lemma levelOpenComap_base (n : ℕ) (a : R) :
    levelOpenComap I J φ hφ g n
      (algebraMap (R ⧸ I^(n+1))
        ((thickeningSheaf I n).presheaf.obj (op (basicOpen I g)))
          (Ideal.Quotient.mk (I^(n+1)) a)) =
    algebraMap (S ⧸ J^(n+1))
      ((thickeningSheaf J n).presheaf.obj (op (basicOpen J (φ g))))
        (Ideal.Quotient.mk (J^(n+1)) (φ a)) := by
  unfold levelOpenComap
  rw [RingHom.comp_apply, levelSheafHom_hom_app I J φ hφ n (basicOpen I g)]
  have hc := comap_algebraMap (levelRingHom I J φ hφ n)
    (thickeningOpen I n (basicOpen I g))
    (thickeningOpen J n ((Opens.map (mapTop I J φ hφ)).obj (basicOpen I g)))
    (thickeningOpen_map_le I J φ hφ n (basicOpen I g))
    (Ideal.Quotient.mk (I^(n+1)) a)
  rw [levelRingHom_mk] at hc
  exact congrArg (((thickeningSheaf J n).presheaf.map
    (eqToHom (congrArg op (map_preimage_basicOpen I J φ hφ g)))).hom) hc

/-- Actual level map read in the completed-localization quotient coordinates. -/
def conjugatedLevelComap (n : ℕ) :
    (Localization.Away g ⧸ (I.map (algebraMap R (Localization.Away g)))^(n+1)) →+*
      (Localization.Away (φ g) ⧸
        (J.map (algebraMap S (Localization.Away (φ g))))^(n+1)) :=
  (basicOpenLevelEquiv J (φ g) n).toRingHom.comp
    ((levelOpenComap I J φ hφ g n).comp (basicOpenLevelEquiv I g n).symm.toRingHom)

/-- M1+M2: base elements determine this ACTUAL quotient/localization map. -/
lemma conjugatedLevelComap_base (n : ℕ) (a : R) :
    conjugatedLevelComap I J φ hφ g n
      (Ideal.Quotient.mk ((I.map (algebraMap R (Localization.Away g)))^(n+1))
        (algebraMap R (Localization.Away g) a)) =
    Ideal.Quotient.mk ((J.map (algebraMap S (Localization.Away (φ g))))^(n+1))
      (algebraMap S (Localization.Away (φ g)) (φ a)) := by
  have hs : (basicOpenLevelEquiv I g n).symm
      (Ideal.Quotient.mk ((I.map (algebraMap R (Localization.Away g)))^(n+1))
        (algebraMap R (Localization.Away g) a)) =
    algebraMap (R ⧸ I^(n+1))
      ((thickeningSheaf I n).presheaf.obj (op (basicOpen I g)))
        (Ideal.Quotient.mk (I^(n+1)) a) := by
    apply (basicOpenLevelEquiv I g n).injective
    rw [RingEquiv.apply_symm_apply, basicOpenLevelEquiv_algebraMap_mk]
  change basicOpenLevelEquiv J (φ g) n
      (levelOpenComap I J φ hφ g n ((basicOpenLevelEquiv I g n).symm
        (Ideal.Quotient.mk ((I.map (algebraMap R (Localization.Away g)))^(n+1))
          (algebraMap R (Localization.Away g) a)))) = _
  rw [hs, levelOpenComap_base, basicOpenLevelEquiv_algebraMap_mk]

/-- ACTUAL formal structure-sheaf comap on the corresponding root basic open. -/
def openComap :
    ((structureSheaf I).presheaf.obj (op (basicOpen I g)) : Type u) →+*
      ((structureSheaf J).presheaf.obj (op (basicOpen J (φ g))) : Type u) :=
  (((structureSheaf J).presheaf.map
    (eqToHom (congrArg op (map_preimage_basicOpen I J φ hφ g)))).hom).comp
      (((mapSheafHom I J φ hφ).hom.app (op (basicOpen I g))).hom)

/-- The ACTUAL sheaf map, read in the true adic completed-localization rings. -/
def completedOpenComap : awayCompletion I g →+* awayCompletion J (φ g) :=
  (sectionsBasicOpenEquiv J (φ g)).toRingHom.comp
    ((openComap I J φ hφ g).comp (sectionsBasicOpenEquiv I g).symm.toRingHom)

/-- The finite-level factorization is DERIVED from the actual limit sheaf map,
not supplied as an input to a replacement completion interface. -/
lemma completedOpenComap_level (n : ℕ) (x : awayCompletion I g) :
    AdicCompletion.evalₐ (J.map (algebraMap S (Localization.Away (φ g)))) (n+1)
      (completedOpenComap I J φ hφ g x) =
    conjugatedLevelComap I J φ hφ g n
      (AdicCompletion.evalₐ (I.map (algebraMap R (Localization.Away g))) (n+1) x) := by
  have hs := eval_sectionsBasicOpenEquiv I g n ((sectionsBasicOpenEquiv I g).symm x)
  rw [RingEquiv.apply_symm_apply] at hs
  change AdicCompletion.evalₐ (J.map (algebraMap S (Localization.Away (φ g)))) (n+1)
      (sectionsBasicOpenEquiv J (φ g)
        (openComap I J φ hφ g ((sectionsBasicOpenEquiv I g).symm x))) = _
  rw [eval_sectionsBasicOpenEquiv]
  unfold openComap
  rw [RingHom.comp_apply, limitπ_map_eqToHom J n _ _
    (map_preimage_basicOpen I J φ hφ g)]
  have hp := mapSheafHom_hom_app_pi I J φ hφ n (basicOpen I g)
    ((sectionsBasicOpenEquiv I g).symm x)
  have ht := congrArg (fun t => basicOpenLevelEquiv J (φ g) n
    ((((thickeningSheaf J n).presheaf.map
      (eqToHom (congrArg op (map_preimage_basicOpen I J φ hφ g)))).hom) t)) hp
  refine ht.trans ?_
  change _ = basicOpenLevelEquiv J (φ g) n
    (levelOpenComap I J φ hφ g n ((basicOpenLevelEquiv I g n).symm
      (AdicCompletion.evalₐ (I.map (algebraMap R (Localization.Away g))) (n+1) x)))
  rw [hs, RingEquiv.symm_apply_apply]
  rfl

end Iut.SourceFaithful.GateAThetaObjectSheafNaturality
#print axioms Iut.SourceFaithful.GateAThetaObjectSheafNaturality.levelOpenComap_base
#print axioms Iut.SourceFaithful.GateAThetaObjectSheafNaturality.conjugatedLevelComap_base

#print axioms Iut.SourceFaithful.GateAThetaObjectSheafNaturality.completedOpenComap_level
