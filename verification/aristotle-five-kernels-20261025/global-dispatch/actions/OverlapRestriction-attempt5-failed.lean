import GateASourceLineOverlapSquare
import GateAOpenImmersionSectionKernel

/-! SOURCE ONLY. The original level map restricted canonically to the
original completed overlaps; equality with the checked power-map construction
is DERIVED by the universal property of the original open immersion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineOverlapRestriction
open GateASourceLineNodePullback GateASourceLineOverlapSquare GateASourceConstTower.Actual
local instance genericOverlapOpen (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (q : R) (hq : q ∈ I) (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (GateASourceEtaLevelLine.overlapMap R I q hq i) :=
  GateASourceEtaLevelLine.overlapMap_open R I q hq i

private def genericOverlapSectionsEquiv (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (q : R) (hq : q ∈ I) (i : ULift.{u} ℤ) :
    GateARootChainGlue.Ax R I q ≃+*
      (GateASourceEtaLevelLine.chain R I q hq).presheaf.obj
        (op (GateASourceEtaLevelLine.overlapOpen R I q hq i)) := by
  letI := GateASourceEtaLevelLine.overlapMap_open R I q hq i
  exact (globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal R I q hq)).symm.trans
    (GateAOpenImmersionSectionKernel.sectionRingEquiv (GateASourceEtaLevelLine.overlapMap R I q hq i) ⊤)

private theorem genericOverlapSectionsEquiv_apply (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (q : R) (hq : q ∈ I) (i : ULift.{u} ℤ)
    (a : GateARootChainGlue.Ax R I q) :
    genericOverlapSectionsEquiv R I q hq i a =
      (PresheafedSpace.IsOpenImmersion.invApp
        (GateASourceEtaLevelLine.overlapMap R I q hq i).toHom ⊤).hom
        ((globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal R I q hq)).symm a) := by
  exact GateAOpenImmersionSectionKernel.sectionRingEquiv_apply _ _ _

private theorem genericFrameQuadratic (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (q : R) (hq : q ∈ I) (i : ULift.{u} ℤ) :
    genericOverlapSectionsEquiv R I q hq i
      ((GateARootChainCuspCoeff.Φ R I q I.fg_of_isNoetherianRing).symm
        (RestrictedLaurentSeries.X R I 1 ^ 2)) =
      GateASourceEtaLevelLine.quadraticTransition R I q hq i := by
  have hX : RestrictedLaurentSeries.X R I 1 ^ 2 =
      algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I) (LaurentPolynomial.T 2) := by
    change (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I)
      (LaurentPolynomial.T 1)) ^ 2 = _
    rw [← map_pow, LaurentPolynomial.T_pow]
    norm_num
  calc
    genericOverlapSectionsEquiv R I q hq i
        ((GateARootChainCuspCoeff.Φ R I q I.fg_of_isNoetherianRing).symm
          (RestrictedLaurentSeries.X R I 1 ^ 2)) =
      (PresheafedSpace.IsOpenImmersion.invApp
        (GateASourceEtaLevelLine.overlapMap R I q hq i).toHom ⊤).hom
        ((globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal R I q hq)).symm
          ((GateARootChainCuspCoeff.Φ R I q I.fg_of_isNoetherianRing).symm
            (RestrictedLaurentSeries.X R I 1 ^ 2))) :=
      genericOverlapSectionsEquiv_apply R I q hq i _
    _ = (PresheafedSpace.IsOpenImmersion.invApp
        (GateASourceEtaLevelLine.overlapMap R I q hq i).toHom ⊤).hom
        ((globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal R I q hq)).symm
          ((GateARootChainCuspCoeff.Φ R I q I.fg_of_isNoetherianRing).symm
            (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I)
              (LaurentPolynomial.T 2)))) :=
      congrArg (fun z : RestrictedLaurentSeries R I =>
        (PresheafedSpace.IsOpenImmersion.invApp
          (GateASourceEtaLevelLine.overlapMap R I q hq i).toHom ⊤).hom
          ((globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal R I q hq)).symm
            ((GateARootChainCuspCoeff.Φ R I q I.fg_of_isNoetherianRing).symm z))) hX
    _ = GateASourceEtaLevelLine.quadraticTransition R I q hq i := rfl

private theorem sections_xMap {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)
    (qR : R) (qS : S) (k : ℕ) (hq : φ qR = qS ^ k)
    [IsAdicRing (GateARootChainGlue.Jx R I qR)] [IsAdicRing (GateARootChainGlue.Jx S J qS)] :
    globalSectionsMap (GateARootChainGlue.Jx R I qR) (GateARootChainGlue.Jx S J qS)
      (GateASourceEtaBaseChain.xMap I J φ hφ qR qS k hq) =
      GateALevelRootCover.axLevel I J φ hφ qR qS k := by
  unfold GateASourceEtaBaseChain.xMap
  exact globalSectionsMap_locallyRingedSpaceMap _ _ _ _

/-- Full section/power transport is proved BEFORE actualTower specialization. -/
private theorem genericFramePower {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)
    (qR : R) (qS : S) (k : ℕ) (hq : φ qR = qS ^ k) (hS : qS ∈ J)
    [IsAdicRing (GateARootChainGlue.Jx R I qR)] [IsAdicRing (GateARootChainGlue.Jx S J qS)]
    (i : ULift.{u} ℤ) :
    genericOverlapSectionsEquiv S J qS hS i
      (globalSectionsMap (GateARootChainGlue.Jx R I qR) (GateARootChainGlue.Jx S J qS)
        (GateASourceEtaBaseChain.xMap I J φ hφ qR qS k hq)
        ((GateARootChainCuspCoeff.Φ R I qR I.fg_of_isNoetherianRing).symm
          (RestrictedLaurentSeries.X R I 1 ^ 2))) =
    genericOverlapSectionsEquiv S J qS hS i
      ((GateARootChainCuspCoeff.Φ S J qS J.fg_of_isNoetherianRing).symm
        (RestrictedLaurentSeries.X S J 1 ^ (k * 2))) := by
  rw [sections_xMap]
  apply congrArg (genericOverlapSectionsEquiv S J qS hS i)
  apply (GateARootChainCuspCoeff.Φ S J qS J.fg_of_isNoetherianRing).injective
  simp only [GateALevelRootCover.axLevel, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  exact GateALevelNodeMap.overlapLevelMap_T_pow I J φ hφ k 2

variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
abbrev overlapSpace (n : ℕ+) := locallyRingedSpaceObj
  (GateARootChainGlue.Jx ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n))

local instance originalOverlapAdic (n : ℕ+) :
    IsAdicRing (GateARootChainGlue.Jx ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n)) :=
  GateASourceEtaLevelLine.overlapAdic ((T D w htwo hw).R n)
    ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)

local instance originalOverlapOpen (n : ℕ+) (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
  GateASourceEtaLevelLine.overlapMap_open ((T D w htwo hw).R n)
    ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i

private theorem range_comp_subset {A B C : LocallyRingedSpace.{u}}
    (f : A ⟶ B) (g : B ⟶ C) : Set.range (f ≫ g).base ⊆ Set.range g.base := by
  rintro _ ⟨a, rfl⟩
  exact ⟨f.base a, rfl⟩

private theorem range_subset_of_square {A B C Z : LocallyRingedSpace.{u}}
    (a : A ⟶ B) (b : B ⟶ Z) (c : A ⟶ C) (d : C ⟶ Z)
    (hs : a ≫ b = c ≫ d) : Set.range (a ≫ b).base ⊆ Set.range d.base := by
  rw [hs]
  exact range_comp_subset c d

private theorem overlap_range (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    Set.range (sourceOverlap D w htwo hw m i ≫ sourceLevel D w htwo hw n m h).base ⊆
      Set.range (sourceOverlap D w htwo hw n i).base :=
  range_subset_of_square _ _ _ _ (originalOverlap_square D w htwo hw n m h i)

/-- Canonical restriction of the SAME original f_mn, not a newly selected
ring map. Its existence is derived from the constructed original square. -/
def canonicalOverlapRestriction (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    overlapSpace D w htwo hw m ⟶ overlapSpace D w htwo hw n := by
  letI : LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
    GateASourceEtaLevelLine.overlapMap_open ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i
  exact LocallyRingedSpace.IsOpenImmersion.lift (sourceOverlap D w htwo hw n i)
    (sourceOverlap D w htwo hw m i ≫ sourceLevel D w htwo hw n m h)
    (overlap_range D w htwo hw n m h i)

/-- This actual restricted level map IS the original completed power map.
No assumed pullback/naturality or source marking is needed. -/
theorem canonicalOverlapRestriction_eq (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    canonicalOverlapRestriction D w htwo hw n m h i =
      sourceOverlapLevel D w htwo hw n m h := by
  letI : LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
    GateASourceEtaLevelLine.overlapMap_open ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i
  exact (LocallyRingedSpace.IsOpenImmersion.lift_uniq (sourceOverlap D w htwo hw n i)
    (sourceOverlap D w htwo hw m i ≫ sourceLevel D w htwo hw n m h)
    (overlap_range D w htwo hw n m h i) (sourceOverlapLevel D w htwo hw n m h)
    (originalOverlap_square D w htwo hw n m h i).symm).symm

/-- Exact factorization through the actual original overlap immersion.
This is the canonical lift equation, not a pullback equality supplied as input. -/
theorem canonicalOverlapRestriction_fac (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    canonicalOverlapRestriction D w htwo hw n m h i ≫ sourceOverlap D w htwo hw n i =
      sourceOverlap D w htwo hw m i ≫ sourceLevel D w htwo hw n m h := by
  rw [canonicalOverlapRestriction_eq]
  exact (originalOverlap_square D w htwo hw n m h i).symm

/-- Genuine module-pullback naturality on the actual source overlap,
derived from the canonical lift equation. This transports local frames;
it does not assert an unproved equality of independently selected maps. -/
def canonicalOverlapPullbackSquare (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    (sourceLevel D w htwo hw n m h).pullbackModules ⋙
      (sourceOverlap D w htwo hw m i).pullbackModules ≅
    (sourceOverlap D w htwo hw n i).pullbackModules ⋙
      (canonicalOverlapRestriction D w htwo hw n m h i).pullbackModules :=
  LocallyRingedSpace.Hom.pullbackModulesCommSqIso
    (canonicalOverlapRestriction_fac D w htwo hw n m h i).symm

/-- Actual overlap-section identification, using the original open immersion
and formal-spectrum global sections, with no selected frame scalar. -/
def overlapSectionsEquiv (n : ℕ+) (i : ULift.{u} ℤ) :=
  genericOverlapSectionsEquiv ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i

private theorem overlapSectionsEquiv_apply (n : ℕ+) (i : ULift.{u} ℤ)
    (a : GateARootChainGlue.Ax ((T D w htwo hw).R n) ((T D w htwo hw).I n)
      ((T D w htwo hw).q n)) :
    overlapSectionsEquiv D w htwo hw n i a =
      (PresheafedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw n i).toHom ⊤).hom
        ((globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal
          ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n)
          ((T D w htwo hw).q_mem n))).symm a) :=
  genericOverlapSectionsEquiv_apply _ _ _ _ _ _

/-- Intrinsic section pullback of the SAME original restricted level map.
The unique lift equation makes this f_mn's overlap restriction, not an
independently chosen coefficient map. -/
def intrinsicSectionMap (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :=
  (overlapSectionsEquiv D w htwo hw m i).toRingHom.comp
    ((globalSectionsMap (GateARootChainGlue.Jx ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n))
      (GateARootChainGlue.Jx ((T D w htwo hw).R m)
        ((T D w htwo hw).I m) ((T D w htwo hw).q m))
      (canonicalOverlapRestriction D w htwo hw n m h i)).comp
        (overlapSectionsEquiv D w htwo hw n i).symm.toRingHom)

/-- Genuine overlap-section frame transport, retaining k=m/n. The ring
calculation is the previously proved actualTower axLevel theorem. -/
theorem intrinsicSectionMap_framePower (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    intrinsicSectionMap D w htwo hw n m h i
      (overlapSectionsEquiv D w htwo hw n i
        ((GateARootChainCuspCoeff.Φ ((T D w htwo hw).R n) ((T D w htwo hw).I n)
          ((T D w htwo hw).q n) ((T D w htwo hw).I n).fg_of_isNoetherianRing).symm
          (RestrictedLaurentSeries.X ((T D w htwo hw).R n) ((T D w htwo hw).I n) 1 ^ 2))) =
    overlapSectionsEquiv D w htwo hw m i
      ((GateARootChainCuspCoeff.Φ ((T D w htwo hw).R m) ((T D w htwo hw).I m)
        ((T D w htwo hw).q m) ((T D w htwo hw).I m).fg_of_isNoetherianRing).symm
        (RestrictedLaurentSeries.X ((T D w htwo hw).R m) ((T D w htwo hw).I m) 1 ^
          (((m : ℕ)/(n : ℕ)) * 2))) := by
  simp only [intrinsicSectionMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rw [canonicalOverlapRestriction_eq]
  change overlapSectionsEquiv D w htwo hw m i
      (globalSectionsMap _ _ (GateASourceEtaBaseChain.xMap _ _ _ _ _ _ _ _ ) _) = _
  exact genericFramePower ((T D w htwo hw).I n) ((T D w htwo hw).I m)
    ((T D w htwo hw).φ n m h) ((T D w htwo hw).φ_le n m h)
    ((T D w htwo hw).q n) ((T D w htwo hw).q m) ((m : ℕ)/(n : ℕ))
    ((T D w htwo hw).φ_q n m h) ((T D w htwo hw).q_mem m) i


/-- The intrinsic completed frame is the LITERAL original T² transition
section, including its original open immersion and formal chart maps. -/
theorem frameSections_quadraticTransition (n : ℕ+) (i : ULift.{u} ℤ) :
    overlapSectionsEquiv D w htwo hw n i
      ((GateARootChainCuspCoeff.Φ ((T D w htwo hw).R n) ((T D w htwo hw).I n)
        ((T D w htwo hw).q n) ((T D w htwo hw).I n).fg_of_isNoetherianRing).symm
        (RestrictedLaurentSeries.X ((T D w htwo hw).R n) ((T D w htwo hw).I n) 1 ^ 2)) =
    GateASourceEtaLevelLine.quadraticTransition ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i := by
  exact genericFrameQuadratic ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i

/-- The actual original level map transports the original quadratic
transition to its k-th tensor power, with k=m/n never cancelled. -/
theorem intrinsicSectionMap_quadraticTransition (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (i : ULift.{u} ℤ) :
    intrinsicSectionMap D w htwo hw n m h i
      (GateASourceEtaLevelLine.quadraticTransition ((T D w htwo hw).R n)
        ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i) =
    (GateASourceEtaLevelLine.quadraticTransition ((T D w htwo hw).R m)
      ((T D w htwo hw).I m) ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) i) ^
      ((m : ℕ)/(n : ℕ)) := by
  rw [← frameSections_quadraticTransition D w htwo hw n i]
  refine (intrinsicSectionMap_framePower D w htwo hw n m h i).trans ?_
  rw [← frameSections_quadraticTransition D w htwo hw m i]
  rw [← map_pow, ← map_pow, ← pow_mul]
  congr 3
  omega

end Iut.SourceFaithful.GateASourceLineOverlapRestriction
#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.canonicalOverlapRestriction
#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.canonicalOverlapRestriction_eq

#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.intrinsicSectionMap_framePower

#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.frameSections_quadraticTransition
#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.intrinsicSectionMap_quadraticTransition

#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.canonicalOverlapRestriction_fac
#print axioms Iut.SourceFaithful.GateASourceLineOverlapRestriction.canonicalOverlapPullbackSquare
