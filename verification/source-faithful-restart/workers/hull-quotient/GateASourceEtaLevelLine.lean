import GateASourceEtaBaseChain
import GateAOpenImage
import GateAThetaLine
import GateASourceConstTower

/-!
The actual T² quadratic line on the original inversion-glued chain over
any noetherian coefficient ring. This is the same chart/open/transition
construction used at the original marked level, extended to the existing
coherent O_KN models. It does not identify O_J with those models or supply
the Prop1.1/Lemma1.2 action pair. No new source root is chosen here.
-/
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceEtaLevelLine
open GateARootChainToChain
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (r : R) (hr : r ∈ I)
abbrev chain := (tateChainInv R I r hr I.fg_of_isNoetherianRing).toLocallyRingedSpace
abbrev nodeChart (i : ULift.{u} ℤ) := ιT R I r hr I.fg_of_isNoetherianRing i
instance nodeChart_open (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (nodeChart R I r hr i) := by
  exact FormalScheme.GlueData.ι_isOpenImmersion
    (tateChainInvFormalGlueData R I r hr I.fg_of_isNoetherianRing) i
theorem nodeChart_cover (x : chain R I r hr) :
    ∃ i y, (nodeChart R I r hr i).base y = x :=
  (tateChainInvFormalGlueData R I r hr I.fg_of_isNoetherianRing).ι_jointly_surjective x
def nodeImage (i : ULift.{u} ℤ) : Opens (chain R I r hr) :=
  (PresheafedSpace.IsOpenImmersion.opensFunctor (nodeChart R I r hr i).toHom).obj ⊤
def chartRange (i : ULift.{u} ℤ) : Set (chain R I r hr) := Set.range (nodeChart R I r hr i).base

def overlapIdeal (_hr : r ∈ I) := awayCompletionIdeal (annulusIdealOfDefinition R I r) (overlapX R I r)
instance overlapAdic : IsAdicRing (overlapIdeal R I r hr) :=
  isAdicRing_awayCompletionIdeal _ _ (annulusIdealOfDefinition_fg _ _ _ I.fg_of_isNoetherianRing)

/-- The exact gluing datum already used to construct the original root chain. -/
abbrev chainGlue : LocallyRingedSpace.GlueData.{u} :=
  tateChainInvLRSGlueData R I
    r hr I.fg_of_isNoetherianRing


/-- The actual chosen overlap, not a substitute intersection space. -/
def pairMap (i j : ULift.{u} ℤ) :=
  (chainGlue R I r hr).f i j ≫ nodeChart R I r hr i

local instance pairMap_open (i j : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (pairMap R I r hr i j) := by
  letI := nodeChart_open R I r hr i
  letI := (chainGlue R I r hr).f_open i j
  exact @LocallyRingedSpace.IsOpenImmersion.comp _ _ _
    ((chainGlue R I r hr).f i j) ((chainGlue R I r hr).f_open i j)
    (nodeChart R I r hr i) (nodeChart_open R I r hr i)

/-- The chosen overlap is cartesian by the original gluing theorem. -/
def pairPullbackIso (i j : ULift.{u} ℤ) :
    (chainGlue R I r hr).V (i,j) ≅
      Limits.pullback (nodeChart R I r hr i) (nodeChart R I r hr j) :=
  Limits.IsLimit.conePointUniqueUpToIso
    ((chainGlue R I r hr).vPullbackConeIsLimit i j) (Limits.limit.isLimit _)

@[reassoc]
theorem pairPullbackIso_hom_fst (i j : ULift.{u} ℤ) :
    (pairPullbackIso R I r hr i j).hom ≫ Limits.pullback.fst _ _ =
      (chainGlue R I r hr).f i j :=
  Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingCospan.left

/-- The genuine overlap image is EXACTLY the intersection of the node images.
No extra intersection/cover identification is assumed. -/
theorem pairMap_range (i j : ULift.{u} ℤ) :
    Set.range (pairMap R I r hr i j).base =
      Set.range (nodeChart R I r hr i).base ∩
        Set.range (nodeChart R I r hr j).base := by
  have he : pairMap R I r hr i j =
      (pairPullbackIso R I r hr i j).hom ≫
        (Limits.pullback.fst (nodeChart R I r hr i) (nodeChart R I r hr j) ≫
          nodeChart R I r hr i) := by
    rw [← Category.assoc, pairPullbackIso_hom_fst]
    rfl
  rw [he, LocallyRingedSpace.range_iso_hom_comp_base]
  exact Iut.SourceFaithful.GateAOpenImage.range_pullback_to_base_of_left _ _


private theorem pairLeg_range {i j : ULift.{u} ℤ} (hij : i ≠ j) :
    Set.range ((chainGlue R I r hr).f i j).base =
      Set.range (tateF R I r i j).base := by
  change Set.range (((CategoryTheory.GlueData.ofGlueData'
    (tateChainInvGlueData' R I
      r hr
      I.fg_of_isNoetherianRing)).f i j)).base = _
  simp only [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', tateChainInvGlueData', dif_neg hij]
  erw [LocallyRingedSpace.range_eqToHom_comp_base]


/-- Two different genuine overlap opens inside one node have disjoint images
in the original chain. This is inherited from its actual x/y basic opens. -/
theorem pairMap_ranges_disjoint {i j k : ULift.{u} ℤ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (Set.range (pairMap R I r hr i j).base)
      (Set.range (pairMap R I r hr i k).base) := by
  have hd : Disjoint (Set.range ((chainGlue R I r hr).f i j).base)
      (Set.range ((chainGlue R I r hr).f i k).base) := by
    rw [pairLeg_range R I r hr hij, pairLeg_range R I r hr hik]
    exact tateF_range_disjoint R I
      r hr I.fg_of_isNoetherianRing hjk
  apply Set.disjoint_left.mpr
  rintro x ⟨a,ha⟩ ⟨b,hb⟩
  change (nodeChart R I r hr i).base
    (((chainGlue R I r hr).f i j).base a) = x at ha
  change (nodeChart R I r hr i).base
    (((chainGlue R I r hr).f i k).base b) = x at hb
  have hi : Function.Injective (nodeChart R I r hr i).base :=
    (inferInstance : LocallyRingedSpace.IsOpenImmersion
      (nodeChart R I r hr i)).base_open.injective
  have he : ((chainGlue R I r hr).f i j).base a =
      ((chainGlue R I r hr).f i k).base b :=
    hi (ha.trans hb.symm)
  exact (Set.disjoint_left.mp hd) ⟨a,rfl⟩ ⟨b,he.symm⟩

theorem triple_node_inter_eq_empty {i j k : ULift.{u} ℤ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (chartRange R I r hr i ∩ chartRange R I r hr j) ∩ chartRange R I r hr k = ∅ := by
  exact GateAOpenImage.triple_empty_of_overlap _ _ _ _ _
    (pairMap_range R I r hr i j) (pairMap_range R I r hr i k)
    (pairMap_ranges_disjoint R I r hr hij hik hjk)

/-- The literal completed-localization overlap mapped into the original chain. -/
def overlapMap (i : ULift.{u} ℤ) :=
  annulusOverlapChart R I r ≫
    nodeChart R I r hr i

local instance overlapMap_open (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (overlapMap R I r hr i) := by
  letI := nodeChart_open R I r hr i
  letI := isOpenImmersion_annulusOverlapChart R I
    r I.fg_of_isNoetherianRing
  exact @LocallyRingedSpace.IsOpenImmersion.comp _ _ _
    (annulusOverlapChart R I r)
    (isOpenImmersion_annulusOverlapChart _ _ _ I.fg_of_isNoetherianRing)
    (nodeChart R I r hr i) (nodeChart_open R I r hr i)

/-- This is an actual open in the original chain, retaining its integer sheet. -/
def overlapOpen (i : ULift.{u} ℤ) : Opens (chain R I r hr) :=
  (PresheafedSpace.IsOpenImmersion.opensFunctor
    (overlapMap R I r hr i).toHom).obj ⊤


/-- For the actual adjacent integer labels, the completed-localization
open is exactly the intersection of the two original node images. -/
theorem overlapMap_range {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :
    Set.range (overlapMap R I r hr i).base =
      Set.range (nodeChart R I r hr i).base ∩
        Set.range (nodeChart R I r hr j).base := by
  have hne : i ≠ j := by intro he; subst j; simp at hij
  calc
    Set.range (overlapMap R I r hr i).base =
        Set.range (pairMap R I r hr i j).base := by
      symm
      exact Iut.SourceFaithful.GateAOpenImage.range_tate_forward_comp
        R I r
        hr I.fg_of_isNoetherianRing hij
        (nodeChart R I r hr i)
    _ = _ := pairMap_range R I r hr i j


/-- Equality of the ACTUAL opens, not only a pointwise overlap model. -/
theorem overlapOpen_eq {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :
    overlapOpen R I r hr i =
      nodeImage R I r hr i ⊓ nodeImage R I r hr j := by
  apply SetLike.coe_injective
  change Set.image (overlapMap R I r hr i).base Set.univ =
    Set.image (nodeChart R I r hr i).base Set.univ ∩
    Set.image (nodeChart R I r hr j).base Set.univ
  simpa only [Set.image_univ] using overlapMap_range R I r hr hij


/-- Laurent polynomials enter actual sections through completion, the original
localization chart and the original chain structure sheaf. -/
def overlapLaurentSection (i : ULift.{u} ℤ) :
    LaurentPolynomial R →+*
      (chain R I r hr).presheaf.obj (op (overlapOpen R I r hr i)) :=
  (PresheafedSpace.IsOpenImmersion.invApp
    (overlapMap R I r hr i).toHom ⊤).hom.comp
    ((FormalSpectrum.globalSectionsEquiv (overlapIdeal R I r hr)).symm.toRingHom.comp
      ((annulusOverlapChartRingEquiv R I
        r I.fg_of_isNoetherianRing).symm.toRingHom.comp
        (algebraMap (LaurentPolynomial R)
          (RestrictedLaurentSeries R I))))

/-- The genuine T² transition, now a section of the original formal structure sheaf. -/
def quadraticTransition (i : ULift.{u} ℤ) :=
  overlapLaurentSection R I r hr i (LaurentPolynomial.T 2)

/-- Invertibility is proved in that actual section ring. -/
theorem quadraticTransition_isUnit (i : ULift.{u} ℤ) :
    IsUnit (quadraticTransition R I r hr i) :=
  (LaurentPolynomial.isUnit_T 2).map (overlapLaurentSection R I r hr i)

/-- The very same T² section transported to the actual node intersection. -/
def intersectionTransition {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :=
  ((chain R I r hr).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq R I r hr hij)))).hom
      (quadraticTransition R I r hr i)

theorem intersectionTransition_isUnit {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :
    IsUnit (intersectionTransition R I r hr hij) :=
  (quadraticTransition_isUnit R I r hr i).map
    ((chain R I r hr).presheaf.map
      (eqToHom (congrArg op (overlapOpen_eq R I r hr hij)))).hom

abbrev Y := chain R I r hr

def nodeOpen (i : ℤ) : Opens (Y R I r hr) :=
  nodeImage R I r hr ⟨i⟩

abbrev Sections (U : Opens (Y R I r hr)) :=
  (Y R I r hr).presheaf.obj (op U)

/-- The literal positive adjacent transition, with 1 on disjoint nonadjacent
pairs. The latter value cannot influence the glued sheaf. -/
def positiveTransition (i j : ℤ) :
    (Sections R I r hr (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j))ˣ :=
  if h : j-i=1 then
    (intersectionTransition_isUnit R I r hr
      (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit
  else 1

/-- Restriction in the SAME actual structure sheaf. -/
def restrict {U W : Opens (Y R I r hr)} (h : W ≤ U) :
    Sections R I r hr U →+* Sections R I r hr W :=
  ((Y R I r hr).presheaf.map (homOfLE h).op).hom

/-- Self and reverse choices retain the section-coefficient convention
s_i = g_ij s_j for O(D); its dual would use inverse transitions. -/
def transition (i j : ℤ) :
    Sections R I r hr (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j) :=
  if i=j then 1 else if i < j then positiveTransition R I r hr i j else
    restrict R I r hr (show
      nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ≤
      nodeOpen R I r hr j ⊓ nodeOpen R I r hr i by order)
      ((positiveTransition R I r hr j i)⁻¹ :
        (Sections R I r hr (nodeOpen R I r hr j ⊓ nodeOpen R I r hr i))ˣ)

/-- The actual integer node opens cover the original root chain. -/
theorem nodeOpen_cover : (⨆ i : ℤ, nodeOpen R I r hr i) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨i,y,hy⟩ := nodeChart_cover R I r hr x
  apply (Opens.mem_iSup).mpr
  refine ⟨i.down, ?_⟩
  change x ∈ nodeImage R I r hr ⟨i.down⟩
  change x ∈ Set.image (nodeChart R I r hr ⟨i.down⟩).base Set.univ
  exact ⟨y,Set.mem_univ _,hy⟩

/-- Actual node-image opens have the fixed-carrier chart range as their
    underlying set; the image-of-univ conversion is explicit. -/
theorem nodeOpen_coe (i : ℤ) :
    (nodeOpen R I r hr i : Set (chain R I r hr)) = chartRange R I r hr ⟨i⟩ := by
  change Set.image (nodeChart R I r hr ⟨i⟩).base Set.univ =
    Set.range (nodeChart R I r hr ⟨i⟩).base
  exact Set.image_univ

/-- Distinct triple intersections are actually empty, not an added input. -/
theorem triple_empty {i j k : ℤ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ⊓ nodeOpen R I r hr k = ⊥ := by
  apply SetLike.coe_injective
  rw [Opens.coe_inf, Opens.coe_inf, Opens.coe_bot]
  rw [nodeOpen_coe, nodeOpen_coe, nodeOpen_coe]
  exact triple_node_inter_eq_empty R I r hr
    (fun h => hij (congrArg ULift.down h))
    (fun h => hik (congrArg ULift.down h))
    (fun h => hjk (congrArg ULift.down h))

@[simp]
theorem restrict_restrict {U W Z : Opens (Y R I r hr)}
    (h : W ≤ U) (h' : Z ≤ W) (x : Sections R I r hr U) :
    restrict R I r hr h' (restrict R I r hr h x) =
      restrict R I r hr (h'.trans h) x := by
  change ((Y R I r hr).presheaf.map (homOfLE h).op ≫
    (Y R I r hr).presheaf.map (homOfLE h').op) x = _
  rw [← Functor.map_comp]
  rfl

/-- Opposite original transitions cancel after restriction to any common open. -/
theorem transition_reverse (i j : ℤ) (W : Opens (Y R I r hr))
    (h : W ≤ nodeOpen R I r hr i ⊓ nodeOpen R I r hr j) :
    restrict R I r hr h (transition R I r hr i j) *
      restrict R I r hr (show W ≤ nodeOpen R I r hr j ⊓
        nodeOpen R I r hr i by order) (transition R I r hr j i) = 1 := by
  by_cases he : i=j
  · subst j
    simp [transition]
  by_cases hij : i < j
  · have hji : ¬ (j < i) := by omega
    simp only [transition, if_neg he, if_pos hij, if_neg (Ne.symm he), if_neg hji,
      restrict_restrict]
    rw [← map_mul]
    simp
  · have hji : j < i := by omega
    simp only [transition, if_neg he, if_neg hij, if_neg (Ne.symm he), if_pos hji,
      restrict_restrict]
    rw [← map_mul]
    simp

/-- The canonical quadratic-divisor transitions satisfy the cocycle law in
actual structure-sheaf sections on the SAME original formal space. -/
def divisorCocycle : LocallyRingedSpace.ModCocycle (nodeOpen R I r hr) where
  g := transition R I r hr
  self i := by simp [transition] <;> rfl
  mul i j k := by
    change restrict R I r hr _ (transition R I r hr i j) *
      restrict R I r hr _ (transition R I r hr j k) =
        restrict R I r hr _ (transition R I r hr i k)
    by_cases hij : i=j
    · subst j
      simp [transition]
    by_cases hjk : j=k
    · subst k
      simp [transition]
    by_cases hik : i=k
    · subst k
      have hself : transition R I r hr i i = 1 := by
        unfold transition
        exact if_pos rfl
      rw [hself, map_one]
      exact transition_reverse R I r hr i j
        (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ⊓ nodeOpen R I r hr i) (by order)
    · have hempty := triple_empty R I r hr hij hik hjk
      have hs : Subsingleton (Sections R I r hr
          (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ⊓ nodeOpen R I r hr k)) :=
        CommRingCat.subsingleton_of_isTerminal ((Y R I r hr).sheaf.isTerminalOfEqEmpty hempty)
      exact hs.elim _ _

/-- O(D) is the ACTUAL sheaf obtained by gluing the original quadratic-divisor
transitions. This is a construction, not a supplied line-bundle witness. -/
def quadraticLine : SheafOfModules.{u} (Y R I r hr).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y R I r hr).ringSheaf)
    (divisorCocycle R I r hr)

/-- On every open inside one original node, this SAME line has its actual
O-linear section trivialization, compatible with restriction. -/
def quadraticLine_sectionsEquiv (i : ℤ) (W : Opens (Y R I r hr))
    (hW : W ≤ nodeOpen R I r hr i) :
    (quadraticLine R I r hr).val.obj (op W) ≃ₗ[Sections R I r hr W]
      Sections R I r hr W :=
  LocallyRingedSpace.modTwistSectionsEquiv (divisorCocycle R I r hr) i hW



/-- The actual base-chain level morphism on the original coherent O_KN
    models. The period quotient m/n is retained in its node power map. -/
def actualBaseMap (D : Iut.InitialThetaData.{u})
    (w : NumberField.FinitePlace D.Kt) (htwo : Iut.TwoTorsionRational D)
    (hw : Iut.IsBadK D w) (n m : ℕ+) (h : (n : ℕ) ∣ (m : ℕ)) :=
  let T : GateALevelRootCover.ConstTower.{u} := GateASourceConstTower.Actual.actualTower D w htwo hw
  GateASourceEtaBaseChain.levelMap (T.I n) (T.I m) (T.φ n m h) (T.φ_le n m h)
    (T.q n) (T.q m) ((m : ℕ) / (n : ℕ)) (T.φ_q n m h) (T.q_mem n) (T.q_mem m)

/-- The actual doubled-level quadratic line over the EXISTING coherent
    O_K(2N) model, using exactly its prescribed parameter and original
    integer node labels. Base change to the full O_Jdouble model is not
    silently identified here. -/
def actualDoubledLine (D : Iut.InitialThetaData.{u})
    (w : NumberField.FinitePlace D.Kt) (htwo : Iut.TwoTorsionRational D)
    (hw : Iut.IsBadK D w) (n : ℕ+) :=
  let T : GateALevelRootCover.ConstTower.{u} := GateASourceConstTower.Actual.actualTower D w htwo hw
  let m : ℕ+ := ⟨2 * (n : ℕ), Nat.mul_pos two_pos n.pos⟩
  quadraticLine (T.R m) (T.I m) (T.q m) (T.q_mem m)

end Iut.SourceFaithful.GateASourceEtaLevelLine

#print axioms Iut.SourceFaithful.GateASourceEtaLevelLine.divisorCocycle
#print axioms Iut.SourceFaithful.GateASourceEtaLevelLine.actualBaseMap
#print axioms Iut.SourceFaithful.GateASourceEtaLevelLine.actualDoubledLine
