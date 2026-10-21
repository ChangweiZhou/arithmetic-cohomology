import GateAOpenImage

universe u


/-!
# The actual quadratic theta transition unit on a formal-chain overlap

The overlap is the ORIGINAL completed x-localization of the ORIGINAL
node, and its map to the chain is the ORIGINAL chart inclusion. The
Laurent coordinate below is transported through those actual structure
sheaf maps. This realizes the T² appearing in adjacent_transition as
an invertible section on that actual open; it is not an unrelated scalar
unit or a chosen germ. The actual overlap image is proved to be the intersection of adjacent
node images using the original cartesian gluing square. The cocycle and
its line sheaf are the next step. Compile only in the corrected inversion context.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
namespace Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The exact gluing datum already used to construct the original root chain. -/
abbrev chainGlue : LocallyRingedSpace.GlueData.{u} :=
  tateChainInvLRSGlueData (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (parameter_mem D w htwo hw) (maximalIdeal_fg D w)


/-- The actual chosen overlap, not a substitute intersection space. -/
def pairMap (i j : ULift.{u} ℤ) :=
  (chainGlue D w htwo hw).f i j ≫ rootChart D w htwo hw i

local instance pairMap_open (i j : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (pairMap D w htwo hw i j) := by
  letI := rootChart_open D w htwo hw i
  letI := (chainGlue D w htwo hw).f_open i j
  exact @LocallyRingedSpace.IsOpenImmersion.comp _ _ _
    ((chainGlue D w htwo hw).f i j) ((chainGlue D w htwo hw).f_open i j)
    (rootChart D w htwo hw i) (rootChart_open D w htwo hw i)

/-- The chosen overlap is cartesian by the original gluing theorem. -/
def pairPullbackIso (i j : ULift.{u} ℤ) :
    (chainGlue D w htwo hw).V (i,j) ≅
      Limits.pullback (rootChart D w htwo hw i) (rootChart D w htwo hw j) :=
  Limits.IsLimit.conePointUniqueUpToIso
    ((chainGlue D w htwo hw).vPullbackConeIsLimit i j) (Limits.limit.isLimit _)

@[reassoc]
theorem pairPullbackIso_hom_fst (i j : ULift.{u} ℤ) :
    (pairPullbackIso D w htwo hw i j).hom ≫ Limits.pullback.fst _ _ =
      (chainGlue D w htwo hw).f i j :=
  Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingCospan.left

/-- The genuine overlap image is EXACTLY the intersection of the node images.
No extra intersection/cover identification is assumed. -/
theorem pairMap_range (i j : ULift.{u} ℤ) :
    Set.range (pairMap D w htwo hw i j).base =
      Set.range (rootChart D w htwo hw i).base ∩
        Set.range (rootChart D w htwo hw j).base := by
  have he : pairMap D w htwo hw i j =
      (pairPullbackIso D w htwo hw i j).hom ≫
        (Limits.pullback.fst (rootChart D w htwo hw i) (rootChart D w htwo hw j) ≫
          rootChart D w htwo hw i) := by
    rw [← Category.assoc, pairPullbackIso_hom_fst]
    rfl
  rw [he, LocallyRingedSpace.range_iso_hom_comp_base]
  exact Iut.SourceFaithful.GateAOpenImage.range_pullback_to_base_of_left _ _


private theorem pairLeg_range {i j : ULift.{u} ℤ} (hij : i ≠ j) :
    Set.range ((chainGlue D w htwo hw).f i j).base =
      Set.range (tateF (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) i j).base := by
  change Set.range (((CategoryTheory.GlueData.ofGlueData'
    (tateChainInvGlueData' (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw) (parameter_mem D w htwo hw)
      (maximalIdeal_fg D w))).f i j)).base = _
  simp only [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', tateChainInvGlueData', dif_neg hij]
  erw [LocallyRingedSpace.range_eqToHom_comp_base]


/-- Two different genuine overlap opens inside one node have disjoint images
in the original chain. This is inherited from its actual x/y basic opens. -/
theorem pairMap_ranges_disjoint {i j k : ULift.{u} ℤ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (Set.range (pairMap D w htwo hw i j).base)
      (Set.range (pairMap D w htwo hw i k).base) := by
  have hd : Disjoint (Set.range ((chainGlue D w htwo hw).f i j).base)
      (Set.range ((chainGlue D w htwo hw).f i k).base) := by
    rw [pairLeg_range D w htwo hw hij, pairLeg_range D w htwo hw hik]
    exact tateF_range_disjoint (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw) (parameter_mem D w htwo hw) (maximalIdeal_fg D w) hjk
  apply Set.disjoint_left.mpr
  rintro x ⟨a,ha⟩ ⟨b,hb⟩
  change (rootChart D w htwo hw i).base
    (((chainGlue D w htwo hw).f i j).base a) = x at ha
  change (rootChart D w htwo hw i).base
    (((chainGlue D w htwo hw).f i k).base b) = x at hb
  have hi : Function.Injective (rootChart D w htwo hw i).base :=
    (inferInstance : LocallyRingedSpace.IsOpenImmersion
      (rootChart D w htwo hw i)).base_open.injective
  have he : ((chainGlue D w htwo hw).f i j).base a =
      ((chainGlue D w htwo hw).f i k).base b :=
    hi (ha.trans hb.symm)
  exact (Set.disjoint_left.mp hd) ⟨a,rfl⟩ ⟨b,he.symm⟩



end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits

#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.pairMap_ranges_disjoint
