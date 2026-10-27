import GateASourceLineActualCocycleCompatibility

/-! SOURCE ONLY. Actual tensor comparison by explicit refinement of twist
coefficient families. The source-specific global Iso takes no compatibility
premise: it consumes actualCocycleCompatibility proved from the original maps.
No prescribed source line/Pic marking or E is inferred. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineActualTensorIso
open GateASourceLineActualCocycleCompatibility
section Refinement
variable {Y : LocallyRingedSpace.{u}} {U V : ℤ → Opens Y}
  (h : ∀ i, V i ≤ U i) (c : ModCocycle U)
private abbrev P := modTwist (SheafOfModules.unit Y.ringSheaf) c
private abbrev Q := modTwist (SheafOfModules.unit Y.ringSheaf) (refineCocycle h c)

private def coeff {W : Opens Y} (s : (P c).val.obj (op W)) (i : ℤ) :=
  TopCat.Presheaf.restrictOpen (F := Y.presheaf) (modTwistComp s i)
    (W ⊓ V i) (inf_le_inf le_rfl (h i))

private theorem coeff_compat {W : Opens Y} (s : (P c).val.obj (op W)) (i j : ℤ) :
    TopCat.Presheaf.restrictOpen (F := Y.presheaf) (coeff h c s i)
      (W ⊓ (V i ⊓ V j)) (by order) =
    TopCat.Presheaf.restrictOpen (F := Y.presheaf) ((refineCocycle h c).g i j)
      (W ⊓ (V i ⊓ V j)) (by order) •
    TopCat.Presheaf.restrictOpen (F := Y.presheaf) (coeff h c s j)
      (W ⊓ (V i ⊓ V j)) (by order) := by
  have hi := h i
  have hj := h j
  have hs := modTwistComp_compat_res s i j (W ⊓ (V i ⊓ V j)) (by order)
  simpa only [coeff, refineCocycle, yres_res, modRes_res] using hs

/-- Restrict coefficients to the ACTUAL refined cover. -/
def refinementHom : P c ⟶ Q h c :=
  modHomMk (fun W ↦
    { toFun s := modTwistMk (N := SheafOfModules.unit Y.ringSheaf)
        (c := refineCocycle h c) (coeff h c s) (coeff_compat h c s)
      map_zero' := by ext i; simp [coeff]
      map_add' s t := by ext i; simp [coeff, yres_add] })
    (fun W r s ↦ by
      ext i
      simp [coeff, modTwistComp_smul, yres_mul])
    (fun W W' hW s ↦ by
      ext i
      simp [coeff, modTwistComp_res, yres_res, modRes_res])

private theorem refinementHom_comp {W : Opens Y} (s : (P c).val.obj (op W)) (i : ℤ) :
    modTwistComp ((refinementHom h c).val.app (op W) s) i = coeff h c s i := rfl

private theorem refinementHom_frame {W : Opens Y} (s : (P c).val.obj (op W)) (i : ℤ) :
    modTwistComp ((refinementHom h c).val.app (op W) s) i =
      modTwistSectionsEquiv c i (inf_le_right.trans (h i))
        (modRes s (W ⊓ V i) inf_le_left) := by
  simp only [refinementHom_comp, coeff, modTwistSectionsEquiv_apply,
    modTwistComp_res, modRes_res]

private theorem cover_inf (hCover : ⨆ i, V i = ⊤) (W : Opens Y) :
    W ≤ ⨆ i, W ⊓ V i := by
  rw [← inf_iSup_eq, hCover, inf_top_eq]
  exact le_rfl

private theorem refinementHom_injective (hCover : ⨆ i, V i = ⊤) (W : Opens Y) :
    Function.Injective ((refinementHom h c).val.app (op W)) := by
  intro s t heq
  apply modRes_eq_of_cover (P c) (fun i ↦ W ⊓ V i) (cover_inf hCover W)
    (fun _ ↦ inf_le_left)
  intro i
  apply (modTwistSectionsEquiv c i (inf_le_right.trans (h i))).injective
  have hi := congrArg (fun a ↦ modTwistComp a i) heq
  simpa only [refinementHom_frame] using hi

private def localLift {W : Opens Y} (t : (Q h c).val.obj (op W)) (i : ℤ) :
    (P c).val.obj (op (W ⊓ V i)) :=
  (modTwistSectionsEquiv c i (inf_le_right.trans (h i))).symm (modTwistComp t i)

private theorem localLift_compat {W : Opens Y} (t : (Q h c).val.obj (op W)) (i j : ℤ) :
    modRes (localLift h c t i) ((W ⊓ V i) ⊓ (W ⊓ V j)) inf_le_left =
      modRes (localLift h c t j) ((W ⊓ V i) ⊓ (W ⊓ V j)) inf_le_right := by
  let Z := (W ⊓ V i) ⊓ (W ⊓ V j)
  have hi0 := h i
  have hj0 := h j
  have hi : Z ≤ U i := by dsimp [Z]; order
  have hj : Z ≤ U j := by dsimp [Z]; order
  apply (modTwistSectionsEquiv c i hi).injective
  have hc := modTwistSectionsEquiv_change (N := SheafOfModules.unit Y.ringSheaf)
    (c := c) (i := i) (hW := hi) j hj
    (modRes (localLift h c t j) Z inf_le_right)
  rw [hc]
  have ht := modTwistComp_compat_res t i j Z (by dsimp [Z]; order)
  simpa only [localLift, modTwistSectionsEquiv_res, LinearEquiv.apply_symm_apply,
    refineCocycle, yres_res, modRes_res] using ht

private theorem refinementHom_surjective (hCover : ⨆ i, V i = ⊤) (W : Opens Y) :
    Function.Surjective ((refinementHom h c).val.app (op W)) := by
  intro t
  obtain ⟨s, hs, _⟩ := modRes_existsUnique_gluing (P c) (fun i ↦ W ⊓ V i)
    (cover_inf hCover W) (fun _ ↦ inf_le_left) (localLift h c t) (localLift_compat h c t)
  refine ⟨s, ?_⟩
  apply modTwist_ext
  intro i
  rw [refinementHom_frame, hs i]
  exact LinearEquiv.apply_symm_apply _ _

/-- Actual sheaf isomorphism for a cover refinement. Its inverse and both
composition identities come from the proved sectionwise bijectivity. -/
def refinementIso (hCover : ⨆ i, V i = ⊤) : P c ≅ Q h c :=
  modIsoOfBijective (refinementHom h c) fun W ↦
    ⟨refinementHom_injective h c hCover W, refinementHom_surjective h c hCover W⟩

private theorem refinementIso_frame (hCover : ⨆ i, V i = ⊤) {W : Opens Y}
    (s : (P c).val.obj (op W)) (i : ℤ) :
    modTwistComp ((refinementIso h c hCover).hom.val.app (op W) s) i =
      modTwistSectionsEquiv c i (inf_le_right.trans (h i))
        (modRes s (W ⊓ V i) inf_le_left) :=
  refinementHom_frame h c s i

/-- Uniqueness relative to the fixed literal local coefficient maps. -/
theorem refinementHom_unique (φ : P c ⟶ Q h c)
    (hφ : ∀ W (s : (P c).val.obj (op W)) i,
      modTwistComp (φ.val.app (op W) s) i = coeff h c s i) :
    φ = refinementHom h c := by
  apply modHom_ext
  intro W s
  apply modTwist_ext
  intro i
  exact (hφ W s i).trans (refinementHom_comp h c s i).symm
end Refinement

open GateASourceLineNodePullback GateASourceLineNodeRefinement GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev C (n : ℕ+) := GateASourceEtaLevelLine.divisorCocycle
  ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)

private abbrev pulledC (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLineTwistPullback.cocycleComap (sourceLevel D w htwo hw n m h) (C D w htwo hw n)

/-- The normalized actual comparison on the explicit pullback twist. -/
def actualNormalizedTensorIso (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  refinementIso (fun i ↦ node_refines_preimage D w htwo hw n m h i)
    (pulledC D w htwo hw n m h)
    (GateASourceEtaLevelLine.nodeOpen_cover ((T D w htwo hw).R m)
      ((T D w htwo hw).I m) ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m)) ≪≫
    (modTwistFunctorCongr (actualCocycleCompatibility D w htwo hw n m h)).app
      (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)

/-- ORIGINAL CONSTRUCTED tensor-line comparison. Every compatibility input
is derived from the actual original maps; there is no target-shaped premise.
Source Pic/prescribed marking and E remain separate. -/
def actualTensorPullbackIso (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLineTwistPullback.actualPullbackQuadratic D w htwo hw n m h ≪≫
    actualNormalizedTensorIso D w htwo hw n m h

private theorem congrTwist_frame {Y : LocallyRingedSpace.{u}} {V : ℤ → Opens Y}
    {a b : ModCocycle V} (hab : a = b) {W : Opens Y}
    (s : (modTwist (SheafOfModules.unit Y.ringSheaf) a).val.obj (op W)) (i : ℤ) :
    modTwistComp (((modTwistFunctorCongr hab).app
      (SheafOfModules.unit Y.ringSheaf)).hom.val.app (op W) s) i = modTwistComp s i := rfl

/-- The ACTUAL comparison preserves the specified literal local frames.
This is relative frame1 normalization, not an extra absolute source marking. -/
theorem actualNormalizedTensorIso_frame (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (W : Opens (sourceChain D w htwo hw m))
    (s : (modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
      (pulledC D w htwo hw n m h)).val.obj (op W)) (i : ℤ) :
    modTwistComp ((actualNormalizedTensorIso D w htwo hw n m h).hom.val.app (op W) s) i =
      modTwistSectionsEquiv (pulledC D w htwo hw n m h) i
        (inf_le_right.trans (node_refines_preimage D w htwo hw n m h i))
        (modRes s (W ⊓ nodeOpen D w htwo hw m i) inf_le_left) := by
  exact (congrTwist_frame (actualCocycleCompatibility D w htwo hw n m h) _ i).trans
    (refinementIso_frame _ _ _ s i)

/-- Actual fixed-frame uniqueness; its frame property is already supplied
by the constructed actualNormalizedTensorIso, not assumed for its existence. -/
theorem actualNormalizedTensorIso_unique (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (φ : modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
        (pulledC D w htwo hw n m h) ⟶
      modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
        (C D w htwo hw m ^ ((m : ℕ)/(n : ℕ))))
    (hφ : ∀ W (s : (modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
        (pulledC D w htwo hw n m h)).val.obj (op W)) i,
      modTwistComp (φ.val.app (op W) s) i =
        modTwistSectionsEquiv (pulledC D w htwo hw n m h) i
          (inf_le_right.trans (node_refines_preimage D w htwo hw n m h i))
          (modRes s (W ⊓ nodeOpen D w htwo hw m i) inf_le_left)) :
    φ = (actualNormalizedTensorIso D w htwo hw n m h).hom := by
  apply modHom_ext
  intro W s
  apply modTwist_ext
  intro i
  exact (hφ W s i).trans (actualNormalizedTensorIso_frame D w htwo hw n m h W s i).symm

end Iut.SourceFaithful.GateASourceLineActualTensorIso
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.refinementIso
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.refinementHom_unique
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.actualTensorPullbackIso

#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.actualNormalizedTensorIso_frame
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.actualNormalizedTensorIso_unique
