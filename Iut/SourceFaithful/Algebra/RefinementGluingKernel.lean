import Oka.Geometry.RingedSpace.LocallyRingedSpace.CocycleTwist

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.RefinementGluingKernel
section DefineRefinement
variable {Y : LocallyRingedSpace.{u}} {U V : ℤ → Opens Y}
  (hV : ∀ i, V i ≤ U i) (c : ModCocycle U)
def refineCocycle : ModCocycle V where
  g i j := TopCat.Presheaf.restrictOpen (F := Y.presheaf) (c.g i j)
    (V i ⊓ V j) (inf_le_inf (hV i) (hV j))
  self i := by simp only [c.self, yres_one]
  mul i j k := by
    have hc := c.mul_res i j k (V i ⊓ V j ⊓ V k)
      (inf_le_inf (inf_le_inf (hV i) (hV j)) (hV k))
    simpa only [yres_res] using hc

end DefineRefinement

section Refinement
variable {Y : LocallyRingedSpace.{u}} {U V : ℤ → Opens Y}
  (h : ∀ i, V i ≤ U i) (c : ModCocycle U)
private abbrev P := modTwist (SheafOfModules.unit Y.ringSheaf) c
private abbrev Q := modTwist (SheafOfModules.unit Y.ringSheaf) (refineCocycle h c)

private def coeff {W : Opens Y} (s : (P c).val.obj (op W)) (i : ℤ) :=
  modRes (modTwistComp s i)
    (W ⊓ V i) (inf_le_inf le_rfl (h i))

private theorem coeff_compat {W : Opens Y} (s : (P c).val.obj (op W)) (i j : ℤ) :
    modRes (coeff h c s i)
      (W ⊓ (V i ⊓ V j)) (by order) =
    TopCat.Presheaf.restrictOpen (F := Y.presheaf) ((refineCocycle h c).g i j)
      (W ⊓ (V i ⊓ V j)) (by order) •
    modRes (coeff h c s j)
      (W ⊓ (V i ⊓ V j)) (by order) := by
  have hi := h i
  have hj := h j
  have hs := modTwistComp_compat_res (N := SheafOfModules.unit Y.ringSheaf)
    (c := c) (W := W) s i j (W ⊓ (V i ⊓ V j))
    (inf_le_inf le_rfl (inf_le_inf (h i) (h j)))
  simpa only [coeff, refineCocycle, yres_res, modRes_res] using hs

/-- Restrict coefficients to the ACTUAL refined cover. -/
def refinementHom : P c ⟶ Q h c :=
  modHomMk (fun W ↦
    { toFun s := modTwistMk (N := SheafOfModules.unit Y.ringSheaf)
        (c := refineCocycle h c) (coeff h c s) (coeff_compat h c s)
      map_zero' := by ext i; simp [coeff, modRes_zero]
      map_add' s t := by ext i; simp [coeff, modRes_add] })
    (fun W r s ↦ by
      ext i
      change coeff h c (r • s) i =
        (TopCat.Presheaf.restrictOpen (F := Y.presheaf) r (W ⊓ V i) inf_le_left) •
          coeff h c s i
      simp only [coeff, modTwistComp_smul, modRes_smul, yres_res])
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

private theorem localLift_res_frame {W : Opens Y} (t : (Q h c).val.obj (op W))
    (i : ℤ) {Z : Opens Y} (hZ : Z ≤ W ⊓ V i) :
    modTwistSectionsEquiv c i (hZ.trans (inf_le_right.trans (h i)))
      (modRes (localLift h c t i) Z hZ) =
      modRes (modTwistComp t i) Z hZ := by
  simpa only [localLift, LinearEquiv.apply_symm_apply] using
    (modTwistSectionsEquiv_res (N := SheafOfModules.unit Y.ringSheaf)
      (c := c) (i := i) (hW := inf_le_right.trans (h i)) hZ
      ((modTwistSectionsEquiv c i (inf_le_right.trans (h i))).symm
        (modTwistComp t i)))

private theorem localLift_compat {W : Opens Y} (t : (Q h c).val.obj (op W)) (i j : ℤ) :
    modRes (localLift h c t i) ((W ⊓ V i) ⊓ (W ⊓ V j)) inf_le_left =
      modRes (localLift h c t j) ((W ⊓ V i) ⊓ (W ⊓ V j)) inf_le_right := by
  let Z := (W ⊓ V i) ⊓ (W ⊓ V j)
  have hi : Z ≤ U i := by dsimp [Z]; exact inf_le_left.trans (inf_le_right.trans (h i))
  have hj : Z ≤ U j := by dsimp [Z]; exact inf_le_right.trans (inf_le_right.trans (h j))
  apply (modTwistSectionsEquiv c i hi).injective
  have hc := modTwistSectionsEquiv_change (N := SheafOfModules.unit Y.ringSheaf)
    (c := c) (i := i) (hW := hi) j hj
    (modRes (localLift h c t j) Z inf_le_right)
  rw [hc]
  rw [localLift_res_frame h c t i inf_le_left,
    localLift_res_frame h c t j inf_le_right]
  have ht := modTwistComp_compat_res (N := SheafOfModules.unit Y.ringSheaf)
    (c := refineCocycle h c) (W := W) t i j Z (by dsimp [Z]; order)
  simpa only [refineCocycle, yres_res] using ht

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

theorem refinementIso_frame (hCover : ⨆ i, V i = ⊤) {W : Opens Y}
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
end Iut.SourceFaithful.RefinementGluingKernel
#print axioms Iut.SourceFaithful.RefinementGluingKernel.refinementIso
#print axioms Iut.SourceFaithful.RefinementGluingKernel.refinementHom_unique
#print axioms Iut.SourceFaithful.RefinementGluingKernel.refinementIso_frame
