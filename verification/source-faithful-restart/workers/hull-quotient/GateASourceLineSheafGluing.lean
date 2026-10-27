import GateASourceLineTwistPullback

/-! SOURCE ONLY. Local translation of returned TaskII Step4: construct
actual module morphisms from restriction-compatible local maps by sheaf
unique gluing. No desired global isomorphism is an input. This is not yet
an original-source conclusion: its actual local compatibility must be proved. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineSheafGluing
variable {Y : LocallyRingedSpace.{u}} {ι : Type}
  (P Q : SheafOfModules.{u} Y.ringSheaf) (V : ι → Opens Y)
  (hV : ⨆ i, V i = ⊤)
  (e : ∀ i W, W ≤ V i → P.val.obj (op W) →ₗ[Y.presheaf.obj (op W)] Q.val.obj (op W))
  (he : ∀ i W W' (hW : W ≤ V i) (h : W' ≤ W) (s : P.val.obj (op W)),
    e i W' (h.trans hW) (modRes s W' h) = modRes (e i W hW s) W' h)
  (hc : ∀ i j W (hi : W ≤ V i) (hj : W ≤ V j) (s : P.val.obj (op W)),
    e i W hi s = e j W hj s)

include hV in
private theorem inf_cover (W : Opens Y) : W ≤ ⨆ i, W ⊓ V i := by
  rw [← inf_iSup_eq, hV, inf_top_eq]
  exact le_rfl

private def piece (W : Opens Y) (s : P.val.obj (op W)) (i : ι) :=
  e i (W ⊓ V i) inf_le_right (modRes s (W ⊓ V i) inf_le_left)

include he hc in
private theorem pieces_compatible (W : Opens Y) (s : P.val.obj (op W)) (i j : ι) :
    modRes (piece P Q V e W s i) ((W ⊓ V i) ⊓ (W ⊓ V j)) inf_le_left =
      modRes (piece P Q V e W s j) ((W ⊓ V i) ⊓ (W ⊓ V j)) inf_le_right := by
  rw [piece, piece, ← he, ← he]
  simp only [modRes_res]
  exact hc i j _ (by order) (by order) _

/-- Actual globally glued section, using the SHEAF gluing theorem. -/
def gluedSection (W : Opens Y) (s : P.val.obj (op W)) : Q.val.obj (op W) :=
  (modRes_existsUnique_gluing Q (fun i ↦ W ⊓ V i) (inf_cover V hV W)
    (fun _ ↦ inf_le_left) (piece P Q V e W s)
    (pieces_compatible P Q V e he hc W s)).choose

/-- The glued section has exactly the prescribed local coefficients. -/
theorem gluedSection_restrict (W : Opens Y) (s : P.val.obj (op W)) (i : ι) :
    modRes (gluedSection P Q V hV e he hc W s) (W ⊓ V i) inf_le_left =
      e i (W ⊓ V i) inf_le_right (modRes s (W ⊓ V i) inf_le_left) :=
  (modRes_existsUnique_gluing Q (fun i ↦ W ⊓ V i) (inf_cover V hV W)
    (fun _ ↦ inf_le_left) (piece P Q V e W s)
    (pieces_compatible P Q V e he hc W s)).choose_spec.1 i

/-- The global map is a genuine O-linear sheaf morphism, not just a family
of scalar equations. -/
def gluedHom : P ⟶ Q :=
  modHomMk (fun W ↦
    { toFun := gluedSection P Q V hV e he hc W
      map_zero' := by
        apply modRes_eq_of_cover Q (fun i ↦ W ⊓ V i) (inf_cover V hV W)
          (fun _ ↦ inf_le_left)
        intro i
        simp only [gluedSection_restrict, modRes_zero, map_zero]
      map_add' s t := by
        apply modRes_eq_of_cover Q (fun i ↦ W ⊓ V i) (inf_cover V hV W)
          (fun _ ↦ inf_le_left)
        intro i
        simp only [gluedSection_restrict, modRes_add, map_add] })
    (fun W r s ↦ by
      apply modRes_eq_of_cover Q (fun i ↦ W ⊓ V i) (inf_cover V hV W)
        (fun _ ↦ inf_le_left)
      intro i
      simp only [gluedSection_restrict, modRes_smul, LinearMap.map_smul])
    (fun W W' h s ↦ by
      apply modRes_eq_of_cover Q (fun i ↦ W' ⊓ V i) (inf_cover V hV W')
        (fun _ ↦ inf_le_left)
      intro i
      have ht := he i (W ⊓ V i) (W' ⊓ V i) inf_le_right
        (inf_le_inf h le_rfl) (modRes s (W ⊓ V i) inf_le_left)
      have hg := congrArg (fun t ↦ modRes t (W' ⊓ V i) (inf_le_inf h le_rfl))
        (gluedSection_restrict P Q V hV e he hc W s i)
      simp only [modRes_res] at hg
      simp only [gluedSection_restrict, modRes_res]
      exact (by simpa only [modRes_res] using ht).trans hg.symm)

/-- Uniqueness is checked on the ACTUAL cover, without a global marking
or a selected global morphism premise. -/
theorem gluedHom_unique (φ : P ⟶ Q)
    (hφ : ∀ W (s : P.val.obj (op W)) i,
      modRes (φ.val.app (op W) s) (W ⊓ V i) inf_le_left =
        e i (W ⊓ V i) inf_le_right (modRes s (W ⊓ V i) inf_le_left)) :
    φ = gluedHom P Q V hV e he hc := by
  apply modHom_ext
  intro W s
  apply modRes_eq_of_cover Q (fun i ↦ W ⊓ V i) (inf_cover V hV W)
    (fun _ ↦ inf_le_left)
  intro i
  exact (hφ W s i).trans (gluedSection_restrict P Q V hV e he hc W s i).symm
end Iut.SourceFaithful.GateASourceLineSheafGluing
#print axioms Iut.SourceFaithful.GateASourceLineSheafGluing.gluedSection_restrict
#print axioms Iut.SourceFaithful.GateASourceLineSheafGluing.gluedHom
#print axioms Iut.SourceFaithful.GateASourceLineSheafGluing.gluedHom_unique
