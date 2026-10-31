module

public import RequestProject.DRR.Divisor.SheafTensorSectionRestriction

/-!
# Local-to-global extensionality for original NESTED sheaf tensor maps

The map from the tensor product of GLOBAL sections to sections of a
tensor sheaf need not be surjective. Consequently, equality of two
maps on global nested pure tensors is NOT automatically equality of
original sheaf morphisms. Treating it as so would be a serious gap
in the DRR two-Cartier insertion exchange.

This lemma uses only the ACTUAL repo ingredients:
  - locally rank-one frames of the two inner sheaves G and H;
  - the original locally surjective sheafification unit on each
    chosen common frame open;
  - naturality of the sheafification unit under ORIGINAL restrictions;
  - naturality of true module-sheaf morphisms under restrictions;
  - sheaf locality / separatedness on the original target.

It proves that maps FROM the original nested tensor sheaf
F tensor (G tensor H) are determined by their values on nested
pure sections on ALL opens. No global pure-tensor surjectivity,
determinant comparison scalar or formal CUBE assumption is used.

This is a source-only candidate. The user requested no Lean
compilation; no typecheck or axiom audit has been run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- ORIGINAL nested tensor sheaf morphisms are determined by their
genuine nested pure section tensors. Crucially, this only uses
surjectivity of the tensor-section unit on SMALL opens where
G,H admit common frames, then glues equalities using the sheaf
axiom. It never assumes global Γ(G)⊗Γ(H) → Γ(G⊗H) is surjective. -/
theorem nestedSheafTensorHom_ext_of_pure
    (F G H T : X.Modules)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H)
    (u v : sheafTensor F (sheafTensor G H) ⟶ T)
    (hpure : ∀ (W : X.Opens) (x : Γ(F, W))
        (y : Γ(G, W)) (z : Γ(H, W)),
      u.app W
        (sheafTensorSection F (sheafTensor G H) W
          (x ⊗ₜ[Γ(X,W)]
            sheafTensorSection G H W
              (y ⊗ₜ[Γ(X,W)] z))) =
      v.app W
        (sheafTensorSection F (sheafTensor G H) W
          (x ⊗ₜ[Γ(X,W)]
            sheafTensorSection G H W
              (y ⊗ₜ[Γ(X,W)] z)))) :
    u = v := by
  apply sheafTensorSection_hom_ext
  intro W x y
  let c := commonFrames G H hG hH
  let V : X → X.Opens := fun z => W ⊓ c.U z
  have hcov : W ≤ ⨆ z, V z := by
    intro z hz
    exact Opens.mem_iSup.mpr ⟨z, hz, c.mem z⟩
  let s : Γ(sheafTensor F (sheafTensor G H), W) :=
    sheafTensorSection F (sheafTensor G H) W
      (x ⊗ₜ[Γ(X,W)] y)
  refine TopCat.Sheaf.eq_of_locally_eq'
    ⟨T.presheaf, T.isSheaf⟩ V W
    (fun z => homOfLE inf_le_left) hcov (u.app W s) (v.app W s)
    (fun z => ?_)
  let Z : X.Opens := V z
  have hZW : Z ≤ W := inf_le_left
  have hZc : Z ≤ c.U z := inf_le_right
  let xZ : Γ(F, Z) := F.presheaf.map (homOfLE hZW).op x
  let yZ : Γ(sheafTensor G H, Z) :=
    (sheafTensor G H).presheaf.map (homOfLE hZW).op y
  obtain ⟨w, hw⟩ :=
    (sheafTensorSection_surjective_on_frame
      c.U c.A c.B c.iSup_eq_top z Z hZc) yZ
  change T.presheaf.map (homOfLE hZW).op (u.app W s) =
    T.presheaf.map (homOfLE hZW).op (v.app W s)
  rw [originalModuleHom_restrict u hZW s,
    originalModuleHom_restrict v hZW s]
  have hs := sheafTensorSection_restrict F (sheafTensor G H)
    hZW x y
  change u.app Z
      ((sheafTensor F (sheafTensor G H)).presheaf.map
        (homOfLE hZW).op s) =
    v.app Z
      ((sheafTensor F (sheafTensor G H)).presheaf.map
        (homOfLE hZW).op s)
  rw [show
    (sheafTensor F (sheafTensor G H)).presheaf.map
      (homOfLE hZW).op s =
    sheafTensorSection F (sheafTensor G H) Z
      (xZ ⊗ₜ[Γ(X,Z)] yZ) from hs]
  rw [← hw]
  induction w using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, TensorProduct.tmul_zero]
  | tmul a b =>
      exact hpure Z xZ a b
  | add a b ha hb =>
      simpa only [map_add, TensorProduct.tmul_add] using
        congrArg₂ (· + ·) ha hb

end ArithCoh.DRR.Divisor
