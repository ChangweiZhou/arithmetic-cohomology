module

public import RequestProject.SerreLambda.SerreTargetFramesOmega
public import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-!
# Actual external tensor sections and open restriction

Two original sections are pulled back by the genuine adjunction units,
restricted to their common open, and inserted into the actual tensor sheaf
by its genuine sheafification unit. The construction commutes with further
restriction. No external-section or Kunneth isomorphism is an input.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace ArithCoh.Mumford.ExternalTensorSections

open ArithCoh.SerreLambda ArithCoh.RelativeCanonical

variable {P X Y : Scheme.{0}}

/-- The actual tensor-sheaf unit is compatible with its genuine restriction maps. -/
theorem sheafTensorSection_res (F G : P.Modules) {W W' : P.Opens} (h : W' ≤ W)
    (x : Γ(F, W)) (y : Γ(G, W)) :
    (sheafTensor F G).presheaf.map (homOfLE h).op
        (sheafTensorSection F G W (x ⊗ₜ[Γ(P, W)] y)) =
      sheafTensorSection F G W'
        (F.presheaf.map (homOfLE h).op x ⊗ₜ[Γ(P, W')]
          G.presheaf.map (homOfLE h).op y) := by
  have hn := PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R := P.presheaf) F.val G.val))
    (homOfLE h).op (x ⊗ₜ[Γ(P, W)] y)
  exact hn.symm

/-- Restrict the actual pullback of an original section to the specified common open. -/
def pulledSection (a : P ⟶ X) (F : X.Modules) (U : X.Opens) (W : P.Opens)
    (h : W ≤ a ⁻¹ᵁ U) : Γ(F, U) →+ Γ((Scheme.Modules.pullback a).obj F, W) where
  toFun x := ((Scheme.Modules.pullback a).obj F).presheaf.map (homOfLE h).op
    (serrePullbackSection a F U x)
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]

theorem pulledSection_res (a : P ⟶ X) (F : X.Modules) (U : X.Opens)
    {W W' : P.Opens} (h : W ≤ a ⁻¹ᵁ U) (h' : W' ≤ W) (x : Γ(F, U)) :
    ((Scheme.Modules.pullback a).obj F).presheaf.map (homOfLE h').op
        (pulledSection a F U W h x) =
      pulledSection a F U W' (h'.trans h) x := by
  change ((Scheme.Modules.pullback a).obj F).val.map (homOfLE h').op
    (((Scheme.Modules.pullback a).obj F).val.map (homOfLE h).op
      (serrePullbackSection a F U x)) = _
  rw [← PresheafOfModules.map_comp_apply]
  rfl

theorem pulledSection_source_res (a : P ⟶ X) (F : X.Modules)
    {U U' : X.Opens} (hU : U' ≤ U) (W : P.Opens) (hW : W ≤ a ⁻¹ᵁ U')
    (x : Γ(F, U)) :
    pulledSection a F U' W hW (F.presheaf.map (homOfLE hU).op x) =
      pulledSection a F U W (hW.trans (a.preimage_mono hU)) x := by
  change ((Scheme.Modules.pullback a).obj F).presheaf.map (homOfLE hW).op
    (serrePullbackSection a F U' (F.presheaf.map (homOfLE hU).op x)) = _
  rw [serrePullbackSection_res]
  change ((Scheme.Modules.pullback a).obj F).val.map (homOfLE hW).op
    (((Scheme.Modules.pullback a).obj F).val.map (homOfLE (a.preimage_mono hU)).op
      (serrePullbackSection a F U x)) = _
  rw [← PresheafOfModules.map_comp_apply]
  rfl

def externalSheaf (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules) : P.Modules :=
  sheafTensor ((Scheme.Modules.pullback a).obj F) ((Scheme.Modules.pullback b).obj G)

/-- A genuine pure external tensor section, constructed from the two original sections. -/
def externalSection (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) (x : Γ(F, U)) (y : Γ(G, V)) :
    Γ(externalSheaf a b F G, W) :=
  sheafTensorSection ((Scheme.Modules.pullback a).obj F) ((Scheme.Modules.pullback b).obj G) W
    (pulledSection a F U W hU x ⊗ₜ[Γ(P, W)] pulledSection b G V W hV y)

theorem externalSection_add_left (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V)
    (x x' : Γ(F, U)) (y : Γ(G, V)) :
    externalSection a b F G U V W hU hV (x + x') y =
      externalSection a b F G U V W hU hV x y +
        externalSection a b F G U V W hU hV x' y := by
  unfold externalSection
  rw [map_add, TensorProduct.add_tmul, map_add]

theorem externalSection_add_right (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V)
    (x : Γ(F, U)) (y y' : Γ(G, V)) :
    externalSection a b F G U V W hU hV x (y + y') =
      externalSection a b F G U V W hU hV x y +
        externalSection a b F G U V W hU hV x y' := by
  unfold externalSection
  rw [map_add, TensorProduct.tmul_add, map_add]

/-- The actual external product commutes with restriction on the product scheme. -/
theorem externalSection_res (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) {W W' : P.Opens}
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) (h : W' ≤ W)
    (x : Γ(F, U)) (y : Γ(G, V)) :
    (externalSheaf a b F G).presheaf.map (homOfLE h).op
        (externalSection a b F G U V W hU hV x y) =
      externalSection a b F G U V W' (h.trans hU) (h.trans hV) x y := by
  unfold externalSection externalSheaf
  rw [sheafTensorSection_res, pulledSection_res, pulledSection_res]

/-- The same actual product is compatible with restricting both original factors. -/
theorem externalSection_source_res (a : P ⟶ X) (b : P ⟶ Y)
    (F : X.Modules) (G : Y.Modules)
    {U U' : X.Opens} {V V' : Y.Opens} (hU : U' ≤ U) (hV : V' ≤ V)
    (W : P.Opens) (hW1 : W ≤ a ⁻¹ᵁ U') (hW2 : W ≤ b ⁻¹ᵁ V')
    (x : Γ(F, U)) (y : Γ(G, V)) :
    externalSection a b F G U' V' W hW1 hW2
        (F.presheaf.map (homOfLE hU).op x) (G.presheaf.map (homOfLE hV).op y) =
      externalSection a b F G U V W
        (hW1.trans (a.preimage_mono hU)) (hW2.trans (b.preimage_mono hV)) x y := by
  unfold externalSection
  rw [pulledSection_source_res, pulledSection_source_res]

end ArithCoh.Mumford.ExternalTensorSections
