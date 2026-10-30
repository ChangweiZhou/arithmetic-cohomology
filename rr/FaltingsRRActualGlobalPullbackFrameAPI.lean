import FaltingsRRActualGlobalOmegaFrameNormalization
import FaltingsRRActualResidueFrameTransport

/-! Narrow accepted pullback-frame constructors for SAME global-e integration.
Existing checked private generic adjunction-unit producers are referenced
by their literal kernel declarations;no proof/interface premise is added. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open scoped TensorProduct
local macro "serrePullbackSectionNative%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackSection
  `(@$(Lean.mkIdent n))
local macro "serrePullbackSection_resNative%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackSection_res
  `(@$(Lean.mkIdent n))
local macro "serrePullbackSection_smulNative%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackSection_smul
  `(@$(Lean.mkIdent n))
local macro "serrePullbackLineCoordinates_generator_typedNative%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackLineGeneratorTyped
  `(@$(Lean.mkIdent n))
namespace ArithCoh.SerreLambda
abbrev serrePullbackSection := serrePullbackSectionNative%
abbrev serrePullbackSection_res := serrePullbackSection_resNative%
abbrev serrePullbackSection_smul := serrePullbackSection_smulNative%
abbrev serrePullbackLineCoordinates_generator_typed := serrePullbackLineCoordinates_generator_typedNative%
end ArithCoh.SerreLambda
namespace ArithCoh.Curves.ModuleTrivialOn
variable {X : Scheme.{0}} {L : X.Modules} {U : X.Opens}
def restrict {Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (A : ModuleTrivialOn L U) : ModuleTrivialOn (L.restrict f) (f ⁻¹ᵁ U) where
  e W hW :=
    let hWU : f ''ᵁ W ≤ U := (f.image_mono hW).trans (f.image_preimage_le U)
    { toFun s := (f.appIso W).hom (A.e (f ''ᵁ W) hWU s)
      invFun r := (A.e (f ''ᵁ W) hWU).symm ((f.appIso W).inv r)
      left_inv s := by simp
      right_inv r := by simp
      map_add' s t := by simp
      map_smul' r t := by
        change (f.appIso W).hom
          (A.e (f ''ᵁ W) hWU ((f.appIso W).inv r • (show Γ(L, f ''ᵁ W) from t))) = _
        rw [map_smul]
        change (f.appIso W).hom ((f.appIso W).inv r * _) = r * _
        simp }
  res W W' hW h s := by
    have hWU : f ''ᵁ W ≤ U := (f.image_mono hW).trans (f.image_preimage_le U)
    dsimp
    rw [A.res _ _ hWU (f.image_mono h)]
    have hn : X.presheaf.map (homOfLE (f.image_mono h)).op ≫ (f.appIso W').hom =
        (f.appIso W).hom ≫ Y.presheaf.map (homOfLE h).op := by
      simp [Scheme.Hom.appIso_hom']
    exact congr($(hn) (A.e (f ''ᵁ W) hWU s))


end ArithCoh.Curves.ModuleTrivialOn
namespace ArithCoh.Mumford.ExternalTensorSections
variable {P X : Scheme.{0}}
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


end ArithCoh.Mumford.ExternalTensorSections
namespace ArithCoh.Mumford.ExternalTensorBalanced
open ArithCoh.Mumford.ExternalTensorSections
variable {P X : Scheme.{0}}
theorem pulledSection_smul (a : P ⟶ X) (F : X.Modules) (U : X.Opens) (W : P.Opens)
    (h : W ≤ a ⁻¹ᵁ U) (r : Γ(X, U)) (x : Γ(F, U)) :
    pulledSection a F U W h (r • x) =
      (a.appLE U W h r) • pulledSection a F U W h x := by
  change ((Scheme.Modules.pullback a).obj F).val.map (homOfLE h).op
      (serrePullbackSection a F U (r • x)) =
    (a.appLE U W h r) • ((Scheme.Modules.pullback a).obj F).val.map (homOfLE h).op
      (serrePullbackSection a F U x)
  rw [serrePullbackSection_smul]
  exact (((Scheme.Modules.pullback a).obj F).val.map (homOfLE h).op).hom.map_smul _ _


end ArithCoh.Mumford.ExternalTensorBalanced
namespace ArithCoh.Mumford.ExternalTensorOpenIso
attribute [local irreducible] lineCoordinatesOfRestrictionIso
open ArithCoh.Mumford.ExternalTensorSections ArithCoh.Mumford.ExternalTensorBalanced
variable {P X : Scheme.{0}}
def frameIsoOfTop {Z : Scheme.{0}} {H : Z.Modules}
    (A : ModuleTrivialOn H ⊤) : H ≅ SheafOfModules.unit Z.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (A.e V.unop le_top).toModuleIso)
      (fun {V W} k => by
        ext s
        exact A.res V.unop W.unop le_top k.unop.le s))

/-- The actual restriction frame constructed from the original natural coordinates. -/
def restrictionFrame {F : X.Modules} {U : X.Opens} (A : ModuleTrivialOn F U) :
    F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  frameIsoOfTop ((A.restrict U.ι).mono (by simp))

/-- Its original local unit generator is literally the top unit. -/
theorem restrictionFrame_generator {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) :
    (restrictionFrame A).hom.app ⊤
      (F.presheaf.map (eqToHom U.ι_image_top).op ((A.e U le_rfl).symm 1)) =
        (1 : Γ(U.toScheme, ⊤)) := by
  change (U.ι.appIso ⊤).hom
    (A.e (U.ι ''ᵁ ⊤) _
      (F.presheaf.map (eqToHom U.ι_image_top).op ((A.e U le_rfl).symm 1))) = 1
  have hs := A.res U (U.ι ''ᵁ ⊤) le_rfl U.ι_image_top.le
    ((A.e U le_rfl).symm 1)
  have hk : eqToHom U.ι_image_top = homOfLE U.ι_image_top.le := Subsingleton.elim _ _
  rw [hk, hs, LinearEquiv.apply_symm_apply, map_one, map_one]

/-- Genuine pullback coordinates, normalized by that actual restriction frame. -/
def pullbackCoordinates (a : P ⟶ X) {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) :
    ModuleTrivialOn ((Scheme.Modules.pullback a).obj F) (a ⁻¹ᵁ U) :=
  lineCoordinatesOfRestrictionIso (pullbackLocalFrame a F U (restrictionFrame A))

theorem pullbackCoordinates_generator (a : P ⟶ X) {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) :
    (pullbackCoordinates a A).e (a ⁻¹ᵁ U) le_rfl
      (serrePullbackSection a F U ((A.e U le_rfl).symm 1)) = 1 :=
  serrePullbackLineCoordinates_generator_typed a F U (restrictionFrame A)
    ((A.e U le_rfl).symm 1) (restrictionFrame_generator A)

/-- On every subopen, these actual pullback coordinates preserve the original scalar. -/
theorem pullbackCoordinates_section (a : P ⟶ X) {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) (W : P.Opens) (hW : W ≤ a ⁻¹ᵁ U) (x : Γ(F, U)) :
    (pullbackCoordinates a A).e W hW (pulledSection a F U W hW x) =
      a.appLE U W hW (A.e U le_rfl x) := by
  have hx : x = (A.e U le_rfl x) • (A.e U le_rfl).symm 1 := by
    apply (A.e U le_rfl).injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hgen : (pullbackCoordinates a A).e W hW
      (pulledSection a F U W hW ((A.e U le_rfl).symm 1)) = 1 := by
    change (pullbackCoordinates a A).e W hW
      (((Scheme.Modules.pullback a).obj F).presheaf.map (homOfLE hW).op
        (serrePullbackSection a F U ((A.e U le_rfl).symm 1))) = 1
    rw [(pullbackCoordinates a A).res _ _ le_rfl hW,
      pullbackCoordinates_generator, map_one]
  calc
    _ = (pullbackCoordinates a A).e W hW
        (pulledSection a F U W hW ((A.e U le_rfl x) • (A.e U le_rfl).symm 1)) :=
      congrArg _ (congrArg (pulledSection a F U W hW) hx)
    _ = _ := by rw [pulledSection_smul, map_smul, hgen, smul_eq_mul, mul_one]


end ArithCoh.Mumford.ExternalTensorOpenIso
