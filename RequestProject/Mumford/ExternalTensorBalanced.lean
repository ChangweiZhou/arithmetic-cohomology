module

public import RequestProject.Mumford.ExternalTensorSections

/-!
# The actual balanced external-section map over an affine base

The scalar actions come from the genuine scheme structure morphisms to
`Spec R`. Their equality on the product makes the actual pullback-unit and
sheafification-unit section product bilinear over `R`. Its tensor lift and
open restriction identities are constructed here. An external-section
isomorphism or geometric Künneth comparison is never an input.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Category Opposite TopologicalSpace
open scoped TensorProduct

namespace ArithCoh.Mumford.ExternalTensorBalanced

open ExternalTensorSections ArithCoh.SerreLambda ArithCoh.RelativeCanonical

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}

/-- The genuine scalar morphism on any open of a scheme over `Spec R`. -/
def scalarHom (f : X ⟶ Spec (.of R)) (U : X.Opens) : CommRingCat.of R ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (by simp)

def scalarMap (f : X ⟶ Spec (.of R)) (U : X.Opens) : R →+* Γ(X, U) :=
  (scalarHom f U).hom

/-- Restriction of scalars along the actual structure morphism. -/
abbrev sectionModule (f : X ⟶ Spec (.of R)) (F : X.Modules) (U : X.Opens) :
    Module R Γ(F, U) := Module.compHom Γ(F, U) (scalarMap f U)

theorem scalarHom_pullback (a : P ⟶ X) (f : X ⟶ Spec (.of R))
    (U : X.Opens) (W : P.Opens) (h : W ≤ a ⁻¹ᵁ U) :
    scalarHom f U ≫ a.appLE U W h = scalarHom (a ≫ f) W := by
  unfold scalarHom
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]

theorem scalarMap_pullback (a : P ⟶ X) (f : X ⟶ Spec (.of R))
    (U : X.Opens) (W : P.Opens) (h : W ≤ a ⁻¹ᵁ U) (r : R) :
    a.appLE U W h (scalarMap f U r) = scalarMap (a ≫ f) W r :=
  congrArg (fun k => k r) (scalarHom_pullback a f U W h)

theorem scalarHom_res (f : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    scalarHom f U ≫ X.presheaf.map (homOfLE h).op = scalarHom f V := by
  unfold scalarHom
  rw [Category.assoc, Scheme.Hom.appLE_map]

theorem scalarMap_res (f : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) (r : R) :
    X.presheaf.map (homOfLE h).op (scalarMap f U r) = scalarMap f V r :=
  congrArg (fun k => k r) (scalarHom_res f h)

/-- The genuine pulled section is semilinear for the genuine open section-ring map. -/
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

/-- Actual open restriction is linear over the original affine base. -/
def sectionRestriction (f : X ⟶ Spec (.of R)) (F : X.Modules)
    {U V : X.Opens} (h : V ≤ U) :
    letI := sectionModule f F U
    letI := sectionModule f F V
    Γ(F, U) →ₗ[R] Γ(F, V) := by
  letI := sectionModule f F U
  letI := sectionModule f F V
  exact
    { toFun := F.presheaf.map (homOfLE h).op
      map_add' := map_add _
      map_smul' := fun r x => by
        change F.val.map (homOfLE h).op (scalarMap f U r • x) =
          scalarMap f V r • F.val.map (homOfLE h).op x
        rw [PresheafOfModules.map_smul]
        change X.presheaf.map (homOfLE h).op (scalarMap f U r) •
            F.val.map (homOfLE h).op x = scalarMap f V r • F.val.map (homOfLE h).op x
        rw [scalarMap_res] }

@[simp] theorem sectionRestriction_apply (f : X ⟶ Spec (.of R)) (F : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(F, U)) :
    sectionRestriction f F h x = F.presheaf.map (homOfLE h).op x := rfl

section External

variable (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
  (U : X.Opens) (V : Y.Opens) (W : P.Opens)
  (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V)

theorem externalSection_smul_left (r : R) (x : Γ(F, U)) (y : Γ(G, V)) :
    letI := sectionModule f F U
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    externalSection a b F G U V W hU hV (r • x) y =
      r • externalSection a b F G U V W hU hV x y := by
  letI := sectionModule f F U
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  change externalSection a b F G U V W hU hV (scalarMap f U r • x) y =
    scalarMap (a ≫ f) W r • externalSection a b F G U V W hU hV x y
  unfold externalSection
  rw [pulledSection_smul, scalarMap_pullback, ← TensorProduct.smul_tmul', map_smul]

include hp in
theorem externalSection_smul_right (r : R) (x : Γ(F, U)) (y : Γ(G, V)) :
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    externalSection a b F G U V W hU hV x (r • y) =
      r • externalSection a b F G U V W hU hV x y := by
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  change externalSection a b F G U V W hU hV x (scalarMap g V r • y) =
    scalarMap (a ≫ f) W r • externalSection a b F G U V W hU hV x y
  unfold externalSection
  rw [pulledSection_smul, scalarMap_pullback, ← hp, TensorProduct.tmul_smul, map_smul]

/-- The actual external section product is bilinear over the genuine common base. -/
def externalBilinear :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    Γ(F, U) →ₗ[R] Γ(G, V) →ₗ[R] Γ(externalSheaf a b F G, W) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  exact LinearMap.mk₂ R (externalSection a b F G U V W hU hV)
    (externalSection_add_left a b F G U V W hU hV)
    (externalSection_smul_left f a b F G U V W hU hV)
    (externalSection_add_right a b F G U V W hU hV)
    (externalSection_smul_right f g a b hp F G U V W hU hV)

/-- The tensor lift of the genuine balanced external-section product. -/
def externalTensorMap :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    Γ(F, U) ⊗[R] Γ(G, V) →ₗ[R] Γ(externalSheaf a b F G, W) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  exact TensorProduct.lift (externalBilinear f g a b hp F G U V W hU hV)

@[simp] theorem externalTensorMap_tmul (x : Γ(F, U)) (y : Γ(G, V)) :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    externalTensorMap f g a b hp F G U V W hU hV (x ⊗ₜ[R] y) =
      externalSection a b F G U V W hU hV x y := rfl

end External

/-- The actual tensor lift commutes with genuine restriction on the product. -/
theorem externalTensorMap_res (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
    (a : P ⟶ X) (b : P ⟶ Y) (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) {W W' : P.Opens}
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) (h : W' ≤ W) :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W'
    (sectionRestriction (a ≫ f) (externalSheaf a b F G) h).comp
      (externalTensorMap f g a b hp F G U V W hU hV) =
        externalTensorMap f g a b hp F G U V W' (h.trans hU) (h.trans hV) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W'
  apply TensorProduct.ext'
  intro x y
  simpa only [LinearMap.comp_apply, externalTensorMap_tmul, sectionRestriction_apply]
    using externalSection_res a b F G U V hU hV h x y

/-- It also commutes with restricting both original factors to smaller opens. -/
theorem externalTensorMap_source_res (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
    (a : P ⟶ X) (b : P ⟶ Y) (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
    {U U' : X.Opens} {V V' : Y.Opens} (hU : U' ≤ U) (hV : V' ≤ V)
    (W : P.Opens) (hW1 : W ≤ a ⁻¹ᵁ U') (hW2 : W ≤ b ⁻¹ᵁ V') :
    letI := sectionModule f F U
    letI := sectionModule f F U'
    letI := sectionModule g G V
    letI := sectionModule g G V'
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    (externalTensorMap f g a b hp F G U' V' W hW1 hW2).comp
      (TensorProduct.map (sectionRestriction f F hU) (sectionRestriction g G hV)) =
        externalTensorMap f g a b hp F G U V W
          (hW1.trans (a.preimage_mono hU)) (hW2.trans (b.preimage_mono hV)) := by
  letI := sectionModule f F U
  letI := sectionModule f F U'
  letI := sectionModule g G V
  letI := sectionModule g G V'
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  apply TensorProduct.ext'
  intro x y
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, externalTensorMap_tmul,
    sectionRestriction_apply] using externalSection_source_res a b F G hU hV W hW1 hW2 x y

end ArithCoh.Mumford.ExternalTensorBalanced
