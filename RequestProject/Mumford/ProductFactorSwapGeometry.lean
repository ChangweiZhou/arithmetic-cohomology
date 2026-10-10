module

public import RequestProject.Mumford.SheafTensorSymmetry
public import RequestProject.Mumford.ProductCechComparison
public import RequestProject.SerreLambda.PullbackUnitCoherence

/-!
# Genuine factor interchange and its external tensor pullback map

The scheme automorphism comes from the actual pullback universal property.
The tensor pullback comparison is constructed from the actual adjunction
units and sheafification, and its section formula retains those units.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.SerreLambda ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.ProductFactorSwapGeometry

open ExternalTensorSections SheafTensorSymmetry

section TensorPullback

variable {P X : Scheme.{0}} (u : P ⟶ X) (M N : X.Modules)

/-- The actual two pullback units give a balanced section tensor in the
genuine pushforward module, with its original source-ring action. -/
def tensorPullbackBilinear (W : X.Opens) :
    Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) →ₗ[Γ(X, W)]
      Γ((Scheme.Modules.pushforward u).obj
        (sheafTensor ((Scheme.Modules.pullback u).obj M)
          ((Scheme.Modules.pullback u).obj N)), W) where
  toFun x :=
    { toFun := fun y => sheafTensorSection ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N) (u ⁻¹ᵁ W)
        (serrePullbackSection u M W x ⊗ₜ[Γ(P, u ⁻¹ᵁ W)] serrePullbackSection u N W y)
      map_add' y y' := by rw [map_add, TensorProduct.tmul_add, map_add]
      map_smul' r y := by
        change sheafTensorSection _ _ (u ⁻¹ᵁ W)
          (serrePullbackSection u M W x ⊗ₜ[Γ(P, u ⁻¹ᵁ W)]
            serrePullbackSection u N W (r • y)) = (u.app W r) • _
        rw [serrePullbackSection_smul, TensorProduct.tmul_smul, map_smul] }
  map_add' x x' := by
    ext y
    change sheafTensorSection _ _ _
      (serrePullbackSection u M W (x + x') ⊗ₜ[Γ(P, u ⁻¹ᵁ W)]
        serrePullbackSection u N W y) = _
    rw [map_add, TensorProduct.add_tmul, map_add]
    rfl
  map_smul' r x := by
    ext y
    change sheafTensorSection _ _ (u ⁻¹ᵁ W)
      (serrePullbackSection u M W (r • x) ⊗ₜ[Γ(P, u ⁻¹ᵁ W)]
        serrePullbackSection u N W y) = (u.app W r) • _
    rw [serrePullbackSection_smul, ← TensorProduct.smul_tmul', map_smul]
    rfl

/-- The genuine tensor-unit map on module presheaves. -/
def tensorPullbackPresheafUnit :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val ⟶
      ((Scheme.Modules.pushforward u).obj
        (sheafTensor ((Scheme.Modules.pullback u).obj M)
          ((Scheme.Modules.pullback u).obj N))).val where
  app W := by
    change ModuleCat.of Γ(X, W.unop) (Γ(M, W.unop) ⊗[Γ(X, W.unop)] Γ(N, W.unop)) ⟶
      ModuleCat.of Γ(X, W.unop) Γ((Scheme.Modules.pushforward u).obj
        (sheafTensor ((Scheme.Modules.pullback u).obj M)
          ((Scheme.Modules.pullback u).obj N)), W.unop)
    exact ModuleCat.ofHom (TensorProduct.lift (tensorPullbackBilinear u M N W.unop))
  naturality {W W'} k := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change sheafTensorSection _ _ (u ⁻¹ᵁ W'.unop)
      (serrePullbackSection u M W'.unop (M.presheaf.map k x) ⊗ₜ[Γ(P, u ⁻¹ᵁ W'.unop)]
        serrePullbackSection u N W'.unop (N.presheaf.map k y)) =
      (sheafTensor ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N)).presheaf.map
          (homOfLE (u.preimage_mono k.unop.le)).op
          (sheafTensorSection _ _ (u ⁻¹ᵁ W.unop)
            (serrePullbackSection u M W.unop x ⊗ₜ[Γ(P, u ⁻¹ᵁ W.unop)]
              serrePullbackSection u N W.unop y))
    rw [show k = (homOfLE k.unop.le).op from Subsingleton.elim _ _]
    rw [serrePullbackSection_res, serrePullbackSection_res, sheafTensorSection_res]

/-- Sheafification produces the actual tensor-unit sheaf morphism. -/
def tensorPullbackUnit : sheafTensor M N ⟶
    (Scheme.Modules.pushforward u).obj
      (sheafTensor ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj N)) :=
  (sheafTensorHomEquiv M N _).symm (tensorPullbackPresheafUnit u M N)

theorem tensorPullbackUnit_section (W : X.Opens) (x : Γ(M, W)) (y : Γ(N, W)) :
    (tensorPullbackUnit u M N).app W (sheafTensorSection M N W (x ⊗ₜ[Γ(X, W)] y)) =
      sheafTensorSection ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N) (u ⁻¹ᵁ W)
        (serrePullbackSection u M W x ⊗ₜ[Γ(P, u ⁻¹ᵁ W)] serrePullbackSection u N W y) := by
  rw [sheafTensorSection_post]
  unfold tensorPullbackUnit
  rw [Equiv.apply_symm_apply]
  rfl

/-- The actual comparison from pullback of a tensor sheaf to the tensor of
the genuine pullbacks, obtained by the pullback adjunction. -/
def pullbackTensorComparison : (Scheme.Modules.pullback u).obj (sheafTensor M N) ⟶
    sheafTensor ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv _ _).symm
    (tensorPullbackUnit u M N)

/-- The comparison has exactly the original adjunction-unit normalization. -/
theorem pullbackTensorComparison_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction u).unit.app (sheafTensor M N) ≫
      (Scheme.Modules.pushforward u).map (pullbackTensorComparison u M N) =
      tensorPullbackUnit u M N :=
  ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv _ _).apply_symm_apply _

theorem pullbackTensorComparison_section (W : X.Opens) (x : Γ(M, W)) (y : Γ(N, W)) :
    (pullbackTensorComparison u M N).app (u ⁻¹ᵁ W)
      (serrePullbackSection u (sheafTensor M N) W (sheafTensorSection M N W (x ⊗ₜ[Γ(X, W)] y))) =
      sheafTensorSection ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N) (u ⁻¹ᵁ W)
        (serrePullbackSection u M W x ⊗ₜ[Γ(P, u ⁻¹ᵁ W)] serrePullbackSection u N W y) := by
  have he := congrArg (fun k => k.app W (sheafTensorSection M N W (x ⊗ₜ[Γ(X, W)] y)))
    (pullbackTensorComparison_unit u M N)
  exact he.trans (tensorPullbackUnit_section u M N W x y)

end TensorPullback

section UnitComposition

variable {P X Y : Scheme.{0}} (u : P ⟶ X) (v : X ⟶ Y) (F : Y.Modules)

/-- The actual composition comparison sends the composite original units
to the unit of the genuine composite scheme morphism. -/
theorem serrePullbackSection_comp (U : Y.Opens) (x : Γ(F, U)) :
    ((Scheme.Modules.pullbackComp u v).hom.app F).app ((u ≫ v) ⁻¹ᵁ U)
      (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) (v ⁻¹ᵁ U)
        (serrePullbackSection v F U x)) = serrePullbackSection (u ≫ v) F U x := by
  exact congrArg (fun k => k.app U x) (pullbackUnit_comp_hom u v F)

theorem pullbackCongr_section {u v : P ⟶ X} (e : u = v) (F : X.Modules)
    (U : X.Opens) (x : Γ(F, U)) :
    ((Scheme.Modules.pullbackCongr e).hom.app F).app (u ⁻¹ᵁ U)
      (serrePullbackSection u F U x) =
      ((Scheme.Modules.pullback v).obj F).presheaf.map
        (eqToHom (show u ⁻¹ᵁ U = v ⁻¹ᵁ U by rw [e])).op
        (serrePullbackSection v F U x) := by
  subst v
  change serrePullbackSection u F U x =
    ((Scheme.Modules.pullback u).obj F).presheaf.map (𝟙 (op (u ⁻¹ᵁ U)))
      (serrePullbackSection u F U x)
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Genuine pullback composition and equality transport, bundled before
specializing the scheme automorphism. -/
def pullbackCompCongrIso (w : P ⟶ Y) (e : u ≫ v = w) :
    (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback v).obj F) ≅
      (Scheme.Modules.pullback w).obj F :=
  (Scheme.Modules.pullbackComp u v).app F ≪≫ (Scheme.Modules.pullbackCongr e).app F

theorem pullbackCompCongrIso_section (w : P ⟶ Y) (e : u ≫ v = w)
    (U : Y.Opens) (x : Γ(F, U)) :
    (pullbackCompCongrIso u v F w e).hom.app (u ⁻¹ᵁ (v ⁻¹ᵁ U))
      (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) (v ⁻¹ᵁ U)
        (serrePullbackSection v F U x)) =
      ((Scheme.Modules.pullback w).obj F).presheaf.map
        (eqToHom (show u ⁻¹ᵁ (v ⁻¹ᵁ U) = w ⁻¹ᵁ U by
          change (u ≫ v) ⁻¹ᵁ U = w ⁻¹ᵁ U
          rw [e])).op (serrePullbackSection w F U x) := by
  change ((Scheme.Modules.pullbackCongr e).hom.app F).app ((u ≫ v) ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackComp u v).hom.app F).app ((u ≫ v) ⁻¹ᵁ U)
      (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) (v ⁻¹ᵁ U)
        (serrePullbackSection v F U x))) = _
  rw [serrePullbackSection_comp]
  exact pullbackCongr_section e F U x

/-- Composition normalization also retains the original restriction to an
arbitrary genuine common open. -/
theorem pullbackCompCongrIso_pulled (w : P ⟶ Y) (e : u ≫ v = w)
    (U : Y.Opens) (W : X.Opens) (hW : W ≤ v ⁻¹ᵁ U) (x : Γ(F, U)) :
    (pullbackCompCongrIso u v F w e).hom.app (u ⁻¹ᵁ W)
      (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) W
        (pulledSection v F U W hW x)) =
      pulledSection w F U (u ⁻¹ᵁ W)
        (by rw [← e, Scheme.Hom.comp_preimage]; exact u.preimage_mono hW) x := by
  change (pullbackCompCongrIso u v F w e).hom.app (u ⁻¹ᵁ W)
    (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) W
      (((Scheme.Modules.pullback v).obj F).presheaf.map (homOfLE hW).op
        (serrePullbackSection v F U x))) =
    ((Scheme.Modules.pullback w).obj F).presheaf.map
      (homOfLE (show u ⁻¹ᵁ W ≤ w ⁻¹ᵁ U from by
        rw [← e, Scheme.Hom.comp_preimage]; exact u.preimage_mono hW)).op
      (serrePullbackSection w F U x)
  rw [serrePullbackSection_res]
  have hn := PresheafOfModules.naturality_apply (pullbackCompCongrIso u v F w e).hom.val
    (homOfLE (u.preimage_mono hW)).op
    (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) (v ⁻¹ᵁ U)
      (serrePullbackSection v F U x))
  change (pullbackCompCongrIso u v F w e).hom.app (u ⁻¹ᵁ W)
    (((Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback v).obj F)).presheaf.map
      (homOfLE (u.preimage_mono hW)).op
      (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) (v ⁻¹ᵁ U)
        (serrePullbackSection v F U x))) =
    ((Scheme.Modules.pullback w).obj F).presheaf.map (homOfLE (u.preimage_mono hW)).op
      ((pullbackCompCongrIso u v F w e).hom.app (u ⁻¹ᵁ (v ⁻¹ᵁ U))
        (serrePullbackSection u ((Scheme.Modules.pullback v).obj F) (v ⁻¹ᵁ U)
          (serrePullbackSection v F U x))) at hn
  rw [hn]
  rw [pullbackCompCongrIso_section]
  change (((Scheme.Modules.pullback w).obj F).presheaf.map
      (eqToHom (show u ⁻¹ᵁ (v ⁻¹ᵁ U) = w ⁻¹ᵁ U by
        change (u ≫ v) ⁻¹ᵁ U = w ⁻¹ᵁ U; rw [e])).op ≫
    ((Scheme.Modules.pullback w).obj F).presheaf.map (homOfLE (u.preimage_mono hW)).op)
      (serrePullbackSection w F U x) =
    ((Scheme.Modules.pullback w).obj F).presheaf.map
      (homOfLE (show u ⁻¹ᵁ W ≤ w ⁻¹ᵁ U from by
        rw [← e, Scheme.Hom.comp_preimage]; exact u.preimage_mono hW)).op
      (serrePullbackSection w F U x)
  rw [← CategoryTheory.Functor.map_comp]
  rfl

end UnitComposition

section FactorSwap

variable {P X S : Scheme.{0}} (f : X ⟶ S) (a b : P ⟶ X) (h : IsPullback a b f f)

/-- Genuine scheme factor interchange, produced by the actual pullback limit. -/
def factorSwap : P ⟶ P := h.lift b a h.w.symm

@[reassoc (attr := simp)] theorem factorSwap_a : factorSwap f a b h ≫ a = b := h.lift_fst _ _ _
@[reassoc (attr := simp)] theorem factorSwap_b : factorSwap f a b h ≫ b = a := h.lift_snd _ _ _

@[reassoc (attr := simp)] theorem factorSwap_squared :
    factorSwap f a b h ≫ factorSwap f a b h = 𝟙 P := by
  apply h.hom_ext <;> simp

/-- The actual interchange is its own inverse as a scheme isomorphism. -/
def factorSwapIso : P ≅ P where
  hom := factorSwap f a b h
  inv := factorSwap f a b h
  hom_inv_id := factorSwap_squared f a b h
  inv_hom_id := factorSwap_squared f a b h

instance factorSwap_isIso : IsIso (factorSwap f a b h) := (factorSwapIso f a b h).isIso_hom

theorem factorSwap_base : factorSwap f a b h ≫ a ≫ f = a ≫ f := by
  rw [factorSwap_a_assoc, h.w.symm]

@[simp] theorem factorSwap_preimage_left (U : X.Opens) :
    factorSwap f a b h ⁻¹ᵁ (a ⁻¹ᵁ U) = b ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, factorSwap_a]

@[simp] theorem factorSwap_preimage_right (U : X.Opens) :
    factorSwap f a b h ⁻¹ᵁ (b ⁻¹ᵁ U) = a ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, factorSwap_b]

theorem factorSwap_preimage_rectangle (U V : X.Opens) :
    factorSwap f a b h ⁻¹ᵁ (a ⁻¹ᵁ U ⊓ b ⁻¹ᵁ V) = a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ U := by
  rw [Scheme.Hom.preimage_inf, factorSwap_preimage_left, factorSwap_preimage_right, inf_comm]

theorem factorSwap_preimage_squared (W : P.Opens) :
    factorSwap f a b h ⁻¹ᵁ (factorSwap f a b h ⁻¹ᵁ W) = W := by
  rw [← Scheme.Hom.comp_preimage, factorSwap_squared, Scheme.Hom.id_preimage]

/-- Genuine pushforward along the involution twice is the identity functor
on each original module sheaf. -/
def factorSwapPushforwardSquaredIso (H : P.Modules) :
    (Scheme.Modules.pushforward (factorSwap f a b h)).obj
      ((Scheme.Modules.pushforward (factorSwap f a b h)).obj H) ≅ H :=
  (Scheme.Modules.pushforwardComp (factorSwap f a b h) (factorSwap f a b h)).app H ≪≫
    (Scheme.Modules.pushforwardCongr (factorSwap_squared f a b h)).app H ≪≫
    (Scheme.Modules.pushforwardId P).app H

theorem factorSwap_unit_isIso (H : P.Modules) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (factorSwap f a b h)).unit.app H) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (factorSwap f a b h)).isIso_unit_app_of_iso
    (factorSwapPushforwardSquaredIso f a b h H).symm

/-- Section pullback by the actual scheme automorphism is bijective before
any tensor-line or finite-model comparison is used. -/
theorem factorSwap_section_bijective (H : P.Modules) (W : P.Opens) :
    Function.Bijective (serrePullbackSection (factorSwap f a b h) H W) := by
  letI := factorSwap_unit_isIso f a b h H
  exact ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackPushforwardAdjunction (factorSwap f a b h)).unit.app H).app W)

/-- Composition of the actual pullback functors identifies the first factor
pulled back by interchange with the original second factor. -/
def factorLeftPullbackIso (F : X.Modules) :
    (Scheme.Modules.pullback (factorSwap f a b h)).obj ((Scheme.Modules.pullback a).obj F) ≅
      (Scheme.Modules.pullback b).obj F :=
  pullbackCompCongrIso (factorSwap f a b h) a F b (factorSwap_a f a b h)

def factorRightPullbackIso (G : X.Modules) :
    (Scheme.Modules.pullback (factorSwap f a b h)).obj ((Scheme.Modules.pullback b).obj G) ≅
      (Scheme.Modules.pullback a).obj G :=
  pullbackCompCongrIso (factorSwap f a b h) b G a (factorSwap_b f a b h)

theorem factorLeftPullbackIso_section (F : X.Modules) (U : X.Opens) (x : Γ(F, U)) :
    (factorLeftPullbackIso f a b h F).hom.app (factorSwap f a b h ⁻¹ᵁ (a ⁻¹ᵁ U))
      (serrePullbackSection (factorSwap f a b h) ((Scheme.Modules.pullback a).obj F)
        (a ⁻¹ᵁ U) (serrePullbackSection a F U x)) =
      ((Scheme.Modules.pullback b).obj F).presheaf.map
        (eqToHom (factorSwap_preimage_left f a b h U)).op (serrePullbackSection b F U x) := by
  exact pullbackCompCongrIso_section (factorSwap f a b h) a F b (factorSwap_a f a b h) U x

theorem factorRightPullbackIso_section (G : X.Modules) (U : X.Opens) (y : Γ(G, U)) :
    (factorRightPullbackIso f a b h G).hom.app (factorSwap f a b h ⁻¹ᵁ (b ⁻¹ᵁ U))
      (serrePullbackSection (factorSwap f a b h) ((Scheme.Modules.pullback b).obj G)
        (b ⁻¹ᵁ U) (serrePullbackSection b G U y)) =
      ((Scheme.Modules.pullback a).obj G).presheaf.map
        (eqToHom (factorSwap_preimage_right f a b h U)).op (serrePullbackSection a G U y) := by
  exact pullbackCompCongrIso_section (factorSwap f a b h) b G a (factorSwap_b f a b h) U y

/-- Genuine external tensor pullback followed by factor-composition isos
and actual sheaf commutation. Its construction starts from the scheme swap. -/
def externalFactorSwapPullback (F G : X.Modules) :
    (Scheme.Modules.pullback (factorSwap f a b h)).obj (externalSheaf a b F G) ⟶
      externalSheaf a b G F :=
  pullbackTensorComparison (factorSwap f a b h) ((Scheme.Modules.pullback a).obj F)
      ((Scheme.Modules.pullback b).obj G) ≫
    sheafTensorMap (factorLeftPullbackIso f a b h F).hom (factorRightPullbackIso f a b h G).hom ≫
    (sheafTensorCommIso ((Scheme.Modules.pullback b).obj F)
      ((Scheme.Modules.pullback a).obj G)).hom

/-- Actual section pullback by the scheme automorphism, then its genuine
external tensor linearization. -/
def externalFactorSwapSection (F G : X.Modules) (W : P.Opens) :
    Γ(externalSheaf a b F G, W) →+ Γ(externalSheaf a b G F, factorSwap f a b h ⁻¹ᵁ W) :=
  ((externalFactorSwapPullback f a b h F G).app (factorSwap f a b h ⁻¹ᵁ W)).hom.comp
    (serrePullbackSection (factorSwap f a b h) (externalSheaf a b F G) W)

theorem externalFactorSwapSection_pure (F G : X.Modules) (W : P.Opens)
    (x : Γ((Scheme.Modules.pullback a).obj F, W))
    (y : Γ((Scheme.Modules.pullback b).obj G, W)) :
    externalFactorSwapSection f a b h F G W (sheafTensorSection _ _ W (x ⊗ₜ[Γ(P, W)] y)) =
      sheafTensorSection _ _ (factorSwap f a b h ⁻¹ᵁ W)
        ((factorRightPullbackIso f a b h G).hom.app _
            (serrePullbackSection (factorSwap f a b h) ((Scheme.Modules.pullback b).obj G) W y) ⊗ₜ
          (factorLeftPullbackIso f a b h F).hom.app _
            (serrePullbackSection (factorSwap f a b h) ((Scheme.Modules.pullback a).obj F) W x)) := by
  change (sheafTensorCommIso _ _).hom.app _
    ((sheafTensorMap _ _).app _
      ((pullbackTensorComparison _ _ _).app _
        (serrePullbackSection _ _ W (sheafTensorSection _ _ W (x ⊗ₜ[Γ(P, W)] y))))) = _
  rw [pullbackTensorComparison_section, sheafTensorSection_map, sheafTensorCommIso_section]

/-- The genuine scheme involution exchanges the two original external
sections, including both actual common-open restrictions. -/
theorem externalFactorSwapSection_external (F G : X.Modules)
    (U V : X.Opens) (W : P.Opens) (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V)
    (x : Γ(F, U)) (y : Γ(G, V)) :
    externalFactorSwapSection f a b h F G W
      (externalSection a b F G U V W hU hV x y) =
      externalSection a b G F V U (factorSwap f a b h ⁻¹ᵁ W)
        (((factorSwap f a b h).preimage_mono hV).trans
          (factorSwap_preimage_right f a b h V).le)
        (((factorSwap f a b h).preimage_mono hU).trans
          (factorSwap_preimage_left f a b h U).le) y x := by
  unfold externalSection
  rw [externalFactorSwapSection_pure]
  rw [show (factorRightPullbackIso f a b h G).hom.app _
      (serrePullbackSection (factorSwap f a b h) ((Scheme.Modules.pullback b).obj G) W
        (pulledSection b G V W hV y)) =
      pulledSection a G V (factorSwap f a b h ⁻¹ᵁ W)
        (((factorSwap f a b h).preimage_mono hV).trans
          (factorSwap_preimage_right f a b h V).le) y from
    pullbackCompCongrIso_pulled (factorSwap f a b h) b G a (factorSwap_b f a b h) V W hV y]
  rw [show (factorLeftPullbackIso f a b h F).hom.app _
      (serrePullbackSection (factorSwap f a b h) ((Scheme.Modules.pullback a).obj F) W
        (pulledSection a F U W hU x)) =
      pulledSection b F U (factorSwap f a b h ⁻¹ᵁ W)
        (((factorSwap f a b h).preimage_mono hU).trans
          (factorSwap_preimage_left f a b h U).le) x from
    pullbackCompCongrIso_pulled (factorSwap f a b h) a F b (factorSwap_a f a b h) U W hU x]

/-- This action uses the actual scheme map on structure-sheaf scalars. -/
theorem externalFactorSwapSection_smul (F G : X.Modules) (W : P.Opens)
    (r : Γ(P, W)) (z : Γ(externalSheaf a b F G, W)) :
    externalFactorSwapSection f a b h F G W (r • z) =
      (factorSwap f a b h).app W r • externalFactorSwapSection f a b h F G W z := by
  change (externalFactorSwapPullback f a b h F G).app _
    (serrePullbackSection _ _ W (r • z)) = _
  rw [serrePullbackSection_smul, Scheme.Modules.Hom.app_smul]
  rfl

theorem externalFactorSwapSection_res (F G : X.Modules) {W W' : P.Opens}
    (e : W' ≤ W) (z : Γ(externalSheaf a b F G, W)) :
    (externalSheaf a b G F).presheaf.map
      (homOfLE ((factorSwap f a b h).preimage_mono e)).op
      (externalFactorSwapSection f a b h F G W z) =
    externalFactorSwapSection f a b h F G W'
      ((externalSheaf a b F G).presheaf.map (homOfLE e).op z) := by
  change (externalSheaf a b G F).presheaf.map _
    ((externalFactorSwapPullback f a b h F G).app _ (serrePullbackSection _ _ W z)) =
      (externalFactorSwapPullback f a b h F G).app _
        (serrePullbackSection _ _ W' ((externalSheaf a b F G).presheaf.map _ z))
  rw [serrePullbackSection_res]
  exact (PresheafOfModules.naturality_apply (externalFactorSwapPullback f a b h F G).val
    (homOfLE ((factorSwap f a b h).preimage_mono e)).op _).symm

end FactorSwap

end ArithCoh.Mumford.ProductFactorSwapGeometry
