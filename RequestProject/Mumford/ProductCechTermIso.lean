module

public import RequestProject.Mumford.ProductCechComparison
public import RequestProject.Mumford.ExternalTensorOpenIso

/-!
# Genuine affine rectangle term isomorphisms

The scalar transport below identifies the original base-action Čech sections
with the identical genuine sections used by the external tensor lift.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Category Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
  ArithCoh.PNSerre ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Mumford.ProductCechTermIso

open ExternalTensorSections ExternalTensorBalanced ProductCechComparison

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}

/-- The identity on genuine sections is linear for the two proved equal base actions. -/
def baseSectionEquiv {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R))
    (H : Z.Modules) (U : Z.Opens) :
    letI := sectionModule f H U
    RSec (baseAction (baseHom f) H) U ≃ₗ[R] Γ(H, U) := by
  letI := sectionModule f H U
  exact
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        change baseSec (baseHom f) U r • (show Γ(H, U) from x) =
          scalarMap f U r • (show Γ(H, U) from x)
        rfl }

@[simp] theorem baseSectionEquiv_apply {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R))
    (H : Z.Modules) (U : Z.Opens) (x : RSec (baseAction (baseHom f) H) U) :
    baseSectionEquiv f H U x = x := rfl

/-- The two tensor lifts use identical genuine pure-section products. -/
theorem baseExternalTensorMap_toBalanced
    (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
    (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
    (baseSectionEquiv (a ≫ f) (externalSheaf a b F G) W).toLinearMap.comp
        (baseExternalTensorMap f g a b hp F G U V W hU hV) =
      (externalTensorMap f g a b hp F G U V W hU hV).comp
        (TensorProduct.map (baseSectionEquiv f F U).toLinearMap
          (baseSectionEquiv g G V).toLinearMap) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  apply TensorProduct.ext'
  intro x y
  rfl

/-- Bijectivity is unchanged by the proved identity scalar transports. -/
theorem baseExternalTensorMap_bijective_of_balanced
    (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
    (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V)
    (hM : letI := sectionModule f F U
      letI := sectionModule g G V
      letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
      Function.Bijective (externalTensorMap f g a b hp F G U V W hU hV)) :
    Function.Bijective (baseExternalTensorMap f g a b hp F G U V W hU hV) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) W
  let eS := TensorProduct.congr (baseSectionEquiv f F U) (baseSectionEquiv g G V)
  let eT := baseSectionEquiv (a ≫ f) (externalSheaf a b F G) W
  have hc (z) : eT (baseExternalTensorMap f g a b hp F G U V W hU hV z) =
      externalTensorMap f g a b hp F G U V W hU hV (eS z) :=
    congrArg (fun k => k z) (baseExternalTensorMap_toBalanced f g a b hp F G U V W hU hV)
  constructor
  · intro x y hxy
    apply eS.injective
    apply hM.injective
    rw [← hc, ← hc, hxy]
  · intro y
    obtain ⟨z, hz⟩ := hM.surjective (eT y)
    refine ⟨eS.symm z, ?_⟩
    apply eT.injective
    rw [hc, LinearEquiv.apply_symm_apply, hz]

/-- A nonempty actual atlas intersection inherits an actual local frame. -/
def intersectionFrame {Z : Scheme.{0}} (H : Z.Modules) (UZ : FiniteAffineCover Z)
    [LinearOrder UZ.ι] (A : LineBundleAtlas H UZ) (I : Finset UZ.ι) (hI : I.Nonempty) :
    ModuleTrivialOn H ((stdSys ⊤ UZ.U).O I) := by
  classical
  exact (A (Classical.choose hI)).mono (stdSys_le ⊤ UZ.U (Classical.choose_spec hI))

section ActualAffineRectangles

variable (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (h : CategoryTheory.IsPullback a b f g) (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι] [X.IsSeparated] [Y.IsSeparated]
  (AF : LineBundleAtlas F UX) (AG : LineBundleAtlas G UY)

/-- The actual affine rectangle coefficient isomorphism, proved from the original
atlas frames and actual fibre-product square. -/
def rectangleCoefficientIso (p q : ℕ)
    (I : {I : Finset UX.ι // I.card = p + 1}) (J : {J : Finset UY.ι // J.card = q + 1}) :
    (atlasCechSystem f F UX).M I.val ⊗[R] (atlasCechSystem g G UY).M J.val ≃ₗ[R]
      RSec (rectangleAction f a b F G) (rectangleOpen a b UX UY I.val J.val) := by
  classical
  have hI : I.val.Nonempty := Finset.card_pos.mp (by rw [I.property]; omega)
  have hJ : J.val.Nonempty := Finset.card_pos.mp (by rw [J.property]; omega)
  have hU : IsAffineOpen (leftOpen UX I.val) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine UX I.val hI
  have hV : IsAffineOpen (rightOpen UY J.val) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine UY J.val hJ
  exact LinearEquiv.ofBijective
    (baseExternalTensorMap f g a b h.w F G (leftOpen UX I.val) (rightOpen UY J.val)
      (rectangleOpen a b UX UY I.val J.val) inf_le_left inf_le_right)
    (baseExternalTensorMap_bijective_of_balanced f g a b h.w F G
      (leftOpen UX I.val) (rightOpen UY J.val)
      (rectangleOpen a b UX UY I.val J.val) inf_le_left inf_le_right
      (ExternalTensorOpenIso.externalTensorMap_bijective f g a b h F G
        (leftOpen UX I.val) (rightOpen UY J.val) hU hV
        (intersectionFrame F UX AF I.val hI) (intersectionFrame G UY AG J.val hJ)
        (ExternalTensorOpenIso.locallyRankOne_of_frames UX.U AF UX.covers)
        (ExternalTensorOpenIso.locallyRankOne_of_frames UY.U AG UY.covers)))

@[simp] theorem rectangleCoefficientIso_apply (p q : ℕ)
    (I : {I : Finset UX.ι // I.card = p + 1}) (J : {J : Finset UY.ι // J.card = q + 1})
    (z : (atlasCechSystem f F UX).M I.val ⊗[R] (atlasCechSystem g G UY).M J.val) :
    rectangleCoefficientIso f g a b h F G UX UY AF AG p q I J z =
      baseExternalTensorMap f g a b h.w F G (leftOpen UX I.val) (rightOpen UY J.val)
        (rectangleOpen a b UX UY I.val J.val) inf_le_left inf_le_right z := rfl

/-- The actual full bidegree isomorphism, constructed from genuine coefficient
inverses and actual finite tensor distribution. -/
def rectangleTensorIso (p q : ℕ) :
    ((fullAtlasCechComplex f F UX).X p) ⊗[R] ((fullAtlasCechComplex g G UY).X q) ≃ₗ[R]
      (((rectangleBicomplex f a b F G UX UY).X p).X q) :=
  (tensorTermCoordinates f g F G UX UY p q).trans
    ((LinearEquiv.piCongrRight fun J => LinearEquiv.piCongrRight fun I =>
      rectangleCoefficientIso f g a b h F G UX UY AF AG p q I J).trans
      (rectangleCoordinates f a b F G UX UY p q).symm)

/-- The constructed inverse belongs to precisely the original external section map. -/
theorem rectangleTensorIso_apply (p q : ℕ)
    (z : ((fullAtlasCechComplex f F UX).X p) ⊗[R] ((fullAtlasCechComplex g G UY).X q)) :
    rectangleTensorIso f g a b h F G UX UY AF AG p q z =
      rectangleTensorMap f g a b h.w F G UX UY p q z := by
  apply (rectangleCoordinates f a b F G UX UY p q).injective
  change rectangleCoordinates f a b F G UX UY p q
      ((rectangleCoordinates f a b F G UX UY p q).symm
        (fun J I => rectangleCoefficientIso f g a b h F G UX UY AF AG p q I J
          (tensorTermCoordinates f g F G UX UY p q z J I))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext J I
  rw [rectangleCoefficientIso_apply]
  exact (rectangleTensorMap_coordinates f g a b h.w F G UX UY p q z I J).symm

include AF AG in
/-- Every actual component of the genuine bicomplex comparison is invertible. -/
theorem rectangleComparison_component_isIso (p q : ℕ) :
    IsIso (((rectangleComparisonBicomplex f g a b h.w F G UX UY).f p).f q) := by
  have he : (rectangleTensorIso f g a b h F G UX UY AF AG p q).toLinearMap =
      rectangleTensorMap f g a b h.w F G UX UY p q := by
    apply LinearMap.ext
    exact rectangleTensorIso_apply f g a b h F G UX UY AF AG p q
  change IsIso (ModuleCat.ofHom (rectangleTensorMap f g a b h.w F G UX UY p q))
  rw [← he]
  exact inferInstanceAs (IsIso (rectangleTensorIso f g a b h F G UX UY AF AG p q).toModuleIso.hom)

include AF AG in
/-- The actual complete double Čech comparison is an isomorphism of bicomplexes. -/
theorem rectangleComparisonBicomplex_isIso :
    IsIso (rectangleComparisonBicomplex f g a b h.w F G UX UY) := by
  letI : ∀ p : ℕ, IsIso ((rectangleComparisonBicomplex f g a b h.w F G UX UY).f p) := fun p => by
    letI : ∀ q : ℕ, IsIso (((rectangleComparisonBicomplex f g a b h.w F G UX UY).f p).f q) :=
      fun q => rectangleComparison_component_isIso f g a b h F G UX UY AF AG p q
    exact HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

include AF AG in
/-- The original full tensor total is isomorphic to the actual geometric double
rectangle total.  Both differentials and all total degrees are unchanged. -/
theorem productCechComparison_isIso :
    IsIso (productCechComparison f g a b h.w F G UX UY) := by
  letI := rectangleComparisonBicomplex_isIso f g a b h F G UX UY AF AG
  change IsIso ((HomologicalComplex₂.totalFunctor (ModuleCat R) (.up ℕ) (.up ℕ) (.up ℕ)).map
    (rectangleComparisonBicomplex f g a b h.w F G UX UY))
  infer_instance

/-- The genuine cochain isomorphism, with its actual inverse. -/
def productCechComparisonIso :
    CechTensorTotal.fullProductTensorTotal f g F G UX UY ≅ rectangleTotal f a b F G UX UY := by
  letI := productCechComparison_isIso f g a b h F G UX UY AF AG
  exact asIso (productCechComparison f g a b h.w F G UX UY)

@[simp] theorem productCechComparisonIso_hom :
    (productCechComparisonIso f g a b h F G UX UY AF AG).hom =
      productCechComparison f g a b h.w F G UX UY := rfl

end ActualAffineRectangles

end ArithCoh.Mumford.ProductCechTermIso
