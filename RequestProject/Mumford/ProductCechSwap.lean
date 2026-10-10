module

public import RequestProject.Mumford.SheafTensorSymmetry
public import RequestProject.Mumford.ProductCechComparison
public import RequestProject.Mumford.CurveTensorKoszulSwap

/-! Actual rectangle-axis interchange from tensor-sheaf commutation, with the genuine Koszul total flip. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Finset
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
  ArithCoh.PNSerre ArithCoh.SerreLambda ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.ProductCechSwap
open ProductCechComparison ExternalTensorSections SheafTensorSymmetry CurveTensorKoszulSwap

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι]

/-- Tensor-sheaf commutation is linear over the genuine common base. -/
def commonSectionSwap (W : P.Opens) :
    RSec (rectangleAction f a b F G) W →ₗ[R] RSec (rectangleAction g b a G F) W where
  toFun := (sheafTensorCommIso ((Scheme.Modules.pullback a).obj F)
    ((Scheme.Modules.pullback b).obj G)).hom.app W
  map_add' := map_add _
  map_smul' r z := by
    change (sheafTensorCommIso _ _).hom.app W
        (baseSec (baseHom (a ≫ f)) W r • (show Γ(externalSheaf a b F G, W) from z)) =
      baseSec (baseHom (b ≫ g)) W r • (sheafTensorCommIso _ _).hom.app W z
    rw [hp]
    exact ((sheafTensorCommIso _ _).hom.val.app (op W)).hom.map_smul _ _

theorem commonSectionSwap_res {W W' : P.Opens} (h : W' ≤ W)
    (z : RSec (rectangleAction f a b F G) W) :
    commonSectionSwap f g a b hp F G W' (rres (rectangleAction f a b F G) h z) =
      rres (rectangleAction g b a G F) h (commonSectionSwap f g a b hp F G W z) := by
  exact sheafTensorCommIso_res _ _ h z

theorem commonSectionSwap_squared (W : P.Opens)
    (z : RSec (rectangleAction f a b F G) W) :
    commonSectionSwap g f b a hp.symm G F W (commonSectionSwap f g a b hp F G W z) = z := by
  exact congrArg (fun k => k.app W z)
    (sheafTensorCommIso_squared ((Scheme.Modules.pullback a).obj F)
      ((Scheme.Modules.pullback b).obj G))

/-- The exchanged rectangle is the same actual open, with its factors reversed. -/
def rectangleSwapInclusion (I : Finset UX.ι) (J : Finset UY.ι) :
    rectangleOpen b a UY UX J I ≤ rectangleOpen a b UX UY I J :=
  le_inf inf_le_right inf_le_left

/-- The actual section symmetry followed by the genuine equal-open restriction. -/
def rectangleCoefficientSwap (I : Finset UX.ι) (J : Finset UY.ι) :
    RSec (rectangleAction f a b F G) (rectangleOpen a b UX UY I J) →ₗ[R]
      RSec (rectangleAction g b a G F) (rectangleOpen b a UY UX J I) :=
  (rres (rectangleAction g b a G F) (rectangleSwapInclusion a b UX UY I J)).comp
    (commonSectionSwap f g a b hp F G (rectangleOpen a b UX UY I J))

/-- The section symmetry commutes with both genuine rectangle restrictions. -/
theorem rectangleCoefficientSwap_res
    {I I' : Finset UX.ι} {J J' : Finset UY.ι} (hI : I ⊆ I') (hJ : J ⊆ J')
    (z : RSec (rectangleAction f a b F G) (rectangleOpen a b UX UY I J)) :
    rectangleCoefficientSwap f g a b hp F G UX UY I' J'
      (rres (rectangleAction f a b F G)
        (inf_le_inf (a.preimage_mono ((stdSys ⊤ UX.U).anti hI))
          (b.preimage_mono ((stdSys ⊤ UY.U).anti hJ))) z) =
    rres (rectangleAction g b a G F)
      (inf_le_inf (b.preimage_mono ((stdSys ⊤ UY.U).anti hJ))
        (a.preimage_mono ((stdSys ⊤ UX.U).anti hI)))
      (rectangleCoefficientSwap f g a b hp F G UX UY I J z) := by
  unfold rectangleCoefficientSwap
  simp only [LinearMap.comp_apply]
  refine (congrArg
    (rres (rectangleAction g b a G F) (rectangleSwapInclusion a b UX UY I' J'))
    (commonSectionSwap_res f g a b hp F G
      (W := rectangleOpen a b UX UY I J) (W' := rectangleOpen a b UX UY I' J')
      (inf_le_inf (a.preimage_mono ((stdSys ⊤ UX.U).anti hI))
        (b.preimage_mono ((stdSys ⊤ UY.U).anti hJ))) z)).trans ?_
  change sres (modAb (externalSheaf b a G F)) _
      (sres (modAb (externalSheaf b a G F)) _ _) =
    sres (modAb (externalSheaf b a G F)) _
      (sres (modAb (externalSheaf b a G F)) _ _)
  rw [sres_sres, sres_sres]

theorem rectangleCoefficientSwap_squared (I : Finset UX.ι) (J : Finset UY.ι)
    (z : RSec (rectangleAction f a b F G) (rectangleOpen a b UX UY I J)) :
    rectangleCoefficientSwap g f b a hp.symm G F UY UX J I
      (rectangleCoefficientSwap f g a b hp F G UX UY I J z) = z := by
  unfold rectangleCoefficientSwap
  simp only [LinearMap.comp_apply]
  rw [commonSectionSwap_res, commonSectionSwap_squared]
  change sres (modAb (externalSheaf a b F G)) _
      (sres (modAb (externalSheaf a b F G)) _ z) = z
  rw [sres_sres]
  exact sres_refl _ _ _

/-- The original pullback-unit external products are exchanged without an assumed product isomorphism. -/
theorem rectangleCoefficientSwap_external (I : Finset UX.ι) (J : Finset UY.ι)
    (x : Γ(F, leftOpen UX I)) (y : Γ(G, rightOpen UY J)) :
    rectangleCoefficientSwap f g a b hp F G UX UY I J
      (externalSection a b F G (leftOpen UX I) (rightOpen UY J)
        (rectangleOpen a b UX UY I J) inf_le_left inf_le_right x y) =
    externalSection b a G F (leftOpen UY J) (rightOpen UX I)
      (rectangleOpen b a UY UX J I) inf_le_left inf_le_right y x := by
  change (externalSheaf b a G F).presheaf.map
      (homOfLE (rectangleSwapInclusion a b UX UY I J)).op
      ((sheafTensorCommIso _ _).hom.app _ _) = _
  rw [externalSection_comm, externalSection_res]

/-- Actual axis exchange on all concentrated rectangle cochains, including zero off-degree entries. -/
def rectangleSwapCochains (p q : ℕ)
    (z : (((rectangleBicomplex f a b F G UX UY).X p).X q)) :
    (((rectangleBicomplex g b a G F UY UX).X q).X p) := by
  refine ⟨fun I => ⟨fun J =>
    rectangleCoefficientSwap f g a b hp F G UX UY I J ((z.val J).val I), ?_⟩, ?_⟩
  · intro J hJ
    change rectangleCoefficientSwap f g a b hp F G UX UY I J ((z.val J).val I) = 0
    rw [z.property J hJ]
    change rectangleCoefficientSwap f g a b hp F G UX UY I J 0 = 0
    exact map_zero _
  · intro I hI
    apply Subtype.ext
    funext J
    change rectangleCoefficientSwap f g a b hp F G UX UY I J ((z.val J).val I) = 0
    rw [(z.val J).property I hI]
    exact map_zero _

/-- The axis exchange is a genuine linear map on original bicomplex terms. -/
def rectangleSwapLinear (p q : ℕ) :
    (((rectangleBicomplex f a b F G UX UY).X p).X q) →ₗ[R]
      (((rectangleBicomplex g b a G F UY UX).X q).X p) where
  toFun := rectangleSwapCochains f g a b hp F G UX UY p q
  map_add' z z' := by
    apply Subtype.ext
    funext I
    apply Subtype.ext
    funext J
    exact map_add (rectangleCoefficientSwap f g a b hp F G UX UY I J) _ _
  map_smul' r z := by
    apply Subtype.ext
    funext I
    apply Subtype.ext
    funext J
    exact map_smul (rectangleCoefficientSwap f g a b hp F G UX UY I J) _ _

@[simp] theorem rectangleSwapLinear_apply (p q : ℕ)
    (z : (((rectangleBicomplex f a b F G UX UY).X p).X q))
    (I : Finset UX.ι) (J : Finset UY.ι) :
    ((rectangleSwapLinear f g a b hp F G UX UY p q z).val I).val J =
      rectangleCoefficientSwap f g a b hp F G UX UY I J ((z.val J).val I) := rfl

theorem rectangleSwapLinear_squared (p q : ℕ)
    (z : (((rectangleBicomplex f a b F G UX UY).X p).X q)) :
    rectangleSwapLinear g f b a hp.symm G F UY UX q p
      (rectangleSwapLinear f g a b hp F G UX UY p q z) = z := by
  apply Subtype.ext
  funext J
  apply Subtype.ext
  funext I
  exact rectangleCoefficientSwap_squared f g a b hp F G UX UY I J _

/-- Every actual axis exchange is invertible by reversing the same genuine section maps. -/
def rectangleSwapComponentIso (p q : ℕ) :
    (((rectangleBicomplex f a b F G UX UY).X p).X q) ≅
      (((rectangleBicomplex g b a G F UY UX).X q).X p) :=
  (LinearEquiv.ofLinear (rectangleSwapLinear f g a b hp F G UX UY p q)
    (rectangleSwapLinear g f b a hp.symm G F UY UX q p)
    (by ext z; exact rectangleSwapLinear_squared g f b a hp.symm G F UY UX q p z)
    (by ext z; exact rectangleSwapLinear_squared f g a b hp F G UX UY p q z)).toModuleIso

/-- Axis interchange exchanges the actual horizontal differential with the vertical one. -/
theorem rectangleSwap_horizontal (p q : ℕ) :
    (((rectangleBicomplex g b a G F UY UX).X q).d p (p + 1)).hom.comp
        (rectangleSwapLinear f g a b hp F G UX UY p q) =
      (rectangleSwapLinear f g a b hp F G UX UY (p + 1) q).comp
        (((rectangleBicomplex f a b F G UX UY).d p (p + 1)).f q).hom := by
  rw [rectangleBicomplex_vdiff, rectangleBicomplex_hdiff]
  ext z
  apply Subtype.ext
  funext I
  apply Subtype.ext
  funext J
  change horizontalEvaluation g b a G F UY UX q I J
      ((verticalSystem g b a G F UY UX q).d
        (rectangleSwapCochains f g a b hp F G UX UY p q z).val I) =
    rectangleCoefficientSwap f g a b hp F G UX UY I J
      ((horizontalSystem f a b F G UX UY J).d (z.val J).val I)
  rw [System.d_apply, System.d_apply]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  change sgn i (I.erase i) •
      rres (rectangleAction g b a G F)
        (inf_le_inf le_rfl (a.preimage_mono ((stdSys ⊤ UX.U).anti (erase_subset i I))))
        (rectangleCoefficientSwap f g a b hp F G UX UY (I.erase i) J
          ((z.val J).val (I.erase i))) = _
  congr 1
  exact (rectangleCoefficientSwap_res f g a b hp F G UX UY
    (erase_subset i I) (Subset.refl J) ((z.val J).val (I.erase i))).symm

/-- Axis interchange exchanges the actual vertical differential with the horizontal one. -/
theorem rectangleSwap_vertical (p q : ℕ) :
    (((rectangleBicomplex g b a G F UY UX).d q (q + 1)).f p).hom.comp
        (rectangleSwapLinear f g a b hp F G UX UY p q) =
      (rectangleSwapLinear f g a b hp F G UX UY p (q + 1)).comp
        (((rectangleBicomplex f a b F G UX UY).X p).d q (q + 1)).hom := by
  rw [rectangleBicomplex_hdiff, rectangleBicomplex_vdiff]
  ext z
  apply Subtype.ext
  funext I
  apply Subtype.ext
  funext J
  change (horizontalSystem g b a G F UY UX I).d
      ((rectangleSwapCochains f g a b hp F G UX UY p q z).val I).val J =
    rectangleCoefficientSwap f g a b hp F G UX UY I J
      (horizontalEvaluation f a b F G UX UY p J I
        ((verticalSystem f a b F G UX UY p).d z.val J))
  rw [System.d_apply, System.d_apply]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j hj
  change sgn j (J.erase j) •
      rres (rectangleAction g b a G F)
        (inf_le_inf (b.preimage_mono ((stdSys ⊤ UY.U).anti (erase_subset j J))) le_rfl)
        (rectangleCoefficientSwap f g a b hp F G UX UY I (J.erase j)
          ((z.val (J.erase j)).val I)) = _
  congr 1
  exact (rectangleCoefficientSwap_res f g a b hp F G UX UY
    (Subset.refl I) (erase_subset j J) ((z.val (J.erase j)).val I)).symm

/-- The geometric bicomplex interchange starts from actual tensor-sheaf sections. -/
def rectangleSwapBicomplex :
    rectangleBicomplex f a b F G UX UY ⟶ (rectangleBicomplex g b a G F UY UX).flip :=
  HomologicalComplex₂.homMk
    (fun pq => ModuleCat.ofHom (rectangleSwapLinear f g a b hp F G UX UY pq.1 pq.2))
    (fun p p' q h => by
      change p + 1 = p' at h
      subst p'
      apply ModuleCat.hom_ext
      exact rectangleSwap_horizontal f g a b hp F G UX UY p q)
    (fun p q q' h => by
      change q + 1 = q' at h
      subst q'
      apply ModuleCat.hom_ext
      exact rectangleSwap_vertical f g a b hp F G UX UY p q)

instance rectangleSwapBicomplex_isIso :
    IsIso (rectangleSwapBicomplex f g a b hp F G UX UY) := by
  have : ∀ p : ℕ, IsIso ((rectangleSwapBicomplex f g a b hp F G UX UY).f p) := by
    intro p
    have : ∀ q : ℕ, IsIso (((rectangleSwapBicomplex f g a b hp F G UX UY).f p).f q) := by
      intro q
      exact (rectangleSwapComponentIso f g a b hp F G UX UY p q).isIso_hom
    exact HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Actual tensor-sheaf interchange followed by the mathematically signed total flip. -/
def rectangleSwapIso :
    rectangleTotal f a b F G UX UY ≅ rectangleTotal g b a G F UY UX :=
  HomologicalComplex₂.total.mapIso (asIso (rectangleSwapBicomplex f g a b hp F G UX UY))
    (.up ℕ) ≪≫ (rectangleBicomplex g b a G F UY UX).totalFlipIso (.up ℕ)

/-- The geometric swap exchanges each original external tensor component. -/
@[reassoc] theorem rectangleTensorMap_swap (p q : ℕ) :
    ModuleCat.ofHom (rectangleTensorMap f g a b hp F G UX UY p q) ≫
        ModuleCat.ofHom (rectangleSwapLinear f g a b hp F G UX UY p q) =
      (β_ ((fullAtlasCechComplex f F UX).X p) ((fullAtlasCechComplex g G UY).X q)).hom ≫
        ModuleCat.ofHom (rectangleTensorMap g f b a hp.symm G F UY UX q p) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro c d
  apply Subtype.ext
  funext I
  apply Subtype.ext
  funext J
  exact rectangleCoefficientSwap_external f g a b hp F G UX UY I J _ _

/-- Actual rectangle total interchange carries the native Koszul sign on every summand. -/
@[reassoc] theorem rectangleSwap_summand (p q n : ℕ) (h : p + q = n) :
    (rectangleBicomplex f a b F G UX UY).ιTotal (.up ℕ) p q n h ≫
        (rectangleSwapIso f g a b hp F G UX UY).hom.f n =
      ((-1 : ℤˣ) ^ (p * q)) •
        (ModuleCat.ofHom (rectangleSwapLinear f g a b hp F G UX UY p q) ≫
          (rectangleBicomplex g b a G F UY UX).ιTotal (.up ℕ) q p n
            (by change q + p = n; omega)) := by
  change (rectangleBicomplex f a b F G UX UY).ιTotal (.up ℕ) p q n h ≫
    (HomologicalComplex₂.total.map (rectangleSwapBicomplex f g a b hp F G UX UY) (.up ℕ)).f n ≫
      ((rectangleBicomplex g b a G F UY UX).totalFlipIso (.up ℕ)).hom.f n = _
  rw [HomologicalComplex₂.ιTotal_map_assoc _ _
      (rectangleSwapBicomplex f g a b hp F G UX UY) (.up ℕ) p q n h,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom (rectangleBicomplex g b a G F UY UX)
      (.up ℕ) q p n h]
  simp only [koszulSign, Nat.mul_comm q p, Linear.comp_units_smul]
  rfl

/-- The genuine external-product comparison intertwines the two independently constructed swaps. -/
@[reassoc] theorem productCechComparison_swap :
    productCechComparison f g a b hp F G UX UY ≫
        (rectangleSwapIso f g a b hp F G UX UY).hom =
      (nativeTensorSwapIso (fullAtlasCechComplex f F UX) (fullAtlasCechComplex g G UY)).hom ≫
        productCechComparison g f b a hp.symm G F UY UX := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  simp only [HomologicalComplex.comp_f]
  rw [productCechComparison_summand_assoc f g a b hp F G UX UY p q n h,
    rectangleSwap_summand f g a b hp F G UX UY p q n h,
    nativeTensorSwap_summand_assoc (fullAtlasCechComplex f F UX)
      (fullAtlasCechComplex g G UY) p q n h]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [productCechComparison_summand g f b a hp.symm G F UY UX q p n (by omega)]
  simp only [Linear.comp_units_smul, rectangleTensorMap_swap_assoc]

end ArithCoh.Mumford.ProductCechSwap
