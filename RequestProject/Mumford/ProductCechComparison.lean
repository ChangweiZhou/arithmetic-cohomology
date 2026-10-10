module

public import RequestProject.Mumford.ExternalTensorAffineIso
public import RequestProject.Mumford.CechTensorTotal
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The genuine rectangle Čech bicomplex of an external tensor sheaf

Both directions use the original sheaf restrictions on the actual opens
`a ⁻¹ᵁ U_I ⊓ b ⁻¹ᵁ V_J`.  No individual projection preimage is asserted affine.
The tensor comparison is built from the genuine balanced external sections.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite TopologicalSpace Finset
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
  ArithCoh.PNSerre ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Mumford.ProductCechComparison

open ExternalTensorSections ExternalTensorBalanced

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (hp : a ≫ f = b ≫ g) (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι]

abbrev leftOpen (I : Finset UX.ι) : X.Opens := (stdSys ⊤ UX.U).O I
abbrev rightOpen (J : Finset UY.ι) : Y.Opens := (stdSys ⊤ UY.U).O J

/-- Only the intersection of both projection preimages is a rectangle. -/
def rectangleOpen (I : Finset UX.ι) (J : Finset UY.ι) : P.Opens :=
  a ⁻¹ᵁ leftOpen UX I ⊓ b ⁻¹ᵁ rightOpen UY J

/-- The actual horizontal open system at one vertical intersection. -/
def horizontalOpenSystem (J : Finset UY.ι) : OpenSys P UX.ι where
  O I := rectangleOpen a b UX UY I J
  union I I' := by
    simp only [rectangleOpen, leftOpen, (stdSys ⊤ UX.U).union, Scheme.Hom.preimage_inf]
    ac_rfl

/-- The original external sheaf, with the original common-base action. -/
abbrev rectangleAction := baseAction (baseHom (a ≫ f)) (externalSheaf a b F G)

/-- Sections and restrictions on genuine rectangle opens. -/
def horizontalSystem (J : Finset UY.ι) : System UX.ι R :=
  baseCechSystem (rectangleAction f a b F G) (horizontalOpenSystem a b UX UY J)

/-- Restricting the vertical intersection is an actual horizontal Čech system map. -/
def horizontalRestriction {J J' : Finset UY.ι} (h : J ⊆ J') :
    CechSystemMap (horizontalSystem f a b F G UX UY J)
      (horizontalSystem f a b F G UX UY J') where
  app I := rres (rectangleAction f a b F G)
    (inf_le_inf le_rfl (b.preimage_mono ((stdSys ⊤ UY.U).anti h)))
  naturality hI x := by
    change sres (modAb (externalSheaf a b F G)) _
        (sres (modAb (externalSheaf a b F G)) _ x) =
      sres (modAb (externalSheaf a b F G)) _
        (sres (modAb (externalSheaf a b F G)) _ x)
    rw [sres_sres, sres_sres]

/-- The vertical Čech coefficients retain the entire actual horizontal degree. -/
def verticalSystem (p : ℕ) : System UY.ι R where
  M J := concentratedCochains (horizontalSystem f a b F G UX UY J) (p + 1)
  ρ h := (horizontalRestriction f a b F G UX UY h).concentrated (p + 1)
  ρ_id J x := by
    apply Subtype.ext
    funext I
    change sres (modAb (externalSheaf a b F G)) _ (x.val I) = x.val I
    exact sres_refl _ _ _
  ρ_comp h h' x := by
    apply Subtype.ext
    funext I
    change sres (modAb (externalSheaf a b F G)) _
      (sres (modAb (externalSheaf a b F G)) _ (x.val I)) = _
    exact sres_sres _ _ _ _

/-- The horizontal differential is an actual map of the vertical Čech systems. -/
def horizontalDifferentialSystemMap (p : ℕ) :
    CechSystemMap (verticalSystem f a b F G UX UY p)
      (verticalSystem f a b F G UX UY (p + 1)) where
  app J := concentratedDifferential (horizontalSystem f a b F G UX UY J) (p + 1)
  naturality h x := by
    apply Subtype.ext
    exact ((horizontalRestriction f a b F G UX UY h).comm_d x.val).symm

/-- The corresponding horizontal map of the unchanged vertical complexes. -/
def horizontalComplexMap (p : ℕ) :
    systemCechComplex (verticalSystem f a b F G UX UY p) ⟶
      systemCechComplex (verticalSystem f a b F G UX UY (p + 1)) :=
  (horizontalDifferentialSystemMap f a b F G UX UY p).complexMap

/-- The actual double rectangle Čech bicomplex, with both directions untruncated. -/
def rectangleBicomplex : HomologicalComplex₂ (ModuleCat R) (.up ℕ) (.up ℕ) :=
  CochainComplex.of
    (fun p => systemCechComplex (verticalSystem f a b F G UX UY p))
    (horizontalComplexMap f a b F G UX UY)
    (fun p => by
      ext q x
      apply Subtype.ext
      funext J
      apply Subtype.ext
      exact (horizontalSystem f a b F G UX UY J).d_d (x.val J).val)

/-- Bidegree `(p,q)` contains exactly the original rectangle sections at those degrees. -/
def rectangleCoordinates (p q : ℕ) :
    (((rectangleBicomplex f a b F G UX UY).X p).X q) ≃ₗ[R]
      (∀ J : {J : Finset UY.ι // J.card = q + 1},
        ∀ I : {I : Finset UX.ι // I.card = p + 1},
          RSec (rectangleAction f a b F G) (rectangleOpen a b UX UY I.val J.val)) :=
  (concentratedCochainsEquiv (verticalSystem f a b F G UX UY p) (q + 1)).trans
    (LinearEquiv.piCongrRight fun J =>
      concentratedCochainsEquiv (horizontalSystem f a b F G UX UY J.val) (p + 1))

/-- The actual coproduct total retains the usual Koszul sign in the vertical direction. -/
abbrev rectangleTotal : CochainComplex (ModuleCat R) ℕ :=
  (rectangleBicomplex f a b F G UX UY).total (.up ℕ)

/-- The genuine scalar map agrees with the existing base-action scalar on every open. -/
theorem scalarMap_eq_baseSec (U : X.Opens) (r : R) :
    scalarMap f U r = baseSec (baseHom f) U r := by
  rfl

/-- The already-constructed external product, using precisely the original
base-action section modules of the Čech complexes. -/
def baseExternalBilinear (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) :
    RSec (baseAction (baseHom f) F) U →ₗ[R]
      RSec (baseAction (baseHom g) G) V →ₗ[R]
        RSec (rectangleAction f a b F G) W :=
  LinearMap.mk₂ R (externalSection a b F G U V W hU hV)
    (externalSection_add_left a b F G U V W hU hV)
    (fun r x y => by
      change externalSection a b F G U V W hU hV (baseSec (baseHom f) U r • (show Γ(F, U) from x)) y =
        baseSec (baseHom (a ≫ f)) W r • externalSection a b F G U V W hU hV x y
      rw [← scalarMap_eq_baseSec, ← scalarMap_eq_baseSec]
      exact externalSection_smul_left f a b F G U V W hU hV r x y)
    (externalSection_add_right a b F G U V W hU hV)
    (fun r x y => by
      change externalSection a b F G U V W hU hV x (baseSec (baseHom g) V r • (show Γ(G, V) from y)) =
        baseSec (baseHom (a ≫ f)) W r • externalSection a b F G U V W hU hV x y
      rw [← scalarMap_eq_baseSec, ← scalarMap_eq_baseSec]
      exact externalSection_smul_right f g a b hp F G U V W hU hV r x y)

/-- The actual product of two concentrated cochains, evaluated on all rectangles. -/
def rectangleProduct (p q : ℕ)
    (c : concentratedCochains (atlasCechSystem f F UX) (p + 1))
    (d : concentratedCochains (atlasCechSystem g G UY) (q + 1)) :
    concentratedCochains (verticalSystem f a b F G UX UY p) (q + 1) := by
  refine ⟨fun J => ⟨fun I =>
    baseExternalBilinear f g a b hp F G (leftOpen UX I) (rightOpen UY J)
      (rectangleOpen a b UX UY I J) inf_le_left inf_le_right (c.val I) (d.val J), ?_⟩, ?_⟩
  · intro I hI
    simp only [c.property I hI, map_zero, LinearMap.zero_apply]
  · intro J hJ
    apply Subtype.ext
    funext I
    simp only [d.property J hJ, map_zero]
    rfl

/-- The genuine rectangle product is bilinear on the original full Čech terms. -/
def rectangleBilinear (p q : ℕ) :
    concentratedCochains (atlasCechSystem f F UX) (p + 1) →ₗ[R]
      concentratedCochains (atlasCechSystem g G UY) (q + 1) →ₗ[R]
        concentratedCochains (verticalSystem f a b F G UX UY p) (q + 1) :=
  LinearMap.mk₂ R (rectangleProduct f g a b hp F G UX UY p q)
    (fun c c' d => by
      apply Subtype.ext
      funext J
      apply Subtype.ext
      funext I
      change baseExternalBilinear f g a b hp F G _ _ _ _ _ (c.val I + c'.val I) (d.val J) = _
      rw [map_add, LinearMap.add_apply]
      rfl)
    (fun r c d => by
      apply Subtype.ext
      funext J
      apply Subtype.ext
      funext I
      change baseExternalBilinear f g a b hp F G _ _ _ _ _ (r • c.val I) (d.val J) = _
      rw [map_smul, LinearMap.smul_apply]
      rfl)
    (fun c d d' => by
      apply Subtype.ext
      funext J
      apply Subtype.ext
      funext I
      change baseExternalBilinear f g a b hp F G _ _ _ _ _ (c.val I) (d.val J + d'.val J) = _
      rw [map_add]
      rfl)
    (fun r c d => by
      apply Subtype.ext
      funext J
      apply Subtype.ext
      funext I
      change baseExternalBilinear f g a b hp F G _ _ _ _ _ (c.val I) (r • d.val J) = _
      rw [map_smul]
      rfl)

/-- The genuine tensor component map, before taking the Koszul total. -/
def rectangleTensorMap (p q : ℕ) :
    ((fullAtlasCechComplex f F UX).X p) ⊗[R] ((fullAtlasCechComplex g G UY).X q) →ₗ[R]
      (((rectangleBicomplex f a b F G UX UY).X p).X q) :=
  TensorProduct.lift (rectangleBilinear f g a b hp F G UX UY p q)

@[simp] theorem rectangleTensorMap_tmul (p q : ℕ)
    (c : (fullAtlasCechComplex f F UX).X p)
    (d : (fullAtlasCechComplex g G UY).X q) (I : Finset UX.ι) (J : Finset UY.ι) :
    ((rectangleTensorMap f g a b hp F G UX UY p q (c ⊗ₜ[R] d)).val J).val I =
      externalSection a b F G (leftOpen UX I) (rightOpen UY J)
        (rectangleOpen a b UX UY I J) inf_le_left inf_le_right (c.val I) (d.val J) := rfl

/-- The actual external product commutes with the horizontal face restriction. -/
theorem baseExternalBilinear_res_left {I I' : Finset UX.ι} (h : I ⊆ I')
    (J : Finset UY.ι) (x : (atlasCechSystem f F UX).M I)
    (y : (atlasCechSystem g G UY).M J) :
    baseExternalBilinear f g a b hp F G (leftOpen UX I') (rightOpen UY J)
      (rectangleOpen a b UX UY I' J) inf_le_left inf_le_right
      ((atlasCechSystem f F UX).ρ h x) y =
    (horizontalSystem f a b F G UX UY J).ρ h
      (baseExternalBilinear f g a b hp F G (leftOpen UX I) (rightOpen UY J)
        (rectangleOpen a b UX UY I J) inf_le_left inf_le_right x y) := by
  change externalSection a b F G _ _ _ _ _
    (F.presheaf.map (homOfLE ((stdSys ⊤ UX.U).anti h)).op x) y =
    (externalSheaf a b F G).presheaf.map _ (externalSection a b F G _ _ _ _ _ x y)
  have hn := externalSection_source_res a b F G ((stdSys ⊤ UX.U).anti h) le_rfl
    (rectangleOpen a b UX UY I' J) inf_le_left inf_le_right x y
  have hr := externalSection_res a b F G (leftOpen UX I) (rightOpen UY J)
    (W := rectangleOpen a b UX UY I J) (W' := rectangleOpen a b UX UY I' J)
    inf_le_left inf_le_right
    (inf_le_inf (a.preimage_mono ((stdSys ⊤ UX.U).anti h)) le_rfl) x y
  simpa using hn.trans hr.symm

/-- The same genuine product commutes with the vertical face restriction. -/
theorem baseExternalBilinear_res_right (I : Finset UX.ι)
    {J J' : Finset UY.ι} (h : J ⊆ J') (x : (atlasCechSystem f F UX).M I)
    (y : (atlasCechSystem g G UY).M J) :
    baseExternalBilinear f g a b hp F G (leftOpen UX I) (rightOpen UY J')
      (rectangleOpen a b UX UY I J') inf_le_left inf_le_right x
      ((atlasCechSystem g G UY).ρ h y) =
    (horizontalRestriction f a b F G UX UY h).app I
      (baseExternalBilinear f g a b hp F G (leftOpen UX I) (rightOpen UY J)
        (rectangleOpen a b UX UY I J) inf_le_left inf_le_right x y) := by
  change externalSection a b F G _ _ _ _ _ x
    (G.presheaf.map (homOfLE ((stdSys ⊤ UY.U).anti h)).op y) =
    (externalSheaf a b F G).presheaf.map _ (externalSection a b F G _ _ _ _ _ x y)
  have hn := externalSection_source_res a b F G le_rfl ((stdSys ⊤ UY.U).anti h)
    (rectangleOpen a b UX UY I J') inf_le_left inf_le_right x y
  have hr := externalSection_res a b F G (leftOpen UX I) (rightOpen UY J)
    (W := rectangleOpen a b UX UY I J) (W' := rectangleOpen a b UX UY I J')
    inf_le_left inf_le_right
    (inf_le_inf le_rfl (b.preimage_mono ((stdSys ⊤ UY.U).anti h))) x y
  simpa using hn.trans hr.symm

/-- The actual horizontal differential, with the shape cast eliminated. -/
theorem rectangleBicomplex_hdiff (p q : ℕ) :
    ((rectangleBicomplex f a b F G UX UY).d p (p + 1)).f q =
      ModuleCat.ofHom ((horizontalDifferentialSystemMap f a b F G UX UY p).concentrated (q + 1)) := by
  simp only [rectangleBicomplex, CochainComplex.of_d]
  rfl

/-- The actual vertical differential, with the shape cast eliminated. -/
theorem rectangleBicomplex_vdiff (p q : ℕ) :
    ((rectangleBicomplex f a b F G UX UY).X p).d q (q + 1) =
      ModuleCat.ofHom (concentratedDifferential (verticalSystem f a b F G UX UY p) (q + 1)) := by
  change (systemCechComplex (verticalSystem f a b F G UX UY p)).d q (q + 1) = _
  simp only [systemCechComplex, CochainComplex.of_d]

/-- The unchanged original full atlas differential, with its shape cast eliminated. -/
theorem fullAtlas_d (p : ℕ) :
    (fullAtlasCechComplex f F UX).d p (p + 1) =
      ModuleCat.ofHom (concentratedDifferential (atlasCechSystem f F UX) (p + 1)) := by
  change (systemCechComplex (atlasCechSystem f F UX)).d p (p + 1) = _
  simp only [systemCechComplex, CochainComplex.of_d]

/-- Compatibility with the genuine alternating horizontal Čech differential. -/
theorem rectangleTensorMap_horizontal (p q : ℕ) :
    (((rectangleBicomplex f a b F G UX UY).d p (p + 1)).f q).hom.comp
        (rectangleTensorMap f g a b hp F G UX UY p q) =
      (rectangleTensorMap f g a b hp F G UX UY (p + 1) q).comp
        (TensorProduct.map ((fullAtlasCechComplex f F UX).d p (p + 1)).hom LinearMap.id) := by
  rw [rectangleBicomplex_hdiff, fullAtlas_d]
  apply TensorProduct.ext'
  intro c d
  apply Subtype.ext
  funext J
  apply Subtype.ext
  funext I
  change (∑ i ∈ I, sgn i (I.erase i) •
      (horizontalSystem f a b F G UX UY J).ρ (erase_subset i I)
        (baseExternalBilinear f g a b hp F G _ _ _ _ _ (c.val (I.erase i)) (d.val J))) =
    baseExternalBilinear f g a b hp F G _ _ _ _ _
      ((atlasCechSystem f F UX).d c.val I) (d.val J)
  rw [System.d_apply]
  simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact (baseExternalBilinear_res_left f g a b hp F G UX UY
    (erase_subset i I) J (c.val (I.erase i)) (d.val J)).symm

/-- Evaluation of an actual horizontal concentrated cochain is linear. -/
def horizontalEvaluation (p : ℕ) (J : Finset UY.ι) (I : Finset UX.ι) :
    (verticalSystem f a b F G UX UY p).M J →ₗ[R]
      RSec (rectangleAction f a b F G) (rectangleOpen a b UX UY I J) where
  toFun c := c.val I
  map_add' c d := rfl
  map_smul' r c := rfl

/-- Compatibility with the genuine alternating vertical Čech differential. -/
theorem rectangleTensorMap_vertical (p q : ℕ) :
    (((rectangleBicomplex f a b F G UX UY).X p).d q (q + 1)).hom.comp
        (rectangleTensorMap f g a b hp F G UX UY p q) =
      (rectangleTensorMap f g a b hp F G UX UY p (q + 1)).comp
        (TensorProduct.map LinearMap.id ((fullAtlasCechComplex g G UY).d q (q + 1)).hom) := by
  rw [rectangleBicomplex_vdiff, fullAtlas_d]
  apply TensorProduct.ext'
  intro c d
  apply Subtype.ext
  funext J
  apply Subtype.ext
  funext I
  change horizontalEvaluation f a b F G UX UY p J I
      ((verticalSystem f a b F G UX UY p).d
        (rectangleProduct f g a b hp F G UX UY p q c d).val J) =
    baseExternalBilinear f g a b hp F G _ _ _ _ _
      (c.val I) ((atlasCechSystem g G UY).d d.val J)
  rw [System.d_apply, System.d_apply]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j hj
  change sgn j (J.erase j) •
      (horizontalRestriction f a b F G UX UY (erase_subset j J)).app I
        (baseExternalBilinear f g a b hp F G _ _ _ _ _ (c.val I) (d.val (J.erase j))) = _
  congr 1
  exact (baseExternalBilinear_res_right f g a b hp F G UX UY I
    (erase_subset j J) (c.val I) (d.val (J.erase j))).symm

/-- The original tensor bicomplex, before taking its unchanged actual total. -/
abbrev atlasTensorBicomplex : HomologicalComplex₂ (ModuleCat R) (.up ℕ) (.up ℕ) :=
  (((CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex
    (.up ℕ) (.up ℕ)).obj (fullAtlasCechComplex f F UX)).obj (fullAtlasCechComplex g G UY)

/-- The genuine double Čech comparison, with both differential laws proved. -/
def rectangleComparisonBicomplex :
    atlasTensorBicomplex f g F G UX UY ⟶ rectangleBicomplex f a b F G UX UY :=
  HomologicalComplex₂.homMk
    (fun pq => ModuleCat.ofHom (rectangleTensorMap f g a b hp F G UX UY pq.1 pq.2))
    (fun p p' q h => by
      change p + 1 = p' at h
      subst p'
      apply ModuleCat.hom_ext
      exact rectangleTensorMap_horizontal f g a b hp F G UX UY p q)
    (fun p q q' h => by
      change q + 1 = q' at h
      subst q'
      apply ModuleCat.hom_ext
      exact rectangleTensorMap_vertical f g a b hp F G UX UY p q)

/-- The actual cochain map from the original complete tensor Čech total. -/
def productCechComparison :
    CechTensorTotal.fullProductTensorTotal f g F G UX UY ⟶ rectangleTotal f a b F G UX UY :=
  HomologicalComplex₂.total.map (rectangleComparisonBicomplex f g a b hp F G UX UY) (.up ℕ)

/-- Actual finite distribution of the two full Čech terms into rectangle tensors. -/
def tensorTermCoordinates (p q : ℕ) :
    ((fullAtlasCechComplex f F UX).X p) ⊗[R] ((fullAtlasCechComplex g G UY).X q) ≃ₗ[R]
      (∀ J : {J : Finset UY.ι // J.card = q + 1},
        ∀ I : {I : Finset UX.ι // I.card = p + 1},
          (atlasCechSystem f F UX).M I.val ⊗[R] (atlasCechSystem g G UY).M J.val) := by
  classical
  letI : Fintype UX.ι := Fintype.ofFinite _
  letI : Fintype UY.ι := Fintype.ofFinite _
  exact (TensorProduct.congr
      (concentratedCochainsEquiv (atlasCechSystem f F UX) (p + 1))
      (concentratedCochainsEquiv (atlasCechSystem g G UY) (q + 1))).trans
    ((TensorProduct.piRight R R
      (∀ I : {I : Finset UX.ι // I.card = p + 1}, (atlasCechSystem f F UX).M I.val)
      (fun J : {J : Finset UY.ι // J.card = q + 1} => (atlasCechSystem g G UY).M J.val)).trans
      (LinearEquiv.piCongrRight fun J => TensorProduct.piLeft R
        ((atlasCechSystem g G UY).M J.val)
        (fun I : {I : Finset UX.ι // I.card = p + 1} => (atlasCechSystem f F UX).M I.val)))

@[simp] theorem tensorTermCoordinates_tmul (p q : ℕ)
    (c : (fullAtlasCechComplex f F UX).X p)
    (d : (fullAtlasCechComplex g G UY).X q)
    (I : {I : Finset UX.ι // I.card = p + 1}) (J : {J : Finset UY.ι // J.card = q + 1}) :
    tensorTermCoordinates f g F G UX UY p q (c ⊗ₜ[R] d) J I =
      c.val I.val ⊗ₜ[R] d.val J.val := by
  classical
  simp only [tensorTermCoordinates, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
    TensorProduct.piLeft, TensorProduct.comm_tmul]
  rfl

/-- Each genuine tensor summand maps by the actual external section component. -/
@[reassoc] theorem productCechComparison_summand (p q n : ℕ) (h : p + q = n) :
    CechTensorTotal.summand (fullAtlasCechComplex f F UX) (fullAtlasCechComplex g G UY)
      p q n h ≫ (productCechComparison f g a b hp F G UX UY).f n =
    ModuleCat.ofHom (rectangleTensorMap f g a b hp F G UX UY p q) ≫
      (rectangleBicomplex f a b F G UX UY).ιTotal (.up ℕ) p q n h := by
  exact HomologicalComplex₂.ιTotal_map _ _ (rectangleComparisonBicomplex f g a b hp F G UX UY)
    (.up ℕ) p q n h

/-- The actual rectangle differential has horizontal sign one and vertical sign
`(-1)^p`, with the genuine original restriction differentials. -/
@[reassoc] theorem rectangleSummand_differential (p q n : ℕ) (h : p + q = n) :
    (rectangleBicomplex f a b F G UX UY).ιTotal (.up ℕ) p q n h ≫
        (rectangleTotal f a b F G UX UY).d n (n + 1) =
      ((rectangleBicomplex f a b F G UX UY).d p (p + 1)).f q ≫
        (rectangleBicomplex f a b F G UX UY).ιTotal (.up ℕ) (p + 1) q (n + 1) (by change p + 1 + q = n + 1; omega) +
      ((-1 : ℤˣ) ^ p) •
        (((rectangleBicomplex f a b F G UX UY).X p).d q (q + 1) ≫
          (rectangleBicomplex f a b F G UX UY).ιTotal (.up ℕ) p (q + 1) (n + 1) (by change p + (q + 1) = n + 1; omega)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show p + 1 = p + 1 from rfl) q (n + 1)
      (by change p + 1 + q = n + 1; omega),
    HomologicalComplex₂.d₂_eq _ _ p (show q + 1 = q + 1 from rfl) (n + 1)
      (by change p + (q + 1) = n + 1; omega)]
  rw [show ComplexShape.ε₁ (.up ℕ) (.up ℕ) (.up ℕ) (p, q) = (1 : ℤˣ) from rfl,
    show ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (p, q) = (-1 : ℤˣ) ^ p from rfl,
    one_smul]

/-- Evaluation of the actual rectangle coordinates is the original section. -/
@[simp] theorem rectangleCoordinates_apply (p q : ℕ)
    (z : (((rectangleBicomplex f a b F G UX UY).X p).X q))
    (I : {I : Finset UX.ι // I.card = p + 1}) (J : {J : Finset UY.ι // J.card = q + 1}) :
    rectangleCoordinates f a b F G UX UY p q z J I = (z.val J.val).val I.val := rfl

/-- The same actual external tensor map in the original Čech section modules. -/
def baseExternalTensorMap (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) :
    RSec (baseAction (baseHom f) F) U ⊗[R] RSec (baseAction (baseHom g) G) V →ₗ[R]
      RSec (rectangleAction f a b F G) W :=
  TensorProduct.lift (baseExternalBilinear f g a b hp F G U V W hU hV)

@[simp] theorem baseExternalTensorMap_tmul (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V)
    (x : RSec (baseAction (baseHom f) F) U) (y : RSec (baseAction (baseHom g) G) V) :
    baseExternalTensorMap f g a b hp F G U V W hU hV (x ⊗ₜ[R] y) =
      externalSection a b F G U V W hU hV x y := rfl

/-- In finite product coordinates, the actual comparison consists exactly of
its genuine affine rectangle section maps. -/
theorem rectangleTensorMap_coordinates (p q : ℕ)
    (z : ((fullAtlasCechComplex f F UX).X p) ⊗[R] ((fullAtlasCechComplex g G UY).X q))
    (I : {I : Finset UX.ι // I.card = p + 1}) (J : {J : Finset UY.ι // J.card = q + 1}) :
    rectangleCoordinates f a b F G UX UY p q
        (rectangleTensorMap f g a b hp F G UX UY p q z) J I =
      baseExternalTensorMap f g a b hp F G (leftOpen UX I.val) (rightOpen UY J.val)
        (rectangleOpen a b UX UY I.val J.val) inf_le_left inf_le_right
        (tensorTermCoordinates f g F G UX UY p q z J I) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul c d =>
      rw [rectangleCoordinates_apply, rectangleTensorMap_tmul,
        tensorTermCoordinates_tmul, baseExternalTensorMap_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end ArithCoh.Mumford.ProductCechComparison
