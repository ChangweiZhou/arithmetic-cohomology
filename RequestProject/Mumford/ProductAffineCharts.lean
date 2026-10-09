module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Actual affine tensor charts of a scheme fibre product

Two genuine affine open covers construct a genuine open cover of the scheme
fibre product. Each covering chart is identified with the spectrum of the
tensor product of its actual section rings, with scalar actions induced by
the original structure morphisms. Both actual projections are recorded.
This constructs geometry needed by product Cech comparison; it does not
assume or assert a geometric Kunneth isomorphism.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ArithCoh.Mumford.ProductAffineCharts

universe u v w

variable (R : Type u) [CommRing R]

/-- The actual scalar map on the sections of an affine scheme over `Spec R`. -/
def structureScalar {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    CommRingCat.of R ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop

theorem structureScalar_spec {X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ Spec (.of R)) :
    Spec.map (structureScalar R f) = X.isoSpec.inv ≫ f := by
  rw [structureScalar, Spec.map_comp, ← Scheme.isoSpec_Spec_inv]
  exact Scheme.isoSpec_inv_naturality f

variable {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
  (UX : Scheme.OpenCover.{v} X) (UY : Scheme.OpenCover.{w} Y)
  [∀ i, IsAffine (UX.X i)] [∀ j, IsAffine (UY.X j)]

/-- The genuine product cover, constructed from the two actual open covers. -/
def productCover : Scheme.OpenCover.{max v w} (pullback f g) :=
  Scheme.Pullback.openCoverOfLeftRight UX UY f g

abbrev chart (i : UX.I₀) (j : UY.I₀) : Scheme.{u} :=
  (productCover R f g UX UY).X (i, j)

def leftAlgebra (i : UX.I₀) : Algebra R Γ(UX.X i, ⊤) :=
  (structureScalar R (UX.f i ≫ f)).hom.toAlgebra

def rightAlgebra (j : UY.I₀) : Algebra R Γ(UY.X j, ⊤) :=
  (structureScalar R (UY.f j ≫ g)).hom.toAlgebra

abbrev TensorRing (i : UX.I₀) (j : UY.I₀) :=
  letI := leftAlgebra R f UX i
  letI := rightAlgebra R g UY j
  Γ(UX.X i, ⊤) ⊗[R] Γ(UY.X j, ⊤)

/-- The actual product chart is cartesian in the actual affine coordinates. -/
theorem chart_tensor_isPullback (i : UX.I₀) (j : UY.I₀) :
    letI := leftAlgebra R f UX i
    letI := rightAlgebra R g UY j
    IsPullback
      (pullback.fst (UX.f i ≫ f) (UY.f j ≫ g) ≫ (UX.X i).isoSpec.hom)
      (pullback.snd (UX.f i ≫ f) (UY.f j ≫ g) ≫ (UY.X j).isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(UX.X i, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(UY.X j, ⊤)))) := by
  letI := leftAlgebra R f UX i
  letI := rightAlgebra R g UY j
  refine (IsPullback.of_hasPullback (UX.f i ≫ f) (UY.f j ≫ g)).of_iso
    (Iso.refl _) (UX.X i).isoSpec (UY.X j).isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · change (UX.f i ≫ f) ≫ 𝟙 _ =
      (UX.X i).isoSpec.hom ≫ Spec.map (structureScalar R (UX.f i ≫ f))
    rw [structureScalar_spec]
    simp
  · change (UY.f j ≫ g) ≫ 𝟙 _ =
      (UY.X j).isoSpec.hom ≫ Spec.map (structureScalar R (UY.f j ≫ g))
    rw [structureScalar_spec]
    simp

/-- Spectrum presentation of the actual covering chart, derived from its pullback. -/
def chartTensorIso (i : UX.I₀) (j : UY.I₀) :
    letI := leftAlgebra R f UX i
    letI := rightAlgebra R g UY j
    chart R f g UX UY i j ≅ Spec (.of (TensorRing R f g UX UY i j)) := by
  letI := leftAlgebra R f UX i
  letI := rightAlgebra R g UY j
  exact (chart_tensor_isPullback R f g UX UY i j).isoPullback ≪≫
    pullbackSpecIso R Γ(UX.X i, ⊤) Γ(UY.X j, ⊤)

@[reassoc] theorem chartTensorIso_hom_left (i : UX.I₀) (j : UY.I₀) :
    letI := leftAlgebra R f UX i
    letI := rightAlgebra R g UY j
    (chartTensorIso R f g UX UY i j).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          Γ(UX.X i, ⊤) →+* TensorRing R f g UX UY i j)) =
      pullback.fst (UX.f i ≫ f) (UY.f j ≫ g) ≫ (UX.X i).isoSpec.hom := by
  letI := leftAlgebra R f UX i
  letI := rightAlgebra R g UY j
  simp only [chartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem chartTensorIso_hom_right (i : UX.I₀) (j : UY.I₀) :
    letI := leftAlgebra R f UX i
    letI := rightAlgebra R g UY j
    (chartTensorIso R f g UX UY i j).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
          Γ(UY.X j, ⊤) →+* TensorRing R f g UX UY i j)) =
      pullback.snd (UX.f i ≫ f) (UY.f j ≫ g) ≫ (UY.X j).isoSpec.hom := by
  letI := leftAlgebra R f UX i
  letI := rightAlgebra R g UY j
  change (chartTensorIso R f g UX UY i j).hom ≫
    Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
        Γ(UY.X j, ⊤) →ₐ[R] TensorRing R f g UX UY i j))) = _
  simp only [chartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

instance chart_isAffine (i : UX.I₀) (j : UY.I₀) : IsAffine (chart R f g UX UY i j) :=
  IsAffine.of_isIso (chartTensorIso R f g UX UY i j).hom

/-- The actual product covering map has precisely the original first projection. -/
@[reassoc] theorem productCover_f_fst (i : UX.I₀) (j : UY.I₀) :
    (productCover R f g UX UY).f (i, j) ≫ pullback.fst f g =
      pullback.fst (UX.f i ≫ f) (UY.f j ≫ g) ≫ UX.f i := by
  simp only [productCover, Scheme.Pullback.openCoverOfLeftRight_f, pullback.map, pullback.lift_fst]

/-- The actual product covering map has precisely the original second projection. -/
@[reassoc] theorem productCover_f_snd (i : UX.I₀) (j : UY.I₀) :
    (productCover R f g UX UY).f (i, j) ≫ pullback.snd f g =
      pullback.snd (UX.f i ≫ f) (UY.f j ≫ g) ≫ UY.f j := by
  simp only [productCover, Scheme.Pullback.openCoverOfLeftRight_f, pullback.map, pullback.lift_snd]

end ArithCoh.Mumford.ProductAffineCharts
