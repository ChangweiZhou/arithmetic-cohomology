module

public import RequestProject.PNSerreDuality.S3BAugmentation
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! The actual augmentation cone in module coordinates, with its finite Čech filtration. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

abbrev s3bAugmentationCone : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.mappingCone (s3bAugmentation R N F hN)

/-- The canonical first projection of the actual cone. -/
def s3bConeLeft (k : ℤ) :
    (s3bAugmentationCone R N F hN).X k →ₗ[R] (s3bTotalCech R N F hN).X (k + 1) :=
  (homotopyCofiber.fstX (s3bAugmentation R N F hN) k (k + 1) rfl).hom

/-- The canonical second projection of the actual cone. -/
def s3bConeRight (k : ℤ) :
    (s3bAugmentationCone R N F hN).X k →ₗ[R]
      (sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)).X k :=
  (homotopyCofiber.sndX (s3bAugmentation R N F hN) k).hom

lemma s3bConeLeft_eq (k : ℤ) (z : (s3bAugmentationCone R N F hN).X k) :
    s3bConeLeft R N F hN k z =
      (homotopyCofiber.fstX (s3bAugmentation R N F hN) k (k + 1) rfl).hom z := rfl

lemma s3bConeRight_eq (k : ℤ) (z : (s3bAugmentationCone R N F hN).X k) :
    s3bConeRight R N F hN k z =
      (homotopyCofiber.sndX (s3bAugmentation R N F hN) k).hom z := rfl

lemma s3bCone_ext (k : ℤ) {z z' : (s3bAugmentationCone R N F hN).X k}
    (hleft : s3bConeLeft R N F hN k z = s3bConeLeft R N F hN k z')
    (hright : s3bConeRight R N F hN k z = s3bConeRight R N F hN k z') : z = z' := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z') := by
    apply homotopyCofiber.ext_to_X (s3bAugmentation R N F hN) k (k + 1) rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change s3bConeLeft R N F hN k (r • z) = s3bConeLeft R N F hN k (r • z')
      rw [map_smul, map_smul, hleft]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change s3bConeRight R N F hN k (r • z) = s3bConeRight R N F hN k (r • z')
      rw [map_smul, map_smul, hright]
  simpa only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one] using
    congrArg (fun f => f.hom (1 : R)) h

lemma s3bConeLeft_d (k : ℤ) (z : (s3bAugmentationCone R N F hN).X k) :
    s3bConeLeft R N F hN (k + 1)
        (((s3bAugmentationCone R N F hN).d k (k + 1)).hom z) =
      -((s3bTotalCech R N F hN).d (k + 1) (k + 1 + 1)).hom (s3bConeLeft R N F hN k z) := by
  rw [s3bConeLeft_eq, s3bConeLeft_eq]
  have h := congrArg (fun f => f.hom z)
    (homotopyCofiber.d_fstX (s3bAugmentation R N F hN) k (k + 1) (k + 1 + 1) rfl rfl)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_neg, LinearMap.comp_apply,
    LinearMap.neg_apply, map_neg] using h

lemma s3bConeRight_d (k : ℤ) (z : (s3bAugmentationCone R N F hN).X k) :
    s3bConeRight R N F hN (k + 1)
        (((s3bAugmentationCone R N F hN).d k (k + 1)).hom z) =
      ((s3bAugmentation R N F hN).f (k + 1)).hom (s3bConeLeft R N F hN k z) +
        ((sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)).d k (k + 1)).hom
          (s3bConeRight R N F hN k z) := by
  rw [s3bConeRight_eq, s3bConeLeft_eq, s3bConeRight_eq]
  have h := congrArg (fun f => f.hom z)
    (homotopyCofiber.d_sndX (s3bAugmentation R N F hN) k (k + 1) rfl)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_add, LinearMap.comp_apply,
    LinearMap.add_apply] using h

/-- Insert a total cochain into the shifted source summand of the actual cone. -/
def s3bConeInl (k : ℤ) :
    (s3bTotalCech R N F hN).X k →ₗ[R] (s3bAugmentationCone R N F hN).X (k - 1) :=
  (homotopyCofiber.inlX (s3bAugmentation R N F hN) k (k - 1) (by
    change k - 1 + 1 = k
    omega)).hom

lemma s3bConeLeft_d_inl (k : ℤ) (w : (s3bTotalCech R N F hN).X k) :
    s3bConeLeft R N F hN k
      (((s3bAugmentationCone R N F hN).d (k - 1) k).hom (s3bConeInl R N F hN k w)) =
      -((s3bTotalCech R N F hN).d k (k + 1)).hom w := by
  have h : homotopyCofiber.inlX (s3bAugmentation R N F hN) k (k - 1) (by
      change k - 1 + 1 = k; omega) ≫
      (s3bAugmentationCone R N F hN).d (k - 1) k ≫
      homotopyCofiber.fstX (s3bAugmentation R N F hN) k (k + 1) rfl =
      -(s3bTotalCech R N F hN).d k (k + 1) := by
    have hi : (ComplexShape.up ℤ).Rel (k - 1) k := by
      change k - 1 + 1 = k
      omega
    have hd := homotopyCofiber.inlX_d (s3bAugmentation R N F hN) (k - 1) k (k + 1) hi rfl
    simpa [Category.assoc] using congrArg
      (fun f => f ≫ homotopyCofiber.fstX (s3bAugmentation R N F hN) k (k + 1) rfl) hd
  simpa only [s3bConeLeft, s3bConeInl, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_neg, LinearMap.neg_apply] using congrArg (fun f => f.hom w) h

lemma s3bConeRight_d_inl (k : ℤ) (w : (s3bTotalCech R N F hN).X k) :
    s3bConeRight R N F hN k
      (((s3bAugmentationCone R N F hN).d (k - 1) k).hom (s3bConeInl R N F hN k w)) =
      ((s3bAugmentation R N F hN).f k).hom w := by
  have h : homotopyCofiber.inlX (s3bAugmentation R N F hN) k (k - 1) (by
      change k - 1 + 1 = k; omega) ≫
      (s3bAugmentationCone R N F hN).d (k - 1) k ≫
      homotopyCofiber.sndX (s3bAugmentation R N F hN) k =
      (s3bAugmentation R N F hN).f k := by
    have hi : (ComplexShape.up ℤ).Rel (k - 1) k := by
      change k - 1 + 1 = k
      omega
    have hd := homotopyCofiber.inlX_d (s3bAugmentation R N F hN) (k - 1) k (k + 1) hi rfl
    simpa [Category.assoc] using congrArg
      (fun f => f ≫ homotopyCofiber.sndX (s3bAugmentation R N F hN) k) hd
  exact congrArg (fun f => f.hom w) h

/-- The resolved sheaf's actual Čech complex is concentrated in degrees zero through N. -/
lemma s3bResolvedCech_isZero (k : ℤ) (hk : k < 0 ∨ (N : ℤ) < k) :
    IsZero ((sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)).X k) := by
  rcases hk with hk | hk
  · exact HomologicalComplex.isZero_extend_X
      (sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N)) ComplexShape.embeddingUpNat k
      (fun q => by change (q : ℤ) ≠ k; omega)
  · have hq : ComplexShape.embeddingUpNat.f k.toNat = k := by
      change (k.toNat : ℤ) = k
      omega
    apply ((sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N)).extendXIso
      ComplexShape.embeddingUpNat hq).isZero_iff.mpr
    exact systemCechComplex_isZero
      (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N)) k.toNat
      (by simp only [Fintype.card_fin]; omega)

end ArithCoh.PNSerre
