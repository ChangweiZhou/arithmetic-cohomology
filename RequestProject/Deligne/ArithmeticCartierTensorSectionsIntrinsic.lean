import RequestProject.Deligne.ArithmeticCartierTensorFrames

/-! The actual Gamma tensor receiver compared to its intrinsic section unit.
The target and scalar action are the literal original finite Cartier sheaf
sections. No multiplication/determinant or frame-compatibility map is input. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Mumford.OriginalS6Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
attribute [local instance] RestrictScalars.moduleOrig
attribute [local irreducible] sheafTensor arithmeticCartierTensorComparison

/-- The intrinsic actual section-sheafification unit, with only the literal
arithmetic restriction-of-scalars wrappers. It has no common-frame choice. -/
def arithmeticCartierSectionTensorUnit (L M : C.X.Modules) :
    (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤) ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤)) →ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M), ⊤) :=
  (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤)
    Γ(sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M), ⊤)).symm.toLinearMap.comp
    ((sheafTensorSection ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M) ⊤).comp
      (TensorProduct.congr
        (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤))
        (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤))).toLinearMap)

/-- The actual intrinsic comparison on original global sections. -/
def arithmeticCartierComparisonSections (L M : C.X.Modules) :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M), ⊤) →ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M), ⊤) where
  toFun := (arithmeticCartierTensorComparison C E L M).app ⊤
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul (arithmeticCartierTensorComparison C E L M)

private theorem targetSections_tensorUnit {L M : C.X.Modules} (a : AffineCommonFrames L M)
    (x : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤))
    (y : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤)) :
    (arithmeticCartierTensorFrameIso C E a).hom.app ⊤
      (arithmeticCartierSectionTensorUnit C E L M (x ⊗ₜ[Γ(E.D, ⊤)] y)) =
      chartSecMul (pullbackCocycle_product_transition E.ι (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.B))
        ((arithmeticCartierLeftFrameIso C E a).hom.app ⊤ x)
        ((arithmeticCartierRightFrameIso C E a).hom.app ⊤ y) := by
  change (chartTensorIso
      (pullbackCocycle_product_transition E.ι (lineFrameCocycle a.U a.A) (lineFrameCocycle a.U a.B))
      (preimage_iSup_eq_top E.ι a.cover)).hom.app ⊤
    ((sheafTensorMap (arithmeticCartierLeftFrameIso C E a).hom
      (arithmeticCartierRightFrameIso C E a).hom).app ⊤
      (sheafTensorSection ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M)
        ⊤ (x ⊗ₜ[Γ(E.D, ⊤)] y))) = _
  rw [sheafTensorSection_map, chartTensorIso_section]

private theorem productSections_tensorOn {L M : C.X.Modules} (a : AffineCommonFrames L M)
    (x : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤))
    (y : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤)) :
    (arithmeticCartierProductFrameIso C E a).hom.app ⊤
      (arithmeticCartierTensorSectionsOn C E L M a (x ⊗ₜ[Γ(E.D, ⊤)] y)) =
      chartSecMul (pullbackCocycle_product_transition E.ι (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.B))
        ((arithmeticCartierLeftFrameIso C E a).hom.app ⊤ x)
        ((arithmeticCartierRightFrameIso C E a).hom.app ⊤ y) := by
  change (originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) (arithmeticCartierProductFrameIso C E a))
    (arithmeticCartierTensorSectionsOn C E L M a (x ⊗ₜ[Γ(E.D, ⊤)] y)) = _
  unfold arithmeticCartierTensorSectionsOn
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  change (originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) (arithmeticCartierProductFrameIso C E a))
    ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) (arithmeticCartierProductFrameIso C E a)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The original chosen-frame Gamma multiplication followed by the intrinsic
comparison is EXACTLY the intrinsic global section unit, on the same modules. -/
theorem arithmeticCartierTensorSectionsOn_intrinsic {L M : C.X.Modules}
    (a : AffineCommonFrames L M) :
    (arithmeticCartierComparisonSections C E L M).comp
      (arithmeticCartierTensorSectionsOn C E L M a).toLinearMap =
      arithmeticCartierSectionTensorUnit C E L M := by
  apply TensorProduct.ext'
  intro x y
  apply (appLinearEquiv (arithmeticCartierTensorFrameIso C E a) ⊤).injective
  have hs := congrArg (fun f => f.app ⊤
    (arithmeticCartierTensorSectionsOn C E L M a (x ⊗ₜ[Γ(E.D, ⊤)] y)))
    (arithmeticCartierTensorComparison_frame_square C E a)
  change (arithmeticCartierTensorFrameIso C E a).hom.app ⊤
    ((arithmeticCartierTensorComparison C E L M).app ⊤
      (arithmeticCartierTensorSectionsOn C E L M a (x ⊗ₜ[Γ(E.D, ⊤)] y))) =
    (arithmeticCartierTensorFrameIso C E a).hom.app ⊤
      (arithmeticCartierSectionTensorUnit C E L M (x ⊗ₜ[Γ(E.D, ⊤)] y))
  exact hs.trans ((productSections_tensorOn C E a x y).trans (targetSections_tensorUnit C E a x y).symm)

/-- The actual intrinsic comparison is injective on the literal restricted
section modules. The inverse comes from the proved sheaf isomorphism. -/
theorem arithmeticCartierComparisonSections_injective {L M : C.X.Modules}
    (a : AffineCommonFrames L M) :
    Function.Injective (arithmeticCartierComparisonSections C E L M) := by
  let e := originalRestrictedIntrinsicChartEquiv (R := 𝓞 K)
    (arithmeticCartierTensorIsoOn C E a)
  have he : arithmeticCartierComparisonSections C E L M = e.toLinearMap := by
    apply LinearMap.ext
    intro z
    change (arithmeticCartierTensorComparison C E L M).app ⊤ z =
      (arithmeticCartierTensorIsoOn C E a).hom.app ⊤ z
    exact congrArg (fun f => f.app ⊤ z) (arithmeticCartierTensorIsoOn_hom C E a).symm
  rw [he]
  exact e.injective

/-- Independence of the WHOLE original global-section tensor equivalence
from the common frame atlas, through the same intrinsic section unit. -/
theorem arithmeticCartierTensorSectionsOn_independent {L M : C.X.Modules}
    (a b : AffineCommonFrames L M) :
    arithmeticCartierTensorSectionsOn C E L M a = arithmeticCartierTensorSectionsOn C E L M b := by
  apply LinearEquiv.ext
  intro z
  apply arithmeticCartierComparisonSections_injective C E a
  exact (LinearMap.congr_fun (arithmeticCartierTensorSectionsOn_intrinsic C E a) z).trans
    (LinearMap.congr_fun (arithmeticCartierTensorSectionsOn_intrinsic C E b) z).symm

/-- The actual H0 receiver satisfies the intrinsic section-unit triangle.
Its H0 comparison is the original one, not a supplied identification. -/
theorem arithmeticCartierTensorToH0_intrinsic (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) (z :
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤) ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤)) :
    arithmeticCartierComparisonSections C E L M
      (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
        ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M))
        (arithmeticCartierTensorToH0 C E L M hL hM z)) =
      arithmeticCartierSectionTensorUnit C E L M z := by
  haveI := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C
  have hz := LinearEquiv.congr_fun (arithmeticCartierTensorToH0_sections C E L M hL hM) z
  simp only [LinearEquiv.trans_apply] at hz
  rw [hz]
  exact LinearMap.congr_fun (arithmeticCartierTensorSectionsOn_intrinsic C E
    (affineCommonFrames L M hL hM)) z

end ArithCoh.Deligne
