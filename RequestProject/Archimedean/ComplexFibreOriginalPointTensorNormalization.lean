import RequestProject.Archimedean.ComplexFibreOriginalPointTwistTensor
import RequestProject.Archimedean.OriginalClosedImmersionIdealInclusion
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization

/-! Exact section multiplication for the original point insertion tensor maps. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean

/-- The actual closed-image ideal comparison preserves the literal multiplication
coefficient of the original tensor-to-insertion-kernel map on every open. -/
theorem originalClosedImmersion_idealTensor_section_mul
    {D X : Scheme.{0}} (f : D ⟶ X) [IsClosedImmersion f]
    (N : X.Modules) (hN : LocallyRankOne N) (W : X.Opens)
    (a : Γ(f.ker.toModules, W)) (b : Γ(N, W)) :
    (((sheafTensorIso (originalClosedImmersion_idealModulesIso f).symm (Iso.refl N) ≪≫
      twistDownIdealTensorIso f N hN).hom ≫ (insertionSequence f N).f).app W)
      (sheafTensorSection f.ker.toModules N W (a ⊗ₜ[Γ(X,W)] b)) =
      (show Γ(X,W) from f.ker.toModulesι.app W a) • b := by
  let e := originalClosedImmersion_idealModulesIso f
  have hMap := sheafTensorSection_map e.inv (𝟙 N) W a b
  change (((twistDownIdealTensorIso f N hN).hom ≫
    kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)).app W)
    ((sheafTensorMap e.inv (𝟙 N)).app W
      (sheafTensorSection f.ker.toModules N W (a ⊗ₜ[Γ(X,W)] b))) = _
  rw [hMap]
  change (((twistDownIdealTensorIso f N hN).hom ≫
    kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)).app W)
    (sheafTensorSection (immersionIdealSheaf f) N W
      (e.inv.app W a ⊗ₜ[Γ(X,W)] b)) = _
  rw [twistDownIdealTensorIso_section_mul f N hN]
  have he := congrArg (fun g => e.inv ≫ g)
    (originalClosedImmersion_idealModulesIso_ambient f)
  change e.inv ≫ (e.hom ≫ f.ker.toModulesι) = e.inv ≫ immersionIdealInclusion f at he
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at he
  have ha := congrArg (fun g => g.app W a) he
  exact congrArg (fun z : Γ(X,W) => z • b) ha.symm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The original point tensor isomorphism followed by the original kernel
inclusion is literal multiplication by the point-ideal section. -/
theorem complexFibreOriginalPointInsertionKernelTensorIso_section_mul
    (p : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L)
    (W : (complexFibre C σ).Opens)
    (a : Γ(p.val.ker.toModules,W)) (b : Γ(complexLine C σ L,W)) :
    (((complexFibreOriginalPointInsertionKernelTensorIso C σ p L hL).hom ≫
      (insertionSequence p.val (complexLine C σ L)).f).app W)
      (sheafTensorSection p.val.ker.toModules (complexLine C σ L) W
        (a ⊗ₜ[Γ(complexFibre C σ,W)] b)) =
      (show Γ(complexFibre C σ,W) from p.val.ker.toModulesι.app W a) • b := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  exact originalClosedImmersion_idealTensor_section_mul p.val (complexLine C σ L)
    (complexLine_locallyRankOne C σ L hL) W a b

/-- The same exact multiplication formula on the original q-twisted coefficient,
including coincident points, with its genuine twist frames derived from smoothness. -/
theorem complexFibreOriginalTwistedPointInsertionKernelTensorIso_section_mul
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L)
    (W : (complexFibre C σ).Opens)
    (a : Γ(p.val.ker.toModules,W)) (b : Γ(twistDown q.val (complexLine C σ L),W)) :
    (((complexFibreOriginalTwistedPointInsertionKernelTensorIso C σ hSmooth p q L hL).hom ≫
      (insertionSequence p.val (twistDown q.val (complexLine C σ L))).f).app W)
      (sheafTensorSection p.val.ker.toModules (twistDown q.val (complexLine C σ L)) W
        (a ⊗ₜ[Γ(complexFibre C σ,W)] b)) =
      (show Γ(complexFibre C σ,W) from p.val.ker.toModulesι.app W a) • b := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  exact originalClosedImmersion_idealTensor_section_mul p.val
    (twistDown q.val (complexLine C σ L))
    (complexFibreOriginalPointTwist_locallyRankOne C σ hSmooth q L hL) W a b

end ArithCoh.Archimedean
