import RequestProject.Archimedean.OriginalAffineChartCoordinateUnit
import RequestProject.Archimedean.LocalCoordinateSectionTop
import RequestProject.Archimedean.OriginalAffinePullbackUnitSections

/-! The complete actual affine chart comparison on the canonical pullback
of an original section. All top-open transports come from the original
closed immersion and its affine charts. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)
  (M : Y.Modules) (N : ModuleCat Γ(Y, U))
  (e : M.restrict hU.fromSpec ≅ tilde N)

theorem originalAffineChartPullbackIso_unit_section (s : Γ(M, U)) :
    (originalAffineChartPullbackIso i U hU M N e).hom.app ⊤
      (originalAffinePullbackUnitSection i U hU M s) =
    ((affineTildePullbackIso (i.app U)).hom.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (i.app U))).unit.app
        (tilde N)).app ⊤
        (e.hom.app ⊤
          (M.presheaf.map
            (homOfLE (show hU.fromSpec ''ᵁ ⊤ ≤ U by simp)).op s))) := by
  have hg : (hU.preimage i).fromSpec ''ᵁ ⊤ ≤ i ⁻¹ᵁ U := by simp
  have hj : hU.fromSpec ''ᵁ ⊤ ≤ U := by simp
  have h := originalLocalCoordinateSquare_unit_section i (hU.preimage i).fromSpec
    (Spec.map (i.app U)) hU.fromSpec (originalClosedAffineChartSquare i U hU)
    M (tilde N) (tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)) e
    ((affineTildePullbackIso (i.app U)).app N) U s
  simp only [Iso.app_hom, Scheme.Hom.comp_preimage] at h
  have hVW : (Spec.map (i.app U)) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) =
      (hU.preimage i).fromSpec ⁻¹ᵁ (i ⁻¹ᵁ U) :=
    congrArg (fun q => q ⁻¹ᵁ U) (originalClosedAffineChartSquare i U hU).symm
  unfold originalAffineChartPullbackIso originalAffinePullbackUnitSection
  generalize hχ : (originalLocalPullbackSquareIso i (hU.preimage i).fromSpec
      (Spec.map (i.app U)) hU.fromSpec (originalClosedAffineChartSquare i U hU)
      M (tilde N) (tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)) e
      ((affineTildePullbackIso (i.app U)).app N)).hom = χ at h ⊢
  refine localCoordinateSection_top_reduce i (hU.preimage i).fromSpec
    (Spec.map (i.app U)) hU.fromSpec M ((Scheme.Modules.pullback i).obj M) (tilde N)
    ((Scheme.Modules.pullback (Spec.map (i.app U))).obj (tilde N))
    (tilde ((ModuleCat.extendScalars (i.app U).hom).obj N))
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (i.app U))).unit.app (tilde N))
    e.hom ((affineTildePullbackIso (i.app U)).hom.app N)
    χ
    U s hg hj (hU.fromSpec ⁻¹ᵁ U) ((hU.preimage i).fromSpec ⁻¹ᵁ (i ⁻¹ᵁ U))
    hU.fromSpec_preimage_self (hU.preimage i).fromSpec_preimage_self
    (hU.fromSpec.image_preimage_le U) ((hU.preimage i).fromSpec.image_preimage_le (i ⁻¹ᵁ U))
    hVW ?_
  exact h

end ArithCoh.Archimedean
